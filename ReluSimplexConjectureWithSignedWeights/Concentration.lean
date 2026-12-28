/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Lines

/-!
# Concentration on the positive lines at equality

Choose one representative of each line among the possible positive sites.
Their total net mass is at least one. The square bound forces exactly p
lines with equal net masses and rules out any mass away from those lines.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Set Function
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d q : ℕ} {ρ : SignedMeasure (Euc d)}

theorem representatives (S : Finset (Euc d)) :
    ∃ T : Finset (Euc d), T ⊆ S ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → b ≠ -a) ∧
      ∀ a ∈ S, a ∈ T ∨ -a ∈ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T,hT,hn,hc⟩ := ih
    by_cases h : -a ∈ T
    · exact ⟨T,hT.trans (Finset.subset_insert _ _),hn,fun b hb => by
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact Or.inr h
        exact hc b hb⟩
    refine ⟨insert a T,Finset.insert_subset_insert _ hT,?_,fun b hb => ?_⟩
    · intro b hb c hc' hne
      rcases Finset.mem_insert.mp hb with rfl|hbT <;>
        rcases Finset.mem_insert.mp hc' with rfl|hc'
      · contradiction
      · exact fun e => h (e ▸ hc')
      · intro e
        exact h (by rw [e,neg_neg]; exact hbT)
      exact hn b hbT c hc' hne
    · rcases Finset.mem_insert.mp hb with rfl|hb
      · exact Or.inl (Finset.mem_insert_self _ _)
      exact (hc b hb).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)

theorem mass_rigid (hp : 1 ≤ p) (hq : q ≤ p) (c : Fin q → ℝ)
    (hs : 1 ≤ ∑ i, c i) (hc : ∑ i, (c i)^2 ≤ 1/(p:ℝ)) :
    q = p ∧ ∑ i, c i = 1 ∧ ∀ i, c i = (p:ℝ)⁻¹ := by
  have hp0 : (0:ℝ) < p := by positivity
  have hq' : (q:ℝ) ≤ p := by exact_mod_cast hq
  have hz := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg ((p:ℝ)*c i-1))
  have he : ∑ i, ((p:ℝ)*c i-1)^2 =
      (p:ℝ)^2*(∑ i, c i^2)-2*(p:ℝ)*(∑ i, c i)+q := by
    simp only [sub_sq,mul_pow,mul_one,one_pow,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [Finset.mul_sum,mul_assoc]
  have hh : (p:ℝ)^2*(∑ i, c i^2) ≤ p := by
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (p:ℝ))).trans ?_
    field_simp
    exact le_rfl
  have hl := mul_le_mul_of_nonneg_left hs hp0.le
  refine ⟨by exact_mod_cast (show (q:ℝ) = p by linarith),?_,fun i => ?_⟩
  · apply mul_left_cancel₀ hp0.ne'
    linarith
  · have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => sq_nonneg ((p:ℝ)*c i-1))).mp (by linarith) i (Finset.mem_univ _)
    apply mul_left_cancel₀ hp0.ne'
    rw [mul_inv_cancel₀ hp0.ne']
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem line_disjoint {u : Fin q → Euc d} (hs : ∀ i j, i ≠ j → u j ≠ u i ∧ u j ≠ -u i) :
    Pairwise (Disjoint on (fun i => ({u i,-u i} : Set (Euc d)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hv hw
  simp only [mem_insert_iff,mem_singleton_iff] at hv hw
  obtain ⟨h₁,h₂⟩ := hs i j hij
  rcases hv with rfl|rfl <;> rcases hw with hw|hw
  · exact h₁ hw.symm
  · exact h₂ (by rw [hw,neg_neg])
  · exact h₂ hw.symm
  · exact h₁ (neg_injective hw).symm

theorem mass_parts (ρ : SignedMeasure (Euc d)) {S : Set (Euc d)} (hS : MeasurableSet S) :
    ρ S = ρ.toJordanDecomposition.posPart.real S - ρ.toJordanDecomposition.negPart.real S := by
  erw [← signedIndicator ρ hS,signedIntegral,integral_indicator_one hS,integral_indicator_one hS]

theorem lines_support (hp : 3 ≤ p) (hd : 1 ≤ d) (hρ : Admissible p ρ)
    (he : corr ρ id kernel = simplexEnergy p) :
    ∃ u : Fin p → Euc d, (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → u j ≠ u i ∧ u j ≠ -u i) ∧
      (∀ i, ρ {u i,-u i} = (p:ℝ)⁻¹) ∧
      (∀ᵐ v ∂ρ.toJordanDecomposition.posPart, ∃ i, v = u i) ∧
      (∀ᵐ v ∂ρ.toJordanDecomposition.negPart, ∃ i, v = u i ∨ v = -u i) := by
  obtain ⟨S,hc,hS⟩ := hρ.2.2
  let A := S.filter (fun v => ‖v‖ = 1)
  have hA : A.card ≤ p := (Finset.card_filter_le _ _).trans hc
  have hA' : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, v ∈ A := by
    filter_upwards [hS,(ae_add_measure_iff.mp hρ.2.1).1] with v hv hv'
    exact Finset.mem_filter.mpr ⟨hv,hv'⟩
  obtain ⟨T,hT,hn,ht⟩ := representatives A
  let u := fun i : Fin T.card => (T.equivFin.symm i).val
  have hu (i) : ‖u i‖ = 1 := (Finset.mem_filter.mp (hT (T.equivFin.symm i).property)).2
  have hr (v : Euc d) (hv : v ∈ T) : ∃ i, v = u i :=
    ⟨T.equivFin ⟨v,hv⟩,by simp [u]⟩
  have hs (i j) (h : i ≠ j) : u j ≠ u i ∧ u j ≠ -u i := by
    have hi : u i ≠ u j := (Subtype.val_injective.comp T.equivFin.symm.injective).ne h
    exact ⟨hi.symm,hn _ (T.equivFin.symm i).property _ (T.equivFin.symm j).property hi⟩
  let L := fun i => ({u i,-u i} : Set (Euc d))
  let U := ⋃ i, L i
  have hm (i) : MeasurableSet (L i) := by unfold L; measurability
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  let P := ρ.toJordanDecomposition.posPart
  let N := ρ.toJordanDecomposition.negPart
  have hpos : P.real U = P.real univ := by
    apply measureReal_congr
    filter_upwards [hA'] with v hv
    have hv' : v ∈ U := by
      rcases ht v hv with h|h
      · obtain ⟨i,rfl⟩ := hr v h
        exact mem_iUnion.mpr ⟨i,by simp [L]⟩
      obtain ⟨i,hi⟩ := hr (-v) h
      exact mem_iUnion.mpr ⟨i,by simp [L,← hi]⟩
    exact propext ⟨fun _ => trivial,fun _ => hv'⟩
  have hmass : ∑ i, ρ (L i) = 1 + N.real univ - N.real U := by
    simp_rw [fun i => mass_parts ρ (hm i)]
    rw [Finset.sum_sub_distrib,← measureReal_iUnion_fintype (line_disjoint hs) hm,
      ← measureReal_iUnion_fintype (line_disjoint hs) hm,hpos]
    have htot := hρ.1
    rw [mass_parts ρ MeasurableSet.univ] at htot
    change P.real univ-N.real univ = 1 at htot
    linarith
  have hle : N.real U ≤ N.real univ := measureReal_mono (subset_univ _)
  obtain ⟨hcard,hsum,hweight⟩ := mass_rigid (by omega : 1 ≤ p)
    ((Finset.card_le_card hT).trans hA) (fun i => ρ (L i)) (by linarith)
    (lines_sq hp hd hρ he u hu hs)
  have hTA := Finset.eq_of_subset_of_card_le hT (by omega)
  have hneg : ∀ᵐ v ∂N, v ∈ U := by
    rw [ae_iff]
    change N Uᶜ = 0
    rw [← measureReal_eq_zero_iff,measureReal_compl hU]
    linarith
  subst p
  refine ⟨u,hu,hs,hweight,?_,?_⟩
  · exact hA'.mono fun v hv => hr v (hTA.symm ▸ hv)
  exact hneg.mono fun v hv => mem_iUnion.mp hv

end ReLUSimplex
end
