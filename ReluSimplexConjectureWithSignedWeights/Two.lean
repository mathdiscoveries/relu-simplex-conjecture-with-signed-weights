/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Pair

/-!
# Equality for the two-site signed problem

With antipodal positive sites the untilted test reaches its maximum
only on their common line. Equality thus reduces to a two-entry list,
where the full-slot theorem fixes both net weights.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {u v : Euc d}

theorem antipodal_cap (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    potential u u 0 v ≤ 1/4 ∧ (potential u u 0 v = 1/4 ↔ v = u ∨ v = -u) := by
  have ht := unit_inner hu hv
  have hl := ht.1
  have hr := ht.2
  have he : potential u u 0 v = (kernel (inner ℝ u v) + kernel (-inner ℝ u v)) / 2 := by
    simp [potential]
  rw [he]
  have hb := cap_disk (x := inner ℝ u v) (y := 0) (by nlinarith)
  rw [abs_zero, cap_zero] at hb
  refine ⟨hb,fun h => ?_,?_⟩
  · by_contra hn
    push Not at hn
    have hn₁ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.1))
    have hn₂ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.2))
    rw [norm_sub_sq_real,hv,hu,real_inner_comm u v] at hn₁
    rw [norm_sub_sq_real,hv,norm_neg,hu,inner_neg_right,real_inner_comm u v] at hn₂
    have h₁ : inner ℝ u v < 1 := by linarith
    have h₂ : -1 < inner ℝ u v := by linarith
    have hh : -inner ℝ u v ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
    have h₃ : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have h₄ : (-1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
    rcases le_total 0 (inner ℝ u v) with h0|h0
    · have hm := slopeK_mono.monotoneOn hh ht (by linarith)
      linarith [kernel_support_strict ht h₃ h₁.ne', kernel_support hh h₄,
        kernel_one,kernel_neg_one,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₁.le)]
    · have hm := slopeK_mono.monotoneOn ht hh (by linarith)
      linarith [kernel_support_strict ht h₄ h₂.ne, kernel_support hh h₃,
        kernel_one,kernel_neg_one,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h₂.le)]
  · rintro (rfl|rfl) <;> simp only [inner_neg_right, unit_self hu, neg_neg, kernel_one,
      kernel_neg_one] <;> norm_num

theorem supported_pair {ρ : SignedMeasure (Euc d)}
    (hp : ∀ᵐ w ∂ρ.toJordanDecomposition.posPart, w = u ∨ w = v)
    (hn : ∀ᵐ w ∂ρ.toJordanDecomposition.negPart, w = u ∨ w = v) (hne : u ≠ v) :
    ∃ x : Fin 2 → ℝ, ρ = atoms ![u,v] x := by
  let w := fun a => ρ.toJordanDecomposition.posPart.real {a} -
      ρ.toJordanDecomposition.negPart.real {a}
  have hi (μ : Measure (Euc d)) [IsFiniteMeasure μ]
      (h : ∀ᵐ a ∂μ, a = u ∨ a = v) (f : Euc d → ℝ) :
      (∫ a, f a ∂μ) = μ.real {u} * f u + μ.real {v} * f v := by
    conv_lhs => rw [(Measure.ae_eq_or_eq_iff_eq_dirac_add_dirac hne).mp h]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ _))
      ((integrable_dirac (by simp)).smul_measure (measure_ne_top μ _))]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def]
  refine ⟨![w u,w v], ?_⟩
  ext S hS
  rw [← signedIndicator ρ hS, ← signedIndicator (atoms _ _) hS, atoms_integral, signedIntegral,
    hi _ hp, hi _ hn, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w]
  ring

theorem antipodal_bound (hd : 1 ≤ d) (hu : ‖u‖ = 1)
    (ρ : SignedMeasure (Euc d)) (hm : ρ Set.univ = 1)
    (hρ : ∀ᵐ w ∂ρ.totalVariation, ‖w‖ = 1)
    (hp : ∀ᵐ w ∂ρ.toJordanDecomposition.posPart, w = u ∨ w = -u) :
    let Q := signedIntegral ρ (fun a => signedIntegral ρ (fun b => kernel (inner ℝ a b)))
    simplexEnergy 2 ≤ Q ∧ (Q = simplexEnergy 2 → Extremal 2 ρ) := by
  have ha : ∀ᵐ w ∂ρ.toJordanDecomposition.posPart, potential u u 0 w = 1/4 := by
    filter_upwards [hp, (ae_add_measure_iff.mp hρ).1] with w hw hw'
    exact (antipodal_cap hu hw').2.mpr hw
  have hh := probe_bound hd hu hu 0 (1/4) ρ hm hρ ha (fun _ hw => (antipodal_cap hu hw).1)
  rw [show (2:ℝ)*(1/4)-(1/4+0^2) = simplexEnergy 2 by rw [simplexEnergy_two]; norm_num] at hh
  refine ⟨hh.1, fun he => ?_⟩
  have hn : ∀ᵐ w ∂ρ.toJordanDecomposition.negPart, w = u ∨ w = -u := by
    filter_upwards [hh.2 he, (ae_add_measure_iff.mp hρ).2] with w hw hw'
    exact (antipodal_cap hu hw').2.mp hw
  have hne : u ≠ -u := by
    intro h
    have hh' := congrArg (fun x => inner ℝ u x) h
    simp only [inner_neg_right, unit_self hu] at hh'
    norm_num at hh'
  obtain ⟨x,rfl⟩ := supported_pair hp hn hne
  rw [← signedIntegral_one, atoms_integral] at hm
  simp only [mul_one] at hm
  rw [atoms_energy] at he
  have hv (i : Fin 2) : ‖(![u,-u] : Fin 2 → Euc d) i‖ = 1 := by fin_cases i <;> simp [hu]
  obtain ⟨hx,hv'⟩ := (full_slots (by decide) hd hv hm).2.mp he
  refine ⟨![u,-u],hv',0,le_rfl,fun _ => rfl,?_⟩
  rw [zero_smul, sub_zero, add_zero, one_smul, funext hx]

theorem two_signed_bound (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d)) (hρ : Admissible 2 ρ) :
    let Q := signedIntegral ρ (fun a => signedIntegral ρ (fun b => kernel (inner ℝ a b)))
    simplexEnergy 2 ≤ Q ∧ (Q = simplexEnergy 2 ↔ Extremal 2 ρ) := by
  obtain ⟨hm,hunit,S,hcard,hs⟩ := hρ
  let T := S.filter (fun v => ‖v‖ = 1)
  have hc : T.card ≤ 2 := (Finset.card_filter_le _ _).trans hcard
  have ht : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, v ∈ T := by
    filter_upwards [hs, (ae_add_measure_iff.mp hunit).1] with v hv hv'
    exact Finset.mem_filter.mpr ⟨hv,hv'⟩
  by_cases h : T.card ≤ 1
  · have hh := (strict_decrease 1 2 le_rfl (by decide)).trans_le
      (one_signed_bound hd ρ ⟨hm,hunit,T,h,ht⟩).1
    exact ⟨hh.le,fun he => (hh.ne' he).elim,fun h => h.energy_eq (by decide)⟩
  obtain ⟨u,v,hne,he⟩ := Finset.card_eq_two.mp (show T.card = 2 by omega)
  have hu : ‖u‖ = 1 := (Finset.mem_filter.mp (show u ∈ T by rw [he]; simp)).2
  have hv : ‖v‖ = 1 := (Finset.mem_filter.mp (show v ∈ T by rw [he]; simp)).2
  simp only [he, Finset.mem_insert, Finset.mem_singleton] at ht
  by_cases ha : u = -v
  · have hv' : v = -u := by rw [ha, neg_neg]
    rw [hv'] at ht
    obtain ⟨hb,hh⟩ := antipodal_bound hd hu ρ hm hunit ht
    exact ⟨hb,hh,fun h => h.energy_eq (by decide)⟩
  have hh := pair_strict hd hu hv hne ha ρ hm hunit ht
  exact ⟨hh.le,fun he => (hh.ne' he).elim,fun h => h.energy_eq (by decide)⟩

end ReLUSimplex
end
