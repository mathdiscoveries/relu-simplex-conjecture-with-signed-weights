/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Reflection

/-!
# Rigidity of the oriented frame

The second and fourth moments give zero variance of the squared off-diagonal
entries. In the null relation with positive coefficients, each row then
bounds its coefficient by the average. Equality fixes all orientations.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {ρ : SignedMeasure (Euc d)} {u : Fin p → Euc d}

theorem offdiag_rigid (hp : 3 ≤ p) (hu : ∀ i, ‖u i‖ = 1)
    (hm : ∀ k : ℕ, (∑ i, ∑ j, (inner ℝ (u i) (u j)^2)^(k+1)) / (p:ℝ)^2 =
      avg p (fun t => (t^2)^(k+1))) :
    ∀ i j, i ≠ j → -1/((p:ℝ)-1) ≤ inner ℝ (u i) (u j) := by
  let s := -1/((p:ℝ)-1)
  let a := fun i j => inner ℝ (u i) (u j)^2
  have hp0 : (0:ℝ) < p := by positivity
  have hs : s < 0 := div_neg_of_neg_of_pos (by norm_num)
    (sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)))
  have h (k : ℕ) : ∑ i, ∑ j, (a i j)^(k+1) = (p:ℝ)*(1+((p:ℝ)-1)*(s^2)^(k+1)) := by
    have hh := (div_eq_iff (by positivity : (p:ℝ)^2 ≠ 0)).mp (hm k)
    rw [hh]
    simp only [avg,one_pow,s]
    field_simp
  have h1 := h 0
  have h2 := h 1
  norm_num at h1 h2
  let f := fun i j => (a i j - s^2)^2
  have he : ∑ i, ∑ j, f i j = (p:ℝ)*(1-s^2)^2 := by
    simp only [f,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,
      ← Finset.mul_sum,h1,h2]
    ring
  let g := fun (i j : Fin p) => if i = j then (1-s^2)^2 else 0
  have hg : ∑ i : Fin p, ∑ j, g i j = (p:ℝ)*(1-s^2)^2 := by simp [g]
  have hle (i j) : g i j ≤ f i j := by
    unfold g f a
    split
    · subst j; rw [unit_self (hu i),one_pow]
    exact sq_nonneg _
  intro i j hij
  have hi := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle i j))).mp (hg.trans he.symm) i (Finset.mem_univ _)
  have h' := (Finset.sum_eq_sum_iff_of_le (fun j _ => hle i j)).mp hi j (Finset.mem_univ _)
  rw [eq_comm] at h'
  simp only [g,hij,ite_false,f,sq_eq_zero_iff,sub_eq_zero] at h'
  change s ≤ _
  unfold a at h'
  nlinarith

theorem oriented_rigid (hp : 3 ≤ p) (hu : ∀ i, ‖u i‖ = 1)
    (hl : ∀ i j, i ≠ j → -1/((p:ℝ)-1) ≤ inner ℝ (u i) (u j))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i) (hz : ∑ i, c i • u i = 0) :
    Simplex u ∧ ∀ i j, c i = c j := by
  let s := -1/((p:ℝ)-1)
  have hp0 : (0:ℝ) < p := by positivity
  have hm : (0:ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  let a := fun i j => c j*s + if i = j then c i*(1-s) else 0
  let b := fun i j => c j*inner ℝ (u i) (u j)
  have hab (i j : Fin p) : a i j ≤ b i j := by
    by_cases h : i = j
    · subst j; unfold a b; rw [ite_eq_left rfl,unit_self (hu i)]; linarith
    unfold a b
    rw [ite_eq_right h,add_zero]
    exact mul_le_mul_of_nonneg_left (hl i j h) (hc j).le
  have ha (i : Fin p) : ∑ j, a i j = ((p:ℝ)*c i-∑ j, c j)/((p:ℝ)-1) := by
    simp only [a,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,s]
    field_simp
    ring
  have hb (i : Fin p) : ∑ j, b i j = 0 := by
    have h := congrArg (fun z => inner ℝ (u i) z) hz
    simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using h
  have hle (i : Fin p) : c i ≤ (∑ j, c j)/p := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hab i j)
    rw [ha,hb,div_le_iff₀ hm,zero_mul,sub_nonpos] at h
    exact (le_div_iff₀' hp0).mpr h
  have he (i : Fin p) : c i = (∑ j, c j)/p := by
    refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)).mp ?_ i
      (Finset.mem_univ _)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  refine ⟨⟨hu,fun i j hij => ?_⟩,fun i j => (he i).trans (he j).symm⟩
  have h : ∑ j, a i j = ∑ j, b i j := by rw [ha,hb,he i,mul_div_cancel₀ _ hp0.ne',sub_self,zero_div]
  have hh := (Finset.sum_eq_sum_iff_of_le (fun j _ => hab i j)).mp h j (Finset.mem_univ _)
  unfold a b at hh
  rw [ite_eq_right hij,add_zero] at hh
  exact mul_left_cancel₀ (hc j).ne' hh.symm

end ReLUSimplex
end
