/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.LimitLoss
public import ReluSimplexConjectureWithSignedWeights.Signed

/-!
# Optimization with a positive-entry budget

A mean of the wrong sign cannot be optimal at positive radius. In the
other branch normalization preserves the count of aligned entries and
the signed theorem identifies all cases of equality.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p M d : ℕ} {B : ℝ≥0∞} {μ : ℝ} {b : Fin M → ℝ} {v : Fin M → Euc d}

theorem aligned_mean (hb : InBox B b) (hc : (Finset.univ.filter (fun i => 0 < μ*b i)).card ≤ p)
    (hs : 0 < μ * (∑ i, b i)) :
    B = ∞ ∨ |(∑ i, b i) / (M:ℝ)| ≤ (p:ℝ)*B.toReal/M := by
  rcases hb with h|h
  · exact Or.inl h
  right
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ M)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm := abs_pos.mpr (left_ne_zero_of_mul hs.ne')
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_mul,abs_of_pos hs,Finset.mul_sum]
  let S := Finset.univ.filter (fun i => 0 < μ*b i)
  calc
    _ ≤ ∑ i ∈ S, μ*b i := by
      apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
      intro i hi hi'
      exact le_of_not_gt fun ha => hi' (Finset.mem_filter.mpr ⟨hi,ha⟩)
    _ ≤ ∑ _i ∈ S, |μ| *B.toReal := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) hm.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm (S.card:ℝ) |μ|]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) hm.le

theorem aligned_energy (hM : 1 ≤ M) (hp : 1 ≤ p) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    (hc : (Finset.univ.filter (fun i => 0 < μ*b i)).card ≤ p)
    (hs : 0 < μ * (∑ i, b i)) :
    let z := (∑ i, b i) / (M:ℝ)
    simplexEnergy p * z^2 ≤ energy v b / (M:ℝ)^2 ∧
      (energy v b / (M:ℝ)^2 = simplexEnergy p*z^2 ↔
        Extremal p (atoms v (fun i => b i / (M*z)))) := by
  let s := ∑ i, b i
  have hm : (0:ℝ) < M := by positivity
  have hs' : s ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hx : ∑ i, (s⁻¹ • b) i = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hs'
  have hx' : (Finset.univ.filter (fun i => 0 < (s⁻¹ • b) i)).card ≤ p := by
    refine le_trans (Finset.card_le_card (Finset.monotone_filter_right _ ?_)) hc
    intro i _ hi
    have hh := mul_pos hs hi
    change 0 < μ*s*(s⁻¹*b i) at hh
    rwa [← mul_assoc,mul_assoc μ s, mul_inv_cancel₀ hs',mul_one] at hh
  have he := list_equality p M d hp hd v _ hv hx hx'
  have hl := (positive_weights p M d hp hd v _ hv hx hx').1
  rw [energy_scale,inv_pow,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_ne_zero hs')] at hl
  rw [energy_scale,inv_pow,← div_eq_inv_mul,div_eq_iff (pow_ne_zero 2 hs')] at he
  dsimp only
  rw [mul_div_cancel₀ _ hm.ne',div_pow,← mul_div_assoc,div_left_inj' (by positivity),he]
  exact ⟨div_le_div_of_nonneg_right hl (sq_nonneg _),by simp only [div_eq_inv_mul]; rfl⟩

/-- Corollary 2 for the limit loss. The clipped minimum is attained. The equality
test covers zero, finite positive and infinite boxes and specializes to uniform
coefficients on a simplex at full budget and positive radius. -/
theorem clipped_optimum (M p d : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (hpm : p ≤ M)
    (hd : 1 ≤ d) (hpd : p - 1 ≤ d) (C μ : ℝ) (hμ : μ ≠ 0) (B : ℝ≥0∞) :
    let feasible := fun (v : Fin M → Euc d) (b : Fin M → ℝ) =>
      (∀ i, ‖v i‖ = 1) ∧ InBox B b ∧ (Finset.univ.filter (fun i => 0 < μ * b i)).card ≤ p
    let z₀ := clippedMean M p μ B
    let opt := C - 2 * (1 / (2 * Real.pi)) * μ * z₀ + simplexEnergy p * z₀ ^ 2
    (∃ v b, feasible v b ∧ limitLoss C μ v b = opt) ∧
    ∀ v b, feasible v b →
      let z := (∑ i, b i) / (M : ℝ)
      opt ≤ limitLoss C μ v b ∧
      (limitLoss C μ v b = opt ↔ B = 0 ∨
        (z = z₀ ∧ z ≠ 0 ∧ Extremal p (atoms v (fun i => b i / (M * z))))) ∧
      (p = M → 0 < B → (limitLoss C μ v b = opt ↔ Simplex v ∧ ∀ i, b i = z₀)) := by
  intro feasible β opt
  have hm : 1 ≤ M := by omega
  refine ⟨clipped_value_attained hm hp hpm hd hpd C μ B,fun v b h => ?_⟩
  obtain ⟨hv,hb,hc⟩ := h
  intro z
  have hfull (he : p = M) (hB : 0 < B) :
      limitLoss C μ v b = opt ↔ Simplex v ∧ ∀ i, b i = β := by
    subst p
    exact (clipped_full hm hd hv C μ hμ hb).2.trans (or_iff_right hB.ne')
  refine ⟨?_,?_,hfull⟩
  all_goals
    by_cases hB : B = 0
    · subst B
      have hz (i) : b i = 0 := by simpa using (hb.resolve_left (by simp)) i
      simp [limitLoss,opt,β,clippedMean,energy,hz]
    have hβ : β ≠ 0 := clipped_ne_zero hm hp hμ (pos_of_ne_zero hB)
    have hE := simplexEnergy_pos hp
    have hzero : opt < C := by
      have hq := clipped_quadratic (B := B) M hp μ 0 (Or.inr (by rw [abs_zero]; positivity))
      have he := mul_pos hE (sq_pos_of_ne_zero hβ)
      change simplexEnergy p * β^2 - 2 * (1 / (2 * π)) * μ * β +
        simplexEnergy p * (0-β)^2 ≤ _ at hq
      unfold opt
      linarith only [he,hq]
    have hsign : 0 < μ*β := by
      by_contra! h'
      unfold opt at hzero
      linarith only [hzero,mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 2*(1/(2*π))) h',mul_nonneg hE.le (sq_nonneg β)]
    by_cases ha : 0 < μ * (∑ i, b i)
    case neg =>
      have hle : μ*z ≤ 0 := by
        unfold z
        rw [← mul_div_assoc]
        exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp ha) (by positivity)
      have hlo : C ≤ limitLoss C μ v b := by
        change C ≤ C-2*(1/(2*π))*μ*z + energy v b/(M:ℝ)^2
        linarith only [mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ 2*(1/(2*π))) hle,
          div_nonneg (energy_nonneg hd hv b) (sq_nonneg (M:ℝ))]
      have hne : z ≠ β := fun h => hsign.not_ge (h ▸ hle)
      first | exact hzero.le.trans hlo | simp [hB,hne,(hzero.trans_le hlo).ne']
    obtain ⟨hl,he⟩ := aligned_energy hm hp hd hv hc ha
    have hq : opt + simplexEnergy p*(z-β)^2 ≤
        C-2*(1/(2*π))*μ*z+simplexEnergy p*z^2 := by
      unfold opt β z
      linarith only [clipped_quadratic M hp μ _ (aligned_mean hb hc ha)]
    have hbound : opt + simplexEnergy p*(z-β)^2 ≤ limitLoss C μ v b :=
      hq.trans (add_le_add_right hl _)
  · exact (le_add_of_nonneg_right (mul_nonneg hE.le (sq_nonneg _))).trans hbound
  rw [or_iff_right hB,← he]
  constructor
  · intro h
    have hz : z = β := by
      by_contra hn
      linarith only [h,hbound,mul_pos hE (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    refine ⟨hz,hz.symm ▸ hβ,?_⟩
    change C-2*(1/(2*π))*μ*z + energy v b/(M:ℝ)^2 = opt at h
    change energy v b/(M:ℝ)^2 = simplexEnergy p*z^2
    rw [hz] at h ⊢
    exact add_left_cancel h
  · rintro ⟨hz,_,h⟩
    change C-2*(1/(2*π))*μ*z + energy v b/(M:ℝ)^2 = opt
    change energy v b/(M:ℝ)^2 = simplexEnergy p*z^2 at h
    rw [h,hz]

end ReLUSimplex
end
