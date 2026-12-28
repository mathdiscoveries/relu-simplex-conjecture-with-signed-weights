/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Network

/-!
# Minimum-norm coefficients at fixed directions

Without a coefficient box both the limit loss and the realized loss are
quadratic in the student coefficients. Applying the pseudoinverse of the
kernel matrix to the linear term gives a minimizer, and among all minimizers
it is the unique one of least Euclidean length.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Matrix
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ} {v : Fin M → Euc d}

theorem self_nonneg (x : Fin M → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem gram_null (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {x : Fin M → ℝ} (hx : energy v x = 0) :
    gram v *ᵥ x = 0 := by
  let y := gram v *ᵥ x
  have h (t : ℝ) : 0 ≤ t^2*energy v y - 2*t*(y ⬝ᵥ y) := by
    have h := energy_nonneg hd hv (x - t • y)
    rw [gram_energy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, ← gram_energy,
      ← gram_energy, hx, gram_swap v x y] at h
    simp only [smul_eq_mul] at h
    change 0 ≤ 0 - t*(y ⬝ᵥ y) - (t*(y ⬝ᵥ y) - t*(t*energy v y)) at h
    linarith
  have h0 : 0 ≤ y ⬝ᵥ y := self_nonneg y
  have hE := energy_nonneg hd hv y
  apply dotProduct_self_eq_zero.mp
  change y ⬝ᵥ y = 0
  by_contra hn
  have hp : 0 < y ⬝ᵥ y := lt_of_le_of_ne h0 (Ne.symm hn)
  have h1 := h (y ⬝ᵥ y/(energy v y+1))
  have h2 : (y ⬝ᵥ y/(energy v y+1))^2*energy v y - 2*(y ⬝ᵥ y/(energy v y+1))*(y ⬝ᵥ y) =
      -((y ⬝ᵥ y)^2*(energy v y+2)/(energy v y+1)^2) := by field_simp; ring
  rw [h2] at h1
  have h3 : 0 < (y ⬝ᵥ y)^2*(energy v y+2)/(energy v y+1)^2 := by positivity
  linarith

/-- The quadratic part of a loss in normalized coefficients with linear term `r`. -/
def quadObj (v : Fin M → Euc d) (r x : Fin M → ℝ) : ℝ := energy v x - 2*(x ⬝ᵥ r)

theorem min_norm (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {H} (hH : Penrose (gram v) H)
    {r : Fin M → ℝ} (hr : gram v *ᵥ H *ᵥ r = r) :
    (∀ x, quadObj v r (H *ᵥ r) ≤ quadObj v r x) ∧
      ∀ x, quadObj v r x = quadObj v r (H *ᵥ r) →
        x ⬝ᵥ x = (H *ᵥ r) ⬝ᵥ (H *ᵥ r) + (x-H *ᵥ r) ⬝ᵥ (x-H *ᵥ r) := by
  let y := H *ᵥ r
  have hdiff (x : Fin M → ℝ) : quadObj v r x - quadObj v r y = energy v (x-y) := by
    unfold quadObj
    rw [gram_energy v (x-y), mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      gram_swap v y x, show gram v *ᵥ y = r from hr, ← gram_energy, gram_energy v y,
      show gram v *ᵥ y = r from hr, dotProduct_comm r x]
    ring
  refine ⟨fun x => ?_,fun x hx => ?_⟩
  · have := energy_nonneg hd hv (x-y)
    have := hdiff x
    change quadObj v r y ≤ _
    linarith
  · have h0 : energy v (x-y) = 0 := by rw [← hdiff]; exact sub_eq_zero.mpr hx
    have h1 := gram_null hd hv h0
    have hy : (H * gram v) *ᵥ y = y := by
      unfold y
      rw [← mulVec_mulVec, mulVec_mulVec r (gram v) H, mulVec_mulVec, ← mul_assoc, hH.2.1]
    have horth : (x-y) ⬝ᵥ y = 0 := by
      calc
        _ = (x-y) ⬝ᵥ (H * gram v) *ᵥ y := by rw [hy]
        _ = 0 := by rw [dotProduct_mulVec, ← mulVec_transpose, hH.2.2.2, ← mulVec_mulVec, h1,
          mulVec_zero, zero_dotProduct]
    change _ = y ⬝ᵥ y + (x-y) ⬝ᵥ (x-y)
    have hx' : x = (x-y)+y := by simp
    nth_rw 1 2 [hx']
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm y (x-y), horth]
    ring

theorem square_gram {H} (hH : Penrose (gram v) H) : gram v * (gram v * H) = gram v := by
  calc
    _ = ((gram v * H) * gram v)ᵀ := by rw [transpose_mul, gram_symm, hH.2.2.1]
    _ = _ := by rw [hH.1, gram_symm]

theorem score_range (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {w : Fin N → Euc d}
    (hw : ∀ n, ‖w n‖ = 1) (a : Fin N → ℝ) {H} (hH : Penrose (gram v) H) :
    gram v *ᵥ H *ᵥ (score w (scaled a) ∘ v) = score w (scaled a) ∘ v := by
  have hm : (0:ℝ) < M := by positivity
  let s := score w (scaled a) ∘ v
  let y := s - gram v *ᵥ H *ᵥ s
  have hy : gram v *ᵥ y = 0 := by
    unfold y
    rw [mulVec_sub, mulVec_mulVec s (gram v) H, mulVec_mulVec, square_gram hH, sub_self]
  have hE : energy v y = 0 := by rw [gram_energy, hy, dotProduct_zero]
  have hys : y ⬝ᵥ s = 0 := by
    have h (t : ℝ) : 0 ≤ energy w (scaled a) - 2*t*(y ⬝ᵥ s) := by
      have h := loss_nonneg (w := w) (v := v) a (((M:ℝ)*t) • y)
      have he : scaled (((M:ℝ)*t) • y) = t • y := by
        funext i
        simp only [scaled, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [loss_expand hd hw hv, he, energy_scale, hE, smul_dotProduct, smul_eq_mul] at h
      change 0 ≤ _ - 2*(t*(y ⬝ᵥ s)) + _ at h
      linarith
    by_contra hn
    have h1 := h ((energy w (scaled a)+1)/(2*(y ⬝ᵥ s)))
    rw [show 2*((energy w (scaled a)+1)/(2*(y ⬝ᵥ s)))*(y ⬝ᵥ s) = energy w (scaled a)+1 by
      field_simp] at h1
    linarith
  have hyy : y ⬝ᵥ y = 0 := by
    have h : y ⬝ᵥ y = y ⬝ᵥ s - y ⬝ᵥ gram v *ᵥ H *ᵥ s := by rw [← dotProduct_sub]
    rw [h, hys, gram_swap, hy, zero_dotProduct, sub_zero]
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hyy)).symm

theorem scaled_mul (hM : 1 ≤ M) (x : Fin M → ℝ) : scaled ((M:ℝ) • x) = x := by
  have hm : (0:ℝ) < M := by positivity
  funext i
  simp only [scaled, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem scaled_length (hM : 1 ≤ M) (b : Fin M → ℝ) :
    b ⬝ᵥ b = (M:ℝ)^2*(scaled b ⬝ᵥ scaled b) := by
  have hm : (0:ℝ) < M := by positivity
  simp only [dotProduct, scaled, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- Lift the normalized statement to coefficients before division by the width. -/
theorem min_coefficients (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {H}
    (hH : Penrose (gram v) H) {r : Fin M → ℝ} (hr : gram v *ᵥ H *ᵥ r = r)
    {F : (Fin M → ℝ) → ℝ} {c : ℝ} (hF : ∀ b, F b = c + quadObj v r (scaled b)) :
    let y := (M:ℝ) • H *ᵥ r
    (∀ b, F y ≤ F b) ∧ ∀ b, F b = F y → y ⬝ᵥ y ≤ b ⬝ᵥ b ∧ (b ⬝ᵥ b = y ⬝ᵥ y → b = y) := by
  intro y
  have hm : (0:ℝ) < M := by positivity
  have hy : scaled y = H *ᵥ r := scaled_mul hM _
  obtain ⟨h1,h2⟩ := min_norm hd hv hH hr
  refine ⟨fun b => ?_,fun b hb => ?_⟩
  · rw [hF, hF, hy]
    exact add_le_add_right (h1 _) c
  · rw [hF, hF, hy] at hb
    have h := h2 _ (add_left_cancel hb)
    rw [scaled_length hM y, scaled_length hM b, hy, h]
    have h0 := self_nonneg (scaled b - H *ᵥ r)
    refine ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) (sq_nonneg _),fun he => ?_⟩
    have h3 := mul_left_cancel₀ (by positivity : (M:ℝ)^2 ≠ 0) he
    have h4 := sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith :
      (scaled b - H *ᵥ r) ⬝ᵥ (scaled b - H *ᵥ r) = 0))
    funext i
    have h5 := congrFun h4 i
    simp only [scaled] at h5
    rw [div_eq_iff hm.ne'] at h5
    simp only [y, Pi.smul_apply, smul_eq_mul]
    linarith

/-- For the limit loss, the minimum-norm coefficients are proportional to the row sums
of the pseudoinverse. The factor is the width times the zero-correlation kernel value
times the target mean. -/
theorem limit_min_norm (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {H}
    (hH : Penrose (gram v) H) (C μ : ℝ) :
    let y := (M:ℝ) • H *ᵥ ((1/(2*π)*μ) • 1)
    (∀ b, limitLoss C μ v y ≤ limitLoss C μ v b) ∧
      ∀ b, limitLoss C μ v b = limitLoss C μ v y →
        y ⬝ᵥ y ≤ b ⬝ᵥ b ∧ (b ⬝ᵥ b = y ⬝ᵥ y → b = y) := by
  have hm : (0:ℝ) < M := by positivity
  refine min_coefficients hM hd hv hH (r := (1/(2*π)*μ) • 1) ?_ (c := C) (fun b => ?_)
  · rw [mulVec_smul, mulVec_smul, gram_solve hM hd hv hH]
  · unfold limitLoss quadObj
    have he : scaled b = (M:ℝ)⁻¹ • b := by
      funext i; simp only [scaled, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have hs : scaled b ⬝ᵥ ((1/(2*π)*μ) • (1 : Fin M → ℝ)) = 1/(2*π)*μ*((∑ i, b i)/M) := by
      rw [dotProduct_smul, dotProduct_one, smul_eq_mul]
      simp only [scaled, Finset.sum_div]
    rw [hs, he, energy_scale]
    field_simp
    ring

/-- For a realized target, the minimum-norm coefficients are the width times the
pseudoinverse applied to the correlations of the target with the student features. -/
theorem realized_min_norm (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) {w : Fin N → Euc d}
    (hw : ∀ n, ‖w n‖ = 1) (a : Fin N → ℝ) {H} (hH : Penrose (gram v) H) :
    let y := (M:ℝ) • H *ᵥ (score w (scaled a) ∘ v)
    (∀ b, loss w a v y ≤ loss w a v b) ∧
      ∀ b, loss w a v b = loss w a v y →
        y ⬝ᵥ y ≤ b ⬝ᵥ b ∧ (b ⬝ᵥ b = y ⬝ᵥ y → b = y) :=
  min_coefficients hM hd hv hH (score_range hM hd hv hw a hH) (c := energy w (scaled a))
    (fun b => by rw [loss_expand hd hw hv]; unfold quadObj; ring)

end ReLUSimplex
end
