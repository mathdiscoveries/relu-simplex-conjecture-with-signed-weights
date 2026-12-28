/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Clipping

/-!
# Joint optimization of the limiting loss at full budget

Normalization by a nonzero sum turns arbitrary real coefficients into
mass-one weights. The zero-sum branch needs only nonnegativity. The
projection inequality for the scalar mean forces every optimizer to
have the clipped mean.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p M d : ℕ} {B : ℝ≥0∞} {μ : ℝ} {b : Fin M → ℝ} {v : Fin M → Euc d}

theorem full_energy (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) (b : Fin M → ℝ) :
    let s := ∑ i, b i
    simplexEnergy M * s^2 ≤ energy v b ∧
      (s ≠ 0 → (energy v b = simplexEnergy M * s^2 ↔ Simplex v ∧ ∀ i, b i = s / M)) := by
  intro s
  by_cases hs : s = 0
  · exact ⟨by rw [hs, sq, mul_zero, mul_zero]; exact energy_nonneg hd hv b, fun h => (h hs).elim⟩
  have hx : ∑ i, (s⁻¹ • b) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs
  obtain ⟨hl,he⟩ := full_slots hM hd hv hx
  rw [energy_scale, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero hs)] at hl
  rw [energy_scale, inv_pow, ← div_eq_inv_mul, div_eq_iff (pow_ne_zero 2 hs)] at he
  refine ⟨hl, fun _ => he.trans ?_⟩
  rw [and_comm]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, div_eq_iff hs, mul_comm, div_eq_mul_inv]

theorem mean_in_box (hb : InBox B b) :
    B = ∞ ∨ |(∑ i, b i) / (M : ℝ)| ≤ (M : ℝ) * B.toReal / M := by
  rcases hb with h|h
  · exact Or.inl h
  right
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ M by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem clipped_full (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    (C μ : ℝ) (hμ : μ ≠ 0) (hb : InBox B b) :
    let β := clippedMean M M μ B
    let opt := C - 2 * (1 / (2 * π)) * μ * β + simplexEnergy M * β^2
    opt ≤ limitLoss C μ v b ∧
      (limitLoss C μ v b = opt ↔ B = 0 ∨ (Simplex v ∧ ∀ i, b i = β)) := by
  intro β opt
  let s := ∑ i, b i
  let z := s / (M : ℝ)
  have hpos : (0:ℝ) < M := by positivity
  have hE := simplexEnergy_pos hM
  obtain ⟨hl,he⟩ := full_energy hM hd hv b
  have hq : opt + simplexEnergy M * (z-β)^2 ≤
      C - 2 * (1 / (2 * π)) * μ * z + simplexEnergy M * z^2 := by
    unfold opt β z s
    linarith [clipped_quadratic M hM μ _ (mean_in_box hb)]
  have hdiv : simplexEnergy M * z^2 ≤ energy v b / (M:ℝ)^2 := by
    rw [show z = s / M from rfl, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl (sq_nonneg _)
  have hbound : opt + simplexEnergy M * (z-β)^2 ≤ limitLoss C μ v b :=
    hq.trans (add_le_add_right hdiv _)
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hE.le (sq_nonneg _))).trans hbound, ?_⟩
  by_cases hB : B = 0
  · subst B
    have hz (i : Fin M) : b i = 0 := by
      simpa using (hb.resolve_left (by simp)) i
    simp [limitLoss, opt, β, clippedMean, energy, hz]
  have hβ : β ≠ 0 := clipped_ne_zero hM hM hμ (pos_of_ne_zero hB)
  rw [or_iff_right hB]
  constructor
  · intro h
    have hz : z = β := by
      by_contra hn
      linarith [mul_pos hE (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    have hs : s ≠ 0 := by
      intro h0
      apply hβ
      rw [← hz, show z = s / M from rfl, h0, zero_div]
    have heq : energy v b / (M:ℝ)^2 = simplexEnergy M * z^2 := by
      change C - 2 * (1 / (2 * π)) * μ * z + energy v b / (M:ℝ)^2 = opt at h
      rw [hz] at h ⊢
      exact add_left_cancel h
    rw [show z = s / M from rfl, div_pow, ← mul_div_assoc, div_left_inj' (by positivity)] at heq
    rw [← hz]
    exact (he hs).mp heq
  · rintro ⟨hu,hb'⟩
    have hz : z = β := by
      simp only [z,s,hb',Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    have hs : s ≠ 0 := fun h0 => hβ (by rw [← hz, show z = s / M from rfl, h0, zero_div])
    have heq := (he hs).mpr ⟨hu,fun i => (hb' i).trans hz.symm⟩
    unfold limitLoss
    rw [heq, mul_div_assoc, ← div_pow]
    change C - 2 * (1 / (2 * π)) * μ * z + simplexEnergy M * z^2 = opt
    rw [hz]

end ReLUSimplex
end
