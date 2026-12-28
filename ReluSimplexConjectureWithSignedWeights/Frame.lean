/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Finite
public import ReluSimplexConjectureWithSignedWeights.Penrose

/-!
# The inverse-energy objective for a fixed list

A zero-energy vector has mass zero by the full-slot bound. This places
the ones vector in the range even for a singular Gram matrix, and the
normalized normal-equation solution minimizes the energy.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Matrix
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)

variable {M d : ℕ} {v : Fin M → Euc d}

/-- Gram matrix of the ReLU features. -/
def gram (v : Fin M → Euc d) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j => kernel (inner ℝ (v i) (v j))

theorem gram_symm (v : Fin M → Euc d) : (gram v)ᵀ = gram v := by
  ext i j
  exact congrArg kernel (real_inner_comm _ _)

theorem gram_energy (v : Fin M → Euc d) (x : Fin M → ℝ) :
    energy v x = x ⬝ᵥ gram v *ᵥ x := by
  simp only [energy, mulVec, dotProduct, gram, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem energy_scale (v : Fin M → Euc d) (x : Fin M → ℝ) (c : ℝ) :
    energy v (c • x) = c ^ 2 * energy v x := by
  rw [gram_energy, gram_energy, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

theorem energy_nonneg (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) (x : Fin M → ℝ) :
    0 ≤ energy v x := by
  rw [← gaussian_energy M d hd v x hv]
  exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

theorem mass_zero (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    {x : Fin M → ℝ} (hx : energy v x = 0) : ∑ i, x i = 0 := by
  by_contra h
  have hu : ∑ i, ((∑ j, x j)⁻¹ • x) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ h]
  have hl := (full_slots hM hd hv hu).1
  rw [energy_scale, hx, mul_zero] at hl
  exact (simplexEnergy_pos hM).not_ge hl

theorem gram_swap (v : Fin M → Euc d) (x y : Fin M → ℝ) :
    x ⬝ᵥ gram v *ᵥ y = gram v *ᵥ x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, gram_symm]

theorem gram_solve (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    {H} (hH : Penrose (gram v) H) : gram v *ᵥ H *ᵥ 1 = 1 := by
  let r := gram v *ᵥ H *ᵥ 1 - 1
  have hr : gram v *ᵥ r = 0 := by
    unfold r
    rw [mulVec_sub, mulVec_mulVec (1 : Fin M → ℝ) (gram v) H]
    have he : gram v * (gram v * H) = gram v := by
      calc
        _ = ((gram v * H) * gram v)ᵀ := by rw [transpose_mul, gram_symm, hH.2.2.1]
        _ = _ := by rw [hH.1, gram_symm]
    rw [mulVec_mulVec, he, sub_self]
  have hm := mass_zero hM hd hv (x := r) (by rw [gram_energy, hr, dotProduct_zero])
  apply sub_eq_zero.mp
  change r = 0
  apply dotProduct_self_eq_zero.mp
  calc
    r ⬝ᵥ r = r ⬝ᵥ (gram v *ᵥ H *ᵥ 1 - 1) := rfl
    _ = 0 := by rw [dotProduct_sub, gram_swap, hr, zero_dotProduct, dotProduct_one, hm, sub_zero]

theorem normal_minimum (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1)
    {y : Fin M → ℝ} (hy : gram v *ᵥ y = 1) :
    let R := ∑ i, y i
    0 < R ∧ (∃ x : Fin M → ℝ, (∑ i, x i) = 1 ∧ energy v x = R⁻¹) ∧
      ∀ x : Fin M → ℝ, (∑ i, x i) = 1 → R⁻¹ ≤ energy v x := by
  let R := ∑ i, y i
  have he : energy v y = R := by rw [gram_energy, hy, dotProduct_one]
  have hb (x : Fin M → ℝ) (hx : ∑ i, x i = 1) (a : ℝ) :
      0 ≤ energy v x - 2*a + a^2*R := by
    have hl := energy_nonneg hd hv (x - a • y)
    rw [gram_energy, mulVec_sub, mulVec_smul, hy, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_sub, gram_swap v y x, hy, one_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_one, dotProduct_one, hx,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← gram_energy] at hl
    unfold R
    linarith
  have hR : 0 < R := by
    refine lt_of_le_of_ne (he ▸ energy_nonneg hd hv y) ?_
    intro hz
    let e : Fin M → ℝ := fun i => if i = (⟨0,hM⟩ : Fin M) then 1 else 0
    have h := hb e (by simp [e]) (energy v e / 2 + 1)
    rw [← hz] at h
    linarith
  refine ⟨hR, ⟨R⁻¹ • y, ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hR.ne'
  · rw [energy_scale, he, sq, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
  · intro x hx
    have h := hb x hx R⁻¹
    rw [sq, mul_assoc R⁻¹, inv_mul_cancel₀ hR.ne', mul_one] at h
    change R⁻¹ ≤ _
    linarith

/-- Corollary 2, objective (30). For arbitrary unit lists the pseudoinverse exists,
its entry sum is the reciprocal minimum energy, and only simplices reach the bound.
On a simplex the uniform minimizer is unique. -/
theorem frame_objective (M d : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (v : Fin M → Euc d) (hv : ∀ i, ‖v i‖ = 1) :
    let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j => kernel (inner ℝ (v i) (v j))
    (∃! H, Penrose G H) ∧
    ∀ H, Penrose G H →
      let R := ∑ i, ∑ j, H i j
      0 < R ∧ (∃ x : Fin M → ℝ, (∑ i, x i) = 1 ∧ energy v x = R⁻¹) ∧
      (∀ x : Fin M → ℝ, (∑ i, x i) = 1 → R⁻¹ ≤ energy v x) ∧
      R ≤ (simplexEnergy M)⁻¹ ∧ (R = (simplexEnergy M)⁻¹ ↔ Simplex v) ∧
      (d < M - 1 → R < (simplexEnergy M)⁻¹) ∧
      (Simplex v → ∀ x : Fin M → ℝ, (∑ i, x i) = 1 →
        (energy v x = R⁻¹ ↔ ∀ i, x i = (M : ℝ)⁻¹)) := by

  refine ⟨penrose_existsUnique (gram_symm v), fun H hH => ?_⟩
  have hM' : 1 ≤ M := by omega
  let R := ∑ i, ∑ j, H i j
  have he : (∑ i, (H *ᵥ 1) i) = R := by simp [R, mulVec, dotProduct]
  have hm := normal_minimum hM' hd hv (gram_solve hM' hd hv hH)
  rw [he] at hm
  obtain ⟨hR, ⟨x,hx,hxe⟩, hl⟩ := hm
  have hb := (full_slots hM' hd hv hx).1.trans_eq hxe
  have hR' : R ≤ (simplexEnergy M)⁻¹ := by
    simpa using (one_div_le_one_div_of_le (simplexEnergy_pos hM') hb)
  have heq : R = (simplexEnergy M)⁻¹ ↔ Simplex v := by
    constructor
    · intro h
      rw [h, inv_inv] at hxe
      exact ((full_slots hM' hd hv hx).2.mp hxe).2
    · intro hu
      have hu' := hl (fun _ => (M : ℝ)⁻¹) (by
        simp [mul_inv_cancel₀ (show (M : ℝ) ≠ 0 by positivity)])
      rw [hu.uniform_energy hM'] at hu'
      rw [le_antisymm hb hu', inv_inv]
  refine ⟨hR, ⟨x,hx,hxe⟩, hl, hR', heq, fun h =>
    lt_of_le_of_ne hR' (fun e => h.not_ge (heq.mp e).dimension), ?_⟩
  intro hu z hz
  change energy v z = R⁻¹ ↔ _
  rw [heq.mpr hu, inv_inv, (full_slots hM' hd hv hz).2, and_iff_left hu]

end ReLUSimplex
end
