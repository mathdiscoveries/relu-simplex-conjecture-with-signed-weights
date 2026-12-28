/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Geometry

/-!
# The supporting-line estimate for nonnegative coefficients

The diagonal gap controls deviations from uniform weights. Equality off the
diagonal then determines each inner product separately.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex

local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {v : Fin p → Euc d} {x : Fin p → ℝ}

theorem Simplex.uniform_energy (hv : Simplex v) (hp : 1 ≤ p) :
    energy v (fun _ => (p : ℝ)⁻¹) = simplexEnergy p := by
  by_cases h : p = 1
  · subst p
    simp [energy, simplexEnergy, hv.1 0, kernel_one]
  have hsum (i : Fin p) : (∑ j, kernel (inner ℝ (v i) (v j))) =
      kernel 1 + ((p : ℝ) - 1) * kernel (-1 / ((p : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), unit_self (hv.1 i),
      Finset.sum_congr rfl (fun j hj => congrArg kernel (hv.2 i j (Finset.mem_erase.mp hj).1.symm)),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hp, Nat.cast_one]
  have hpos : (0 : ℝ) < p := by positivity
  simp only [energy, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, simplexEnergy, ite_eq_right h]
  field_simp

theorem sum_sq_gap (hp : 1 ≤ p) (hx : ∑ i, x i = 1) :
    (∑ i, (x i - (p : ℝ)⁻¹)^2) = (∑ i, x i ^ 2) - (p : ℝ)⁻¹ := by
  have h : (0 : ℝ) < p := by positivity
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem affine_sum (v : Fin p → Euc d) (hx : ∑ i, x i = 1) (A B J : ℝ) :
    (∑ i, ∑ j, x i * x j * (A + B * inner ℝ (v i) (v j) + if i = j then J else 0)) =
      A + B * ‖∑ i, x i • v i‖ ^ 2 + J * ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 1
  · congr 1
    · simp only [← Finset.sum_mul, ← Finset.mul_sum, hx, mul_one, one_mul]
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The tangent argument also records the centroid penalty needed in the loss comparison. -/
theorem positive_energy (hp : 2 ≤ p) (hv : ∀ i, ‖v i‖ = 1)
    (hx : ∑ i, x i = 1) (hx' : ∀ i, 0 ≤ x i) :
    simplexEnergy p + slopeK (-1 / ((p : ℝ) - 1)) * ‖∑ i, x i • v i‖ ^ 2 ≤ energy v x ∧
    (energy v x = simplexEnergy p ↔ (∀ i, x i = (p : ℝ)⁻¹) ∧ Simplex v) := by
  let s := -1 / ((p : ℝ) - 1)
  let B := slopeK s
  let A := kernel s - B * s
  let J := kernel 1 - (kernel s + B * (1 - s))
  let T := fun i j => x i * x j * (A + B * inner ℝ (v i) (v j) + if i = j then J else 0)
  let F := fun i j => x i * x j * kernel (inner ℝ (v i) (v j))
  obtain ⟨hl, hr⟩ := angle_bounds hp
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hl, hr.le⟩
  have hJ : 0 < J := sub_pos.mpr (kernel_support_strict hs ⟨by norm_num, le_rfl⟩ hr.ne')
  have ht (i j : Fin p) : T i j ≤ F i j := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hx' i) (hx' j))
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, unit_self (hv i)]
      unfold A J
      exact le_of_eq (by ring)
    · rw [ite_eq_right h]
      unfold A B
      linarith [kernel_support hs (unit_inner (hv i) (hv j))]
  have hrow (i : Fin p) : ∑ j, T i j ≤ ∑ j, F i j :=
    Finset.sum_le_sum (fun j _ => ht i j)
  let G := ∑ i, (x i - (p : ℝ)⁻¹)^2
  let D := B * ‖∑ i, x i • v i‖ ^ 2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := mul_nonneg (slopeK_nonneg s) (sq_nonneg _)
  have hsum : (∑ i, ∑ j, T i j) = simplexEnergy p + D + J*G := by
    rw [show (∑ i, ∑ j, T i j) = _ from affine_sum v hx A B J,
      simplexEnergy_affine hp B]
    unfold G D A J s
    rw [sum_sq_gap (by omega) hx]
    ring
  have hbound : (∑ i, ∑ j, T i j) ≤ energy v x := Finset.sum_le_sum (fun i _ => hrow i)
  refine ⟨by rw [hsum] at hbound; exact (le_add_of_nonneg_right (mul_nonneg hJ.le hG)).trans hbound,
    ?_, ?_⟩
  · intro he
    have hzero : G = 0 := by
      by_contra hn
      linarith [mul_pos hJ (lt_of_le_of_ne hG (Ne.symm hn))]
    have heq : (∑ i, ∑ j, T i j) = ∑ i, ∑ j, F i j := by
      change _ = energy v x
      linarith [mul_nonneg hJ.le hG]
    have hx0 (i : Fin p) : x i = (p : ℝ)⁻¹ := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        sq_nonneg (x j - (p : ℝ)⁻¹))).mp hzero i (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    refine ⟨hx0, hv, fun i j hij => ?_⟩
    have hi := (Finset.sum_eq_sum_iff_of_le (fun k _ => hrow k)).mp heq i (Finset.mem_univ _)
    have hij' := (Finset.sum_eq_sum_iff_of_le (fun k _ => ht i k)).mp hi j (Finset.mem_univ _)
    have hpos : 0 < x i * x j := by rw [hx0, hx0]; positivity
    have hh := mul_left_cancel₀ hpos.ne' hij'
    rw [ite_eq_right hij] at hh
    by_contra hn
    unfold A B at hh
    linarith [kernel_support_strict hs (unit_inner (hv i) (hv j)) hn]
  · rintro ⟨h, hu⟩
    rw [funext h, hu.uniform_energy (by omega)]

end ReLUSimplex
end
