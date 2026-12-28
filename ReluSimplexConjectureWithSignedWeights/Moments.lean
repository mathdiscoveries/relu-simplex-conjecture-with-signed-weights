/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Positive

/-!
# The positive-support rank estimate

Finite tensor coordinates realize powers of the Gram kernel. A projection
onto the span indexed by the positive coefficients tests the signed second
moment in each tensor space.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n d m : ℕ}

/-- Coordinates of the kth tensor power with ordered multi-indices. -/
def tensorPower (k : ℕ) (v : Euc d) : EuclideanSpace ℝ (Fin k → Fin d) :=
  WithLp.toLp 2 (fun f => ∏ i, v (f i))

theorem tensor_inner (k : ℕ) (u v : Euc d) :
    inner ℝ (tensorPower k u) (tensorPower k v) = inner ℝ u v ^ k := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tensorPower, Real.inner_apply, ← Finset.prod_mul_distrib]
  simpa using (Fintype.prod_sum (fun _ : Fin k => fun i : Fin d => u i * v i)).symm

variable {ι : Type} [Fintype ι]

/-- Outer product in Euclidean coordinates with the Frobenius inner product. -/
def outer (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun z => v z.1 * v z.2)

theorem outer_inner (u v : EuclideanSpace ℝ ι) :
    inner ℝ (outer u) (outer v) = inner ℝ u v ^ 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [outer]
  ring

theorem projection_test (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ P : EuclideanSpace ℝ (ι × ι), ‖P‖ ^ 2 = finrank ℝ K ∧
      ∀ v, inner ℝ P (outer v) = ‖K.orthogonalProjectionOnto v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ K
  let P := ∑ i, outer (b i : EuclideanSpace ℝ ι)
  have he (v : EuclideanSpace ℝ ι) : inner ℝ P (outer v) = ‖K.orthogonalProjectionOnto v‖ ^ 2 := by
    unfold P
    rw [← b.sum_sq_inner_right, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [outer_inner, inner_orthogonalProjectionOnto_eq_of_mem_left]
  refine ⟨P, ?_, he⟩
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ P (∑ i, outer (b i : EuclideanSpace ℝ ι)) = _
  rw [inner_sum]
  simp only [he, K.norm_orthogonalProjectionOnto_apply (Subtype.property _),
    Submodule.norm_coe, b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem weighted_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : Fin n → V) (x : Fin n → ℝ) :
    ‖∑ i, x i • v i‖ ^ 2 = ∑ i, ∑ j, x i * x j * inner ℝ (v i) (v j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

theorem second_moment (m : ℕ) (hm : 1 ≤ m) (v : Fin n → EuclideanSpace ℝ ι)
    (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ m) :
    1 / (m : ℝ) ≤ ∑ i, ∑ j, x i * x j * inner ℝ (v i) (v j) ^ 2 := by
  classical
  let S := (Finset.univ.filter (fun i => 0 < x i)).image v
  let K := span ℝ (↑S : Set (EuclideanSpace ℝ ι))
  have hk : finrank ℝ K ≤ m := by
    refine (finrank_span_le_card (↑S : Set (EuclideanSpace ℝ ι))).trans ?_
    simpa using (show S.card ≤ m from Finset.card_image_le.trans hpos)
  obtain ⟨P, hP, he⟩ := projection_test K
  let Y := ∑ i, x i • outer (v i)
  have hY : 1 ≤ inner ℝ P Y := by
    unfold Y
    rw [inner_sum, ← hx]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right, he]
    by_cases hi : 0 < x i
    · have hmem : v i ∈ K := subset_span (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
      rw [K.norm_orthogonalProjectionOnto_apply hmem, hv, one_pow, mul_one]
    · have hn := K.norm_orthogonalProjectionOnto_apply_le (v i)
      rw [hv] at hn
      have hl := norm_nonneg (K.orthogonalProjectionOnto (v i))
      simpa only [mul_one] using mul_le_mul_of_nonpos_left
        (show ‖K.orthogonalProjectionOnto (v i)‖ ^ 2 ≤ 1 by nlinarith) (not_lt.mp hi)
  have hPm : ‖P‖^2 ≤ (m : ℝ) := hP.trans_le (by exact_mod_cast hk)
  have hu := real_inner_le_norm P Y
  have hsq : 1 ≤ (m : ℝ) * ‖Y‖^2 := by
    calc
      _ ≤ (‖P‖ * ‖Y‖)^2 := by nlinarith [hY.trans hu]
      _ = ‖P‖^2 * ‖Y‖^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hPm (sq_nonneg _)
  apply (div_le_iff₀' (by positivity : (0 : ℝ) < m)).mpr
  simpa only [Y, weighted_norm, outer_inner] using hsq

theorem even_moment (k m : ℕ) (hm : 1 ≤ m) (v : Fin n → Euc d)
    (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ m) :
    1 / (m : ℝ) ≤ ∑ i, ∑ j, x i * x j * (inner ℝ (v i) (v j) ^ 2)^k := by
  have ht (i : Fin n) : ‖tensorPower k (v i)‖ = 1 := by
    have h := tensor_inner k (v i) (v i)
    rw [real_inner_self_eq_norm_sq, unit_self (hv i), one_pow] at h
    nlinarith [norm_nonneg (tensorPower k (v i))]
  simpa only [tensor_inner, ← pow_mul, Nat.mul_comm k 2] using
    second_moment m hm (fun i => tensorPower k (v i)) x ht hx hpos

/-- If the ambient dimension is small, the identity projection improves
the estimate for the quadratic moment irrespective of the support count. -/
theorem ambient_second (m : ℕ) (hm : 1 ≤ m) (hd : d ≤ m)
    (v : Fin n → Euc d) (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1) :
    1 / (m : ℝ) ≤ ∑ i, ∑ j, x i * x j * inner ℝ (v i) (v j) ^ 2 := by
  let K : Submodule ℝ (Euc d) := ⊤
  have hk : finrank ℝ K ≤ m := by simpa [K]
  obtain ⟨P, hP, he⟩ := projection_test K
  let Y := ∑ i, x i • outer (v i)
  have hY : 1 ≤ inner ℝ P Y := by
    unfold Y
    rw [inner_sum, ← hx]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right, he, K.norm_orthogonalProjectionOnto_apply (show v i ∈ K from mem_top), hv,
      one_pow, mul_one]
  have hPm : ‖P‖^2 ≤ (m : ℝ) := hP.trans_le (by exact_mod_cast hk)
  have hu := real_inner_le_norm P Y
  have hsq : 1 ≤ (m : ℝ) * ‖Y‖^2 := by
    calc
      _ ≤ (‖P‖ * ‖Y‖)^2 := by nlinarith [hY.trans hu]
      _ = ‖P‖^2 * ‖Y‖^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hPm (sq_nonneg _)
  apply (div_le_iff₀' (by positivity : (0 : ℝ) < m)).mpr
  simpa only [Y, weighted_norm, outer_inner] using hsq

end ReLUSimplex
end
