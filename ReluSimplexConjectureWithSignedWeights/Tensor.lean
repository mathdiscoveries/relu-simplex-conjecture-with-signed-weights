/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Moments
public import ReluSimplexConjectureWithSignedWeights.Comparison

/-!
# Cross moments of a sample and a short list

A bound on the sample second moment in degree one passes to every positive
tensor degree. Projecting the sample tensors onto the span of the M student
tensors then bounds the squared pairing of the two weighted second moments
by a multiple of the second moment of the student.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Module Submodule
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ} {ι : Type} [Fintype ι]

theorem span_energy (g : Fin M → EuclideanSpace ℝ ι) (f : Fin N → EuclideanSpace ℝ ι)
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ q, ∑ n, inner ℝ q (f n)^2 ≤ D*‖q‖^2) :
    ∑ n, ‖(span ℝ (Set.range g)).orthogonalProjectionOnto (f n)‖^2 ≤ M*D := by
  let K := span ℝ (Set.range g)
  let b := stdOrthonormalBasis ℝ K
  have hk : finrank ℝ K ≤ M := (finrank_range_le_card (R := ℝ) g).trans_eq (Fintype.card_fin M)
  have h (n) : ‖K.orthogonalProjectionOnto (f n)‖^2 =
      ∑ j, inner ℝ (b j : EuclideanSpace ℝ ι) (f n)^2 := by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ∑ n, ‖K.orthogonalProjectionOnto (f n)‖^2 ≤ _
  simp_rw [h]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => hf (b j : EuclideanSpace ℝ ι)).trans ?_
  simp only [Submodule.norm_coe, b.orthonormal.1, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hD

theorem projected_cross (g : Fin M → EuclideanSpace ℝ ι) (f : Fin N → EuclideanSpace ℝ ι)
    (hf1 : ∀ n, ‖f n‖ = 1) {D L : ℝ} (hD : 0 ≤ D)
    (hf : ∀ q, ∑ n, inner ℝ q (f n)^2 ≤ D*‖q‖^2)
    {α : Fin N → ℝ} (hα : ∀ n, |α n| ≤ L) (x : Fin M → ℝ) :
    (∑ i, ∑ n, x i*α n*inner ℝ (f n) (g i)^2)^2 ≤
      L^2*(D*min (M*D) N)*(∑ i, ∑ j, x i*x j*inner ℝ (g i) (g j)^2) := by
  let K := span ℝ (Set.range g)
  let P := fun n => K.starProjection (f n)
  have hP (n) (z) (hz : z ∈ K) : inner ℝ (P n) z = inner ℝ (f n) z := by
    have h := K.starProjection_inner_eq_zero (f n) z hz
    rw [inner_sub_left] at h
    exact (sub_eq_zero.mp h).symm
  have hPK (n) : P n ∈ K := K.starProjection_apply_mem _
  have hPn (n) : ‖P n‖ = ‖K.orthogonalProjectionOnto (f n)‖ := rfl
  let T := ∑ n, α n • outer (P n)
  let Y := ∑ i, x i • outer (g i)
  have hTY : inner ℝ Y T = ∑ i, ∑ n, x i*α n*inner ℝ (f n) (g i)^2 := by
    unfold T Y
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, outer_inner]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
    rw [real_inner_comm (P n) (g i), hP n _ (subset_span ⟨i,rfl⟩)]
    ring
  have hY : ‖Y‖^2 = ∑ i, ∑ j, x i*x j*inner ℝ (g i) (g j)^2 := by
    unfold Y
    simp only [weighted_norm, outer_inner]
  have hsum : ∑ n, ‖P n‖^2 ≤ min (M*D) N := by
    refine le_min (span_energy g f hD hf) ?_
    refine (Finset.sum_le_sum fun n _ => ?_ : _ ≤ ∑ _n : Fin N, (1:ℝ)).trans (by simp)
    have h := K.norm_orthogonalProjectionOnto_apply_le (f n)
    rw [hf1] at h
    rw [hPn]
    exact pow_le_one₀ (norm_nonneg _) h
  have hT : ‖T‖^2 ≤ L^2*(D*min (M*D) N) := by
    unfold T
    rw [weighted_norm]
    simp only [outer_inner]
    calc
      _ ≤ ∑ n, ∑ m, L^2*inner ℝ (P n) (f m)^2 := by
        refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
        rw [real_inner_comm (P m) (P n), hP m _ (hPK n), real_inner_comm (P n) (f m)]
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (sq_nonneg _)
        rw [abs_mul, sq]
        exact mul_le_mul (hα n) (hα m) (abs_nonneg _) ((abs_nonneg _).trans (hα n))
      _ ≤ ∑ n, L^2*(D*‖P n‖^2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hD) (sq_nonneg _)
  rw [← hTY, ← hY]
  have h := abs_real_inner_le_norm Y T
  calc
    _ = |inner ℝ Y T|^2 := (sq_abs _).symm
    _ ≤ (‖Y‖*‖T‖)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖T‖^2*‖Y‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (sq_nonneg _)

theorem tensor_norm (k : ℕ) {v : Euc d} (hv : ‖v‖ = 1) : ‖tensorPower k v‖ = 1 := by
  have h := tensor_inner k v v
  rw [real_inner_self_eq_norm_sq, unit_self hv, one_pow] at h
  nlinarith [norm_nonneg (tensorPower k v)]

theorem tensor_operator (k : ℕ) (f : Fin N → Euc d) (hf1 : ∀ n, ‖f n‖ = 1) {D : ℝ}
    (hf : ∀ q, ∑ n, inner ℝ q (f n)^2 ≤ D*‖q‖^2)
    (q : EuclideanSpace ℝ (Fin (k+1) → Fin d)) :
    ∑ n, inner ℝ q (tensorPower (k+1) (f n))^2 ≤ D*‖q‖^2 := by
  let r := fun z : Fin k → Fin d => (WithLp.toLp 2 (fun a : Fin d => q (Fin.cons a z)) : Euc d)
  have hsplit (F : (Fin (k+1) → Fin d) → ℝ) :
      ∑ z, F z = ∑ z : Fin k → Fin d, ∑ a : Fin d, F (Fin.cons a z) := by
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin d)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl
  have hq : ‖q‖^2 = ∑ z, ‖r z‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    exact hsplit _
  have hi (n) : inner ℝ q (tensorPower (k+1) (f n)) =
      ∑ z, inner ℝ (r z) (f n)*tensorPower k (f n) z := by
    rw [PiLp.inner_apply, hsplit]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [tensorPower, Real.inner_apply, r, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hc (n) : inner ℝ q (tensorPower (k+1) (f n))^2 ≤ ∑ z, inner ℝ (r z) (f n)^2 := by
    rw [hi]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    have h : ∑ z, tensorPower k (f n) z^2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (tensorPower k (f n))
      simp only [Real.norm_eq_abs, sq_abs, tensor_norm k (hf1 n), one_pow] at h
      exact h.symm
    rw [h, mul_one]
  calc
    _ ≤ ∑ n, ∑ z, inner ℝ (r z) (f n)^2 := Finset.sum_le_sum fun n _ => hc n
    _ = ∑ z, ∑ n, inner ℝ (r z) (f n)^2 := Finset.sum_comm
    _ ≤ ∑ z, D*‖r z‖^2 := Finset.sum_le_sum fun z _ => hf _
    _ = _ := by rw [← Finset.mul_sum, hq]

theorem moment_cross {k : ℕ} (hk : 1 ≤ k) (v : Fin M → Euc d) (w : Fin N → Euc d)
    (hw : ∀ n, ‖w n‖ = 1) {D L : ℝ} (hD : 0 ≤ D)
    (hq : ∀ q, ∑ n, inner ℝ q (w n)^2 ≤ D*‖q‖^2)
    {α : Fin N → ℝ} (hα : ∀ n, |α n| ≤ L) (x : Fin M → ℝ) :
    (∑ i, ∑ n, x i*α n*(inner ℝ (w n) (v i)^2)^k)^2 ≤
      L^2*(D*min (M*D) N)*(∑ i, ∑ j, x i*x j*(inner ℝ (v i) (v j)^2)^k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := projected_cross (fun i => tensorPower (k+1) (v i)) (fun n => tensorPower (k+1) (w n))
    (fun n => tensor_norm _ (hw n)) hD (tensor_operator k w hw hq) hα x
  simpa only [tensor_inner, ← pow_mul, Nat.mul_comm (k+1) 2] using h

end ReLUSimplex
end
