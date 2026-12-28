/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Tensor
public import ReluSimplexConjectureWithSignedWeights.Curvature

/-!
# The even cross term

A finite functional that is nonnegative on every positive even power is
nonnegative on the even remainder of the kernel. Applied to a completed
square it carries the degreewise bounds of cross moments to the remainder
without expanding it in a series.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Set
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ}

theorem remK_comparison {ι : Type} [Fintype ι] (w t : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc (-1:ℝ) 1)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ ∑ i, w i*(t i^2)^k) :
    0 ≤ ∑ i, w i*remK (t i) := by
  -- reflect every node, balance the mass at zero and add a small atom at one
  have key (ε : ℝ) (hε : 0 < ε) : 0 ≤ (∑ i, w i*remK (t i)) + ε*(1/2) := by
    let I := (ι × Bool) ⊕ Bool
    let W : I → ℝ
      | .inl (i,_) => w i/2
      | .inr true => ε
      | .inr false => -(∑ i, w i) - ε
    let T : I → ℝ
      | .inl (i,true) => t i
      | .inl (i,false) => -t i
      | .inr true => 1
      | .inr false => 0
    have hsum (f : ℝ → ℝ) : ∑ z, W z*f (T z) =
        (∑ i, w i*((f (t i)+f (-t i))/2)) + ε*f 1 - ((∑ i, w i)+ε)*f 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, W, T]
      rw [show (∑ i, (w i/2*f (t i) + w i/2*f (-t i))) =
        ∑ i, w i*((f (t i)+f (-t i))/2) from Finset.sum_congr rfl fun i _ => by ring]
      ring
    have hT : ∀ z, T z ∈ Icc (-1:ℝ) 1 := by
      rintro (⟨i,_|_⟩|_|_)
      · exact ⟨neg_le_neg (ht i).2, by simpa [T] using neg_le_neg (ht i).1⟩
      · exact ht i
      · exact ⟨by norm_num [T], by norm_num [T]⟩
      · exact ⟨by norm_num [T], by norm_num [T]⟩
    have hpow (k : ℕ) (hk : 1 ≤ k) : ∑ z, W z*(T z^2)^k = (∑ i, w i*(t i^2)^k) + ε := by
      rw [hsum (fun x => (x^2)^k)]
      simp [show k ≠ 0 by omega]
    have h := kernel_comparison W T hT
      (by have h := hsum (fun _ => 1); simp only [mul_one] at h; rw [h]; simp)
      (by rw [hsum (fun x => x)]; simp [hε.le])
      (fun k hk => by rw [hpow k hk]; linarith [hw k hk])
      (by rw [hpow 2 (by norm_num)]; linarith [hw 2 (by norm_num)])
    rw [hsum] at h
    have he (i) : (kernel (t i) + kernel (-t i))/2 = remK (t i) + base := by
      have h := remK_neg (t i)
      unfold remK at h ⊢
      linarith
    simp only [he, kernel_zero, kernel_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    have hb := base_range.1
    nlinarith
  by_contra! hn
  have h := key (-(∑ i, w i*remK (t i))) (by linarith)
  linarith

/-- The quadratic form of the even remainder. -/
def evenQ (v : Fin M → Euc d) (x : Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, x i*x j*remK (inner ℝ (v i) (v j))

theorem remK_one : remK 1 = 1/4-base := by unfold remK; rw [kernel_one]; ring

theorem evenQ_nonneg {v : Fin M → Euc d} (hv : ∀ i, ‖v i‖ = 1) (x : Fin M → ℝ) :
    0 ≤ evenQ v x := by
  have h := remK_comparison (ι := Fin M × Fin M) (fun z => x z.1*x z.2)
    (fun z => inner ℝ (v z.1) (v z.2)) (fun z => unit_inner (hv _) (hv _)) (fun k _ => by
      rw [Fintype.sum_prod_type]
      have h := weighted_norm (fun i => tensorPower (2*k) (v i)) x
      simp only [tensor_inner, pow_mul] at h
      rw [← h]
      positivity)
  rw [Fintype.sum_prod_type] at h
  exact h

theorem even_cross {v : Fin M → Euc d} (hv : ∀ i, ‖v i‖ = 1) {w : Fin N → Euc d}
    (hw : ∀ n, ‖w n‖ = 1) {D L : ℝ} (hD : 0 ≤ D)
    (hq : ∀ q, ∑ n, inner ℝ q (w n)^2 ≤ D*‖q‖^2)
    {α : Fin N → ℝ} (hα : ∀ n, |α n| ≤ L) (x : Fin M → ℝ) {s : ℝ} (hs : 0 < s) :
    2*(∑ i, ∑ n, x i*α n*remK (inner ℝ (w n) (v i))) ≤
      s*(L^2*(D*min (M*D) N))/8 + evenQ v x/s := by
  let κ := L^2*(D*min (M*D) N)
  have hκ : 0 ≤ κ := by unfold κ; positivity
  let I := ((Fin M × Fin M) ⊕ (Fin M × Fin N)) ⊕ Unit
  let W : I → ℝ
    | .inl (.inl (i,j)) => x i*x j/s
    | .inl (.inr (i,n)) => -(2*(x i*α n))
    | .inr _ => s*κ
  let T : I → ℝ
    | .inl (.inl (i,j)) => inner ℝ (v i) (v j)
    | .inl (.inr (i,n)) => inner ℝ (w n) (v i)
    | .inr _ => 1
  have hsum (f : ℝ → ℝ) : ∑ z, W z*f (T z) =
      (∑ i, ∑ j, x i*x j*f (inner ℝ (v i) (v j)))/s -
        2*(∑ i, ∑ n, x i*α n*f (inner ℝ (w n) (v i))) + s*κ*f 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [W, T, Finset.univ_unique, Finset.sum_singleton, Finset.sum_div, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := remK_comparison W T (by
      rintro ((⟨i,j⟩|⟨i,n⟩)|_)
      · exact unit_inner (hv i) (hv j)
      · exact unit_inner (hw n) (hv i)
      · exact ⟨by norm_num [T], by norm_num [T]⟩) (fun k hk => by
    rw [hsum (fun t => (t^2)^k), one_pow, one_pow, mul_one]
    have hc := moment_cross hk v w hw hD hq hα x
    change _ ≤ κ*_ at hc
    have hY := weighted_norm (fun i => tensorPower (2*k) (v i)) x
    simp only [tensor_inner, pow_mul] at hY
    have hY0 := hY ▸ sq_nonneg _
    generalize (∑ i, ∑ j, x i*x j*(inner ℝ (v i) (v j)^2)^k) = Y at hc hY0 ⊢
    generalize (∑ i, ∑ n, x i*α n*(inner ℝ (w n) (v i)^2)^k) = C at hc ⊢
    rw [show Y/s-2*C+s*κ = (Y-2*C*s+s^2*κ)/s by field_simp]
    apply div_nonneg _ hs.le
    have h1 : (2*(C*s))^2 ≤ (Y+s^2*κ)^2 := by
      nlinarith [sq_nonneg (Y-s^2*κ), mul_le_mul_of_nonneg_left hc (sq_nonneg s)]
    linarith [(abs_le.mp (abs_le_of_sq_le_sq h1 (by positivity))).2])
  rw [hsum] at h
  have h1 : s*κ*remK 1 ≤ s*κ/8 := by
    rw [remK_one]
    nlinarith [mul_nonneg hs.le hκ, base_range.1]
  change 2*_ ≤ s*κ/8 + evenQ v x/s
  unfold evenQ
  linarith

end ReLUSimplex
end
