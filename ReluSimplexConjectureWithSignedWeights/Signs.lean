/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Directions
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Uniform signs on half of the coordinates

In dimension 2k the law places independent uniform signs, divided by the
square root of k, on the first k coordinates and zero on the others. It is a
finite average of unit point masses. This module proves the subgaussian
exponential moment bound used in SharpRates.lean to obtain the projection
bound with constant four.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {k : ℕ}

/-- The value one or minus one of a Boolean. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

theorem signVal_sq (b : Bool) : signVal b^2 = 1 := by cases b <;> simp [signVal]

/-- Place a vector in the first half of the coordinates. -/
def lowHalf (x : Fin k → ℝ) : Euc (k+k) := WithLp.toLp 2 (Fin.append x 0)

/-- Place a vector in the second half of the coordinates. -/
def highHalf (x : Fin k → ℝ) : Euc (k+k) := WithLp.toLp 2 (Fin.append 0 x)

theorem low_inner (y : Euc (k+k)) (x : Fin k → ℝ) :
    inner ℝ y (lowHalf x) = ∑ i, y (Fin.castAdd k i)*x i := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [lowHalf, Fin.append_left, Fin.append_right, Pi.zero_apply, Real.inner_apply,
    mul_zero, Finset.sum_const_zero, add_zero]

theorem high_inner (y : Euc (k+k)) (x : Fin k → ℝ) :
    inner ℝ y (highHalf x) = ∑ i, y (Fin.natAdd k i)*x i := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [highHalf, Fin.append_left, Fin.append_right, Pi.zero_apply, Real.inner_apply,
    mul_zero, Finset.sum_const_zero, zero_add]

/-- Vector attached to a list of signs, of unit norm when k ≥ 1 and zero for the empty list. -/
def signVec (s : Fin k → Bool) : Euc (k+k) := lowHalf fun i => signVal (s i)/√k

theorem signVec_norm (hk : 1 ≤ k) (s : Fin k → Bool) : ‖signVec s‖ = 1 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
  unfold signVec
  rw [low_inner]
  simp only [lowHalf, Fin.append_left, ← sq, div_pow, signVal_sq, Real.sq_sqrt hk0.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The uniform law on the sign vectors. -/
def signLaw (k : ℕ) : Measure (Euc (k+k)) :=
  ((2:ℝ≥0∞)^k)⁻¹ • ∑ s : Fin k → Bool, Measure.dirac (signVec s)

theorem signLaw_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc (k+k) → F) :
    (∫ x, f x ∂signLaw k) = ((2:ℝ)^k)⁻¹ • ∑ s : Fin k → Bool, f (signVec s) := by
  unfold signLaw
  rw [integral_smul_measure, integral_finsetSum_measure (fun s _ => integrable_dirac (by simp))]
  simp

theorem signLaw_univ : signLaw k Set.univ = 1 := by
  unfold signLaw
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem signLaw_support : signLaw k (Set.range signVec) = 1 := by
  unfold signLaw
  have h (s : Fin k → Bool) : Measure.dirac (signVec s) (Set.range signVec) = 1 := by
    rw [Measure.dirac_apply]
    simp
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem signLaw_ae {p : Euc (k+k) → Prop} (h : ∀ s, p (signVec s)) : ∀ᵐ x ∂signLaw k, p x := by
  unfold signLaw
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro s _
  rw [ae_dirac_eq]
  exact h s

theorem sign_prod (f : Fin k → Bool → ℝ) :
    ∑ s : Fin k → Bool, ∏ i, f i (s i) = ∏ i, (f i true + f i false) := by
  rw [← Fintype.prod_sum]
  simp

theorem sign_pair (i j : Fin k) :
    ∑ s : Fin k → Bool, signVal (s i)*signVal (s j) = if i = j then 2^k else 0 := by
  split_ifs with h
  · subst h
    simp only [← sq, signVal_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hp (s : Fin k → Bool) : signVal (s i)*signVal (s j) =
      ∏ l, (if l = i then signVal (s l) else 1)*(if l = j then signVal (s l) else 1) := by
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [hp]
  rw [sign_prod (fun l b => (if l = i then signVal b else 1)*(if l = j then signVal b else 1))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h, signVal]

theorem signLaw_mean : (∫ x, x ∂signLaw k) = 0 := by
  rw [signLaw_integral]
  have h : ∑ s : Fin k → Bool, signVec s = 0 := by
    have he : ∑ s : Fin k → Bool, signVec s = -∑ s : Fin k → Bool, signVec s := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Function.Involutive.toPerm (fun (s : Fin k → Bool) i => !s i)
        (fun s => funext fun i => Bool.not_not _)) _ _ fun s => ?_
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change signVec s _ = -signVec (fun i => !s i) _
        simp only [signVec, lowHalf, Fin.append_left]
        cases s j <;> simp [signVal, neg_div]
      · simp only [signVec, lowHalf, Fin.append_right, PiLp.neg_apply, Pi.zero_apply, neg_zero]
    have h2 : (2:ℝ) • ∑ s : Fin k → Bool, signVec s = 0 := by
      rw [two_smul]
      nth_rw 2 [he]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [h, smul_zero]

theorem sign_second (hk : 1 ≤ k) (y : Euc (k+k)) :
    (∫ x, inner ℝ y x^2 ∂signLaw k) ≤ ‖y‖^2/k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let c := fun i : Fin k => y (Fin.castAdd k i)
  have he (s : Fin k → Bool) : inner ℝ y (signVec s)^2 =
      (∑ i, ∑ j, c i*c j*(signVal (s i)*signVal (s j)))/k := by
    unfold signVec
    rw [low_inner]
    simp only [mul_div_assoc', ← Finset.sum_div]
    rw [div_pow, Real.sq_sqrt hk0.le, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold c; ring
  have hsum (s : Fin k → Bool) (_ : s ∈ Finset.univ) := he s
  rw [signLaw_integral, Finset.sum_congr rfl hsum, ← Finset.sum_div, Finset.sum_comm]
  have hrow (i : Fin k) : ∑ s : Fin k → Bool, ∑ j, c i*c j*(signVal (s i)*signVal (s j)) =
      2^k*c i^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sign_pair]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [hrow, ← Finset.mul_sum]
  have hc : ∑ i, c i^2 ≤ ‖y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq y, Fin.sum_univ_add]
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  rw [smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ (by positivity)]
  exact div_le_div_of_nonneg_right hc hk0.le

theorem sign_exp (hk : 1 ≤ k) (u : Euc (k+k)) (hu : ‖u‖ = 1) (g : ℝ) :
    (∫ x, exp (g*(√k*inner ℝ u x)) ∂signLaw k) ≤ exp (g^2/2) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs := Real.sqrt_pos.mpr hk0
  rw [signLaw_integral]
  let c := fun i : Fin k => u (Fin.castAdd k i)
  have he (s : Fin k → Bool) : exp (g*(√k*inner ℝ u (signVec s))) =
      ∏ i, exp (g*c i*signVal (s i)) := by
    unfold signVec
    rw [low_inner, ← exp_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold c
    field_simp
  have hc : ∑ i, c i^2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, Fin.sum_univ_add] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
    have : 0 ≤ ∑ i, u (Fin.natAdd k i)^2 := by positivity
    linarith
  simp_rw [he]
  rw [sign_prod (fun i b => exp (g*c i*signVal b))]
  have hcosh (i) : exp (g*c i*signVal true) + exp (g*c i*signVal false) ≤ 2*exp ((g*c i)^2/2) := by
    have h := Real.cosh_le_exp_half_sq (g*c i)
    rw [cosh_eq] at h
    simp only [signVal, ite_true, mul_one, mul_neg, Bool.false_eq_true, ite_false]
    linarith
  rw [smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (by positivity :
    0 ≤ exp (g*c i*signVal true) + exp (g*c i*signVal false))) (fun i _ => hcosh i)
  refine hprod.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  simp only [mul_pow, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  nlinarith [sq_nonneg g]

end ReLUSimplex
end
