/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Signs
public import ReluSimplexConjectureWithSignedWeights.Tails

/-!
# The length of a sum of sign vectors

The squared norm of the sum of N independent sign vectors has mean N. Adding
one vector at a time bounds its variance by twice N squared over k, and
Chebyshev's inequality bounds the probability that it falls below N/2.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {k : ℕ}

theorem signLaw_prob : IsProbabilityMeasure (signLaw k) := ⟨signLaw_univ⟩

theorem signLaw_unit (hk : 1 ≤ k) : ∀ᵐ x ∂signLaw k, ‖x‖ = 1 := signLaw_ae (signVec_norm hk)

theorem length_integrable (hk : 1 ≤ k) (n : ℕ) :
    Integrable (fun x : Fin n → Euc (k+k) => (‖∑ i, x i‖^2-n)^2)
      (Measure.pi fun _ => signLaw k) := by
  have := signLaw_prob (k := k)
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (((n:ℝ)^2+n)^2)
    ((pi_ae (signLaw_unit hk) n).mono fun x hx => ?_)
  have hs : ‖∑ i, x i‖ ≤ n := by simpa [hx] using norm_sum_le Finset.univ x
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have h0 := sq_nonneg ‖∑ i, x i‖
  have hn : (0:ℝ) ≤ n := by positivity
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by nlinarith,by linarith⟩) 2

theorem length_variance (hk : 1 ≤ k) : ∀ n : ℕ,
    (∫ x, (‖∑ i, x i‖^2-n)^2 ∂Measure.pi fun _ : Fin n => signLaw k) ≤ 2*(n:ℝ)^2/k := by
  have := signLaw_prob (k := k)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [split_integral _ (length_integrable hk (n+1))]
    have hsi : Integrable (fun x : Fin n → Euc (k+k) => ‖∑ i, x i‖^2)
        (Measure.pi fun _ => signLaw k) := by
      simpa only [one_smul] using sum_sq_integrable (signLaw_unit hk) (fun _ : Fin n => (1:ℝ))
    have hs : (∫ x, ‖∑ i, x i‖^2 ∂Measure.pi fun _ : Fin n => signLaw k) ≤ n := by
      exact le_of_eq (by simpa using sum_sq_eq (signLaw_unit hk) signLaw_mean n (fun _ => (1:ℝ)))
    have hin (y : Fin n → Euc (k+k)) :
        (∫ x, (‖∑ i, (Fin.cons x y : Fin (n+1) → Euc (k+k)) i‖^2-(n+1:ℕ))^2 ∂signLaw k) ≤
          (‖∑ i, y i‖^2-n)^2 + 4/k*‖∑ i, y i‖^2 := by
      let z := ∑ i, y i
      obtain ⟨hi,hz⟩ := centered_inner (signLaw_unit hk) signLaw_mean z
      have hi2 : Integrable (fun x => inner ℝ z x^2) (signLaw k) := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖z‖^2)
          ((signLaw_unit hk).mono fun x hx => ?_)
        have h := abs_real_inner_le_norm z x
        rw [hx, mul_one] at h
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      calc
        _ = ∫ x, ((‖z‖^2-n)^2 + 4*(‖z‖^2-n)*inner ℝ z x + 4*inner ℝ z x^2) ∂signLaw k := by
          refine integral_congr_ae ((signLaw_unit hk).mono fun x hx => ?_)
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          change (‖x+z‖^2-(n+1:ℕ))^2 = _
          rw [norm_add_sq_real, hx, real_inner_comm z x]
          push_cast
          ring
        _ = (‖z‖^2-n)^2 + 4*∫ x, inner ℝ z x^2 ∂signLaw k := by
          have h1 := integral_add (μ := signLaw k) (integrable_const ((‖z‖^2-(n:ℝ))^2))
            (hi.const_mul (4*(‖z‖^2-n)))
          have h2 := integral_add (μ := signLaw k) (f := fun x => (‖z‖^2-(n:ℝ))^2 +
            4*(‖z‖^2-n)*inner ℝ z x) ((integrable_const _).add (hi.const_mul _)) (hi2.const_mul 4)
          rw [h2, h1, integral_const_mul, integral_const_mul, hz]
          simp
        _ ≤ _ := by
          have h := sign_second hk z
          rw [show 4/(k:ℝ)*‖z‖^2 = 4*(‖z‖^2/k) by ring]
          linarith
    have hstep : Integrable (fun y : Fin n → Euc (k+k) =>
        (‖∑ i, y i‖^2-n)^2 + 4/k*‖∑ i, y i‖^2) (Measure.pi fun _ => signLaw k) :=
      (length_integrable hk n).add (hsi.const_mul _)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
      integral_nonneg fun x => sq_nonneg _) hstep (Filter.Eventually.of_forall hin)).trans ?_
    rw [integral_add (length_integrable hk n) (hsi.const_mul _), integral_const_mul]
    have h2 : 4/(k:ℝ)*(∫ x, ‖∑ i, x i‖^2 ∂Measure.pi fun _ : Fin n => signLaw k) ≤ 4/k*n :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h3 : 2*(n:ℝ)^2/k + 4/k*n ≤ 2*((n+1:ℕ):ℝ)^2/k := by
      rw [show 2*(n:ℝ)^2/k + 4/k*n = (2*(n:ℝ)^2+4*n)/k by ring]
      apply div_le_div_of_nonneg_right _ hk0.le
      push_cast
      nlinarith
    linarith

theorem length_tail (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    (Measure.pi fun _ : Fin N => signLaw k).real {x | ‖∑ i, x i‖^2 < (N:ℝ)/2} ≤ 8/k := by
  have := signLaw_prob (k := k)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin N => signLaw k)
    (Filter.Eventually.of_forall fun x => sq_nonneg _) (length_integrable hk N) ((N:ℝ)^2/4)
  have hsub : (Measure.pi fun _ : Fin N => signLaw k).real {x | ‖∑ i, x i‖^2 < (N:ℝ)/2} ≤
      (Measure.pi fun _ : Fin N => signLaw k).real
        {x | (N:ℝ)^2/4 ≤ (‖∑ i, x i‖^2-N)^2} := measureReal_mono fun x hx => by
    change ‖∑ i, x i‖^2 < (N:ℝ)/2 at hx
    change (N:ℝ)^2/4 ≤ (‖∑ i, x i‖^2-N)^2
    nlinarith
  refine hsub.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2/4)
  refine hm.trans ((length_variance hk N).trans (le_of_eq ?_))
  field_simp
  norm_num

end ReLUSimplex
end
