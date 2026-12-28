/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The sample second moment through an average over the unit ball

The exponential of a nonnegative quadratic form at half a unit vector is at
most its average over the ball of radius one half around that point. Averaging
the exponential over directions in the unit ball therefore controls every
direction at once, at the cost of a volume ratio.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Real Metric
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N d : ℕ}

/-- The sample second moment in a direction, without division by the sample size. -/
def sampleSq (w : Fin N → Euc d) (v : Euc d) : ℝ := ∑ n, inner ℝ v (w n)^2

theorem sampleSq_nonneg (w : Fin N → Euc d) (v : Euc d) : 0 ≤ sampleSq w v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sampleSq_cont : Continuous fun z : (Fin N → Euc d) × Euc d => sampleSq z.1 z.2 := by
  unfold sampleSq
  fun_prop

theorem sampleSq_le {w : Fin N → Euc d} (hw : ∀ n, ‖w n‖ = 1) {v : Euc d} (hv : ‖v‖ ≤ 1) :
    sampleSq w v ≤ N := by
  refine (Finset.sum_le_sum fun n _ => ?_ : _ ≤ ∑ _n : Fin N, (1:ℝ)).trans (by simp)
  have h := abs_real_inner_le_norm v (w n)
  rw [hw, mul_one] at h
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (h.trans hv)

theorem parallel_sum (w : Fin N → Euc d) (e y : Euc d) :
    sampleSq w e/2 ≤ sampleSq w ((1/2:ℝ) • e+y) + sampleSq w ((1/2:ℝ) • e-y) := by
  unfold sampleSq
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [inner_add_left, inner_sub_left, real_inner_smul_left]
  nlinarith [sq_nonneg (inner ℝ y (w n))]

theorem ball_average (w : Fin N → Euc d) {s : ℝ} (hs : 0 ≤ s) {e : Euc d}
    (he : ‖e‖ = 1) :
    volume.real (ball (0 : Euc d) 1)*(1/2)^d*exp (s*sampleSq w e/4) ≤
      ∫ v in ball (0 : Euc d) 1, exp (s*sampleSq w v) := by
  let F := fun v : Euc d => exp (s*sampleSq w v)
  have hF : Continuous F := by unfold F sampleSq; fun_prop
  have hF0 (v) : 0 ≤ F v := (exp_pos _).le
  let c := (1/2:ℝ) • e
  have hc : ‖c‖ = 1/2 := by unfold c; rw [norm_smul, he]; norm_num
  let b := ball (0 : Euc d) (1/2)
  have hint (G : Euc d → ℝ) (hG : Continuous G) (x : Euc d) (r : ℝ) :
      IntegrableOn G (ball x r) :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have h1 : (∫ y in b, F (c+y)) ≤ ∫ v in ball (0 : Euc d) 1, F v := by
    have h := (measurePreserving_add_left (volume : Measure (Euc d)) c).setIntegral_preimage_emb
      (measurableEmbedding_addLeft c) F (ball c (1/2))
    have hb : (fun y => c+y) ⁻¹' ball c (1/2) = b := by
      ext y; simp [b]
    rw [hb] at h
    rw [h]
    refine setIntegral_mono_set (hint F hF _ _) (Filter.Eventually.of_forall hF0)
      (Filter.Eventually.of_forall ?_)
    exact ball_subset_ball' (by rw [dist_zero_right, hc]; norm_num)
  have h2 : (∫ y in b, F (c-y)) = ∫ y in b, F (c+y) := by
    have h := (Measure.measurePreserving_neg (volume : Measure (Euc d))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (Euc d)).measurableEmbedding (fun y => F (c+y)) b
    have hb : (Neg.neg) ⁻¹' b = b := by ext y; simp [b]
    rw [hb] at h
    simpa only [← sub_eq_add_neg] using h
  have hvol : volume.real b = volume.real (ball (0 : Euc d) 1)*(1/2)^d := by
    have h := Measure.addHaar_ball_of_pos (volume : Measure (Euc d)) 0 (by norm_num : (0:ℝ) < 1/2)
    unfold b
    rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin, mul_comm]
    rfl
  have h3 : volume.real b*(2*exp (s*sampleSq w e/4)) ≤ ∫ y in b, (F (c+y)+F (c-y)) := by
    have hp (y : Euc d) : 2*exp (s*sampleSq w e/4) ≤ F (c+y)+F (c-y) := by
      have h := mul_le_mul_of_nonneg_left (parallel_sum w e y) hs
      let a := s*sampleSq w (c+y)/2
      let b := s*sampleSq w (c-y)/2
      have h1 : F (c+y) = exp a*exp a := by unfold F a; rw [← exp_add]; ring_nf
      have h2 : F (c-y) = exp b*exp b := by unfold F b; rw [← exp_add]; ring_nf
      have h3 : exp (s*sampleSq w e/4) ≤ exp a*exp b := by
        rw [← exp_add]
        refine exp_le_exp.mpr ?_
        unfold a b c
        linarith
      rw [h1, h2]
      nlinarith [sq_nonneg (exp a-exp b)]
    have hfin : volume b ≠ ⊤ := measure_ball_lt_top.ne
    calc
      _ = ∫ _y in b, 2*exp (s*sampleSq w e/4) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono (integrableOn_const hfin)
        ((hint _ (by fun_prop) _ _).add (hint _ (by fun_prop) _ _)) hp
  rw [integral_add (hint _ (by fun_prop) _ _) (hint _ (by fun_prop) _ _), h2] at h3
  rw [← hvol]
  change _ ≤ ∫ v in ball (0 : Euc d) 1, F v
  linarith

end ReLUSimplex
end
