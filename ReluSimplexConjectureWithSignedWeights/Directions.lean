/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Average
public import ReluSimplexConjectureWithSignedWeights.Exponential
public import Mathlib.Probability.Moments.Variance

/-!
# Consequences of the direction law for a sample

The projection bound gives an exponential moment for every direction of norm
at most one. Averaged over the unit ball, it bounds the sample second moment
in all directions simultaneously outside an event of probability at most
the negative exponential of the dimension.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real Metric
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N d : ℕ} {W : Measure (Euc d)} {σ : ℝ}

theorem pi_ae {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), ∀ i, p (x i) :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => ν) (i := i)).eventually h

theorem DirectionLaw.prob (h : DirectionLaw W σ) : IsProbabilityMeasure W := ⟨h.1⟩

theorem DirectionLaw.exp_le (h : DirectionLaw W σ) (hd : 1 ≤ d) (hσ : 0 < σ) {v : Euc d}
    (hv : ‖v‖ ≤ 1) : (∫ w, exp (d/(4*σ^2)*inner ℝ v w^2) ∂W) ≤ 2 := by
  have := h.prob
  by_cases hv0 : v = 0
  · simp [hv0]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hvu (w : Euc d) : inner ℝ v w^2 ≤ inner ℝ u w^2 := by
    have he : inner ℝ v w = ‖v‖*inner ℝ u w := by
      unfold u; rw [real_inner_smul_left, mul_inv_cancel_left₀ hn.ne']
    rw [he, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hn.le hv)
  have hub {w : Euc d} (hw : ‖w‖ = 1) : inner ℝ u w^2 ≤ 1 := by
    have h := abs_real_inner_le_norm u w
    rw [hu, hw, one_mul] at h
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  have hint {q : ℝ} (hq : 0 < q) : Integrable (fun w => exp (inner ℝ u w^2/q^2)) W := by
    refine Integrable.of_bound (by fun_prop) (exp (1/q^2)) (h.2.1.mono fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_exp]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (hub hw) (by positivity))
  have hne : {q : ℝ | 0 < q ∧ (∫ w, exp (inner ℝ u w^2/q^2) ∂W) ≤ 2}.Nonempty := by
    refine ⟨2,two_pos,?_⟩
    calc
      _ ≤ ∫ _w, (2:ℝ) ∂W := by
        refine integral_mono_ae (hint two_pos) (integrable_const _) (h.2.1.mono fun w hw => ?_)
        have he := exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
        refine (exp_le_exp.mpr ?_).trans (he.trans (by norm_num))
        linarith [hub hw]
      _ = 2 := by simp
  have hsd := Real.sqrt_pos.mpr hd0
  have hlt : σ/√d < 2*σ/√d := div_lt_div_of_pos_right (by linarith) hsd
  obtain ⟨q,⟨hq,hq'⟩,hql⟩ := exists_lt_of_csInf_lt hne ((h.2.2.2 u hu).trans_lt hlt)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (hint hq) (Filter.Eventually.of_forall fun w => ?_)).trans hq'
  refine exp_le_exp.mpr ?_
  have hq2 : q^2 ≤ 4*σ^2/d := by
    have h := pow_le_pow_left₀ hq.le hql.le 2
    rw [div_pow, Real.sq_sqrt hd0.le] at h
    linarith [show (2*σ)^2/(d:ℝ) = 4*σ^2/d by ring]
  have h1 : (d:ℝ)/(4*σ^2) ≤ 1/q^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rwa [le_div_iff₀ hd0, mul_comm] at hq2
  rw [div_eq_mul_one_div (inner ℝ u w^2), mul_comm (inner ℝ u w^2)]
  exact mul_le_mul h1 (hvu w) (sq_nonneg _) (by positivity)

theorem DirectionLaw.sample_exp (h : DirectionLaw W σ) (hd : 1 ≤ d) (hσ : 0 < σ) {v : Euc d}
    (hv : ‖v‖ ≤ 1) :
    (∫ w, exp (d/(4*σ^2)*sampleSq w v) ∂Measure.pi (fun _ : Fin N => W)) ≤ 2^N := by
  have := h.prob
  have he (w : Fin N → Euc d) : exp (d/(4*σ^2)*sampleSq w v) =
      ∏ n, exp (d/(4*σ^2)*inner ℝ v (w n)^2) := by
    rw [← exp_sum, sampleSq, Finset.mul_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (μ := W) (fun w => exp (d/(4*σ^2)*inner ℝ v w^2)), Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) (h.exp_le hd hσ hv) N

theorem DirectionLaw.second_tail (h : DirectionLaw W σ) (hd : 1 ≤ d) (hσ : 0 < σ) (N : ℕ) :
    ∃ G : Set (Fin N → Euc d), MeasurableSet G ∧
      (Measure.pi fun _ => W).real Gᶜ ≤ exp (-(d:ℝ)) ∧
      ∀ w ∈ G, ∀ e, ‖e‖ = 1 → d*sampleSq w e ≤ 16*σ^2*(2*d+N) := by
  have := h.prob
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  let s := (d:ℝ)/(4*σ^2)
  have hs : 0 < s := by positivity
  let β := (volume : Measure (Euc d)).restrict (ball 0 1)
  have : IsFiniteMeasure β := ⟨by unfold β; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V := volume.real (ball (0 : Euc d) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  let F := fun (w : Fin N → Euc d) (v : Euc d) => exp (s*sampleSq w v)
  have hF : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    exact continuous_exp.comp (continuous_const.mul sampleSq_cont)
  let M := fun w => ∫ v, F w v ∂β
  have hM : StronglyMeasurable M := hF.stronglyMeasurable.integral_prod_right
  have hi : Integrable (Function.uncurry F) ((Measure.pi fun _ => W).prod β) := by
    refine Integrable.of_bound hF.aestronglyMeasurable (exp (s*N)) ?_
    have hb : ∀ᵐ v ∂β, v ∈ ball (0 : Euc d) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (pi_ae h.2.1 N),
      Measure.quasiMeasurePreserving_snd.ae hb] with z hz hz'
    rw [Real.norm_eq_abs, Function.uncurry, abs_exp]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sampleSq_le hz (mem_ball_zero_iff.mp hz').le) hs.le)
  have hE : (∫ w, M w ∂Measure.pi fun _ => W) ≤ 2^N*V := by
    unfold M
    rw [integral_integral_swap hi]
    calc
      _ ≤ ∫ _v, (2:ℝ)^N ∂β := by
        refine integral_mono_ae hi.integral_prod_right (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
        exact h.sample_exp hd hσ (mem_ball_zero_iff.mp hv).le
      _ = _ := by
        rw [integral_const, smul_eq_mul, mul_comm]
        unfold β V
        rw [measureReal_restrict_apply_univ]
  let K := exp d*(2^N*V)
  have hK : 0 < K := by positivity
  refine ⟨{w | M w ≤ K},measurableSet_le hM.measurable measurable_const,?_,fun w hw e he => ?_⟩
  · have hm := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin N => W)
      (Filter.Eventually.of_forall fun w => integral_nonneg fun v => (exp_pos _).le)
      hi.integral_prod_left K
    have hle : (Measure.pi fun _ : Fin N => W).real {w | M w ≤ K}ᶜ ≤
        (Measure.pi fun _ : Fin N => W).real {w | K ≤ M w} :=
      measureReal_mono fun w hw => (not_le.mp (show ¬ M w ≤ K from hw)).le
    refine hle.trans ?_
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^N*V)
    calc
      _ = K*(Measure.pi fun _ : Fin N => W).real {w | K ≤ M w} := by unfold K; ring
      _ ≤ 1*(2^N*V) := by rw [one_mul]; exact hm.trans hE
  · have hb := (ball_average w hs.le he).trans hw
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have hpow (n : ℕ) : (2:ℝ)^n ≤ exp n := by
      have h := pow_le_pow_left₀ (by norm_num) h2 n
      rwa [← exp_nat_mul, mul_one] at h
    have hexp : exp (s*sampleSq w e/4) ≤ exp (2*d+N) := by
      have h1 : exp (s*sampleSq w e/4) ≤ exp d*2^N*2^d := by
        apply le_of_mul_le_mul_left _ (by positivity : 0 < V*(1/2)^d)
        refine hb.trans (le_of_eq ?_)
        unfold K
        rw [one_div, inv_pow]
        field_simp
      refine h1.trans ?_
      rw [show (2:ℝ)*d+N = d+N+d by ring, exp_add, exp_add]
      gcongr
      · exact hpow N
      · exact hpow d
    have h3 := exp_le_exp.mp hexp
    unfold s at h3
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)] at h3
    linarith

end ReLUSimplex
end
