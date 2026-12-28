/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Directions

/-!
# Tails of a weighted sample sum

For fixed bounded weights the norm of the weighted sum of independent centered
unit vectors has bounded differences, and its second moment is the sum of the
squared weights. The mean of the weights is treated in the same way.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real Function
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N d : ℕ} {W : Measure (Euc d)} {P : Measure ℝ}

theorem sum_norm_le {n : ℕ} {x : Fin n → Euc d} (hx : ∀ i, ‖x i‖ ≤ 1) (a : Fin n → ℝ) :
    ‖∑ i, a i • x i‖ ≤ ∑ i, |a i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

theorem sum_sq_integrable [IsProbabilityMeasure W] (h1 : ∀ᵐ w ∂W, ‖w‖ = 1) {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun x : Fin n → Euc d => ‖∑ i, a i • x i‖^2) (Measure.pi fun _ => W) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((∑ i, |a i|)^2) ((pi_ae h1 n).mono fun x hx => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (sum_norm_le (fun i => (hx i).le) a) 2

theorem centered_inner [IsProbabilityMeasure W] (h1 : ∀ᵐ w ∂W, ‖w‖ = 1) (h0 : (∫ w, w ∂W) = 0)
    (y : Euc d) : Integrable (fun w => inner ℝ y w) W ∧ (∫ w, inner ℝ y w ∂W) = 0 := by
  have hi : Integrable (fun w : Euc d => w) W :=
    Integrable.of_bound (by fun_prop) 1 (h1.mono fun w hw => hw.le)
  exact ⟨hi.const_inner y,by rw [integral_inner hi, h0, inner_zero_right]⟩

theorem sum_sq_eq [IsProbabilityMeasure W] (h1 : ∀ᵐ w ∂W, ‖w‖ = 1) (h0 : (∫ w, w ∂W) = 0) :
    ∀ (n : ℕ) (a : Fin n → ℝ),
      (∫ x, ‖∑ i, a i • x i‖^2 ∂Measure.pi fun _ : Fin n => W) = ∑ i, a i^2 := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [split_integral _ (sum_sq_integrable h1 a)]
    let b := fun i : Fin n => a i.succ
    have hin (y : Fin n → Euc d) :
        (∫ x, ‖∑ i, a i • (Fin.cons x y : Fin (n+1) → Euc d) i‖^2 ∂W) =
          a 0^2 + ‖∑ i, b i • y i‖^2 := by
      let S := ∑ i, b i • y i
      obtain ⟨hi,hz⟩ := centered_inner h1 h0 S
      calc
        _ = ∫ x, (a 0^2 + ‖S‖^2 + 2*a 0*inner ℝ S x) ∂W := by
          refine integral_congr_ae (h1.mono fun x hx => ?_)
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          change ‖a 0 • x + S‖^2 = _
          rw [norm_add_sq_real, norm_smul, hx, real_inner_smul_left, real_inner_comm S x,
            Real.norm_eq_abs, mul_one, sq_abs]
          ring
        _ = _ := by
          rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, hz]
          simp [S]
    simp_rw [hin]
    rw [integral_add (integrable_const _) (sum_sq_integrable h1 b), Fin.sum_univ_succ]
    simpa using ih b

theorem norm_mean_le [IsProbabilityMeasure W] (h1 : ∀ᵐ w ∂W, ‖w‖ = 1) (h0 : (∫ w, w ∂W) = 0)
    {A : ℝ} (hA : 0 ≤ A) {a : Fin N → ℝ} (ha : ∀ i, |a i| ≤ A) :
    (∫ x, ‖∑ i, a i • x i‖ ∂Measure.pi fun _ : Fin N => W) ≤ A*√N := by
  have hm : MemLp (fun x : Fin N → Euc d => ‖∑ i, a i • x i‖) 2 (Measure.pi fun _ => W) := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (∑ i, |a i|) ((pi_ae h1 N).mono fun x hx => ?_)
    rw [norm_norm]
    exact sum_norm_le (fun i => (hx i).le) a
  have hv := variance_nonneg (fun x : Fin N → Euc d => ‖∑ i, a i • x i‖) (Measure.pi fun _ => W)
  rw [variance_eq_sub hm] at hv
  have hs := sum_sq_eq h1 h0 N a
  have hb : ∑ i, a i^2 ≤ N*A^2 := by
    refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : Fin N, A^2).trans (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Pi.pow_apply] at hv
  linarith

theorem norm_tail [IsProbabilityMeasure W] (h1 : ∀ᵐ w ∂W, ‖w‖ = 1) (h0 : (∫ w, w ∂W) = 0)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : ∀ i, |a i| ≤ A) :
    (Measure.pi fun _ : Fin N => W).real {w | A*(1+t)*√N ≤ ‖∑ i, a i • w i‖} ≤
      exp (-(t^2)/2) := by
  let T := fun w : Euc d => if ‖w‖ ≤ 1 then w else 0
  have hT : Measurable T :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
  have hT1 (w) : ‖T w‖ ≤ 1 := by unfold T; split_ifs with h; exacts [h, by simp]
  let f := fun w : Fin N → Euc d => ‖∑ i, a i • T (w i)‖
  have hfm : Measurable f := by unfold f; fun_prop
  have hae : f =ᵐ[Measure.pi fun _ => W] fun w => ‖∑ i, a i • w i‖ :=
    (pi_ae h1 N).mono fun w hw => by
      unfold f T
      simp only [(hw _).le, ite_true]
  have hb := bounded_tail (ν := W) hA ht hN hfm
    ⟨∑ i, |a i|,fun w => by
      unfold f; rw [abs_norm]; exact sum_norm_le (fun i => hT1 _) a⟩ (fun w i y => by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [update_self, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm 2 A]
        refine mul_le_mul (ha i) ?_ (norm_nonneg _) hA.le
        exact (norm_sub_le _ _).trans (by linarith [hT1 y, hT1 (w i)])
      · intro j _ hj
        rw [update_of_ne hj, sub_self]
      · simp)
  rw [integral_congr_ae hae] at hb
  refine le_trans ?_ hb
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae] with w hw h
  change A*(1+t)*√N ≤ _ at h
  rw [hw]
  linarith [norm_mean_le h1 h0 hA.le ha]

theorem weight_tail [IsProbabilityMeasure P] {A t μ : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hN : 1 ≤ N)
    (ha : ∀ᵐ a ∂P, |a| ≤ A) (hμ : (∫ a, a ∂P) = μ) :
    (Measure.pi fun _ : Fin N => P).real {a | A*t*√N ≤ |(∑ i, a i) - N*μ|} ≤
      2*exp (-(t^2)/2) := by
  let T := fun a : ℝ => max (-A) (min A a)
  have hT : Measurable T := by unfold T; fun_prop
  have hT1 (a) : |T a| ≤ A := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hTe {a} (h : |a| ≤ A) : T a = a := by
    unfold T
    rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  have hi : Integrable (fun a : ℝ => a) P := Integrable.of_bound (by fun_prop) A ha
  have key (s : ℝ) (hs : |s| = 1) :
      (Measure.pi fun _ : Fin N => P).real {a | s*(N*μ) + A*t*√N ≤ s*∑ i, a i} ≤
        exp (-(t^2)/2) := by
    let f := fun a : Fin N → ℝ => s*∑ i, T (a i)
    have hae : f =ᵐ[Measure.pi fun _ => P] fun a => s*∑ i, a i :=
      (pi_ae ha N).mono fun a h => by
        unfold f
        simp only [hTe (h _)]
    have hb := bounded_tail (ν := P) (f := f) hA ht hN (by unfold f; fun_prop)
      ⟨N*A,fun a => by
        unfold f
        rw [abs_mul, hs, one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun i _ => hT1 (a i)).trans (by simp)⟩ (fun a i y => by
        unfold f
        rw [← mul_sub, abs_mul, hs, one_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [update_self]
          exact (abs_sub _ _).trans (by linarith [hT1 y, hT1 (a i)])
        · intro j _ hj
          rw [update_of_ne hj, sub_self]
        · simp)
    have hm : (∫ a, s*∑ i, a i ∂Measure.pi fun _ : Fin N => P) = s*(N*μ) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => by
        exact (measurePreserving_eval (fun _ : Fin N => P) i).integrable_comp_of_integrable hi)]
      congr 1
      have he (i : Fin N) : (∫ a, a i ∂Measure.pi fun _ : Fin N => P) = μ := by
        rw [← hμ]
        exact integral_comp_eval (μ := fun _ : Fin N => P) (i := i) (f := fun a : ℝ => a) (by fun_prop)
      simp [he]
    rw [integral_congr_ae hae, hm] at hb
    refine le_trans ?_ hb
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with a hw h
    rw [hw]
    exact h
  have hsub : {a : Fin N → ℝ | A*t*√N ≤ |(∑ i, a i) - N*μ|} ⊆
      {a | 1*(N*μ) + A*t*√N ≤ 1*∑ i, a i} ∪ {a | (-1)*(N*μ) + A*t*√N ≤ (-1)*∑ i, a i} := by
    intro a h
    rcases le_abs.mp (show A*t*√N ≤ |(∑ i, a i) - N*μ| from h) with h|h
    · exact Or.inl (show 1*(N*μ) + A*t*√N ≤ 1*∑ i, a i by linarith)
    · exact Or.inr (show (-1)*(N*μ) + A*t*√N ≤ (-1)*∑ i, a i by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [key 1 (by simp), key (-1) (by simp)]

end ReLUSimplex
end
