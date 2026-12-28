/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Recovery

/-!
# Net masses on unoriented lines

Test the signed tensor moment against a linear combination of powers
of finitely many unit vectors. At large even orders only coincidences
up to sign survive, so the norm bound controls squared net line masses.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Filter Topology Set
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d q : ℕ} {ρ : SignedMeasure (Euc d)}

theorem single_limit (hρ : Admissible p ρ) {T : ℕ → SimpleFunc (Euc d) (Euc d)}
    (hu : ∀ n v, ‖T n v‖ = 1)
    (ht : ∀ v, ‖v‖ = 1 → Tendsto (fun n => T n v) atTop (𝓝 v))
    (f : Euc d → ℝ) (hf : Continuous f) :
    Tendsto (fun n => signedIntegral ρ (fun v => f (T n v))) atTop (𝓝 (signedIntegral ρ f)) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Euc d) 1).exists_bound_of_continuousOn hf.continuousOn
  have h {μ : Measure (Euc d)} [IsFiniteMeasure μ] (hm : ∀ᵐ v ∂μ, ‖v‖ = 1) :
      Tendsto (fun n => ∫ v, f (T n v) ∂μ) atTop (𝓝 (∫ v, f v ∂μ)) := by
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf.measurable.comp (T n).measurable).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun v => hC _ (by simpa using hu n v))
      (hm.mono fun v hv => hf.continuousAt.tendsto.comp (ht v hv))
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hρ.2.1
  exact (h hp).sub (h hn)

theorem tensor_test (hd : 1 ≤ d) (hρ : Admissible p ρ)
    (u : Fin q → Euc d) (c : Fin q → ℝ) (k : ℕ) :
    2*(∑ i, c i * signedIntegral ρ (fun v => inner ℝ (u i) v ^ k)) ≤
      corr ρ id (fun t => t^k) + ∑ i, ∑ j, c i*c j*inner ℝ (u i) (u j)^k := by
  obtain ⟨T,hu,ht⟩ := sphere_seq hd
  have hlim := corr_limit hρ (T := fun n => T n) (fun n => (T n).measurable) hu ht
    (f := fun t => t^k) (by fun_prop)
  have hs (i) := (single_limit hρ hu ht (fun v => inner ℝ (u i) v ^ k) (by fun_prop)).const_mul (c i)
  refine le_of_tendsto_of_tendsto ((tendsto_finsetSum _ (fun i _ => hs i)).const_mul 2)
    (hlim.add_const _) ?_
  filter_upwards with n
  obtain ⟨v,x,hv,hx,hc,h,h'⟩ := corr_list (T n) (hu n) hρ
  have hn := sq_nonneg ‖(∑ i, c i • tensorPower k (u i)) - ∑ j, x j • tensorPower k (v j)‖
  rw [norm_sub_sq_real,weighted_norm,weighted_norm,sum_inner] at hn
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,tensor_inner,mul_left_comm (x _) (c _),← Finset.mul_sum] at hn
  rw [h' _ (by fun_prop)]
  simp_rw [show ∀ i, signedIntegral ρ (fun a => inner ℝ (u i) (T n a) ^ k) =
    ∑ j, x j * inner ℝ (u i) (v j)^k from fun i => h (fun z => inner ℝ (u i) z ^ k) (by fun_prop)]
  linarith only [hn]

theorem line_limit {u v : Euc d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Tendsto (fun k : ℕ => (inner ℝ u v ^ 2)^(k+1)) atTop
      (𝓝 (({u,-u} : Set (Euc d)).indicator (fun _ => (1:ℝ)) v)) := by
  by_cases h : v ∈ ({u,-u} : Set (Euc d))
  · rw [indicator_of_mem h]
    rcases h with h|h
    · change v = u at h
      simp [h,hu]
    · change v = -u at h
      simp [h,hu]
  rw [indicator_of_notMem h]
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at h
  have h₁ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.1))
  have h₂ := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.2))
  rw [norm_sub_sq_real,hv,hu,real_inner_comm u v] at h₁
  rw [norm_sub_sq_real,hv,norm_neg,hu,inner_neg_right,real_inner_comm u v] at h₂
  exact (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith))

theorem line_mass_limit (hρ : Admissible p ρ) {u : Euc d} (hu : ‖u‖ = 1) :
    Tendsto (fun k : ℕ => signedIntegral ρ (fun v => (inner ℝ u v ^ 2)^(k+1))) atTop
      (𝓝 (ρ {u,-u})) := by
  have h {μ : Measure (Euc d)} [IsFiniteMeasure μ] (hm : ∀ᵐ v ∂μ, ‖v‖ = 1) :
      Tendsto (fun k : ℕ => ∫ v, (inner ℝ u v ^ 2)^(k+1) ∂μ) atTop
      (𝓝 (∫ v, ({u,-u} : Set (Euc d)).indicator (fun _ => (1:ℝ)) v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n => by fun_prop)
      (integrable_const _) (fun n => ?_) (hm.mono fun v hv => line_limit hu hv)
    filter_upwards [hm] with v hv
    rw [norm_pow,norm_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _)
      (by simpa [hu,hv] using abs_real_inner_le_norm u v))
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hρ.2.1
  rw [← signedIndicator ρ (show MeasurableSet {u,-u} by measurability)]
  exact (h hp).sub (h hn)

theorem lines_sq (hp : 3 ≤ p) (hd : 1 ≤ d) (hρ : Admissible p ρ)
    (he : corr ρ id kernel = simplexEnergy p) (u : Fin q → Euc d)
    (hu : ∀ i, ‖u i‖ = 1) (hs : ∀ i j, i ≠ j → u j ≠ u i ∧ u j ≠ -u i) :
    ∑ i, (ρ {u i,-u i})^2 ≤ 1/(p:ℝ) := by
  let c := fun i => ρ {u i,-u i}
  have hlim (i : Fin q) :
      Tendsto (fun k : ℕ => ∑ j, c i*c j*(inner ℝ (u i) (u j)^2)^(k+1))
        atTop (𝓝 (c i ^ 2)) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ =>
      (line_limit (hu i) (hu j)).const_mul (c i*c j))
    convert h using 2
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      simp [(hs i j hj.symm).1,(hs i j hj.symm).2]
    · simp
  have hh : Tendsto (fun k : ℕ => avg p (fun t => (t^2)^(k+1))) atTop (𝓝 (1/(p:ℝ))) := by
    have hm : 1 < (p:ℝ)-1 := by
      have : (3:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hm0 : 0 < (p:ℝ)-1 := by linarith
    have hlo : -1 < -1/((p:ℝ)-1) := (lt_div_iff₀ hm0).mpr (by linarith)
    have hhi : -1/((p:ℝ)-1) < 0 := div_neg_of_neg_of_pos (by norm_num) hm0
    have h := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (-1/((p:ℝ)-1))) (by nlinarith))
    simpa [avg] using ((h.const_mul ((p:ℝ)-1)).const_add 1).div_const (p:ℝ)
  have hl := (tendsto_finsetSum Finset.univ (fun i _ =>
    (line_mass_limit hρ (hu i)).const_mul (c i))).const_mul 2
  have hr := hh.add (tendsto_finsetSum Finset.univ (fun i _ => hlim i))
  suffices 2*(∑ i, c i*c i) ≤ 1/(p:ℝ) + ∑ i, (c i)^2 by
    simp only [← sq] at this
    change ∑ i, (c i)^2 ≤ _
    linarith
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards with k
  rw [← recover_even hp hd hρ he k]
  simp only [← pow_mul]
  exact tensor_test hd hρ u c (2*(k+1))

end ReLUSimplex
end
