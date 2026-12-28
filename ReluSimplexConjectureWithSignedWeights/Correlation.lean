/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Bounds
public import ReluSimplexConjectureWithSignedWeights.Approximation

/-!
# Signed correlation functionals

A finite approximation to both Jordan parts gives convergence on continuous
tests of a single direction and of a pairwise correlation. The same lists
therefore control the first moment and the scaled kernel at every fixed scale.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Filter Topology Set
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {ρ : SignedMeasure (Euc d)}

/-- Evaluate a correlation test after moving each site by T. -/
def corr (ρ : SignedMeasure (Euc d)) (T : Euc d → Euc d) (f : ℝ → ℝ) : ℝ :=
  signedIntegral ρ (fun u => signedIntegral ρ (fun v => f (inner ℝ (T u) (T v))))

theorem corr_prod {T : Euc d → Euc d} (hm : Measurable T)
    (hu : ∀ᵐ v ∂ρ.totalVariation, ‖T v‖ = 1) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) :
    let P := ρ.toJordanDecomposition.posPart
    let N := ρ.toJordanDecomposition.negPart
    let F := fun z : Euc d × Euc d => f (inner ℝ (T z.1) (T z.2))
    corr ρ T f = ((∫ z, F z ∂P.prod P)-(∫ z, F z ∂P.prod N))-
      ((∫ z, F z ∂N.prod P)-(∫ z, F z ∂N.prod N)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hf
  have hi {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : ∀ᵐ u ∂μ, ‖T u‖ = 1) (hν : ∀ᵐ v ∂ν, ‖T v‖ = 1) :
      Integrable (fun z => f (inner ℝ (T z.1) (T z.2))) (μ.prod ν) := by
    refine (integrable_const C).mono' (hfm.comp (show Measurable (fun z : Euc d × Euc d => inner ℝ (T z.1) (T z.2)) by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae hν] with z hz hw
    exact hC _ (unit_inner hz hw)
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hu
  dsimp only [corr,signedIntegral]
  rw [integral_prod _ (hi hp hp),integral_prod _ (hi hp hn),
    integral_prod _ (hi hn hp),integral_prod _ (hi hn hn),
    integral_sub (hi hp hp).integral_prod_left (hi hp hn).integral_prod_left,
    integral_sub (hi hn hp).integral_prod_left (hi hn hn).integral_prod_left]

theorem corr_limit (hρ : Admissible p ρ) {T : ℕ → Euc d → Euc d}
    (hm : ∀ n, Measurable (T n)) (hu : ∀ n v, ‖T n v‖ = 1)
    (ht : ∀ v, ‖v‖ = 1 → Tendsto (fun n => T n v) atTop (𝓝 v))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => corr ρ (T n) f) atTop (𝓝 (corr ρ id f)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hf.continuousOn
  have h {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : ∀ᵐ u ∂μ, ‖u‖ = 1) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
      Tendsto (fun n => ∫ z, f (inner ℝ (T n z.1) (T n z.2)) ∂μ.prod ν)
        atTop (𝓝 (∫ z, f (inner ℝ z.1 z.2) ∂μ.prod ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => by fun_prop)
      (integrable_const _) (fun n => Eventually.of_forall fun z =>
        hC _ (unit_inner (hu n _) (hu n _))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae hν] with z hz hw
    exact hf.continuousAt.tendsto.comp ((ht _ hz).inner (ht _ hw))
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hρ.2.1
  simp_rw [corr_prod (ρ := ρ) (hm _) (Eventually.of_forall (hu _)) hf.measurable hf.continuousOn,
    corr_prod (ρ := ρ) (T := id) measurable_id hρ.2.1 hf.measurable hf.continuousOn]
  exact ((h hp hp).sub (h hp hn)).sub ((h hn hp).sub (h hn hn))

theorem corr_list (T : SimpleFunc (Euc d) (Euc d)) (ht : ∀ v, ‖T v‖ = 1)
    (hρ : Admissible p ρ) :
    ∃ (v : Fin T.range.card → Euc d) (x : Fin T.range.card → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∑ i, x i) = 1 ∧ (Finset.univ.filter (fun i => 0 < x i)).card ≤ p ∧
      (∀ f : Euc d → ℝ, Continuous f → signedIntegral ρ (fun a => f (T a)) = ∑ i, x i * f (v i)) ∧
      ∀ f : ℝ → ℝ, Continuous f → corr ρ T f = ∑ i, ∑ j, x i*x j*f (inner ℝ (v i) (v j)) := by
  obtain ⟨v,x,hv,hx,hc,he⟩ := simple_list T ht ρ hρ
  refine ⟨v,x,hv,hx,hc,he,fun f hf => ?_⟩
  have h (u : Euc d) := he (fun a => f (inner ℝ u a)) (by fun_prop)
  unfold corr
  simp_rw [h]
  rw [he (fun z => ∑ i, x i * f (inner ℝ z (v i))) (by fun_prop)]
  simp only [Finset.mul_sum,mul_assoc]

theorem sphere_seq (hd : 1 ≤ d) :
    ∃ T : ℕ → SimpleFunc (Euc d) (Euc d), (∀ n v, ‖T n v‖ = 1) ∧
      ∀ v, ‖v‖ = 1 → Tendsto (fun n => T n v) atTop (𝓝 v) := by
  let S := {v : Euc d | ‖v‖ = 1}
  let u := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1 : ℝ)
  have hu : u ∈ S := by simp [S,u]
  exact ⟨SimpleFunc.approxOn id measurable_id S u hu,fun n v =>
    SimpleFunc.approxOn_mem measurable_id hu n v,fun v hv =>
      SimpleFunc.tendsto_approxOn measurable_id hu (subset_closure (show v ∈ S from hv))⟩

/-- Simplex average of a test of the correlation, for p ≥ 2. -/
def avg (p : ℕ) (f : ℝ → ℝ) := (f 1 + ((p:ℝ)-1)*f (-1/((p:ℝ)-1)))/p

theorem scaled_eq (hp : 3 ≤ p) (hd : 1 ≤ d) (hρ : Admissible p ρ)
    (he : corr ρ id kernel = simplexEnergy p) :
    corr ρ id id = 0 ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      corr ρ id (fun t => kernel (r*t)) = avg p (fun t => kernel (r*t)) := by
  obtain ⟨T,hu,ht⟩ := sphere_seq hd
  have hl {f : ℝ → ℝ} (hf : Continuous f) :=
    corr_limit hρ (T := fun n => T n) (fun n => (T n).measurable) hu ht hf
  have hi := hl continuous_id
  have hk := hl continuous_kernel
  rw [he] at hk
  have h0 : corr ρ id id = 0 := by
    apply tendsto_nhds_unique hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => 20*(corr ρ (T n) kernel-simplexEnergy p)) atTop (𝓝 0)
        by simpa using (hk.sub_const (simplexEnergy p)).const_mul 20) ?_ ?_
    · intro n
      obtain ⟨v,x,hv,hx,hc,_,h⟩ := corr_list (T n) (hu n) hρ
      dsimp only
      simp only [h id continuous_id,id_eq,← weighted_norm]
      exact sq_nonneg _
    · intro n
      obtain ⟨v,x,hv,hx,hc,_,h⟩ := corr_list (T n) (hu n) hρ
      dsimp only
      simp only [h id continuous_id,id_eq,← weighted_norm,h kernel continuous_kernel]
      obtain ⟨h₁,h₂⟩ := scaled_finite hp hv hx hc (u := 1) ⟨zero_lt_one,le_rfl⟩
      unfold energy at *
      linarith only [h₁,h₂]
  refine ⟨h0,fun r hr => ?_⟩
  let f := fun t => kernel (r*t)
  have hf : Continuous f := continuous_kernel.comp (continuous_const.mul continuous_id)
  rw [h0] at hi
  have hmid := (((hl hf).sub_const (avg p f)).div_const r).add ((hi.div_const 5).mul_const r)
  have ha : ∀ n, corr ρ (T n) id/4 ≤ (corr ρ (T n) f-avg p f)/r+corr ρ (T n) id/5*r ∧
      (corr ρ (T n) f-avg p f)/r+corr ρ (T n) id/5*r ≤
        corr ρ (T n) kernel-simplexEnergy p+corr ρ (T n) id/5 := by
    intro n
    obtain ⟨v,x,hv,hx,hc,_,h⟩ := corr_list (T n) (hu n) hρ
    simp only [h id continuous_id,id_eq,← weighted_norm,h f hf,h kernel continuous_kernel]
    exact scaled_finite hp hv hx hc hr
  have h1 := le_of_tendsto_of_tendsto (hi.div_const 4) hmid (Eventually.of_forall fun n => (ha n).1)
  have h2 := le_of_tendsto_of_tendsto hmid ((hk.sub_const (simplexEnergy p)).add (hi.div_const 5))
    (Eventually.of_forall fun n => (ha n).2)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (show (corr ρ id f-avg p f)/r = 0 by
    linarith)).resolve_right hr.1.ne')

end ReLUSimplex
end
