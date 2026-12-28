/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Correlation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating correlation identities

On compact scale intervals inside the unit interval, a continuous derivative
has a uniform bound on all correlations. Differentiation under the four
Jordan product integrals then transfers the identity to the derivative test.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Filter Topology Set
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {ρ : SignedMeasure (Euc d)}
local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1

/-- Regularity on the scale and correlation rectangle, and a factored scale derivative. -/
structure TestDeriv (F G : ℝ → ℝ → ℝ) (a : ℝ → ℝ) : Prop where
  fm : ∀ r, Measurable (F r)
  gm : ∀ r, Measurable (G r)
  fc : ∀ r ∈ J, ContinuousOn (F r) I
  gc : ∀ r ∈ J, ContinuousOn (G r) I
  joint : ContinuousOn (fun z : ℝ × ℝ => a z.1 * G z.1 z.2) (J ×ˢ I)
  diff : ∀ r ∈ J, ∀ t ∈ I, HasDerivAt (fun x => F x t) (a r * G r t) r
  nz : ∀ r ∈ Ioo (0:ℝ) 1, a r ≠ 0

variable {F G : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {r : ℝ}

theorem TestDeriv.integral (h : TestDeriv F G a) (hr : r ∈ J)
    {μ ν : Measure (Euc d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ u ∂μ, ‖u‖ = 1) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    HasDerivAt (fun x => ∫ z, F x (inner ℝ z.1 z.2) ∂μ.prod ν)
      (a r * ∫ z, G r (inner ℝ z.1 z.2) ∂μ.prod ν) r := by
  obtain ⟨l,hl,hl'⟩ := exists_between hr.1
  obtain ⟨u,hu,hu'⟩ := exists_between hr.2
  have hs : Icc l u ⊆ J := fun _ hx => ⟨hl.trans_le hx.1,hx.2.trans_lt hu'⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.joint.mono (Set.prod_mono hs (Set.Subset.refl I)))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.fc r hr)
  have hm : Measurable (fun z : Euc d × Euc d => inner ℝ z.1 z.2) := by fun_prop
  have ht : ∀ᵐ z ∂μ.prod ν, inner ℝ z.1 z.2 ∈ I := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae hν] with z hz hw
    exact unit_inner hz hw
  rw [← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x (z : Euc d × Euc d) => F x (inner ℝ z.1 z.2))
    (F' := fun x (z : Euc d × Euc d) => a x * G x (inner ℝ z.1 z.2))
    (Icc_mem_nhds hl' hu)
    (Eventually.of_forall fun x => ((h.fm x).comp hm).aestronglyMeasurable)
    ((integrable_const C).mono' ((h.fm r).comp hm).aestronglyMeasurable
      (ht.mono fun z hz => hC _ hz))
    (measurable_const.mul ((h.gm r).comp hm) |>.aestronglyMeasurable)
    (ht.mono fun z hz x hx => hB (x,_) ⟨hx,hz⟩) (integrable_const B)
    (ht.mono fun z hz x hx => h.diff x (hs hx) _ hz)).2

theorem TestDeriv.corr (h : TestDeriv F G a) (hr : r ∈ J) (hρ : Admissible p ρ) :
    HasDerivAt (fun x => ReLUSimplex.corr ρ id (F x)) (a r * ReLUSimplex.corr ρ id (G r)) r := by
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hρ.2.1
  rw [corr_prod (T := id) measurable_id hρ.2.1 (h.gm r) (h.gc r hr)]
  simp only [mul_sub,id_eq]
  refine (((h.integral hr hp hp).sub (h.integral hr hp hn)).sub
    ((h.integral hr hn hp).sub (h.integral hr hn hn))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
  exact corr_prod (T := id) measurable_id hρ.2.1 (h.fm x) (h.fc x hx)

theorem TestDeriv.average (h : TestDeriv F G a) (hr : r ∈ J) (hp : 3 ≤ p) :
    HasDerivAt (fun x => avg p (F x)) (a r * avg p (G r)) r := by
  have hs := angle_bounds (p := p) (by omega)
  convert ((h.diff r hr 1 ⟨by norm_num,le_rfl⟩).add
    ((h.diff r hr _ ⟨hs.1,hs.2.le⟩).const_mul ((p:ℝ)-1))).div_const (p:ℝ) using 1
  · rfl
  unfold avg
  ring

theorem TestDeriv.transfer (h : TestDeriv F G a) (hp : 3 ≤ p) (hρ : Admissible p ρ)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ReLUSimplex.corr ρ id (F x) = avg p (F x)) :
    ∀ x ∈ Ioo (0:ℝ) 1, ReLUSimplex.corr ρ id (G x) = avg p (G x) := by
  intro x hx
  have hx' : x ∈ J := ⟨by linarith [hx.1],hx.2⟩
  apply mul_left_cancel₀ (h.nz x hx)
  exact ((h.corr hx' hρ).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hx).mono fun y hy => (he y hy).symm)).unique (h.average hx' hp)

end ReLUSimplex
end
