/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Differentiate

/-!
# Recovery of the even moments

Two differentiations remove the arccosine. Subsequent differentiations
raise the even power of the correlation. Continuity at scale zero gives
the moment identities without a termwise integration of an infinite series.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Filter Topology Set Real
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {ρ : SignedMeasure (Euc d)}
local notation "I" => Icc (-1:ℝ) 1
local notation "J" => Ioo (-1:ℝ) 1

theorem scale_inner {r t : ℝ} (hr : r ∈ J) (ht : t ∈ I) :
    r*t ∈ J ∧ 0 < 1-(r*t)^2 := by
  have hs : r^2 < 1 := by nlinarith [hr.1,hr.2]
  have hu : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h : (r*t)^2 < 1 := by rw [mul_pow]; nlinarith
  exact ⟨⟨by nlinarith,by nlinarith⟩,by linarith⟩

/-- The test remaining after factoring out the scalar derivative coefficient. -/
def momentTest (k : ℕ) (r t : ℝ) := (t^2)^(k+1) / (√(1-(r*t)^2))^(2*k+1)

theorem momentTest_cont (k : ℕ) (r : ℝ) (hr : r ∈ J) : ContinuousOn (momentTest k r) I :=
  ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht =>
    pow_ne_zero _ (Real.sqrt_pos.mpr (scale_inner hr ht).2).ne')

theorem momentTest_joint (k : ℕ) (a : ℝ → ℝ) (ha : Continuous a) :
    ContinuousOn (fun z : ℝ × ℝ => a z.1 * momentTest k z.1 z.2) (J ×ˢ I) := by
  unfold momentTest
  exact (ha.comp continuous_fst).continuousOn.mul (ContinuousOn.div (by fun_prop)
    (by fun_prop) (fun z hz => pow_ne_zero _
      (Real.sqrt_pos.mpr (scale_inner hz.1 hz.2).2).ne'))

theorem first_scale : TestDeriv (fun r t => kernel (r*t)) (fun r t => slopeK (r*t)*t)
    (fun _ => 1) := by
  have h := continuous_kernel
  refine ⟨by intro r; fun_prop,by intro r; unfold slopeK; fun_prop,
    by intro r _; fun_prop,by intro r _; unfold slopeK; fun_prop,by unfold slopeK; fun_prop,
    fun r hr t ht => ?_,fun _ _ => one_ne_zero⟩
  simpa only [one_mul,Function.comp_def] using
    (kernel_deriv (scale_inner hr ht).1).comp r ((hasDerivAt_id' r).mul_const t)

theorem second_scale : TestDeriv (fun r t => slopeK (r*t)*t) (momentTest 0)
    (fun _ => 1/(2*π)) := by
  refine ⟨by intro r; unfold slopeK; fun_prop,by intro r; unfold momentTest; fun_prop,
    by intro r _; unfold slopeK; fun_prop,momentTest_cont _,momentTest_joint _ _ continuous_const,
    fun r hr t ht => ?_,fun _ _ => by positivity⟩
  have h := (scale_inner hr ht).1
  have ha := (Real.hasDerivAt_arccos h.1.ne' h.2.ne).comp r ((hasDerivAt_id' r).mul_const t)
  convert (((ha.const_sub π).div_const (2*π)).mul_const t) using 1
  · rfl
  simp only [momentTest,Nat.mul_zero,zero_add,pow_one]
  ring

theorem next_scale (k : ℕ) : TestDeriv (momentTest k) (momentTest (k+1))
    (fun r => (2*(k:ℝ)+1)*r) := by
  refine ⟨by intro r; unfold momentTest; fun_prop,by intro r; unfold momentTest; fun_prop,
    momentTest_cont _,momentTest_cont _,momentTest_joint _ _ (by fun_prop),
    fun r hr t ht => ?_,fun r hr => mul_ne_zero (by positivity) hr.1.ne'⟩
  have h := (scale_inner hr ht).2
  have hn := Real.sqrt_pos.mpr h
  have hh := (((((hasDerivAt_id' r).mul_const t).pow 2).const_sub 1).sqrt h.ne').pow (2*k+1)
  convert (hasDerivAt_const r ((t^2)^(k+1))).div hh (pow_ne_zero _ hn.ne') using 1
  · rfl
  simp only [momentTest, Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    Nat.add_sub_cancel, Pi.pow_apply]
  rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, pow_succ _ (2*k)]
  field_simp
  ring

theorem recover_even (hp : 3 ≤ p) (hd : 1 ≤ d) (hρ : Admissible p ρ)
    (he : corr ρ id kernel = simplexEnergy p) (k : ℕ) :
    corr ρ id (fun t => (t^2)^(k+1)) = avg p (fun t => (t^2)^(k+1)) := by
  have h (j : ℕ) : ∀ r ∈ Ioo (0:ℝ) 1, corr ρ id (momentTest j r) = avg p (momentTest j r) := by
    induction j with
    | zero =>
      exact second_scale.transfer hp hρ (first_scale.transfer hp hρ
        (fun x hx => (scaled_eq hp hd hρ he).2 x ⟨hx.1,hx.2.le⟩))
    | succ j ih => exact (next_scale j).transfer hp hρ ih
  have hz : (0:ℝ) ∈ J := ⟨by norm_num,zero_lt_one⟩
  have h₁ := ((next_scale k).corr hz hρ).continuousAt.continuousWithinAt (s := Ioi 0)
  have h₂ := ((next_scale k).average hz hp).continuousAt.continuousWithinAt (s := Ioi 0)
  have heq : corr ρ id (momentTest k 0) = avg p (momentTest k 0) := by
    apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr'
    exact h k r ⟨hr,hr'⟩
  simpa [show momentTest k 0 = fun t => (t^2)^(k+1) by funext t; simp [momentTest]] using heq

end ReLUSimplex
end
