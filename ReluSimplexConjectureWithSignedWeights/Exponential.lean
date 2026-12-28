/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bounded differences on a finite power of a probability space

Integrating one coordinate at a time and applying Hoeffding's lemma to each
gives an exponential moment bound for a bounded function whose value moves by
at most a fixed amount when one coordinate changes. Markov's inequality then
gives the upper tail.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real Function

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {n : ℕ}

theorem pi_split (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun z : X × (Fin n → X) => (Fin.cons z.1 z.2 : Fin (n+1) → X))
      (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  convert h using 1
  funext z
  exact (Fin.insertNth_zero' z.1 z.2).symm

theorem split_integral (f : (Fin (n+1) → X) → ℝ)
    (hf : Integrable f (Measure.pi fun _ => ν)) :
    (∫ x, f x ∂Measure.pi fun _ => ν) =
      ∫ y, ∫ x, f (Fin.cons x y) ∂ν ∂Measure.pi fun _ : Fin n => ν := by
  have h := pi_split ν n
  have hi := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf.1)]
  exact integral_prod_symm _ hi

theorem hoeffding_one {g : X → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ x y, |g x - g y| ≤ c) (s : ℝ) :
    (∫ x, exp (s * g x) ∂ν) ≤ exp (s * (∫ x, g x ∂ν) + s^2*c^2/8) := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x₀ x₀)
  have : Nonempty X := ⟨x₀⟩
  have hb : BddBelow (Set.range g) := ⟨g x₀ - c, by
    rintro _ ⟨x,rfl⟩
    linarith [(abs_le.mp (hc x x₀)).1]⟩
  let a := ⨅ x, g x
  have hm : ∀ x, g x ∈ Set.Icc a (a+c) := fun x => ⟨ciInf_le hb x, by
    have : g x - c ≤ a := le_ciInf fun y => by linarith [(abs_le.mp (hc x y)).2]
    linarith⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := ν) hg.aemeasurable
    (Filter.Eventually.of_forall hm)).mgf_le s
  have he : ∀ x, exp (s * g x) = exp (s * ∫ x, g x ∂ν) * exp (s * (g x - ∫ x, g x ∂ν)) := by
    intro x; rw [← exp_add]; ring_nf
  simp_rw [he]
  rw [integral_const_mul, exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine h.trans (exp_le_exp.mpr (le_of_eq ?_))
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, add_sub_cancel_left,
    Real.norm_eq_abs, div_pow, sq_abs]
  ring

theorem bounded_mgf (c : ℝ) : ∀ (n : ℕ) (f : (Fin n → X) → ℝ), Measurable f →
    (∃ C, ∀ x, |f x| ≤ C) → (∀ x i y, |f (update x i y) - f x| ≤ c) → ∀ s : ℝ,
      (∫ x, exp (s * f x) ∂Measure.pi (fun _ => ν)) ≤
        exp (s * (∫ x, f x ∂Measure.pi fun _ => ν) + n * (s^2*c^2/8)) := by
  intro n
  induction n with
  | zero =>
    intro f _ _ _ s
    have h : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [h]
    simp
  | succ n ih =>
    intro f hf ⟨C,hC⟩ hc s
    have hcons : Measurable (fun z : X × (Fin n → X) => (Fin.cons z.1 z.2 : Fin (n+1) → X)) :=
      (pi_split ν n).measurable
    have hfi : Integrable f (Measure.pi fun _ => ν) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have hei {n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
        Integrable (fun x => exp (s * f x)) (Measure.pi fun _ => ν) := by
      refine Integrable.of_bound (by fun_prop) (exp (|s| * C)) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_exp]
      exact exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)))
    let F := fun y : Fin n → X => ∫ x, f (Fin.cons x y) ∂ν
    have hsec (y : Fin n → X) : Measurable (fun x => f (Fin.cons x y)) :=
      hf.comp (hcons.comp (measurable_id.prodMk measurable_const))
    have hint (y : Fin n → X) : Integrable (fun x => f (Fin.cons x y)) ν :=
      Integrable.of_bound (hsec y).aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC _)
    have hF : Measurable F := by
      have h : StronglyMeasurable (uncurry fun (y : Fin n → X) (x : X) => f (Fin.cons x y)) :=
        (hf.comp (hcons.comp measurable_swap)).stronglyMeasurable
      exact h.integral_prod_right.measurable
    have hFC : ∀ y, |F y| ≤ C := fun y => by
      have h := norm_integral_le_of_norm_le_const (μ := ν) (C := C)
        (f := fun x => f (Fin.cons x y)) (Filter.Eventually.of_forall fun x => hC _)
      simpa using h
    have hFc : ∀ y i z, |F (update y i z) - F y| ≤ c := fun y i z => by
      unfold F
      rw [← integral_sub (hint _) (hint _)]
      have h := norm_integral_le_of_norm_le_const (μ := ν) (C := c)
        (f := fun x => f (Fin.cons x (update y i z)) - f (Fin.cons x y))
        (Filter.Eventually.of_forall fun x => by
          rw [Fin.cons_update]; exact hc _ _ _)
      simpa using h
    have hh := ih F hF ⟨C,hFC⟩ hFc s
    rw [split_integral f hfi, split_integral _ (hei hf hC)]
    calc
      _ ≤ ∫ y, exp (s * F y) * exp (s^2*c^2/8) ∂Measure.pi fun _ : Fin n => ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          integral_nonneg fun x => (exp_pos _).le) ((hei hF hFC).mul_const _)
          (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← exp_add]
        refine hoeffding_one (hsec y) (fun x x' => ?_) s
        have h := hc (Fin.cons x' y) 0 x
        rwa [Fin.update_cons_zero] at h
      _ ≤ _ := by
        rw [integral_mul_const]
        refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans (le_of_eq ?_)
        rw [← exp_add]
        congr 1
        push_cast
        ring

theorem bounded_tail {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hn : 1 ≤ n) {f : (Fin n → X) → ℝ}
    (hf : Measurable f) (hC : ∃ C, ∀ x, |f x| ≤ C)
    (hc : ∀ x i y, |f (update x i y) - f x| ≤ 2*A) :
    (Measure.pi fun _ => ν).real {x | (∫ x, f x ∂Measure.pi fun _ => ν) + A*t*√n ≤ f x} ≤
      exp (-(t^2)/2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn0
  have hq := Real.sq_sqrt hn0.le
  let s := t/(A*√n)
  obtain ⟨C,hC⟩ := hC
  have hi : Integrable (fun x => exp (s * f x)) (Measure.pi fun _ => ν) := by
    refine Integrable.of_bound (by fun_prop) (exp (|s| * C)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_exp]
    exact exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)))
  refine (measure_ge_le_exp_mul_mgf _ (by unfold s; positivity : 0 ≤ s) hi).trans ?_
  refine (mul_le_mul_of_nonneg_left (bounded_mgf (ν := ν) (2*A) n f hf ⟨C,hC⟩ hc s)
    (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_add]
  congr 1
  have h1 : s*(A*t*√n) = t^2 := by unfold s; field_simp
  have h2 : (n:ℝ)*(s^2*(2*A)^2/8) = t^2/2 := by
    unfold s
    rw [div_pow, mul_pow, hq]
    field_simp
    ring
  rw [h2]
  linear_combination -h1

end ReLUSimplex
end
