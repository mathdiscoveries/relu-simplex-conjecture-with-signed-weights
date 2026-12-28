/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Concentration

/-!
# Splitting the mass on every line

The positive orientation is the one selected by the support of the positive
Jordan part. Reflection contributes a nonpositive weight. Even tests see only
the net mass, while the linear test sees the difference of the two weights.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory Set
open scoped Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ} {ρ : SignedMeasure (Euc d)} {u : Fin p → Euc d}

theorem line_split (hu : ∀ i, ‖u i‖ = 1)
    (hs : ∀ i j, i ≠ j → u j ≠ u i ∧ u j ≠ -u i)
    (hw : ∀ i, ρ {u i,-u i} = (p:ℝ)⁻¹)
    (hp : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, ∃ i, v = u i)
    (hn : ∀ᵐ v ∂ρ.toJordanDecomposition.negPart, ∃ i, v = u i ∨ v = -u i) :
    ∃ b : Fin p → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ f : Euc d → ℝ, signedIntegral ρ f =
      ∑ i, (((p:ℝ)⁻¹+b i)*f (u i) - b i*f (-u i)) := by
  have hne (i j) : u j ≠ -u i := by
    by_cases h : i = j
    · subst j
      intro h'
      have h'' := congrArg (fun v => inner ℝ (u i) v) h'
      norm_num [hu] at h''
    exact (hs i j h).2
  have hinj : Function.Injective u := fun i j h => by
    by_contra hn'
    exact (hs j i (Ne.symm hn')).1 h
  let P := ρ.toJordanDecomposition.posPart
  let N := ρ.toJordanDecomposition.negPart
  have hzero (i) : P.real {-u i} = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (t := {v | ¬ ∃ j, v = u j}) ?_ (ae_iff.mp hp)
    rintro v (hv : v = -u i) ⟨j,hj⟩
    exact hne i j (hj.symm.trans hv)
  have hm (i) : P.real {u i} - N.real {u i} = (p:ℝ)⁻¹+N.real {-u i} := by
    have h := hw i
    rw [mass_parts _ (by measurability)] at h
    have hd : Disjoint ({u i} : Set (Euc d)) {-u i} := by simp [hne]
    change P.real ({u i} ∪ {-u i}) - N.real ({u i} ∪ {-u i}) = _ at h
    rw [measureReal_union hd (by measurability),measureReal_union hd (by measurability),hzero] at h
    linarith
  refine ⟨fun i => N.real {-u i},fun i => measureReal_nonneg,fun f => ?_⟩
  let g := fun (a : Euc d) => ({a} : Set (Euc d)).indicator (fun _ => f a)
  have he {μ : Measure (Euc d)} [IsFiniteMeasure μ]
      (h : ∀ᵐ v ∂μ, ∃ i, v = u i ∨ v = -u i) :
      (∫ v, f v ∂μ) = ∑ i, (μ.real {u i}*f (u i)+μ.real {-u i}*f (-u i)) := by
    have hi (a) : Integrable (g a) μ :=
      (integrable_const _).indicator (measurableSet_singleton _)
    have hg (a) : ∫ v, g a v ∂μ = μ.real {a}*f a := by
      rw [show g a = _ from rfl,integral_indicator (measurableSet_singleton _),
        setIntegral_const,smul_eq_mul]
    calc
      _ = ∫ v, ∑ i, (g (u i) v+g (-u i) v) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with v hv
        obtain ⟨i,hi'⟩ := hv
        rw [Finset.sum_eq_single i]
        · rcases hi' with rfl|rfl <;> simp [g,hne,Ne.symm (hne i i)]
        · intro j _ hj
          rcases hi' with rfl|rfl <;>
            simp [g,(hinj.ne hj.symm),hne,Ne.symm (hne i j)]
        · simp
      _ = _ := by
        erw [integral_finsetSum _ (fun i _ => (hi (u i)).add (hi (-u i)))]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; rw [integral_add (hi _) (hi _),hg,hg]
  have hp' : ∀ᵐ v ∂P, ∃ i, v = u i ∨ v = -u i := hp.mono fun v hv => by
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,Or.inl hi⟩
  rw [signedIntegral,he hp',he hn,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change P.real _*_+P.real _*_- (N.real _*_+N.real _*_) = _
  rw [hzero,← hm]
  ring

variable {b : Fin p → ℝ}
theorem reflected_corr (h : ∀ f : Euc d → ℝ, signedIntegral ρ f =
    ∑ i, (((p:ℝ)⁻¹+b i)*f (u i) - b i*f (-u i))) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) :
    corr ρ id f = (∑ i, ∑ j, f (inner ℝ (u i) (u j))) / (p:ℝ)^2 := by
  have he (v : Euc d) : signedIntegral ρ (fun w => f (inner ℝ v w)) =
      ∑ i, (p:ℝ)⁻¹*f (inner ℝ v (u i)) := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_neg_right,hf]; ring
  simp only [corr,id_eq,he]
  rw [h]
  simp only [inner_neg_left,hf,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem reflected_center (h : ∀ f : Euc d → ℝ, signedIntegral ρ f =
    ∑ i, (((p:ℝ)⁻¹+b i)*f (u i) - b i*f (-u i))) (hz : corr ρ id id = 0) :
    ∑ i, ((p:ℝ)⁻¹+2*b i) • u i = 0 := by
  have he (v : Euc d) : signedIntegral ρ (fun w => inner ℝ v w) =
      ∑ i, ((p:ℝ)⁻¹+2*b i)*inner ℝ v (u i) := by
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_neg_right]; ring
  simp only [corr,id_eq,he] at hz
  rw [h] at hz
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [weighted_norm,← hz]
  simp only [inner_neg_left,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ReLUSimplex
end
