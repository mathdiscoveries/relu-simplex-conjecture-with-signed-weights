/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Optimum

/-!
# Finite network loss

Expand the Gaussian loss at fixed directions using the same kernel for
both networks and the cross term. The coefficient box is compact at
finite radius, so orientation comparisons pass to attained minima.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ} {w : Fin N → Euc d} {v : Fin M → Euc d}

/-- Output weights divided by the width. -/
def scaled (a : Fin N → ℝ) : Fin N → ℝ := fun i => a i / N

/-- The output with the width factor already included in the weights. -/
def output (w : Fin N → Euc d) (x : Fin N → ℝ) (X : Euc d) :=
  ∑ i, x i * max (inner ℝ (w i) X) 0

/-- Correlation with one neuron for a target whose weights include normalization. -/
def score (w : Fin N → Euc d) (x : Fin N → ℝ) (v : Euc d) :=
  ∑ i, x i * kernel (inner ℝ (w i) v)

theorem output_mem (hw : ∀ i, ‖w i‖ = 1) (x : Fin N → ℝ) :
    MemLp (output w x) 2 (stdGaussian (Euc d)) := by
  unfold output
  refine memLp_finsetSum _ fun i _ => ?_
  simpa [neuron,feature] using (neuron_mem (hw i)).const_mul (x i)

theorem output_score (hd : 1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) (x : Fin N → ℝ)
    {u : Euc d} (hu : ‖u‖ = 1) :
    pairing (output w x) (neuron u) = score w x u := by
  have hi (i) : Integrable (fun X => (x i*neuron (w i) X)*neuron u X)
      (stdGaussian (Euc d)) := ((neuron_mem (hw i)).const_mul _).integrable_mul (neuron_mem hu)
  have he (X) : output w x X = ∑ i, x i * neuron (w i) X := by simp [output,neuron,feature]
  unfold pairing score
  simp_rw [he,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [mul_assoc,integral_const_mul,← neuron_pair hd (hw i) hu,pairing]

theorem loss_expand (hd : 1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (a : Fin N → ℝ) (b : Fin M → ℝ) :
    loss w a v b = energy w (scaled a) - 2*(scaled b ⬝ᵥ (score w (scaled a) ∘ v)) +
      energy v (scaled b) := by
  let F := output w (scaled a)
  let G := output v (scaled b)
  have hF := output_mem hw (scaled a)
  have hG := output_mem hv (scaled b)
  have hcross : (∫ X, F X * G X ∂stdGaussian (Euc d)) =
      scaled b ⬝ᵥ (score w (scaled a) ∘ v) := by
    have he (X) : F X * G X = ∑ i, scaled b i * (F X * neuron (v i) X) := by
      simp [G,output,neuron,feature,Finset.mul_sum,mul_left_comm (F X)]
    simp_rw [he]
    erw [integral_finsetSum _ (fun i _ => (hF.integrable_mul (neuron_mem (hv i))).const_mul
      (scaled b i))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul]
      exact
        congrArg (scaled b i * ·) (output_score hd hw _ (hv i))
  have he : loss w a v b = ∫ X, (F X-G X)^2 ∂stdGaussian (Euc d) := by
    simp only [loss,F,G,output,scaled,div_mul_eq_mul_div,Finset.sum_div]
  rw [he,← gaussian_energy N d hd w _ hw,← gaussian_energy M d hd v _ hv,← hcross]
  change _ = (∫ X, F X ^ 2 ∂stdGaussian (Euc d)) - _ + ∫ X, G X^2 ∂stdGaussian (Euc d)
  rw [← integral_const_mul]
  erw [← integral_sub hF.integrable_sq ((hF.integrable_mul hG).const_mul 2),
    ← integral_add (hF.integrable_sq.sub ((hF.integrable_mul hG).const_mul 2)) hG.integrable_sq]
  apply integral_congr_ae
  filter_upwards with X
  change (F X-G X)^2 = F X^2-2*(F X*G X)+G X^2
  ring

theorem loss_nonneg (a : Fin N → ℝ) (b : Fin M → ℝ) :
    0 ≤ loss w a v b := integral_nonneg (fun _ => sq_nonneg _)

theorem best_le {a : Fin N → ℝ} {b : Fin M → ℝ} {B : ℝ≥0∞} {e : Bool}
    (hv : ∀ i, ‖v i‖ = 1) (he : e = true → Simplex v) (hb : InBox B b) :
    bestLoss M w a B e ≤ loss w a v b :=
  csInf_le ⟨0,by rintro _ ⟨v,b,_,_,_,rfl⟩; exact loss_nonneg _ _⟩ ⟨v,b,hv,he,hb,rfl⟩

theorem box_minimum (hd : 1 ≤ d) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (a : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ r, IsLeast (loss w a v '' {b | ∀ i, |b i| ≤ B}) r := by
  have hh : {b : Fin M → ℝ | ∀ i, |b i| ≤ B} =
      Set.Icc (fun _ => -B) (fun _ => B) := by
    ext b; simp [Set.mem_Icc,Pi.le_def,abs_le,forall_and]
  have hc : Continuous (loss w a v) := by
    simp_rw [funext (loss_expand hd hw hv a)]
    unfold energy scaled dotProduct
    fun_prop
  rw [hh]
  exact (isCompact_Icc.image hc).exists_isLeast
    ((Set.nonempty_Icc.mpr (fun _ => neg_le_self hB)).image _)

theorem Simplex.scaled_energy (hv : Simplex v) (hM : 1 ≤ M) (β : ℝ) :
    energy v (scaled (fun _ => β)) = β^2 * simplexEnergy M := by
  rw [← hv.uniform_energy hM,← energy_scale]
  congr 1

end ReLUSimplex
end
