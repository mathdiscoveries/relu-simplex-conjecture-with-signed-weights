/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Cap
public import ReluSimplexConjectureWithSignedWeights.SignedGaussian

/-!
# A Gaussian test for the two-site problem

The test is half an absolute projection plus a multiple of a second
linear projection. Its squared norm and all its evaluations follow from
the two-feature formula. The test need not be normalized.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {e f : Euc d} {μ : Measure (Euc d)} [IsFiniteMeasure μ]

/-- The Gaussian product integral of two real input functions. -/
def pairing (A B : Euc d → ℝ) := ∫ X, A X * B X ∂stdGaussian (Euc d)

/-- A single ReLU as a function of the Gaussian input. -/
def neuron (e : Euc d) := feature (Measure.dirac e)

/-- The tilted absolute projection, expressed as a sum of four neurons. -/
def probe (e f : Euc d) (k : ℝ) :=
  fun X => (neuron e X + neuron (-e) X) / 2 + k * (neuron f X - neuron (-f) X)

/-- The evaluation of the test against a unit neuron with direction v. -/
def potential (e f : Euc d) (k : ℝ) (v : Euc d) :=
  (kernel (inner ℝ e v) + kernel (-inner ℝ e v)) / 2 + k * inner ℝ f v / 2

theorem neuron_mem (he : ‖e‖ = 1) : MemLp (neuron e) 2 (stdGaussian (Euc d)) :=
  feature_memLp (by simp [he])

theorem probe_mem (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k : ℝ) :
    MemLp (probe e f k) 2 (stdGaussian (Euc d)) := by
  have hm := ((neuron_mem he).add (neuron_mem (show ‖-e‖ = 1 by simpa))).mul_const ((2:ℝ)⁻¹)
  unfold probe
  simp only [div_eq_mul_inv]
  exact hm.add (((neuron_mem hf).sub (neuron_mem (show ‖-f‖ = 1 by simpa))).const_mul k)

theorem probe_expand (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k : ℝ)
    {G : Euc d → ℝ} (hg : MemLp G 2 (stdGaussian (Euc d))) :
    pairing (probe e f k) G =
      (pairing (neuron e) G + pairing (neuron (-e)) G) / 2 +
        k * (pairing (neuron f) G - pairing (neuron (-f)) G) := by
  have hi (u : Euc d) (h : ‖u‖ = 1) :
      Integrable (fun X => neuron u X * G X) (stdGaussian (Euc d)) :=
    (neuron_mem h).integrable_mul hg
  have ha := (hi e he).add (hi (-e) (by simpa))
  have hb := (hi f hf).sub (hi (-f) (by simpa))
  unfold pairing
  rw [← integral_add (hi e he) (hi (-e) (by simpa)), ← integral_div,
    ← integral_sub (hi f hf) (hi (-f) (by simpa)), ← integral_const_mul]
  erw [← integral_add (ha.div_const 2) (hb.const_mul k)]
  apply integral_congr_ae
  filter_upwards with X
  simp only [probe, Pi.add_apply, Pi.sub_apply]
  ring

theorem neuron_pair (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    pairing (neuron e) (neuron f) = kernel (inner ℝ e f) := by
  simpa [pairing, neuron, feature] using gaussian_kernel d hd e f he hf

theorem probe_neuron (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k : ℝ)
    {v : Euc d} (hv : ‖v‖ = 1) : pairing (neuron v) (probe e f k) = potential e f k v := by
  have hc (A B : Euc d → ℝ) : pairing A B = pairing B A := by simp only [pairing, mul_comm]
  rw [hc, probe_expand he hf k (neuron_mem hv), neuron_pair hd he hv,
    neuron_pair hd (show ‖-e‖ = 1 by simpa) hv, neuron_pair hd hf hv,
    neuron_pair hd (show ‖-f‖ = 1 by simpa) hv, inner_neg_left, inner_neg_left,
    kernel_reflect (inner ℝ f v), potential]
  ring

theorem probe_norm (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k : ℝ) :
    pairing (probe e f k) (probe e f k) = 1/4 + k^2 := by
  rw [probe_expand he hf k (probe_mem he hf k)]
  simp only [probe_neuron hd he hf k he, probe_neuron hd he hf k hf,
    probe_neuron hd he hf k (show ‖-e‖ = 1 by simpa),
    probe_neuron hd he hf k (show ‖-f‖ = 1 by simpa), potential, inner_neg_right,
    neg_neg, unit_self he, unit_self hf, kernel_one, kernel_neg_one]
  ring

theorem kernel_integrable_left (he : ‖e‖ = 1) (hμ : ∀ᵐ v ∂μ, ‖v‖ = 1) :
    Integrable (fun v => kernel (inner ℝ e v)) μ := by
  refine (integrable_const (1/2 : ℝ)).mono' (continuous_kernel.comp
    (continuous_const.inner continuous_id)).aestronglyMeasurable ?_
  filter_upwards [hμ] with v hv
  obtain ⟨hl, hr⟩ := kernel_range (unit_inner he hv)
  exact (Real.norm_of_nonneg hl).le.trans hr

theorem probe_measure (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k : ℝ)
    (hμ : ∀ᵐ v ∂μ, ‖v‖ = 1) :
    Integrable (potential e f k) μ ∧
      pairing (probe e f k) (feature μ) = ∫ v, potential e f k v ∂μ := by
  have hn (u : Euc d) (hu : ‖u‖ = 1) :
      pairing (neuron u) (feature μ) = ∫ v, kernel (inner ℝ u v) ∂μ := by
    have ha := feature_product hd (μ := Measure.dirac u) (by simp [hu]) hμ
    rw [integral_dirac] at ha
    exact ha.symm
  let g := fun (u v : Euc d) => kernel (inner ℝ u v)
  have hp : potential e f k = fun v =>
      (g e v + g (-e) v) / 2 + k * (g f v - g (-f) v) := by
    funext v
    unfold potential g
    rw [inner_neg_left, inner_neg_left, kernel_reflect (inner ℝ f v)]
    ring
  have hi (u : Euc d) (hu : ‖u‖ = 1) : Integrable (g u) μ := kernel_integrable_left hu hμ
  have ha := (hi e he).add (hi (-e) (by simpa))
  have hb := (hi f hf).sub (hi (-f) (by simpa))
  rw [hp]
  refine ⟨(ha.div_const 2).add (hb.const_mul k), ?_⟩
  erw [integral_add (ha.div_const 2) (hb.const_mul k), integral_div, integral_const_mul,
    integral_add (hi e he) (hi (-e) (by simpa)), integral_sub (hi f hf) (hi (-f) (by simpa))]
  rw [probe_expand he hf k (feature_memLp hμ), hn e he, hn (-e) (by simpa), hn f hf,
    hn (-f) (by simpa)]

/-- Retain the slack on the negative part to detect antipodal rigidity. -/
theorem probe_bound (hd : 1 ≤ d) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (k A : ℝ)
    (ρ : SignedMeasure (Euc d)) (hm : ρ Set.univ = 1)
    (hρ : ∀ᵐ v ∂ρ.totalVariation, ‖v‖ = 1)
    (ha : ∀ᵐ v ∂ρ.toJordanDecomposition.posPart, potential e f k v = A)
    (hb : ∀ v : Euc d, ‖v‖ = 1 → potential e f k v ≤ A) :
    let Q := signedIntegral ρ (fun u => signedIntegral ρ (fun v => kernel (inner ℝ u v)))
    2*A - (1/4+k^2) ≤ Q ∧
      (Q = 2*A - (1/4+k^2) →
        ∀ᵐ v ∂ρ.toJordanDecomposition.negPart, potential e f k v = A) := by
  rw [signed_gaussian hd ρ hρ]
  obtain ⟨hp,hn⟩ := ae_add_measure_iff.mp hρ
  let P := feature ρ.toJordanDecomposition.posPart
  let N := feature ρ.toJordanDecomposition.negPart
  let Z := probe e f k
  let F := P - N
  have hP := feature_memLp hp
  have hN := feature_memLp hn
  have hF : MemLp F 2 (stdGaussian (Euc d)) := hP.sub hN
  have hZ := probe_mem he hf k
  have hZP := (probe_measure hd he hf k hp).2
  have hZN := probe_measure hd he hf k hn
  rw [integral_congr_ae (show potential e f k =ᵐ[ρ.toJordanDecomposition.posPart]
      (fun _ => A) from ha)] at hZP
  have hTest : 2 * (pairing Z P - pairing Z N) ≤ pairing F F + (1/4+k^2) := by
    rw [← probe_norm hd he hf k]
    unfold pairing
    erw [← integral_sub (hZ.integrable_mul hP) (hZ.integrable_mul hN), ← integral_const_mul,
      ← integral_add (hF.integrable_mul hF) (hZ.integrable_mul hZ)]
    refine integral_mono (((hZ.integrable_mul hP).sub (hZ.integrable_mul hN)).const_mul _)
      ((hF.integrable_mul hF).add (hZ.integrable_mul hZ)) ?_
    intro X
    change 2*(Z X * P X - Z X * N X) ≤ (P X - N X) * (P X - N X) + Z X * Z X
    nlinarith [sq_nonneg (P X - N X - Z X)]
  have hm' := (signedIntegral_one ρ).trans hm
  simp only [signedIntegral, integral_const, smul_eq_mul, mul_one] at hm'
  have ha' : (∫ _ : Euc d, A ∂ρ.toJordanDecomposition.posPart) -
      (∫ _ : Euc d, A ∂ρ.toJordanDecomposition.negPart) = A := by
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, ← sub_mul, hm', one_mul]
  have hle : potential e f k ≤ᵐ[ρ.toJordanDecomposition.negPart] (fun _ => A) :=
    hn.mono hb
  have hineq := integral_mono_ae hZN.1 (integrable_const _) hle
  unfold Z P N at hTest
  rw [hZP,hZN.2] at hTest
  change 2*A - (1/4+k^2) ≤ (∫ X, F X ^ 2 ∂stdGaussian (Euc d)) ∧
    ((∫ X, F X ^ 2 ∂stdGaussian (Euc d)) = 2*A - (1/4+k^2) → _)
  have hff : (∫ X, F X ^ 2 ∂stdGaussian (Euc d)) = pairing F F := by simp only [pairing, sq]
  rw [hff]
  constructor
  · linarith
  · intro h
    exact (integral_eq_iff_of_ae_le hZN.1 (integrable_const _) hle).mp (by linarith)

end ReLUSimplex
end
