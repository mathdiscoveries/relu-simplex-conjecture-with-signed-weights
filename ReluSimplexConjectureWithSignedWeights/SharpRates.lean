/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Length
public import ReluSimplexConjectureWithSignedWeights.Bend

/-!
# Matching lower bounds from sign vectors

The target directions are sign vectors on half of the coordinates and the
reference simplex lies in the other half. Rotating the simplex improves every
realization. For two sites, tilting the pair toward the sample sum gives the
slower rate whenever that sum has squared length at least N/2.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {k : ℕ}

theorem gaussian_eighth :
    Integrable (fun g : ℝ => exp (g^2/8)) (gaussianReal 0 1) ∧
      (∫ g, exp (g^2/8) ∂gaussianReal 0 1) ≤ 2 := by
  have he : (∫ g, exp (g^2/8) ∂gaussianReal 0 1) = (√(2*π))⁻¹*√(π/(3/8)) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_gaussian, ← integral_const_mul]
    congr 1
    funext x
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hp : 0 < (√(2*π))⁻¹*√(π/(3/8)) := by positivity
  refine ⟨.of_integral_ne_zero (he ▸ hp.ne'),?_⟩
  rw [he, inv_mul_le_iff₀ (by positivity)]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [pi_pos]

theorem signLaw_direction (hk : 1 ≤ k) : DirectionLaw (signLaw k) 4 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨signLaw_univ,signLaw_unit hk,signLaw_mean,fun u hu => ?_⟩
  apply csInf_le ⟨0,fun _ h => h.1.le⟩
  refine ⟨by positivity,?_⟩
  have hq : (4/√((k+k:ℕ):ℝ))^2 = 8/k := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
    norm_num
  obtain ⟨hi,hb⟩ := gaussian_eighth
  let Y := fun x : Euc (k+k) => √k*inner ℝ u x
  have hY (x : Euc (k+k)) : exp (inner ℝ u x^2/(4/√((k+k:ℕ):ℝ))^2) =
      ∫ g, exp (Y x/2*g) ∂gaussianReal 0 1 := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (Y x/2)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
    rw [h, hq]
    congr 1
    unfold Y
    rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]
    field_simp
    norm_num
  simp_rw [hY]
  rw [signLaw_integral, ← integral_finsetSum _ (fun s _ => integrable_exp_mul_gaussianReal _),
    ← integral_smul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => by positivity) hi
    (Filter.Eventually.of_forall fun g => ?_)).trans hb
  have h := sign_exp hk u hu (g/2)
  rw [signLaw_integral] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    unfold Y
    ring
  · congr 1
    ring

theorem high_simplex {M : ℕ} {u : Fin M → Euc k} (hu : Simplex u) :
    Simplex fun i => highHalf (fun j => u i j) := by
  have h (i j) : inner ℝ (highHalf fun l => u i l) (highHalf fun l => u j l) = inner ℝ (u i) (u j) := by
    rw [high_inner, PiLp.inner_apply]
    simp only [highHalf, Fin.append_right, Real.inner_apply]
  refine ⟨fun i => ?_,fun i j hij => (h i j).trans (hu.2 i j hij)⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h,
    unit_self (hu.1 i), one_pow]

theorem sign_orthogonal (s : Fin k → Bool) (x : Fin k → ℝ) :
    inner ℝ (signVec s) (highHalf x) = 0 := by
  rw [high_inner]
  simp only [signVec, lowHalf, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- For large samples in dimension at least the sample size, the lower bound for arbitrary
pairs exceeds every fixed multiple of the rate without the extra term. -/
theorem extra_term (K : ℝ) : ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, N ≤ d →
    K*(1/(d:ℝ)+1/(N:ℝ)) < (1/200:ℝ)*(N:ℝ)^(-(3/4:ℝ)) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop (400*|K|), Filter.eventually_ge_atTop 1] with N hK hN d hd
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hd' : 1/(d:ℝ) ≤ 1/(N:ℝ) := one_div_le_one_div_of_le hn (by exact_mod_cast hd)
  have hp : (N:ℝ)^(-(3/4:ℝ)) = (N:ℝ)^(1/4:ℝ)*(1/(N:ℝ)) := by
    rw [show (-(3/4:ℝ)) = 1/4+(-1) by norm_num, rpow_add hn, rpow_neg_one, one_div (N:ℝ)]
  have h0 : 0 < 1/(N:ℝ) := by positivity
  have hs : 0 ≤ 1/(d:ℝ)+1/(N:ℝ) := by positivity
  change 400*|K| < (N:ℝ)^(1/4:ℝ) at hK
  rw [hp]
  calc
    _ ≤ |K| * (1/(d:ℝ)+1/(N:ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self K) hs
    _ ≤ |K| * (2*(1/(N:ℝ))) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)
    _ < _ := by nlinarith [mul_lt_mul_of_pos_right hK h0]

/-- Sharpness in Theorem 3 with the explicit constant from the proof. Coefficients of
the target are identically one. A fixed reference and a finitely supported direction
law work for every box of radius at least one. Every sample from the support admits
the orientation gain. For two sites an event of probability at least `1 - 16/d`
also gives the slower rate against arbitrary pairs. -/
theorem sharp_rates (M N d : ℕ) (hM : 2 ≤ M) (hN : M < N)
    (heven : Even d) (hd : 2 * M ≤ d) :
    ∃ (W : Measure (Euc d)) (S : Finset (Euc d)) (u : Fin M → Euc d),
      DirectionLaw W 4 ∧ W (↑S : Set (Euc d)) = 1 ∧ Simplex u ∧
      (∀ w : Fin N → Euc d, (∀ i, w i ∈ S) → ∀ B : ℝ≥0∞, 1 ≤ B →
        let b := fun _ : Fin M => clippedMean M M 1 B
        let a := fun _ : Fin N => (1 : ℝ)
        let r := (1 / 200 : ℝ) * (1 / (d : ℝ) + 1 / (N : ℝ))
        InBox B b ∧ (∃ v : Fin M → Euc d, Simplex v ∧
          r ≤ loss w a u b - loss w a v b) ∧
          r ≤ loss w a u b - bestLoss M w a B (decide (M = 2))) ∧
      (M = 2 → ∃ event, MeasurableSet event ∧
        1 - 16 / (d : ℝ) ≤ (Measure.pi (fun _ : Fin N => W)).real event ∧
        ∀ w ∈ event, ∀ B : ℝ≥0∞, 1 ≤ B →
          let a := fun _ : Fin N => (1 : ℝ)
          (1 / 200 : ℝ) * (1 / (d : ℝ) + (N : ℝ) ^ (-(3 / 4 : ℝ))) ≤
            loss w a u (fun _ => clippedMean M M 1 B) - bestLoss M w a B false) := by
  obtain ⟨k,rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hN1 : 1 ≤ N := by omega
  have := signLaw_prob (k := k)
  obtain ⟨u₀,hu₀⟩ := simplex_exists (d := k) (by omega : 1 ≤ M) hk (by omega)
  let u : Fin M → Euc (k+k) := fun i => highHalf (fun j => u₀ i j)
  have hu : Simplex u := high_simplex hu₀
  let S : Finset (Euc (k+k)) := Finset.univ.image signVec
  have hS {x : Euc (k+k)} (hx : x ∈ S) : ‖x‖ = 1 ∧ ∀ j, inner ℝ x (u j) = 0 := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨signVec_norm hk s,fun j => sign_orthogonal s _⟩
  have hSr : (↑S : Set (Euc (k+k))) = Set.range signVec := by simp [S]
  refine ⟨signLaw k,S,u,signLaw_direction hk,by rw [hSr]; exact signLaw_support,hu,?_,?_⟩
  · intro w hw B hB b a r
    obtain ⟨hβ,_,hbox⟩ := sharp_beta hM hB
    obtain ⟨v,hv,hg,_⟩ := rotated_gain hM hN (by omega : M-1 ≤ k+k) (fun i => (hS (hw i)).1) hu
      (fun i j => (hS (hw i)).2 j) hβ
    exact ⟨hbox,⟨v,hv,hg⟩,hg.trans (sub_le_sub_left (best_le hv.1 (fun _ => hv) hbox) _)⟩
  · intro hM2
    subst hM2
    let E₁ : Set (Fin N → Euc (k+k)) := ⋂ i, {w | w i ∈ S}
    let E₂ : Set (Fin N → Euc (k+k)) := {w | ‖∑ i, w i‖^2 < (N:ℝ)/2}
    have m₁ : MeasurableSet E₁ :=
      MeasurableSet.iInter fun i => (measurable_pi_apply i) S.measurableSet
    have m₂ : MeasurableSet E₂ := (isOpen_lt (by fun_prop) continuous_const).measurableSet
    refine ⟨E₁ ∩ E₂ᶜ,m₁.inter m₂.compl,?_,?_⟩
    · have h₁ : (Measure.pi fun _ : Fin N => signLaw k).real E₁ᶜ = 0 := by
        rw [measureReal_eq_zero_iff]
        have h : ∀ᵐ x ∂signLaw k, x ∈ S :=
          signLaw_ae fun s => Finset.mem_image_of_mem _ (Finset.mem_univ s)
        refine measure_mono_null (fun w hw => ?_) (ae_iff.mp (pi_ae h N))
        simpa [E₁] using hw
      have h₂ := length_tail hk hN1
      have h := measureReal_union_le (μ := Measure.pi fun _ : Fin N => signLaw k) E₁ᶜ E₂
      have hc := measureReal_compl (μ := Measure.pi fun _ : Fin N => signLaw k)
        (m₁.compl.union m₂)
      rw [Set.compl_union, compl_compl, probReal_univ] at hc
      rw [hc]
      have hd16 : 16/((k+k:ℕ):ℝ) = 8/k := by push_cast; field_simp; norm_num
      rw [hd16]
      change (Measure.pi fun _ : Fin N => signLaw k).real E₂ ≤ _ at h₂
      linarith
    · intro w hw B hB a
      have hwS (i) : w i ∈ S := Set.mem_iInter.mp hw.1 i
      have hlen : (N:ℝ)/2 ≤ ‖∑ i, w i‖^2 := not_lt.mp hw.2
      obtain ⟨hβ,hβ',hbox⟩ := sharp_beta (M := 2) le_rfl hB
      obtain ⟨v,hv,_,hg⟩ := rotated_gain le_rfl hN (by omega : 2-1 ≤ k+k)
        (fun i => (hS (hwS i)).1) hu (fun i j => (hS (hwS i)).2 j) hβ
      obtain ⟨v',hv',hg'⟩ := bend_gain hN1 (by omega : 1 ≤ k+k) (fun i => (hS (hwS i)).1) hu
        (fun i j => (hS (hwS i)).2 j) hβ hβ' hlen
      have h₁ := best_le (w := w) (a := a) (e := false) hv.1 (by simp) hbox
      have h₂ := best_le (w := w) (a := a) (e := false) hv' (by simp) hbox
      linarith

end ReLUSimplex
end
