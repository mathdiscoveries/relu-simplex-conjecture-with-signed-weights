/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Compare
public import ReluSimplexConjectureWithSignedWeights.Tails

/-!
# Orientation and reoptimization for random finite targets

One event controls the mean of the target weights, the weighted sum of the
target directions and the sample second moment. On that event the
deterministic comparisons give all assertions at once, with one numerical
constant for every size, law and box.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Classical
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ}

theorem section_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set (X × Y)}
    (hs : MeasurableSet s) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ y ∂ν, μ.real ((fun x => (x,y)) ⁻¹' s) ≤ ε) : (μ.prod ν).real s ≤ ε := by
  apply ENNReal.toReal_le_of_le_ofReal hε
  rw [Measure.prod_apply_symm hs]
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal ε ∂ν := by
      refine lintegral_mono_ae (h.mono fun y hy => ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ ((fun x => (x,y)) ⁻¹' s))]
      exact ENNReal.ofReal_le_ofReal hy
    _ = _ := by simp

theorem good_event {A σ μ t : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hA : 0 < A) (hσ : 0 < σ) (ht : 0 ≤ t)
    {W : Measure (Euc d)} {P : Measure ℝ} (hW : DirectionLaw W σ) (hP : P Set.univ = 1)
    (ha : ∀ᵐ a ∂P, |a| ≤ A) (hμ : (∫ a, a ∂P) = μ) :
    ∃ event, MeasurableSet event ∧
      1 - 3*exp (-(t^2)/2) - exp (-(d:ℝ)) ≤
        ((Measure.pi (fun _ : Fin N => W)).prod (Measure.pi (fun _ : Fin N => P))).real event ∧
      ∀ (w : Fin N → Euc d) (a : Fin N → ℝ), (w,a) ∈ event →
        (∀ n, ‖w n‖ = 1) ∧ (∀ n, |a n| ≤ A) ∧ |(∑ n, a n) - N*μ| < A*t*√N ∧
          ‖∑ n, a n • w n‖ < A*(1+t)*√N ∧
          ∀ e, ‖e‖ = 1 → d*sampleSq w e ≤ 16*σ^2*(2*d+N) := by
  have := hW.prob
  have : IsProbabilityMeasure P := ⟨hP⟩
  let L := (Measure.pi (fun _ : Fin N => W)).prod (Measure.pi (fun _ : Fin N => P))
  obtain ⟨G,hG,hG',hGe⟩ := hW.second_tail hd hσ N
  let B₁ : Set ((Fin N → Euc d) × (Fin N → ℝ)) := {z | ∀ n, ‖z.1 n‖ = 1}ᶜ
  let B₂ : Set ((Fin N → Euc d) × (Fin N → ℝ)) := {z | ∀ n, |z.2 n| ≤ A}ᶜ
  let B₃ : Set ((Fin N → Euc d) × (Fin N → ℝ)) := Set.univ ×ˢ {a | A*t*√N ≤ |(∑ n, a n) - N*μ|}
  let B₄ : Set ((Fin N → Euc d) × (Fin N → ℝ)) := {z | A*(1+t)*√N ≤ ‖∑ n, z.2 n • z.1 n‖}
  let B₅ : Set ((Fin N → Euc d) × (Fin N → ℝ)) := Gᶜ ×ˢ Set.univ
  have m₁ : MeasurableSet B₁ := by
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have m₂ : MeasurableSet B₂ := by
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have m₃ : MeasurableSet B₃ := MeasurableSet.univ.prod
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have m₄ : MeasurableSet B₄ := (isClosed_le continuous_const (by fun_prop)).measurableSet
  have m₅ : MeasurableSet B₅ := hG.compl.prod MeasurableSet.univ
  have hae₁ : ∀ᵐ w ∂Measure.pi (fun _ : Fin N => W), ∀ n, ‖w n‖ = 1 := pi_ae hW.2.1 N
  have hae₂ : ∀ᵐ a ∂Measure.pi (fun _ : Fin N => P), ∀ n, |a n| ≤ A := pi_ae ha N
  have h₁ : L.real B₁ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (Measure.quasiMeasurePreserving_fst.ae hae₁)
  have h₂ : L.real B₂ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (Measure.quasiMeasurePreserving_snd.ae hae₂)
  have h₃ : L.real B₃ ≤ 2*exp (-(t^2)/2) := by
    unfold L B₃
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    exact weight_tail hA ht hN ha hμ
  have h₄ : L.real B₄ ≤ exp (-(t^2)/2) :=
    section_bound m₄ (exp_pos _).le (hae₂.mono fun a h => norm_tail hW.2.1 hW.2.2.1 hA ht hN h)
  have h₅ : L.real B₅ ≤ exp (-(d:ℝ)) := by
    unfold L B₅
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact hG'
  let bad := B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
  have mb : MeasurableSet bad := m₁.union (m₂.union (m₃.union (m₄.union m₅)))
  refine ⟨badᶜ,mb.compl,?_,fun w a h => ?_⟩
  · change _ ≤ L.real badᶜ
    rw [measureReal_compl mb, probReal_univ]
    have e₁ := measureReal_union_le (μ := L) B₁ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅)))
    have e₂ := measureReal_union_le (μ := L) B₂ (B₃ ∪ (B₄ ∪ B₅))
    have e₃ := measureReal_union_le (μ := L) B₃ (B₄ ∪ B₅)
    have e₄ := measureReal_union_le (μ := L) B₄ B₅
    change _ ≤ 1 - L.real (B₁ ∪ (B₂ ∪ (B₃ ∪ (B₄ ∪ B₅))))
    linarith
  · simp only [bad, Set.mem_compl_iff, Set.mem_union, not_or] at h
    obtain ⟨i₁,i₂,i₃,i₄,i₅⟩ := h
    refine ⟨not_not.mp i₁,not_not.mp i₂,not_le.mp fun h => i₃ ⟨trivial,h⟩,not_le.mp i₄,
      hGe w (not_not.mp fun h => i₅ ⟨h,trivial⟩)⟩

theorem best_gap {w : Fin N → Euc d} {a : Fin N → ℝ} {B : ℝ≥0∞} {e : Bool} {u : Fin M → Euc d}
    {b : Fin M → ℝ} (hu : Simplex u) (hb : InBox B b) {X : ℝ}
    (h : ∀ (v : Fin M → Euc d) (b' : Fin M → ℝ), (∀ i, ‖v i‖ = 1) → (e = true → Simplex v) →
      InBox B b' → loss w a u b - loss w a v b' ≤ X) :
    0 ≤ loss w a u b - bestLoss M w a B e ∧ loss w a u b - bestLoss M w a B e ≤ X := by
  refine ⟨sub_nonneg.mpr (best_le hu.1 (fun _ => hu) hb),?_⟩
  have hl : loss w a u b - X ≤ bestLoss M w a B e := by
    unfold bestLoss
    refine le_csInf ⟨loss w a u b,u,b,hu.1,fun _ => hu,hb,rfl⟩ ?_
    rintro r ⟨v,b',hv,he,hb',rfl⟩
    linarith [h v b' hv he hb']
  linarith

/-- Bounds in the normalization of the loss, valid at every point of the event. -/
theorem event_scales {A σ μ t : ℝ} {w : Fin N → Euc d} {a : Fin N → ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (hA : 0 < A) (hσ : 0 < σ) (ht : 1 ≤ t) (hw : ∀ n, ‖w n‖ = 1)
    (h₁ : |(∑ n, a n) - N*μ| < A*t*√N) (h₂ : ‖∑ n, a n • w n‖ < A*(1+t)*√N)
    (h₃ : ∀ e, ‖e‖ = 1 → d*sampleSq w e ≤ 16*σ^2*(2*d+N)) :
    ((∑ n, scaled a n) - μ)^2 ≤ A^2*(t^2/N) ∧ ‖centroid w a‖ ≤ 2*A*(t/√N) ∧
      ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ 32*σ^2*(1/d+1/N) ∧ δ ≤ 32*σ^2/d + 6*σ/√N ∧
        ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ := by
  have hn : (0:ℝ) < N := by positivity
  have hd0 : (0:ℝ) < d := by positivity
  have hs := Real.sqrt_pos.mpr hn
  have hq := Real.sq_sqrt hn.le
  refine ⟨?_,?_,min 1 (32*σ^2*(1/d+1/N)),by positivity,min_le_left _ _,min_le_right _ _,?_,?_⟩
  · have he : (∑ n, scaled a n) - μ = ((∑ n, a n) - N*μ)/N := by
      simp only [scaled, ← Finset.sum_div]
      field_simp
    have h := pow_le_pow_left₀ (abs_nonneg _) h₁.le 2
    rw [sq_abs, mul_pow, hq] at h
    rw [he, div_pow, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    field_simp
  · have he : centroid w a = (N:ℝ)⁻¹ • ∑ n, a n • w n := by
      unfold centroid
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [smul_smul, scaled, div_eq_inv_mul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
    refine h₂.le.trans ?_
    have h : (N:ℝ)*(2*A*(t/√N)) = 2*A*t*√N := by
      nth_rw 1 [← hq]
      field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hs.le
  · have h0 : 0 ≤ 32*σ^2/d := by positivity
    let y := σ/√N
    have hy : 0 < y := by positivity
    have hy2 : 32*σ^2*(1/N) = 32*y^2 := by unfold y; rw [div_pow, hq]; ring
    have h1 : 32*σ^2*(1/d+1/N) = 32*σ^2/d + 32*y^2 := by rw [mul_add, hy2]; ring
    rw [h1, mul_div_assoc 6 σ]
    change _ ≤ _ + 6*y
    rcases le_total 1 (6*y) with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  · intro e he
    rw [mul_min_of_nonneg _ _ hn.le, mul_one]
    refine le_min (sampleSq_le hw he.le) ?_
    have h := h₃ e he
    have h2 : (N:ℝ)*(32*σ^2*(1/d+1/N)) = (32*σ^2*(d+N))/d := by field_simp; ring
    rw [h2, le_div_iff₀ hd0]
    have : 0 ≤ σ^2*N := by positivity
    linarith

/-- The confidence of the event dominates the one printed in (21) of the source. -/
theorem source_confidence (t : ℝ) (d : ℕ) :
    1 - 4*exp (-(t^2)/16) - 2*exp (-(d:ℝ)) ≤ 1 - 3*exp (-(t^2)/2) - exp (-(d:ℝ)) := by
  have h : exp (-(t^2)/2) ≤ exp (-(t^2)/16) := exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  linarith [exp_pos (-(t^2)/16), exp_pos (-(d:ℝ))]

theorem min_diff {S : Set (Fin M → ℝ)} {f g : (Fin M → ℝ) → ℝ} {E r r' : ℝ}
    (h : ∀ b ∈ S, |f b - g b| ≤ E) (hr : IsLeast (f '' S) r) (hr' : IsLeast (g '' S) r') :
    |r-r'| ≤ E := by
  obtain ⟨⟨b,hb,rfl⟩,hl⟩ := hr
  obtain ⟨⟨c,hc,rfl⟩,hl'⟩ := hr'
  have h1 := hl ⟨c,hc,rfl⟩
  have h2 := hl' ⟨b,hb,rfl⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h b hb)).1],by linarith [(abs_le.mp (h c hc)).2]⟩

/-- Theorem 3. One universal constant and one measurable event per experiment and
confidence parameter work for all orientations, coefficient boxes and competitors.
The orientation estimate includes attained box minima. The unrestricted comparison
uses the extra three-halves power for arbitrary pairs. -/
theorem finite_targets :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M N d : ℕ), 2 ≤ M → M < N → M - 1 ≤ d →
    ∀ (A σ μ t : ℝ), 0 < A → 0 < σ → μ ≠ 0 → 0 < t →
    ∀ (W : Measure (Euc d)) (P : Measure ℝ), DirectionLaw W σ →
      P Set.univ = 1 → (∀ᵐ a ∂P, |a| ≤ A) → (∫ a, a ∂P) = μ →
    let law := (Measure.pi (fun _ : Fin N => W)).prod (Measure.pi (fun _ : Fin N => P))
    ∃ event, MeasurableSet event ∧
      1 - 3 * Real.exp (-(t ^ 2) / 2) - Real.exp (-(d : ℝ)) ≤ law.real event ∧
      ∀ (w : Fin N → Euc d) (a : Fin N → ℝ), (w, a) ∈ event →
      ∀ u : Fin M → Euc d, Simplex u →
      (∀ u' : Fin M → Euc d, Simplex u' → ∀ B : ℝ, 0 ≤ B →
        let err := C * A * B * (σ ^ 2 / d + t * (1 + σ) / Real.sqrt N)
        let box := {b : Fin M → ℝ | ∀ i, |b i| ≤ B}
        (∀ b ∈ box, |loss w a u b - loss w a u' b| ≤ err) ∧
        (∃ r r' : ℝ, IsLeast (loss w a u '' box) r ∧ IsLeast (loss w a u' '' box) r' ∧
          |r - r'| ≤ err)) ∧
      (∀ B : ℝ≥0∞,
        let ref := loss w a u (fun _ => clippedMean M M μ B)
        let rate := σ ^ 2 * (1 / (d : ℝ) + 1 / (N : ℝ)) + t ^ 2 / N
        let gap := ref - bestLoss M w a B (decide (M = 2))
        0 ≤ gap ∧ gap ≤ C * A ^ 2 * rate ∧
        (M = 2 → 0 ≤ ref - bestLoss M w a B false ∧
          ref - bestLoss M w a B false ≤
            C * A ^ 2 * (rate + (t / Real.sqrt N) ^ (3 / 2 : ℝ)))) := by
  refine ⟨400,by norm_num,?_⟩
  intro M N d hM hMN hMd A σ μ t hA hσ _ ht W P hW hP ha hμ law
  have hN : 1 ≤ N := by omega
  have hd : 1 ≤ d := by omega
  by_cases ht1 : t < 1
  · refine ⟨∅,MeasurableSet.empty,?_,fun _ _ h => h.elim⟩
    rw [measureReal_empty]
    have h := add_one_le_exp (-(t^2)/2)
    have := exp_pos (-(d:ℝ))
    nlinarith
  have ht1 : 1 ≤ t := not_lt.mp ht1
  obtain ⟨event,hm,hp,he⟩ := good_event hN hd hA hσ ht.le hW hP ha hμ
  refine ⟨event,hm,hp,fun w a hwa u hu => ?_⟩
  obtain ⟨hw,ha',h₁,h₂,h₃⟩ := he w a hwa
  obtain ⟨hmean,hcen,δ,hδ,hδ1,hδ2,hδ3,hs⟩ := event_scales hN hd hA hσ ht1 hw h₁ h₂ h₃
  have hn : (0:ℝ) < N := by positivity
  have hd0 : (0:ℝ) < d := by positivity
  have hsq := Real.sqrt_pos.mpr hn
  have hq := Real.sq_sqrt hn.le
  have hμA : |μ| ≤ A := by
    have : IsProbabilityMeasure P := ⟨hP⟩
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun a : ℝ => a) (C := A) ha
    rw [hμ] at h
    simpa using h
  constructor
  · intro u' hu' B hB err box
    have key : ∀ b ∈ box, |loss w a u b - loss w a u' b| ≤ err := fun b hb => by
      refine (orientation_diff hM hN hd hw hA.le ha' hs hu hu' hB hb).trans ?_
      unfold err
      rw [show 400*A*B*(σ^2/d + t*(1+σ)/√N) = B*(400*A*(σ^2/d + t*(1+σ)/√N)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hB
      have h1 : A*δ/2 ≤ A*(32*σ^2/d + 6*σ/√N)/2 := by gcongr
      have h2 : σ/√N ≤ t*σ/√N := by gcongr; nlinarith
      have h3 : t*(1+σ)/√N = t/√N + t*σ/√N := by ring
      have h4 : 0 < A*(t/√N) := by positivity
      have h5 : 0 < A*(t*σ/√N) := by positivity
      have h6 : 0 ≤ A*(σ^2/d) := by positivity
      have h7 := mul_le_mul_of_nonneg_left h2 hA.le
      rw [h3]
      rw [show A*(32*σ^2/d + 6*σ/√N)/2 = 16*(A*(σ^2/d)) + 3*(A*(σ/√N)) by ring] at h1
      linarith
    obtain ⟨r,hr⟩ := box_minimum hd hw hu.1 a hB
    obtain ⟨r',hr'⟩ := box_minimum hd hw hu'.1 a hB
    exact ⟨key,r,r',hr,hr',min_diff key hr hr'⟩
  · intro B ref rate gap
    have hbox := reference_feasible (by omega : 1 ≤ M) μ B
    have hA2 : 0 < A^2 := by positivity
    have hrate : 0 ≤ t^2/(N:ℝ) := by positivity
    have hsig : 0 ≤ σ^2*(1/(d:ℝ)+1/N) := by positivity
    have hδ4 : 9*A^2*δ ≤ 288*(A^2*(σ^2*(1/d+1/N))) := by
      have := mul_le_mul_of_nonneg_left hδ2 hA2.le
      linarith
    have hcen2 : ‖centroid w a‖^2 ≤ 4*(A^2*(t^2/N)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hcen 2).trans (le_of_eq ?_)
      rw [mul_pow, div_pow, hq]
      ring
    have hu1 : 0 ≤ A^2*(t^2/N) := by positivity
    have hu2 : 0 ≤ A^2*(σ^2*(1/(d:ℝ)+1/N)) := by positivity
    have h1 := best_gap (w := w) (a := a) (e := decide (M = 2)) hu hbox
      (X := 400*A^2*rate) (fun v b hv hv2 hb => by
        have h := gap_bound hM hN hd hw hA.le ha' hμA hδ hδ1 hs hu hv
          (fun h => hv2 (decide_eq_true h)) hb
        refine h.trans ?_
        unfold rate
        linarith)
    refine ⟨h1.1,h1.2,fun hM2 => ?_⟩
    subst hM2
    let θ := √(t/√N)
    have hx : 0 < t/√N := by positivity
    have hθ : 0 < θ := Real.sqrt_pos.mpr hx
    have hθ2 : θ^2 = t/√N := Real.sq_sqrt hx.le
    have hθ4 : θ^4 = t^2/N := by
      rw [show θ^4 = (θ^2)^2 by ring, hθ2, div_pow, hq]
    have hθ3 : θ^3 = (t/√N)^(3/2:ℝ) := by
      rw [← hθ2, ← rpow_natCast_mul hθ.le]
      norm_num
    refine best_gap hu hbox (fun v b hv _ hb => ?_)
    refine (pair_gap_bound hN hd hw hA.le ha' hμA hδ hδ1 hs hθ (by rw [hθ2]; exact hcen)
      hu hv hb).trans ?_
    rw [← hθ3, hθ4]
    have hu3 : 0 ≤ A^2*θ^3 := by positivity
    unfold rate
    linarith

end ReLUSimplex
end
