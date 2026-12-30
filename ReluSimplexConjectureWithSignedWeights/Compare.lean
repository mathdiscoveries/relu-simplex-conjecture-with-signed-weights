/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Coercive
public import ReluSimplexConjectureWithSignedWeights.Average

/-!
# Deterministic loss comparisons for a fixed target

The loss differs from its limit through the mean of the target weights, the
weighted sum of the target directions and an even cross term. The sample
second moment controls the last of these for coefficients of any size, since
the student energy above the simplex value absorbs the cancelling part.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Set Matrix
open scoped ENNReal
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {N M d : ℕ} {w : Fin N → Euc d} {a : Fin N → ℝ} {A δ μ : ℝ}

/-- Even remainder of the normalized target correlation after subtracting its constant term. -/
def evenScore (w : Fin N → Euc d) (a : Fin N → ℝ) (v : Euc d) : ℝ :=
  ∑ n, scaled a n*remK (inner ℝ (w n) v)

/-- Normalized weighted sum of the target directions. -/
def centroid (w : Fin N → Euc d) (a : Fin N → ℝ) : Euc d := ∑ n, scaled a n • w n

theorem score_split (w : Fin N → Euc d) (a : Fin N → ℝ) (v : Euc d) :
    score w (scaled a) v =
      base*(∑ n, scaled a n) + inner ℝ (centroid w a) v/4 + evenScore w a v := by
  unfold score evenScore centroid
  rw [sum_inner, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [real_inner_smul_left]
  unfold remK
  ring

theorem scaled_bound (hN : 1 ≤ N) (ha : ∀ n, |a n| ≤ A) (n : Fin N) : |scaled a n| ≤ A/N := by
  unfold scaled
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < N)]
  exact div_le_div_of_nonneg_right (ha n) (by positivity)

theorem evenScore_bound (hN : 1 ≤ N) (hw : ∀ n, ‖w n‖ = 1) (hA : 0 ≤ A) (ha : ∀ n, |a n| ≤ A)
    (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ) {v : Euc d} (hv : ‖v‖ = 1) :
    |evenScore w a v| ≤ A*δ/8 := by
  have hn : (0:ℝ) < N := by positivity
  unfold evenScore
  calc
    _ ≤ ∑ n, A/N*(inner ℝ v (w n)^2/8) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      have h := remK_range (unit_inner (hw n) hv)
      rw [abs_mul, abs_of_nonneg ((by positivity : (0:ℝ) ≤ _).trans h.1), real_inner_comm (w n) v]
      exact mul_le_mul (scaled_bound hN ha n) (by rw [real_inner_comm] at h; rw [real_inner_comm]; exact h.2)
        ((by positivity : (0:ℝ) ≤ _).trans h.1) (by positivity)
    _ = A/N/8*sampleSq w v := by
      unfold sampleSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ A/N/8*(N*δ) := mul_le_mul_of_nonneg_left (hs v hv) (by positivity)
    _ = _ := by field_simp

theorem simplex_same_energy {u u' : Fin M → Euc d} (hu : Simplex u) (hu' : Simplex u')
    (x : Fin M → ℝ) : energy u x = energy u' x := by
  unfold energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    rw [unit_self (hu.1 i), unit_self (hu'.1 i)]
  · rw [hu.2 i j h, hu'.2 i j h]

theorem orientation_diff (hM : 2 ≤ M) (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1)
    (hA : 0 ≤ A) (ha : ∀ n, |a n| ≤ A) (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ)
    {u u' : Fin M → Euc d} (hu : Simplex u) (hu' : Simplex u') {B : ℝ} (hB : 0 ≤ B)
    {b : Fin M → ℝ} (hb : ∀ i, |b i| ≤ B) :
    |loss w a u b - loss w a u' b| ≤ B*(‖centroid w a‖ + A*δ/2) := by
  have hm : (0:ℝ) < M := by positivity
  rw [loss_expand hd hw hu.1, loss_expand hd hw hu'.1, simplex_same_energy hu hu']
  have he : energy w (scaled a) - 2*(scaled b ⬝ᵥ (score w (scaled a) ∘ u)) + energy u' (scaled b) -
      (energy w (scaled a) - 2*(scaled b ⬝ᵥ (score w (scaled a) ∘ u')) + energy u' (scaled b)) =
      ∑ i, 2*(scaled b i*(score w (scaled a) (u' i) - score w (scaled a) (u i))) := by
    simp only [dotProduct, Function.comp_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [he]
  have hc {v : Euc d} (hv : ‖v‖ = 1) :
      |score w (scaled a) v - base*(∑ n, scaled a n)| ≤ ‖centroid w a‖/4 + A*δ/8 := by
    rw [score_split, show base*(∑ n, scaled a n) + inner ℝ (centroid w a) v/4 + evenScore w a v -
      base*(∑ n, scaled a n) = inner ℝ (centroid w a) v/4 + evenScore w a v by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (evenScore_bound hN hw hA ha hs hv))
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h := abs_real_inner_le_norm (centroid w a) v
    rw [hv, mul_one] at h
    linarith
  calc
    _ ≤ ∑ _i : Fin M, 2*(B/M*(2*(‖centroid w a‖/4 + A*δ/8))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_pos two_pos, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (scaled_bound (by omega) hb i) ?_
        (abs_nonneg _) (by positivity)) two_pos.le
      have h := abs_sub_le (score w (scaled a) (u' i)) (base*(∑ n, scaled a n)) (score w (scaled a) (u i))
      rw [abs_sub_comm (base*_)] at h
      linarith [hc (hu.1 i), hc (hu'.1 i)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

theorem loss_form (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1) {v : Fin M → Euc d} (hv : ∀ i, ‖v i‖ = 1)
    (b : Fin M → ℝ) :
    let z := ∑ i, scaled b i
    loss w a v b = energy w (scaled a) - 2*(base*(∑ n, scaled a n)*z +
      inner ℝ (centroid w a) (∑ i, scaled b i • v i)/4 + ∑ i, scaled b i*evenScore w a (v i)) +
      simplexEnergy M*z^2 + excess v (scaled b) := by
  intro z
  have h : scaled b ⬝ᵥ (score w (scaled a) ∘ v) = base*(∑ n, scaled a n)*z +
      inner ℝ (centroid w a) (∑ i, scaled b i • v i)/4 + ∑ i, scaled b i*evenScore w a (v i) := by
    unfold z
    simp only [dotProduct, Function.comp_apply, score_split, inner_sum, real_inner_smul_right,
      Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [loss_expand hd hw hv, h]
  unfold excess z
  ring

theorem even_absorb (hM : 2 ≤ M) (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1)
    (ha : ∀ n, |a n| ≤ A) (hδ : 0 < δ) (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ)
    {v : Fin M → Euc d} (hv : ∀ i, ‖v i‖ = 1) (x : Fin M → ℝ) :
    2*(∑ i, x i*evenScore w a (v i)) ≤ 8*A^2*δ + excess v x/4 + (∑ i, x i)^2*δ/32 := by
  have hn : (0:ℝ) < N := by positivity
  have hm : (0:ℝ) < M := by positivity
  have hq (q : Euc d) : ∑ n, inner ℝ q (w n)^2 ≤ N*δ*‖q‖^2 := by
    by_cases h : q = 0
    · simp [h]
    have h0 : 0 < ‖q‖ := norm_pos_iff.mpr h
    have hh := hs (‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
    unfold sampleSq at hh
    simp only [real_inner_smul_left, mul_pow, ← Finset.mul_sum] at hh
    rwa [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm (‖q‖^2)] at hh
  have hL := scaled_bound hN ha
  have hc {s : ℝ} (hs' : 0 < s) :=
    even_cross hv hw (by positivity : 0 ≤ N*δ) hq hL x hs'
  have he : ∑ i, x i*evenScore w a (v i) = ∑ i, ∑ n, x i*scaled a n*remK (inner ℝ (w n) (v i)) := by
    simp only [evenScore, Finset.mul_sum, mul_assoc]
  rw [he]
  have hY := evenQ_le hM v x
  have hS := excess_nonneg (by omega : 1 ≤ M) hd hv x
  let z := ∑ i, x i
  change _ ≤ _ + z^2/M at hY
  change _ ≤ 8*A^2*δ + excess v x/4 + z^2*δ/32
  have hz := sq_nonneg z
  have hAδ : 0 ≤ A^2*δ := by positivity
  rcases le_total (z^2/M) (excess v x) with h|h
  · have h1 := hc (s := 8) (by norm_num)
    have h2 : (A/N)^2*(N*δ*min (M*(N*δ)) N) ≤ A^2*δ := by
      calc
        _ ≤ (A/N)^2*(N*δ*N) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp
    have h3 : 0 ≤ z^2*δ/32 := by positivity
    linarith
  · have h1 := hc (s := 64/(M*δ)) (by positivity)
    have h2 : 64/(M*δ)*((A/N)^2*(N*δ*min (M*(N*δ)) N))/8 ≤ 8*A^2*δ := by
      calc
        _ ≤ 64/(M*δ)*((A/N)^2*(N*δ*(M*(N*δ))))/8 := by gcongr; exact min_le_left _ _
        _ = _ := by field_simp; ring
    have h3 : evenQ v x/(64/(M*δ)) ≤ z^2*δ/32 := by
      rw [div_le_iff₀ (by positivity)]
      have : z^2*δ/32*(64/(M*δ)) = 2*(z^2/M) := by field_simp; ring
      linarith
    linarith

theorem clipped_abs (hM : 2 ≤ M) (B : ℝ≥0∞) : |clippedMean M M μ B| ≤ |μ| := by
  obtain ⟨h1,_,_⟩ := simplex_range hM
  have hE := simplexEnergy_pos (by omega : 1 ≤ M)
  have hb : 0 < base := by linarith [base_range.1]
  let y := base*μ/simplexEnergy M
  have hy : |y| ≤ |μ| := by
    unfold y
    rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hE, div_le_iff₀ hE, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  refine le_trans ?_ hy
  by_cases h : B = ∞
  · simp only [clippedMean, h, ite_true]
    exact le_rfl
  simp only [clippedMean, ite_eq_right h]
  change |max (-((M:ℝ)*B.toReal/M)) (min ((M:ℝ)*B.toReal/M) y)| ≤ |y|
  have hr : 0 ≤ (M:ℝ)*B.toReal/M := by positivity
  generalize (M:ℝ)*B.toReal/M = r at hr
  refine abs_le.mpr ⟨le_max_of_le_right (le_min ?_ (neg_abs_le y)),
    max_le ?_ ((min_le_right _ _).trans (le_abs_self y))⟩
  · linarith [abs_nonneg y]
  · linarith [abs_nonneg y]

theorem reference_feasible (hM : 1 ≤ M) (μ : ℝ) (B : ℝ≥0∞) :
    InBox B (fun _ : Fin M => clippedMean M M μ B) := by
  by_cases h : B = ∞
  · exact Or.inl h
  refine Or.inr fun _ => (clipped_radius M M μ h).trans (le_of_eq ?_)
  field_simp

theorem gap_core (hM : 2 ≤ M) (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1)
    (hA : 0 ≤ A) (ha : ∀ n, |a n| ≤ A) (hμ : |μ| ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ)
    {u v : Fin M → Euc d} (hu : Simplex u) (hv : ∀ i, ‖v i‖ = 1) {B : ℝ≥0∞} {b : Fin M → ℝ}
    (hb : InBox B b) {R : ℝ}
    (hlin : inner ℝ (centroid w a) (∑ i, scaled b i • v i)/2 ≤ excess v (scaled b)/2 +
      ((∑ i, scaled b i) - clippedMean M M μ B)^2/64 + R) :
    loss w a u (fun _ => clippedMean M M μ B) - loss w a v b ≤
      ((∑ n, scaled a n) - μ)^2 + 9*A^2*δ + R := by
  have hm : (0:ℝ) < M := by positivity
  let β := clippedMean M M μ B
  let z := ∑ i, scaled b i
  have hβ : |β| ≤ A := (clipped_abs hM B).trans hμ
  have hzb : z = (∑ i, b i)/(M:ℝ) := by unfold z scaled; rw [Finset.sum_div]
  have hz0 : ∑ i : Fin M, scaled (fun _ => β) i = β := by
    simp only [scaled, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hclip := clipped_quadratic (p := M) M (by omega) μ z (by rw [hzb]; exact mean_in_box hb)
  change simplexEnergy M*β^2 - 2*base*μ*β + simplexEnergy M*(z-β)^2 ≤
    simplexEnergy M*z^2 - 2*base*μ*z at hclip
  have hE := (simplex_range hM).1
  have hb8 := base_range
  have huc : ∑ i, scaled (fun _ : Fin M => β) i • u i = 0 := by
    simp only [scaled]
    rw [← Finset.smul_sum, hu.centered hM, smul_zero]
  have hue : excess u (scaled fun _ => β) = 0 := by
    unfold excess
    rw [hu.scaled_energy (by omega), hz0]
    ring
  rw [loss_form hd hw hu.1, loss_form hd hw hv, hz0, huc, hue, inner_zero_right]
  have hcu : |∑ i, scaled (fun _ : Fin M => β) i*evenScore w a (u i)| ≤ A^2*δ/8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin M, A/M*(A*δ/8) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (scaled_bound (by omega) (fun _ => hβ) i)
          (evenScore_bound hN hw hA ha hs (hu.1 i)) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hcu' := (abs_le.mp hcu).1
  have hev := even_absorb hM hN hd hw ha hδ hs hv (scaled b)
  change _ ≤ _ + _ + z^2*δ/32 at hev
  change _ ≤ _ + (z-β)^2/64 + R at hlin
  change _ - 2*(base*_*β + 0/4 + _) + _ + 0 - (_ - 2*(base*_*z + _ + _) + simplexEnergy M*z^2 + _) ≤ _
  have hS := excess_nonneg (by omega : 1 ≤ M) hd hv (scaled b)
  have hz2 : z^2*δ/32 ≤ A^2*δ/16 + (z-β)^2/16 := by
    have h1 : z^2 ≤ 2*A^2 + 2*(z-β)^2 := by
      have h2 : β^2 ≤ A^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
      nlinarith [sq_nonneg (z-2*β)]
    have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
    have h3 := mul_le_mul_of_nonneg_left hδ1 (sq_nonneg (z-β))
    linarith
  generalize (∑ n, scaled a n) = m at *
  have hq := sq_nonneg (z-β)
  have hEq := mul_le_mul_of_nonneg_right (hb8.1.trans hE) hq
  have hmean : 2*(base*((m-μ)*(z-β))) ≤ (m-μ)^2 + (z-β)^2/32 := by
    have h1 : (m-μ)*(z-β) ≤ |(m-μ)*(z-β)| := le_abs_self _
    have h2 : base*((m-μ)*(z-β)) ≤ 1/6*|(m-μ)*(z-β)| :=
      (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
        (mul_le_mul_of_nonneg_right hb8.2 (abs_nonneg _))
    rw [abs_mul] at h2
    nlinarith [sq_nonneg (3*|m-μ| - |z-β|/2), sq_abs (m-μ), sq_abs (z-β), sq_nonneg (m-μ),
      sq_nonneg (|m-μ| - |z-β|/6)]
  have hA2 : 0 ≤ A^2*δ := by positivity
  linarith

theorem gap_bound (hM : 2 ≤ M) (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1)
    (hA : 0 ≤ A) (ha : ∀ n, |a n| ≤ A) (hμ : |μ| ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ)
    {u v : Fin M → Euc d} (hu : Simplex u) (hv : ∀ i, ‖v i‖ = 1) (h2 : M = 2 → Simplex v)
    {B : ℝ≥0∞} {b : Fin M → ℝ} (hb : InBox B b) :
    loss w a u (fun _ => clippedMean M M μ B) - loss w a v b ≤
      ((∑ n, scaled a n) - μ)^2 + 9*A^2*δ + ‖centroid w a‖^2 := by
  apply gap_core hM hN hd hw hA ha hμ hδ hδ1 hs hu hv hb
  have hc := centroid_bound hM hv h2 (scaled b)
  have hi := real_inner_le_norm (centroid w a) (∑ i, scaled b i • v i)
  generalize ‖∑ i, scaled b i • v i‖ = H at *
  nlinarith [sq_nonneg (H-3*‖centroid w a‖), sq_nonneg ‖centroid w a‖,
    sq_nonneg ((∑ i, scaled b i) - clippedMean M M μ B)]

theorem pair_gap_bound (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : ∀ n, ‖w n‖ = 1)
    (hA : 0 ≤ A) (ha : ∀ n, |a n| ≤ A) (hμ : |μ| ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ e, ‖e‖ = 1 → sampleSq w e ≤ N*δ) {θ : ℝ} (hθ : 0 < θ)
    (hh : ‖centroid w a‖ ≤ 2*A*θ^2)
    {u v : Fin 2 → Euc d} (hu : Simplex u) (hv : ∀ i, ‖v i‖ = 1)
    {B : ℝ≥0∞} {b : Fin 2 → ℝ} (hb : InBox B b) :
    loss w a u (fun _ => clippedMean 2 2 μ B) - loss w a v b ≤
      ((∑ n, scaled a n) - μ)^2 + 9*A^2*δ + (3*A^2*θ^3 + 18*A^2*θ^4) := by
  apply gap_core le_rfl hN hd hw hA ha hμ hδ hδ1 hs hu hv hb
  obtain ⟨r,hr,q,hq,hn,he⟩ := pair_centroid hv (scaled b)
  have hi := real_inner_le_norm (centroid w a) (∑ i, scaled b i • v i)
  let β := clippedMean 2 2 μ B
  have hβ : |β| ≤ A := (clipped_abs le_rfl B).trans hμ
  change _ ≤ _ + ((∑ i, scaled b i)-β)^2/64 + _
  generalize (∑ i, scaled b i) = z at *
  let T := A*θ^2
  have hT : 0 ≤ T := by positivity
  have h1 : inner ℝ (centroid w a) (∑ i, scaled b i • v i)/2 ≤ T*(|z| * r) + T*q := by
    have := mul_le_mul hh hn (norm_nonneg _) (by positivity)
    unfold T
    linarith
  have h2 : T*q ≤ q^2/8 + 2*A^2*θ^4 := by
    unfold T
    nlinarith [sq_nonneg (q-4*(A*θ^2))]
  have hr3 : 0 ≤ r^3 := pow_nonneg hr.1 3
  have h3 : T*(|z| * r) ≤ z^2*r^3/12 + (z-β)^2/64 + 3*A^2*θ^3 + 16*A^2*θ^4 := by
    rcases le_total r θ with h|h
    · have hz : |z| ≤ A + |z-β| := by
        have := abs_sub_abs_le_abs_sub z β
        linarith
      have h4 : T*(|z| * r) ≤ T*(A*θ) + T*|z-β| := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hT
        calc
          _ ≤ (A+|z-β|)*r := mul_le_mul_of_nonneg_right hz hr.1
          _ = A*r+|z-β| * r := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h hA)
            (mul_le_of_le_one_right (abs_nonneg _) hr.2)
      have h5 : T*|z-β| ≤ (z-β)^2/64 + 16*A^2*θ^4 := by
        unfold T
        nlinarith [sq_nonneg (|z-β|-32*(A*θ^2)), sq_abs (z-β)]
      have h6 : T*(A*θ) = A^2*θ^3 := by unfold T; ring
      have h7 : 0 ≤ A^2*θ^3 := by positivity
      have h8 : 0 ≤ z^2*r^3/12 := by positivity
      linarith
    · have hr0 : 0 < r := hθ.trans_le h
      have h4 : T*(|z| * r) ≤ z^2*r^3/12 + 3*A^2*θ^3 := by
        apply le_of_mul_le_mul_right _ hr0
        have h5 : T*(|z| * r)*r ≤ z^2*r^4/12 + 3*T^2 := by
          have h6 := sq_nonneg (|z| * r^2-6*T)
          have h7 : (|z| * r^2-6*T)^2 = |z|^2*r^4 - 12*(T*(|z| * r)*r) + 36*T^2 := by ring
          rw [h7, sq_abs] at h6
          linarith
        have h6 : T^2 ≤ A^2*θ^3*r := by
          unfold T
          rw [show (A*θ^2)^2 = A^2*θ^3*θ by ring]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        linarith [show (z^2*r^3/12 + 3*A^2*θ^3)*r = z^2*r^4/12 + 3*(A^2*θ^3*r) by ring]
      have h5 : 0 ≤ (z-β)^2/64 := by positivity
      have h6 : 0 ≤ 16*A^2*θ^4 := by positivity
      linarith
  linarith

end ReLUSimplex
end
