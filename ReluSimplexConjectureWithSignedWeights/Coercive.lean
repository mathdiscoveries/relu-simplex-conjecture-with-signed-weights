/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Cross
public import ReluSimplexConjectureWithSignedWeights.Bend

/-!
# Coercivity of the student energy in its first moment

Subtracting the simplex value at the same mean leaves a remainder that
controls the squared first moment of the student for at least three sites and
for antipodal pairs. For arbitrary pairs the component along the sum of the
two directions is controlled through the cube of the half-length of that sum.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Set
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M d : ℕ} {v : Fin M → Euc d} {x : Fin M → ℝ}

/-- Student energy above the simplex value at the same total weight. -/
def excess (v : Fin M → Euc d) (x : Fin M → ℝ) : ℝ :=
  energy v x - simplexEnergy M*(∑ i, x i)^2

theorem excess_nonneg (hM : 1 ≤ M) (hd : 1 ≤ d) (hv : ∀ i, ‖v i‖ = 1) (x : Fin M → ℝ) :
    0 ≤ excess v x := sub_nonneg.mpr (full_energy hM hd hv x).1

theorem energy_split (v : Fin M → Euc d) (x : Fin M → ℝ) :
    energy v x = base*(∑ i, x i)^2 + ‖∑ i, x i • v i‖^2/4 + evenQ v x := by
  rw [weighted_norm, sq (∑ i, x i), Finset.sum_mul_sum]
  unfold energy evenQ
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold remK
  ring

theorem evenQ_le (hM : 2 ≤ M) (v : Fin M → Euc d) (x : Fin M → ℝ) :
    evenQ v x ≤ excess v x + (∑ i, x i)^2/M := by
  have h := mul_le_mul_of_nonneg_right (simplex_range hM).2.2 (sq_nonneg (∑ i, x i))
  unfold excess
  rw [energy_split]
  have := sq_nonneg ‖∑ i, x i • v i‖
  rw [div_eq_mul_one_div ((∑ i, x i)^2)]
  linarith

theorem even_lower (hM : 3 ≤ M) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hc : (Finset.univ.filter (fun i => 0 < x i)).card < M) :
    simplexEnergy M - base ≤ evenQ v x := by
  let s := -1/((M:ℝ)-1)
  let I := (Fin M × Fin M) ⊕ Bool
  let W : I → ℝ
    | .inl (i,j) => x i*x j
    | .inr true => -1/M
    | .inr false => -((M:ℝ)-1)/M
  let T : I → ℝ
    | .inl (i,j) => inner ℝ (v i) (v j)
    | .inr true => 1
    | .inr false => s
  have hm : (0:ℝ) < M := by positivity
  have hm1 : (0:ℝ) < M-1 := sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
  have hsum (f : ℝ → ℝ) : ∑ z, W z*f (T z) =
      (∑ i, ∑ j, x i*x j*f (inner ℝ (v i) (v j))) - (f 1+((M:ℝ)-1)*f s)/M := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, W, T]
    ring
  have h := remK_comparison W T (by
      rintro (⟨i,j⟩|_|_)
      · exact unit_inner (hv i) (hv j)
      · exact ⟨(angle_bounds (by omega)).1,(angle_bounds (by omega)).2.le⟩
      · exact ⟨by norm_num [T], by norm_num [T]⟩) (fun k hk => by
    rw [hsum (fun t => (t^2)^k), one_pow, one_pow]
    have hl := even_moment k (M-1) (by omega) v x hv hx (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hl
    exact sub_nonneg.mpr ((simplex_even hM k hk).1.trans hl))
  rw [hsum] at h
  refine le_trans (le_of_eq ?_) (sub_nonneg.mp h)
  rw [simplexEnergy, ite_eq_right (by omega)]
  unfold remK
  have hs : ((M:ℝ)-1)*s = -1 := mul_div_cancel₀ _ hm1.ne'
  change (kernel 1+((M:ℝ)-1)*kernel s)/M - base = _
  rw [div_sub' hm.ne', div_left_inj' hm.ne']
  linear_combination (1/4)*hs

theorem slope_large (hM : 3 ≤ M) : 1/6 ≤ slopeK (-1/((M:ℝ)-1)) := by
  have h3 : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hs : (-1/2:ℝ) ≤ -1/((M:ℝ)-1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have ha : arccos (-1/2) = 2*π/3 := by
    rw [show (-1/2:ℝ) = cos (2*π/3) by
      rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have h := slopeK_mono.monotoneOn (a := -1/2) (b := -1/((M:ℝ)-1)) ⟨by norm_num,by norm_num⟩
    ⟨(angle_bounds (by omega)).1,(angle_bounds (by omega)).2.le⟩ hs
  refine le_trans (le_of_eq ?_) h
  unfold slopeK
  rw [ha]
  field_simp
  ring

theorem centroid_bound_large (hM : 3 ≤ M) (hv : ∀ i, ‖v i‖ = 1) (x : Fin M → ℝ) :
    ‖∑ i, x i • v i‖^2/6 ≤ excess v x := by
  let z := ∑ i, x i
  by_cases hz : z = 0
  · unfold excess
    rw [energy_split, show ∑ i, x i = 0 from hz]
    linarith [evenQ_nonneg hv x, sq_nonneg ‖∑ i, x i • v i‖]
  let y := z⁻¹ • x
  have hy : ∑ i, y i = 1 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hz
  have hxy : x = z • y := by
    funext i
    simp only [y, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hz]
  have hn : ∑ i, x i • v i = z • ∑ i, y i • v i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_smul]
      exact congrArg (· • v i) (congrFun hxy i)
  have he : excess v x = z^2*(energy v y - simplexEnergy M) := by
    unfold excess
    change energy v x - simplexEnergy M*z^2 = _
    nth_rw 1 [hxy]
    rw [energy_scale]
    ring
  rw [he, hn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg z)
  by_cases hp : ∀ i, 0 ≤ y i
  · have h := (positive_energy (by omega) hv hy hp).1
    have := mul_le_mul_of_nonneg_right (slope_large hM) (sq_nonneg ‖∑ i, y i • v i‖)
    linarith
  · push Not at hp
    obtain ⟨i,hi⟩ := hp
    have hc : (Finset.univ.filter (fun i => 0 < y i)).card < M := by
      conv_rhs => rw [← Fintype.card_fin M, ← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h =>
        hi.not_gt (Finset.mem_filter.mp (h (Finset.mem_univ i))).2⟩
    have h := even_lower hM hv hy hc
    rw [energy_split, hy]
    linarith [sq_nonneg ‖∑ i, y i • v i‖]

theorem pair_data {v : Fin 2 → Euc d} (hv : ∀ i, ‖v i‖ = 1) (x : Fin 2 → ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, inner ℝ (v 0) (v 1) = 2*u^2-1 ∧
      ‖∑ i, x i • v i‖^2 = (x 0+x 1)^2*u^2 + (x 0-x 1)^2*(1-u^2) ∧
      excess v x = (x 0+x 1)^2*kernel (2*u^2-1)/2 + (x 0-x 1)^2*(1/2-kernel (2*u^2-1))/2 := by
  have h := unit_inner (hv 0) (hv 1)
  let u := √((1+inner ℝ (v 0) (v 1))/2)
  have hu : u^2 = (1+inner ℝ (v 0) (v 1))/2 := Real.sq_sqrt (by linarith [h.1])
  have hi : inner ℝ (v 0) (v 1) = 2*u^2-1 := by linarith
  refine ⟨u,⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by linarith [h.2])⟩,hi,?_,?_⟩
  · rw [weighted_norm]
    simp only [Fin.sum_univ_two, unit_self (hv _), real_inner_comm (v 0) (v 1), hi]
    ring
  · unfold excess energy
    simp only [Fin.sum_univ_two, unit_self (hv _), real_inner_comm (v 0) (v 1), hi, kernel_one,
      simplexEnergy_two]
    ring

theorem centroid_bound_two {v : Fin 2 → Euc d} (hv : Simplex v) (x : Fin 2 → ℝ) :
    ‖∑ i, x i • v i‖^2/6 ≤ excess v x := by
  obtain ⟨u,_,hi,hn,he⟩ := pair_data hv.1 x
  have hs := hv.2 0 1 (by decide)
  have hu : u^2 = 0 := by norm_num at hs; linarith
  rw [hn, he, hu]
  norm_num [kernel_neg_one]
  nlinarith [sq_nonneg (x 0-x 1)]

theorem centroid_bound (hM : 2 ≤ M) (hv : ∀ i, ‖v i‖ = 1) (h2 : M = 2 → Simplex v)
    (x : Fin M → ℝ) : ‖∑ i, x i • v i‖^2/6 ≤ excess v x := by
  by_cases h : M = 2
  · subst h
    exact centroid_bound_two (h2 rfl) x
  · exact centroid_bound_large (by omega) hv x

/-- Decomposition of the first moment for two arbitrary directions. The first term is
paid for by a cube and the second by a square. -/
theorem pair_centroid {v : Fin 2 → Euc d} (hv : ∀ i, ‖v i‖ = 1) (x : Fin 2 → ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1, ∃ q : ℝ, 0 ≤ q ∧
      ‖∑ i, x i • v i‖ ≤ |∑ i, x i| * u + q ∧
      (∑ i, x i)^2*u^3/6 + q^2/4 ≤ excess v x := by
  obtain ⟨u,hu,hi,hn,he⟩ := pair_data hv x
  have h1 : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
  let q := |x 0-x 1| * √(1-u^2)
  have hq : 0 ≤ q := by positivity
  have hq2 : q^2 = (x 0-x 1)^2*(1-u^2) := by unfold q; rw [mul_pow, sq_abs, Real.sq_sqrt h1]
  have hs : ∑ i, x i = x 0+x 1 := Fin.sum_univ_two _
  refine ⟨u,hu,q,hq,?_,?_⟩
  · apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (abs_nonneg _) hu.1) hq)
    have h2 := mul_nonneg (mul_nonneg (abs_nonneg (x 0+x 1)) hu.1) hq
    have h3 : (|x 0+x 1| * u + q)^2 = |x 0+x 1|^2*u^2 + q^2 + 2*(|x 0+x 1| * u*q) := by ring
    rw [hn, hs, ← hq2, h3, sq_abs]
    linarith
  · rw [he, hs, hq2]
    have hk := (kernel_cubic hu).1
    have hu3 : 0 ≤ u^3 := pow_nonneg hu.1 3
    have h3 : 1/3*u^3 ≤ kernel (2*u^2-1) := by
      refine (mul_le_mul_of_nonneg_right ?_ hu3).trans hk
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [pi_lt_four]
    have hc := kernel_chord (t := 2*u^2-1) ⟨by nlinarith [sq_nonneg u],by linarith⟩
    have ha := mul_le_mul_of_nonneg_left h3 (sq_nonneg (x 0+x 1))
    have hb := mul_le_mul_of_nonneg_left (show (1-u^2)/2 ≤ 1/2-kernel (2*u^2-1) by linarith)
      (sq_nonneg (x 0-x 1))
    linarith

end ReLUSimplex
end
