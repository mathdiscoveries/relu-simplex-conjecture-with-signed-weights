/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Iteration

/-!
# Signed comparison for the square-root deficit

After summation the slope term involves only the first moment. Completing
the square bounds the possible shortfall by the squared scale times the
squared norm of that moment.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Real Filter Topology
local notation "V" ι:arg => EuclideanSpace ℝ ι
variable {n d p : ℕ} {v : Fin n → V (Fin d)} {x : Fin n → ℝ}

theorem Contact.finish {A E q k r : ℝ} {w H : V (Fin d)}
    (h : Contact A (‖w‖^2) E q k) (ha : 0 ≤ A) (hu : 4*A ≤ r^2) :
    E-r^2*‖H‖^2 ≤ 2*(q+2*k*(‖w‖^2-inner ℝ w H))-E := by
  have hk := ha.trans h.low
  linarith only [h.err, mul_le_mul_of_nonneg_right h.low (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_right hu (sq_nonneg ‖H‖),
    mul_le_mul_of_nonneg_left (real_inner_le_norm w H) hk,
    mul_le_mul_of_nonneg_right h.high (mul_nonneg (norm_nonneg w) (norm_nonneg H)),
    mul_nonneg ha (sq_nonneg (2*‖w‖-3*‖H‖)),mul_nonneg ha (sq_nonneg ‖H‖)]

theorem signed_support_sum {ι : Type} [Fintype ι] {w : V (Fin d)} {F : Fin n → V ι}
    {Z : V ι} {q k : ℝ} (hx : ∑ i, x i = 1)
    (hf : ∀ i, 0 ≤ inner ℝ Z (F i) ∧ inner ℝ Z (F i) ≤ q + 2*k*(‖w‖^2-inner ℝ w (v i)) ∧
      (0 < x i → inner ℝ Z (F i) = q))
    (hw : ∀ i, 0 < x i → ‖w‖^2-inner ℝ w (v i) = 0) :
    q+2*k*(‖w‖^2-inner ℝ w (∑ i, x i • v i)) ≤ inner ℝ Z (∑ i, x i • F i) := by
  have hh : ∑ i, x i * (q+2*k*(‖w‖^2-inner ℝ w (v i))) ≤ inner ℝ Z (∑ i, x i • F i) := by
    rw [inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right]
    by_cases hi : 0 < x i
    · rw [hw i hi,(hf i).2.2 hi,mul_zero,add_zero]
    exact mul_le_mul_of_nonpos_left (hf i).2.1 (not_lt.mp hi)
  rw [inner_sum]
  simp only [real_inner_smul_right,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_left_comm (x _) (2*k), ← Finset.sum_mul,← Finset.mul_sum,hx,one_mul] at *
  exact hh

theorem signed_root (hp : 3 ≤ p) (hv : ∀ i, ‖v i‖ = 1) (hx : ∑ i, x i = 1)
    (hc : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    let f := fun t : ℝ => 1-√(1-(r*t)^2)
    let m := (p:ℝ)-1
    (f 1 + m*f (-1/m))/p - r^2*‖∑ i, x i • v i‖^2 ≤
      ∑ i, ∑ l, x i*x l*f (inner ℝ (v i) (v l)) := by
  obtain ⟨P,w,hP,hw,hdata⟩ := affine_data (by omega : 1 ≤ p) hv hx hc
  have hm : 2 ≤ (p:ℝ)-1 := by
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hm0 : 0 < (p:ℝ)-1 := by linarith
  let s := -1/((p:ℝ)-1)
  have hlim (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      Tendsto (rootApprox ((r*t)^2)) atTop (𝓝 (1-√(1-(r*t)^2))) := by
    have hl : -1 < r*t := by nlinarith [ht.1]
    have hu : r*t < 1 := by nlinarith [ht.2]
    exact rootApprox_tendsto ⟨sq_nonneg _,by nlinarith⟩
  have h1 := hlim 1 ⟨by norm_num,le_rfl⟩
  have hs := angle_bounds (p := p) (by omega)
  have h2 := hlim s ⟨hs.1,hs.2.le⟩
  dsimp only
  refine le_of_tendsto_of_tendsto
    (((h1.add (h2.const_mul ((p:ℝ)-1))).div_const (p:ℝ)).sub_const _)
    (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun l _ =>
      (hlim _ (unit_inner (hv i) (hv l))).const_mul (x i*x l)))) ?_
  filter_upwards with j
  obtain ⟨ι,inst,F,Z,q,k,hF,hZ,hq,hf⟩ := iter_support hp hv hc hr hr'.le hP hw hdata j
  have hh := signed_support_sum hx hf (fun i hi => ((hdata i).2.2 hi).1)
  have hu : 4*(r^2/2/((p:ℝ)-1)) ≤ r^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg r)]
  have he := hq.finish (H := ∑ i, x i • v i) (by positivity) hu
  have hn := sq_nonneg ‖Z-∑ i, x i • F i‖
  rw [norm_sub_sq_real,weighted_norm] at hn
  simp only [hF] at hn
  simp only [mul_one,s]
  linarith only [hn,he,hZ,hh]

end ReLUSimplex
end
