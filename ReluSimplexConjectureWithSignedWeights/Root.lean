/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Kernel
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Positive polynomial approximation of the square-root deficit

Iteration of the quadratic fixed point equation gives polynomials with
nonnegative coefficients. For a signed sum on [0,1] with all positive integer
moments nonnegative, a positive second moment implies strict positivity of the
sum on the square-root deficit, even if the first moment vanishes.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Filter Topology

/-- The nth lower approximant to 1 − √(1 − z) for z in the unit interval. -/
def rootApprox (z : ℝ) : ℕ → ℝ
  | 0 => z / 2
  | n+1 => (z + (rootApprox z n)^2) / 2

theorem rootApprox_tendsto {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (rootApprox z) atTop (𝓝 (1 - Real.sqrt (1-z))) := by
  obtain ⟨h₀,h₁⟩ := hz
  have hb (n : ℕ) : 0 ≤ rootApprox z n ∧ rootApprox z n ≤ 1 := by
    induction n with
    | zero => rw [rootApprox]; constructor <;> linarith
    | succ n ih => rw [rootApprox]; constructor <;> nlinarith [ih.1, ih.2]
  have hm : Monotone (rootApprox z) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => rw [rootApprox, rootApprox]; nlinarith
    | succ n ih =>
      have ha := pow_le_pow_left₀ (hb n).1 ih 2
      simp only [rootApprox] at ha ⊢
      linarith
  let L := ⨆ n, rootApprox z n
  have hlim : Tendsto (rootApprox z) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
  have he : L = (z + L ^ 2) / 2 :=
    tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hlim)
      ((tendsto_const_nhds.add (hlim.pow 2)).div_const 2)
  have hl : L ≤ 1 := ciSup_le (fun n => (hb n).2)
  have hs : Real.sqrt (1 - z) = 1 - L :=
    by rw [show 1-z = (1-L)^2 by nlinarith, Real.sqrt_sq (by linarith : 0 ≤ 1-L)]
  rwa [hs, sub_sub_cancel]

variable {ι : Type} [Fintype ι] {z : ι → ℝ}

/-- Shifting the moment test allows it to be used twice on a square. -/
theorem weighted_root_lower (n : ℕ) (w : ι → ℝ)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ ∑ i, w i * z i ^ k) :
    (∑ i, w i * z i) / 2 ≤ ∑ i, w i * rootApprox (z i) n := by
  induction n generalizing w with
  | zero => simp [rootApprox, ← mul_div_assoc, Finset.sum_div]
  | succ n ih =>
    have ha (k : ℕ) (hk : 1 ≤ k) :
        0 ≤ ∑ i, w i * rootApprox (z i) n * z i ^ k := by
      have h (j : ℕ) (hj : 1 ≤ j) : 0 ≤ ∑ i, w i * z i ^ k * z i ^ j := by
        simp only [mul_assoc, ← pow_add]
        exact hw _ (by omega)
      have hh := ih (fun i => w i * z i ^ k) h
      simp only [mul_right_comm (w _) (z _ ^ k) (rootApprox _ n)] at hh
      exact (div_nonneg (by simpa using h 1 le_rfl) (by norm_num : (0:ℝ) ≤ 2)).trans hh
    have hh := ih (fun i => w i * rootApprox (z i) n) ha
    have hn : 0 ≤ ∑ i, w i * rootApprox (z i) n * rootApprox (z i) n :=
      (div_nonneg (by simpa using ha 1 le_rfl) (by norm_num : (0:ℝ) ≤ 2)).trans hh
    simp only [rootApprox, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
      sq, ← mul_assoc]
    linarith

theorem root_deficit_pos (w : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ k : ℕ, 1 ≤ k → 0 ≤ ∑ i, w i * z i ^ k)
    (h₂ : 0 < ∑ i, w i * z i ^ 2) :
    0 < ∑ i, w i * (1 - Real.sqrt (1 - z i)) := by
  have hlim : Tendsto (fun n => ∑ i, w i * rootApprox (z i) n) atTop
      (𝓝 (∑ i, w i * (1 - Real.sqrt (1 - z i)))) :=
    tendsto_finsetSum _ (fun i _ => (rootApprox_tendsto (hz i)).const_mul _)
  refine lt_of_lt_of_le (div_pos h₂ (by norm_num : (0:ℝ) < 8))
    (ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hlim) ?_)
  filter_upwards with n
  have ha (k : ℕ) (hk : 1 ≤ k) :
      (∑ i, w i * z i ^ (k+1)) / 2 ≤ ∑ i, w i * rootApprox (z i) n * z i ^ k := by
    have h (j : ℕ) (hj : 1 ≤ j) : 0 ≤ ∑ i, w i * z i ^ k * z i ^ j := by
      simp only [mul_assoc, ← pow_add]
      exact hw _ (by omega)
    simpa only [← mul_assoc, pow_succ, mul_right_comm (w _) (z _ ^ k) (rootApprox _ n)]
      using weighted_root_lower n (fun i => w i * z i ^ k) h
  have hb := weighted_root_lower (z := z) n (fun i => w i * rootApprox (z i) n)
    (fun k hk => (div_nonneg (hw _ (by omega)) (by norm_num)).trans (ha k hk))
  have hc := ha 1 le_rfl
  have hd := hw 1 le_rfl
  simp only [pow_one, show 1+1 = 2 from rfl] at hc hd
  simp only [rootApprox, ← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
  simp only [sq, ← mul_assoc] at *
  linarith

end ReLUSimplex
end
