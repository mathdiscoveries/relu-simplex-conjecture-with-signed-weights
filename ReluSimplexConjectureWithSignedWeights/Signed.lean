/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Rigidity

/-!
# The signed simplex theorem

The finite comparison transfers to arbitrary finite signed measures.
For budgets at least three the equality proof uses the scaled identities,
concentration on lines and rigidity of the frame. Budgets one and two
use the Gaussian supporting functions.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open MeasureTheory ProbabilityTheory
local notation "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {p d : ℕ}

theorem equality_large (hp : 3 ≤ p) (hd : 1 ≤ d) (ρ : SignedMeasure (Euc d))
    (hρ : Admissible p ρ) (he : corr ρ id kernel = simplexEnergy p) :
    Extremal p ρ := by
  obtain ⟨u,hu,hs,hw,hpos,hneg⟩ := lines_support hp hd hρ he
  obtain ⟨b,hb,hsplit⟩ := line_split hu hs hw hpos hneg
  have hlow := offdiag_rigid hp hu (fun k =>
    (reflected_corr hsplit (fun t => (t^2)^(k+1)) (fun t => by rw [neg_sq])).symm.trans
      (recover_even hp hd hρ he k))
  have hz := reflected_center hsplit (scaled_eq hp hd hρ he).1
  have hp0 : (0:ℝ) < p := by positivity
  obtain ⟨hsim,hc⟩ := oriented_rigid hp hu hlow (fun i => by have := hb i; positivity) hz
  let j : Fin p := ⟨0,by omega⟩
  have hconst (i) : b i = b j := by linarith only [hc i j]
  let τ := (p:ℝ)*b j
  have ht : 0 ≤ τ := mul_nonneg hp0.le (hb j)
  refine ⟨u,hsim,τ,ht,fun h => by omega,?_⟩
  ext S hS
  rw [← signedIndicator ρ hS,← signedIndicator _ hS,hsplit,reflection_integral u τ ht,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hconst i]; unfold τ; field_simp

/-- Theorem 1 for signed Borel measures. The negative part may be diffuse.
The kernel double integral and Gaussian square agree, with equality in the lower
bound precisely for the stated simplex and reflection measures. -/
theorem signed_bound (p d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (ν : SignedMeasure (Euc d)) (hν : Admissible p ν) :
    let Q := signedIntegral ν (fun u => signedIntegral ν (fun v => kernel (inner ℝ u v)))
    Q = (∫ X, (signedIntegral ν (fun v => max (inner ℝ v X) 0)) ^ 2 ∂stdGaussian (Euc d)) ∧
    simplexEnergy p ≤ Q ∧ (Q = simplexEnergy p ↔ Extremal p ν) := by
  refine ⟨signed_gaussian hd ν hν.2.1,?_⟩
  by_cases h : p = 1
  · subst p; exact one_signed_bound hd ν hν
  by_cases h' : p = 2
  · subst p; exact two_signed_bound hd ν hν
  exact ⟨transfer_bound hd ν hν _ (fun n v x hv hx hc =>
    (positive_weights p n d hp hd v x hv hx hc).1),
    equality_large (by omega) hd ν hν,fun h => h.energy_eq hp⟩

/-- For arbitrary list length, equality after combining weights at coincident directions. -/
theorem list_equality (p n d : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d)
    (v : Fin n → Euc d) (x : Fin n → ℝ) (hv : ∀ i, ‖v i‖ = 1)
    (hx : (∑ i, x i) = 1) (hpos : (Finset.univ.filter (fun i => 0 < x i)).card ≤ p) :
    energy v x = simplexEnergy p ↔ Extremal p (atoms v x) := by
  simpa only [atoms_energy] using
    (signed_bound p d hp hd _ (atoms_admissible hv hx hpos)).2.2

end ReLUSimplex
end
