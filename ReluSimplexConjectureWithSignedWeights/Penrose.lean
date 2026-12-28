/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReluSimplexConjectureWithSignedWeights.Defs
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Moore–Penrose equations for real symmetric matrices

Unitary diagonalization supplies a solution by taking the reciprocal of
each eigenvalue with the zero eigenvalues left at zero. Symmetry of the
two projections gives uniqueness directly from the four equations.
-/

@[expose] public section
noncomputable section
namespace ReLUSimplex
open Matrix
variable {M : ℕ}
local notation "Mat" => Matrix (Fin M) (Fin M) ℝ

theorem Penrose.unique {G H J : Mat} (hH : Penrose G H) (hJ : Penrose G J) : H = J := by
  obtain ⟨ha,hb,hc,hd⟩ := hH
  obtain ⟨he,hf,hg,hh⟩ := hJ
  have h₁ : G * H = G * J := by
    have h₁ : G * H * (G * J) = G * J := by rw [← mul_assoc, ha]
    have h₂ : G * J * (G * H) = G * H := by rw [← mul_assoc, he]
    have ht := congrArg Matrix.transpose h₁
    rw [transpose_mul, hg, hc, h₂] at ht
    exact ht
  have h₂ : H * G = J * G := by
    have h₁ : H * G * (J * G) = H * G := by rw [mul_assoc, ← mul_assoc G, he]
    have h₂ : J * G * (H * G) = J * G := by rw [mul_assoc, ← mul_assoc G, ha]
    have ht := congrArg Matrix.transpose h₁
    rw [transpose_mul, hd, hh, h₂] at ht
    exact ht.symm
  calc
    H = H * G * H := hb.symm
    _ = J * G * H := by rw [h₂]
    _ = J := by rw [mul_assoc, h₁, ← mul_assoc, hf]

theorem penrose_diagonal (a : Fin M → ℝ) :
    Penrose (diagonal a) (diagonal (fun i => (a i)⁻¹)) := by
  simp only [Penrose, diagonal_mul_diagonal]
  refine ⟨congrArg diagonal (funext fun i => ?_), congrArg diagonal (funext fun i => ?_), ?_, ?_⟩
  · by_cases h : a i = 0 <;> simp [h]
  · by_cases h : a i = 0 <;> simp [h]
  · ext i j
    simp [diagonal_apply, eq_comm]
    split <;> simp_all
  · ext i j
    simp [diagonal_apply, eq_comm]
    split <;> simp_all

theorem Penrose.transport {G H : Mat} (h : Penrose G H) (e : Mat ≃⋆ₐ[ℝ] Mat) :
    Penrose (e G) (e H) := by
  have ht (A : Mat) : (e A)ᵀ = e Aᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  simp only [Penrose, ← map_mul, ht, h.1, h.2.1, h.2.2.1, h.2.2.2, and_self]

theorem penrose_existsUnique {G : Mat} (h : Gᵀ = G) : ∃! H, Penrose G H := by
  have hh : G.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, h]
  obtain ⟨H,hH⟩ : ∃ H, Penrose G H := by
    rw [hh.spectral_theorem]
    exact ⟨_, (penrose_diagonal _).transport _⟩
  exact ⟨H, hH, fun _ h' => h'.unique hH⟩

end ReLUSimplex
end
