/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Matrix.LDL

/-!
# Similitudes of positive definite forms

Let `𝕜` be `ℝ` or `ℂ` and `A` a positive definite matrix over `𝕜`. A *similitude* of `A` with
multiplier `c` is a matrix `Y` with `Yᴴ A Y = c A`.

* An isometry (`c = 1`) is conjugate to a unitary matrix: if `Pᴴ A P = 1`, then `P⁻¹ Y P` is
  unitary.
* Every eigenvalue `r` of a similitude has `r * star r = c`: evaluate the form on an eigenvector.
* A nonzero similitude has `c > 0`: `c (uᴴ A u) = (Y u)ᴴ A (Y u)` for a vector `u` with `Y u ≠ 0`.

## Main results

* `Matrix.PosDef.exists_conj_mem_unitaryGroup`: an isometry of a positive definite form is
  conjugate to a unitary matrix.
* `Matrix.PosDef.mul_star_eq_of_mem_roots`: the eigenvalues `r` of a similitude of a positive
  definite form with multiplier `c` have `r * star r = c`.
* `Matrix.PosDef.pos_of_conjTranspose_mul_mul_eq_smul`: a nonzero similitude of a positive
  definite form has positive multiplier.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (the proofs of
  `New.Variety.IsSignedFrameFor.similitude_and_root_norm` and
  `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean.
-/

public section

open scoped ComplexOrder

namespace Matrix

namespace PosDef

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A Y : Matrix n n 𝕜}

/-- **An isometry of a positive definite form is conjugate to a unitary matrix**: if `A` is
positive definite and `Yᴴ A Y = A`, then `u⁻¹ Y u` is unitary for some `u ∈ GL_n(𝕜)`. -/
theorem exists_conj_mem_unitaryGroup (hA : A.PosDef) (hY : Yᴴ * A * Y = A) :
    ∃ u : GL n 𝕜, (↑u⁻¹ : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := by
  obtain ⟨P, hP⟩ := hA.exists_conjTranspose_mul_mul_eq_one
  -- `P` is invertible with inverse `Pᴴ A`, and `P⁻¹ Y P` is unitary
  have hP' : P * (Pᴴ * A) = 1 := mul_eq_one_comm.1 hP
  let u : GL n 𝕜 := ⟨P, Pᴴ * A, hP', hP⟩
  have hu : (u : Matrix n n 𝕜) = P := rfl
  have hu' : (↑u⁻¹ : Matrix n n 𝕜) = Pᴴ * A := rfl
  refine ⟨u, ?_⟩
  rw [mem_unitaryGroup_iff', hu, hu', star_eq_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.1.eq]
  calc Pᴴ * (Yᴴ * (A * P)) * (Pᴴ * A * Y * P)
      = Pᴴ * Yᴴ * A * (P * (Pᴴ * A)) * Y * P := by simp only [Matrix.mul_assoc]
    _ = Pᴴ * (Yᴴ * A * Y) * P := by rw [hP', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hY, hP]

/-- **Eigenvalues of a similitude of a positive definite form**: if `A` is positive definite and
`Yᴴ A Y = c A` for a scalar `c`, then every root `r` of the characteristic polynomial of `Y` has
`r * star r = c`. -/
theorem mul_star_eq_of_mem_roots (hA : A.PosDef) {c : 𝕜} (hY : Yᴴ * A * Y = c • A) {r : 𝕜}
    (hr : r ∈ Y.charpoly.roots) : r * star r = c := by
  -- evaluate the form on an eigenvector `u` for `r`
  obtain ⟨u, hu0, hu⟩ : ∃ u : n → 𝕜, u ≠ 0 ∧ Y *ᵥ u = r • u := by
    have hroot : Y.charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    rw [← charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    exact hroot.exists_hasEigenvector.imp fun u hu ↦ ⟨hu.2, by simpa using hu.apply_eq_smul⟩
  have hq := (hA.dotProduct_mulVec_pos hu0).ne'
  refine mul_right_cancel₀ hq ?_
  calc r * star r * (star u ⬝ᵥ A *ᵥ u)
      = star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) := by
        rw [hu]
        simp [mulVec_smul, smul_dotProduct, dotProduct_smul]
        ring
    _ = star u ⬝ᵥ (Yᴴ * A * Y) *ᵥ u := by
        rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = c * (star u ⬝ᵥ A *ᵥ u) := by rw [hY, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq n] in
/-- **Similitudes of a positive definite form have positive multiplier**: if `A` is positive
definite and `Yᴴ A Y = c A` for a nonzero matrix `Y`, then `0 < c`. -/
theorem pos_of_conjTranspose_mul_mul_eq_smul (hA : A.PosDef) (hY0 : Y ≠ 0) {c : 𝕜}
    (hY : Yᴴ * A * Y = c • A) : 0 < c := by
  obtain ⟨u, hu⟩ : ∃ u, Y *ᵥ u ≠ 0 := by
    by_contra! h0
    exact hY0 (ext_iff_mulVec.2 fun v ↦ by rw [h0 v, zero_mulVec])
  have hu0 : u ≠ 0 := fun h ↦ hu (by rw [h, mulVec_zero])
  -- `c (uᴴ A u) = (Y u)ᴴ A (Y u)`, and both forms are positive
  have key : star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) = c * (star u ⬝ᵥ A *ᵥ u) := by
    have : star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) = star u ⬝ᵥ (Yᴴ * A * Y) *ᵥ u := by
      rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [this, hY, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have ha := hA.dotProduct_mulVec_pos hu0
  have hc : c = star (Y *ᵥ u) ⬝ᵥ A *ᵥ (Y *ᵥ u) * (star u ⬝ᵥ A *ᵥ u)⁻¹ := by
    rw [key, mul_inv_cancel_right₀ ha.ne']
  rw [hc]
  exact mul_pos (hA.dotProduct_mulVec_pos hu) (RCLike.inv_pos_of_pos ha)

end PosDef

end Matrix
