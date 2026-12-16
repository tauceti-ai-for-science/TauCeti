/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting

/-!
# Isotropic splittings of spaces of maps

Let `D = (k, l, ι)` be an isotropic splitting of a hermitian Gram matrix `A` on `n` over a core
`A₀` on `n₀` along `p` (`TauCeti.IsotropicSplitting`), and let `B` be an invertible hermitian Gram
matrix on `n′`. The maps from `A` to `B` are the `n′ × n` matrices, with the Gram matrix
`B ⊗ (A⁻¹)ᵀ`, the entry `(i, j)` of a matrix sitting at the index `(i, j)`; likewise the maps
from `B` to `A` are the `n × n′` matrices, with the Gram matrix `A ⊗ (B⁻¹)ᵀ`. The splitting `D`
induces splittings of both.

* `TauCeti.IsotropicSplitting.kroneckerSource`: the splitting of `B ⊗ (A⁻¹)ᵀ` over `B ⊗ (A₀⁻¹)ᵀ`
  along `n′ × p`, with frames `B⁻¹ ⊗ lCoordᵀ`, `1 ⊗ kCoordᵀ` and core embedding `1 ⊗ ιCoordᵀ`. As
  maps, the frame `k` consists of the maps `Z ↦ B⁻¹ Z lCoord`, which kill the orthogonal
  complement of the span of `k`, the frame `l` of the maps `Z ↦ Z kCoord`, and the core embedding
  precomposes a map out of `A₀` with `ιCoord`.
* `TauCeti.IsotropicSplitting.kroneckerTarget`: the splitting of `A ⊗ (B⁻¹)ᵀ` over `A₀ ⊗ (B⁻¹)ᵀ`
  along `p × n′`, with frames `k ⊗ Bᵀ`, `l ⊗ 1` and core embedding `ι ⊗ 1`. As maps, the frames
  consist of the maps `Z ↦ k Z B` and `Z ↦ l Z`, and the core embedding postcomposes a map into
  `A₀` with `ι`.

## Main results

* `TauCeti.IsotropicSplitting.kroneckerSource_kCoord`, `kroneckerSource_lCoord`,
  `kroneckerSource_ιCoord`: the coordinates of `kroneckerSource` are `B ⊗ lᵀ`, `1 ⊗ kᵀ` and
  `1 ⊗ ιᵀ`.
* `TauCeti.IsotropicSplitting.kroneckerTarget_kCoord`, `kroneckerTarget_lCoord`,
  `kroneckerTarget_ιCoord`: the coordinates of `kroneckerTarget` are `kCoord ⊗ (B⁻¹)ᵀ`, `lCoord ⊗ 1`
  and `ιCoord ⊗ 1`.

The Gram computations behind the frames are `Matrix.conjTranspose_kronecker_mul_kronecker` and
`Matrix.conjTranspose_kronecker_mul_kronecker_mul_kronecker`.

## References

Ported from `New.Space.Splitting.homSource` and `New.Space.Splitting.homTarget` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), where it is stated for hermitian spaces with
adelic frames over a CM field. Here they are stated for Gram matrices over a commutative ring with
involution.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti

namespace IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ n' p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n] [DecidableEq n₀]
  [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} {B : Matrix n' n' R}

variable [Fintype n'] [DecidableEq n'] (D : IsotropicSplitting A A₀ p)

/-- The **splitting of the maps out of `A`** induced by a splitting `D` of `A` over `A₀` along `p`,
for an invertible hermitian `B` on `n′`: the splitting of the Gram matrix `B ⊗ (A⁻¹)ᵀ` of the
maps from `A` to `B` over the Gram matrix `B ⊗ (A₀⁻¹)ᵀ` of the maps from `A₀` to `B`, along
`n′ × p`, with frames `B⁻¹ ⊗ lCoordᵀ` and `1 ⊗ kCoordᵀ` and core embedding `1 ⊗ ιCoordᵀ`. -/
def kroneckerSource (hB : B.IsHermitian) (hB' : IsUnit B) :
    IsotropicSplitting (B ⊗ₖ A⁻¹ᵀ) (B ⊗ₖ A₀⁻¹ᵀ) (n' × p) where
  k := B⁻¹ ⊗ₖ D.lCoordᵀ
  l := 1 ⊗ₖ D.kCoordᵀ
  ι := 1 ⊗ₖ D.ιCoordᵀ
  isHermitian := hB.kronecker D.isHermitian.inv.transpose
  isUnit_core :=
    Matrix.IsUnit.kronecker hB'
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr D.isUnit_core))
  -- Each Gram block is `conjTranspose_kronecker_mul_kronecker_mul_kronecker` with the frames
  -- written as `kCoord = lᴴ A`, `lCoord = kᴴ A`, `ιCoord = A₀⁻¹ ιᴴ A`, followed by the Gram block
  -- of `D`.
  gram_kk := by
    rw [lCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp
  gram_ll := by
    rw [kCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp
  gram_lk := by
    rw [kCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB')]
  gram_ιι := by
    rw [ιCoord_def, conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      ← ιCoord_def]
    -- `ιCoord ι = 1` and `(A₀⁻¹)ᴴ = A₀⁻¹`.
    simp [← Matrix.mul_assoc, conjTranspose_nonsing_inv, D.isHermitian_core.eq]
  gram_ιk := by
    rw [ιCoord_def, lCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [← Matrix.mul_assoc]
  gram_ιl := by
    rw [ιCoord_def, kCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit]
    simp [← Matrix.mul_assoc]
  card_eq := by
    simp only [Fintype.card_prod, D.card_eq]
    ring

section Source

variable (hB : B.IsHermitian) (hB' : IsUnit B)

/-- The frame `k` of the splitting of the maps out of `A` is `B⁻¹ ⊗ lCoordᵀ`. -/
@[simp] theorem kroneckerSource_k : (D.kroneckerSource hB hB').k = B⁻¹ ⊗ₖ D.lCoordᵀ := (rfl)

/-- The frame `l` of the splitting of the maps out of `A` is `1 ⊗ kCoordᵀ`. -/
@[simp] theorem kroneckerSource_l : (D.kroneckerSource hB hB').l = 1 ⊗ₖ D.kCoordᵀ := (rfl)

/-- The core embedding of the splitting of the maps out of `A` is `1 ⊗ ιCoordᵀ`. -/
@[simp] theorem kroneckerSource_ι : (D.kroneckerSource hB hB').ι = 1 ⊗ₖ D.ιCoordᵀ := (rfl)

/-- The coordinate `kCoord` of the splitting of the maps out of `A` is `B ⊗ lᵀ`. -/
@[simp] theorem kroneckerSource_kCoord : (D.kroneckerSource hB hB').kCoord = B ⊗ₖ D.lᵀ := by
  rw [kCoord_def, kroneckerSource_l, kCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit]
  simp

/-- The coordinate `lCoord` of the splitting of the maps out of `A` is `1 ⊗ kᵀ`. -/
@[simp] theorem kroneckerSource_lCoord : (D.kroneckerSource hB hB').lCoord = 1 ⊗ₖ D.kᵀ := by
  rw [lCoord_def, kroneckerSource_k, lCoord_def,
    conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit]
  -- `(B⁻¹)ᴴ B = B⁻¹ B = 1`.
  simp [conjTranspose_nonsing_inv, hB.eq, nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB')]

/-- The coordinate `ιCoord` of the splitting of the maps out of `A` is `1 ⊗ ιᵀ`. -/
@[simp] theorem kroneckerSource_ιCoord : (D.kroneckerSource hB hB').ιCoord = 1 ⊗ₖ D.ιᵀ := by
  -- `ιᴴ (B ⊗ (A⁻¹)ᵀ) = (B ⊗ (A₀⁻¹)ᵀ) (1 ⊗ ιᵀ)`, as `ιCoordᴴ = A ι A₀⁻¹`.
  have h : (1 ⊗ₖ D.ιCoordᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) = (B ⊗ₖ A₀⁻¹ᵀ) * (1 ⊗ₖ D.ιᵀ) := by
    rw [ιCoord_def, conjTranspose_kronecker_mul_kronecker D.isHermitian D.isUnit,
      ← mul_kronecker_mul, ← transpose_mul]
    simp [conjTranspose_nonsing_inv, D.isHermitian_core.eq]
  rw [ιCoord_def, kroneckerSource_ι, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (D.kroneckerSource hB hB').isUnit_core),
    Matrix.one_mul]

end Source

/-- The **splitting of the maps into `A`** induced by a splitting `D` of `A` over `A₀` along `p`,
for an invertible hermitian `B` on `n′`: the splitting of the Gram matrix `A ⊗ (B⁻¹)ᵀ` of the
maps from `B` to `A` over the Gram matrix `A₀ ⊗ (B⁻¹)ᵀ` of the maps from `B` to `A₀`, along
`p × n′`, with frames `k ⊗ Bᵀ` and `l ⊗ 1` and core embedding `ι ⊗ 1`. -/
def kroneckerTarget (hB : B.IsHermitian) (hB' : IsUnit B) :
    IsotropicSplitting (A ⊗ₖ B⁻¹ᵀ) (A₀ ⊗ₖ B⁻¹ᵀ) (p × n') where
  k := D.k ⊗ₖ Bᵀ
  l := D.l ⊗ₖ 1
  ι := D.ι ⊗ₖ 1
  isHermitian := D.isHermitian.kronecker hB.inv.transpose
  isUnit_core :=
    Matrix.IsUnit.kronecker D.isUnit_core
      ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr hB'))
  -- Each Gram block is the Gram block of `D` tensored with `(B⁻¹)ᵀ` or with `Bᵀ (B⁻¹)ᵀ`.
  gram_kk := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_kk,
      zero_kronecker]
  gram_ll := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_ll,
      zero_kronecker]
  gram_lk := by
    -- `(B⁻¹)ᵀ Bᵀ = (B B⁻¹)ᵀ = 1`.
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_lk,
      conjTranspose_one, Matrix.one_mul, ← transpose_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB'), transpose_one, one_kronecker_one]
  gram_ιι := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_ιι,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  gram_ιk := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_ιk,
      zero_kronecker]
  gram_ιl := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, D.gram_ιl,
      zero_kronecker]
  card_eq := by
    simp only [Fintype.card_prod, D.card_eq]
    ring

section Target

omit [DecidableEq n]

variable (hB : B.IsHermitian) (hB' : IsUnit B)

/-- The frame `k` of the splitting of the maps into `A` is `k ⊗ Bᵀ`. -/
@[simp] theorem kroneckerTarget_k : (D.kroneckerTarget hB hB').k = D.k ⊗ₖ Bᵀ := (rfl)

/-- The frame `l` of the splitting of the maps into `A` is `l ⊗ 1`. -/
@[simp] theorem kroneckerTarget_l : (D.kroneckerTarget hB hB').l = D.l ⊗ₖ 1 := (rfl)

/-- The core embedding of the splitting of the maps into `A` is `ι ⊗ 1`. -/
@[simp] theorem kroneckerTarget_ι : (D.kroneckerTarget hB hB').ι = D.ι ⊗ₖ 1 := (rfl)

/-- The coordinate `kCoord` of the splitting of the maps into `A` is `kCoord ⊗ (B⁻¹)ᵀ`. -/
@[simp] theorem kroneckerTarget_kCoord :
    (D.kroneckerTarget hB hB').kCoord = D.kCoord ⊗ₖ B⁻¹ᵀ := by
  rw [kCoord_def, kroneckerTarget_l, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, kCoord_def]

/-- The coordinate `lCoord` of the splitting of the maps into `A` is `lCoord ⊗ 1`. -/
@[simp] theorem kroneckerTarget_lCoord : (D.kroneckerTarget hB hB').lCoord = D.lCoord ⊗ₖ 1 := by
  -- `(Bᵀ)ᴴ (B⁻¹)ᵀ = (B⁻¹ B)ᵀ = 1`.
  rw [lCoord_def, kroneckerTarget_k, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, hB.eq, ← transpose_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).mp hB'), transpose_one, lCoord_def]

/-- The coordinate `ιCoord` of the splitting of the maps into `A` is `ιCoord ⊗ 1`. -/
@[simp] theorem kroneckerTarget_ιCoord : (D.kroneckerTarget hB hB').ιCoord = D.ιCoord ⊗ₖ 1 := by
  -- `(ι ⊗ 1)ᴴ (A ⊗ (B⁻¹)ᵀ) = (A₀ ⊗ (B⁻¹)ᵀ) (ιCoord ⊗ 1)`, as `ιᴴ A = A₀ ιCoord`.
  have h : (D.ι ⊗ₖ (1 : Matrix n' n' R))ᴴ * (A ⊗ₖ B⁻¹ᵀ) = (A₀ ⊗ₖ B⁻¹ᵀ) * (D.ιCoord ⊗ₖ 1) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      conjTranspose_ι_mul, Matrix.one_mul, Matrix.mul_one]
  rw [ιCoord_def, kroneckerTarget_ι, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (D.kroneckerTarget hB hB').isUnit_core),
    Matrix.one_mul]

end Target

end IsotropicSplitting

end TauCeti
