/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Standard row data in integral frames

Let `O` be a subring of a commutative ring `A` and `χ` a multiplicative character of `O`. The
standard row datum of an integral `b × (b + a)` matrix `s` sends `x` to `χ⁻¹ det (s; x)` when `x`
is integral, and to `0` otherwise (`Subring.standardRowDatum`). This file records how it behaves
under integral changes of frame, and evaluates it on block triangular matrices.

* Changing the coordinates of the columns by an integral invertible `P`, and those of the rows of
  `x` by an integral invertible `G`, multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`.
* When the rows of `x` are a line `k`, a core `m` and a line `l`, the columns are `b`, a line `k`,
  the core `m` and a line `l`, and `x` is block upper triangular in the order `k, (b, m), l`, the
  datum of `s = (y_b, 0, y_m, 0)` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at the core
  block `(Y_b, Y_m)` of `x`, where `c₁`, `c₃` are the diagonal entries of `x` on the two lines,
  provided the other entries of the two lines and of the core rows are integral; otherwise it is
  `0`.

## Main definitions

* `Subring.invExtend`: the inverse `χ⁻¹` of a character of `O`, extended by zero to `A`.

## Main results

* `Subring.standardRowDatum_mul_mul`: the datum in new frames of the rows and columns.
* `Subring.standardRowDatum_triangular`: the datum at a block triangular matrix.
* `Subring.standardRowDatum_integralFrame_triangular`: the datum of `y I^∨` at a block triangular
  matrix read in the frames of two integral frames, the shape of the plane row datum at the points
  of the terms along a line.

## References

These are the steps `New.Exchange.stdColDatum_one_mul_mul` and
`New.Exchange.mul_stdColDatum_triangularForm` of the computation of the terms along a line on
standard data, `New.Exchange.exists_lineTerm_localDatum`, in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There they are stated for the column datum
`χ⁻¹ det` of square matrices over a semilocal field, with one order of the blocks for each of the
two terms along the line; here they are stated for the row datum over any subring, and one
triangular shape covers both terms. `standardRowDatum_integralFrame_triangular` combines the two
as in `New.Exchange.stdRowDatum_frameAt_lineTermSplitting` of the same file, for the frames of the
two induced splittings in place of the Kronecker form of the frame of one composite splitting.
-/

public section

noncomputable section

open Matrix

namespace Subring

variable {A C : Type*} [CommRing A] [CommGroupWithZero C] (O : Subring A) (χ : MulChar O C)

/-! ### The inverse character extended by zero -/

/-- The inverse `χ⁻¹` of a character of `O`, extended by zero from `O` to `A`. -/
def invExtend : A → C :=
  Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0

/-- Unfold `invExtend` as extension by zero. -/
theorem invExtend_def : O.invExtend χ = Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0 :=
  (rfl)

/-- `invExtend` is `χ⁻¹` on `O`. For `simp`, this is `invExtend_of_mem`. -/
theorem invExtend_coe (x : O) : O.invExtend χ x = (χ x)⁻¹ :=
  Subtype.val_injective.extend_apply _ _ x

/-- `invExtend` is `χ⁻¹` at an element of `A` lying in `O`. -/
@[simp]
theorem invExtend_of_mem {x : A} (hx : x ∈ O) : O.invExtend χ x = (χ ⟨x, hx⟩)⁻¹ :=
  invExtend_coe O χ ⟨x, hx⟩

/-- `invExtend` vanishes off `O`. -/
@[simp]
theorem invExtend_of_notMem {x : A} (hx : x ∉ O) : O.invExtend χ x = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- `invExtend` is nonzero exactly at the units of `O`. -/
theorem invExtend_ne_zero_iff {x : A} : O.invExtend χ x ≠ 0 ↔ ∃ u : O, ↑u = x ∧ IsUnit u := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x ∈ O
    · refine ⟨⟨x, hx⟩, rfl, ?_⟩
      by_contra hu
      exact h (by rw [invExtend_of_mem O χ hx, χ.map_nonunit hu, _root_.inv_zero])
    · exact absurd (invExtend_of_notMem O χ hx) h
  · rintro ⟨u, rfl, hu⟩
    rw [invExtend_coe]
    exact inv_ne_zero (hu.map χ).ne_zero

/-! ### Change of frames -/

variable {b a a' : Type*} [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a]
  [DecidableEq a'] (s : Matrix b (b ⊕ a) O)

/-- **The standard row datum in new frames.** Let `P` be integral with an integral right inverse
`P'`, and `G` integral with an integral inverse `G'`. Changing the frame of the columns by `P` and
that of the rows of `x` by `G` multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`:
`Φ_{s P}(G x P) = χ⁻¹ (det (P (1 ⊕ G))) Φ_s(x)`. -/
theorem standardRowDatum_mul_mul {P : Matrix (b ⊕ a) (b ⊕ a') O}
    {P' : Matrix (b ⊕ a') (b ⊕ a) O} (hPP' : P * P' = 1) {G : Matrix a' a O} {G' : Matrix a a' O}
    (hGG' : G * G' = 1) (hG'G : G' * G = 1) (x : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ (s * P) (G.map Subtype.val * x * P.map Subtype.val) =
      (χ (P * fromBlocks 1 0 0 G).det)⁻¹ * O.standardRowDatum χ s x := by
  by_cases hx : ∃ x₀ : Matrix a (b ⊕ a) O, x₀.map Subtype.val = x
  · obtain ⟨x₀, rfl⟩ := hx
    have h_map : G.map Subtype.val * x₀.map Subtype.val * P.map Subtype.val =
        (G * x₀ * P).map Subtype.val := by
      rw [map_val_mul, map_val_mul]
    -- `(s P; G x P) = (1 ⊕ G) (s; x) P`, and `1 ⊕ G` has the inverse `1 ⊕ G'`.
    have h_rows : fromRows (s * P) (G * x₀ * P) = fromBlocks 1 0 0 G * fromRows s x₀ * P := by
      simp [fromBlocks_mul_fromRows, fromRows_mul]
    have h_inv :
        fromBlocks (1 : Matrix b b O) 0 0 G * fromBlocks (1 : Matrix b b O) 0 0 G' = 1 := by
      rw [fromBlocks_multiply]
      simp [hGG']
    have h_inv' :
        fromBlocks (1 : Matrix b b O) 0 0 G' * fromBlocks (1 : Matrix b b O) 0 0 G = 1 := by
      rw [fromBlocks_multiply]
      simp [hG'G]
    -- Rotating `1 ⊕ G` past its inverse: `det ((1 ⊕ G) (s; x) P) = det (s; x) det (P (1 ⊕ G))`.
    have h_det : (fromBlocks 1 0 0 G * fromRows s x₀ * P).det =
        (fromRows s x₀).det * (P * fromBlocks 1 0 0 G).det := by
      rw [Matrix.mul_assoc, det_comm' h_inv h_inv', Matrix.mul_assoc, det_mul]
    rw [h_map, standardRowDatum_map, standardRowDatum_map, h_rows, h_det]
    -- Split the character of the product.
    rw [map_mul, mul_inv, mul_comm]
  · rw [O.standardRowDatum_eq_zero_of_not_integral χ s hx, mul_zero]
    refine O.standardRowDatum_eq_zero_of_not_integral χ _ fun h ↦ hx ?_
    exact (exists_map_eq_iff_exists_map_eq_mul_mul hG'G hPP' x).2 h

/-! ### Block triangular matrices -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] in
/-- The block triangular matrix of `standardRowDatum_triangular` is integral exactly when its
line entries `c₁`, `c₂`, `c₃`, its rows `r_b`, `r_m`, its column `v` and its core block
`(Y_b, Y_m)` are. -/
private theorem forall_mem_triangular_iff (c₁ c₂ c₃ : A) (r_b : b → A) (r_m : m → A)
    (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    (∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
        (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
        (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
          (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O) ↔
      ((∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O) ∧ c₁ ∈ O ∧ c₃ ∈ O ∧
        ∀ i j, fromCols Y_b Y_m i j ∈ O := by
  refine ⟨fun h ↦ ⟨⟨fun j ↦ by simpa using h (.inl ()) (.inl j),
      fun j ↦ by simpa using h (.inl ()) (.inr (.inr (.inl j))),
      by simpa using h (.inl ()) (.inr (.inr (.inr ()))),
      fun i ↦ by simpa using h (.inr (.inl i)) (.inr (.inr (.inr ())))⟩,
    by simpa using h (.inl ()) (.inr (.inl ())),
    by simpa using h (.inr (.inr ())) (.inr (.inr (.inr ()))), ?_⟩, ?_⟩
  · rintro i (j | j)
    · simpa using h (.inr (.inl i)) (.inl j)
    · simpa using h (.inr (.inl i)) (.inr (.inr (.inl j)))
  · rintro ⟨⟨hr_b, hr_m, hc₂, hv⟩, hc₁, hc₃, hY⟩ i j
    have hY_b (i j) : Y_b i j ∈ O := by simpa using hY i (.inl j)
    have hY_m (i j) : Y_m i j ∈ O := by simpa using hY i (.inr j)
    rcases i with _ | i | _ <;> rcases j with j | _ | j | _ <;>
      simp [hr_b, hr_m, hc₂, hv, hc₁, hc₃, hY_b, hY_m]

open scoped Classical in
/-- **The standard row datum at a block triangular matrix.** Order the columns as `b`, a line `k`,
a core `m` and a line `l`, and the rows of `x` as `k`, `m`, `l`. Let `s = (y_b, 0, y_m, 0)` for
an integral `y = (y_b, y_m)`, and let `x` have rows `(r_b, c₁, r_m, c₂)`, `(Y_b, 0, Y_m, v)` and
`(0, 0, 0, c₃)`. Then the datum of `s` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at
`(Y_b, Y_m)` if `r_b`, `r_m`, `c₂` and `v` are integral, and `0` otherwise; here `χ⁻¹` is extended
by zero off `O`. -/
theorem standardRowDatum_triangular (y : Matrix b (b ⊕ m) O) (c₁ c₂ c₃ : A) (r_b : b → A)
    (r_m : m → A) (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    O.standardRowDatum χ (fromCols y.toCols₁ (fromCols 0 (fromCols y.toCols₂ 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) =
      (if (∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
        O.invExtend χ c₁ * O.invExtend χ c₃ * O.standardRowDatum χ y (fromCols Y_b Y_m) := by
  rw [standardRowDatum_eq_dite, standardRowDatum_eq_dite]
  by_cases h : ∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
      (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
      (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
        (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O
  · -- All entries are integral: compare the determinants over `O` after mapping them to `A`.
    obtain ⟨hc, hc₁, hc₃, hY⟩ :=
      (forall_mem_triangular_iff O c₁ c₂ c₃ r_b r_m Y_b Y_m v).1 h
    rw [dite_eq_left h, ite_eq_left hc, dite_eq_left hY, invExtend_of_mem O χ hc₁,
      invExtend_of_mem O χ hc₃, one_mul]
    simp only [← mul_inv, ← map_mul]
    congr 2
    -- `Subtype.val` is the coercion of the ring hom `O.subtype`, which commutes with `det`.
    have hval {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) :
        ((M.det : O) : A) = (M.map Subtype.val).det :=
      RingHom.map_det O.subtype M
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, hval, hval, Subtype.coe_mk, Subtype.coe_mk]
    convert Matrix.det_fromRows_triangular (y.toCols₁.map Subtype.val)
      (y.toCols₂.map Subtype.val) c₁ c₂ c₃ r_b r_m Y_b Y_m v using 2
    · ext (i | (_ | i | _)) (j | (_ | j | _)) <;> simp
    · congr 1
      ext (i | i) (j | j) <;> simp
  · -- Some entry of `x` is not integral: one of the factors on the right vanishes.
    rw [dite_eq_right h]
    rw [forall_mem_triangular_iff, not_and_or, not_and_or (a := c₁ ∈ O),
      not_and_or (a := c₃ ∈ O)] at h
    rcases h with hc | hc₁ | hc₃ | hY
    · rw [ite_eq_right hc, zero_mul, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₁, mul_zero, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₃, mul_zero, zero_mul]
    · rw [dite_eq_right hY, mul_zero]

/-! ### Two integral frames -/

variable {m' n n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

open scoped Classical in
/-- **The standard row datum in two integral frames.** Let `Q_A` be an integral frame of `n′`
with core `n` along a line, and `Q_X` one of `m′` with core `m` along a line, with
`σ′ : b ⊕ m′ ≃ n′` and `σ : b ⊕ m ≃ n`. Let `y` be an integral `b × n` matrix. There is a unit
`u` of `O` such that the datum of `y I_A^∨` (read in the coordinates `σ′`) at `P_X T Q_A^∨` is
`χ⁻¹(u) χ⁻¹(α) χ⁻¹(c₃)` times the datum of `y` at `Y` (both read in the coordinates `σ`) if `r`,
`c₂` and `v` are integral, and `0` otherwise. Here `P_X = (K | I | L)` is the frame of `Q_X`,
`Q_A^∨ = (K^∨; I^∨; L^∨)` the dual frame of `Q_A`, and `T` the block triangular matrix with rows
`(α, r, c₂)`, `(0, Y, v)` and `(0, 0, c₃)` in the blocks of lines and cores; `χ⁻¹` is extended by
zero off `O`. -/
theorem standardRowDatum_integralFrame_triangular (QA : TauCeti.IntegralFrame O n' n Unit)
    (QX : TauCeti.IntegralFrame O m' m Unit) (σ' : b ⊕ m' ≃ n') (σ : b ⊕ m ≃ n)
    (y : Matrix b n O) :
    ∃ u : Oˣ, ∀ (α c₂ c₃ : A) (r : n → A) (Y : Matrix m n A) (v : m → A),
      O.standardRowDatum χ
          (of fun i j ↦ ⟨(y.map Subtype.val * QA.dualI) i (σ' j),
            Matrix.mul_apply_mem (fun i k ↦ (y i k).property) QA.mem_dualI i (σ' j)⟩)
          (of fun i j ↦ (QX.K * of (fun _ _ ↦ α) * QA.dualK +
            (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * QA.dualI +
              (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
                QA.dualL : Matrix m' n' A) i (σ' j)) =
        (χ u)⁻¹ * ((if (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
          O.invExtend χ α * O.invExtend χ c₃ *
            O.standardRowDatum χ (of fun i j ↦ y i (σ j)) (of fun i j ↦ Y i (σ j))) := by
  -- The frame of the rows, from `QX`, and its inverse.
  let G : Matrix m' (Unit ⊕ (m ⊕ Unit)) O := of fun i j ↦ ⟨_, QX.mem_P i j⟩
  let G' : Matrix (Unit ⊕ (m ⊕ Unit)) m' O := of fun i j ↦ ⟨_, QX.mem_Q i j⟩
  have hGG' : G * G' = 1 := by
    ext i j
    simpa [G, G', Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrFun (congrFun QX.P_mul_Q i) j
  have hG'G : G' * G = 1 := by
    ext i j
    simpa [G, G', Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrFun (congrFun QX.Q_mul_P i) j
  -- The columns `b ⊕ (k ⊕ (m ⊕ l))` of the triangular form, carried to the adapted columns
  -- `k ⊕ (n ⊕ l)` of `QA` by `σ`.
  let e : b ⊕ (Unit ⊕ (m ⊕ Unit)) ≃ Unit ⊕ (n ⊕ Unit) :=
    (Equiv.sumAssoc b Unit (m ⊕ Unit)).symm.trans <|
      ((Equiv.sumComm b Unit).sumCongr (Equiv.refl _)).trans <|
        (Equiv.sumAssoc Unit b (m ⊕ Unit)).trans <|
          (Equiv.refl Unit).sumCongr ((Equiv.sumAssoc b m Unit).symm.trans
            (σ.sumCongr (Equiv.refl Unit)))
  let QF : Matrix (Unit ⊕ (n ⊕ Unit)) n' A := fromRows QA.dualK (fromRows QA.dualI QA.dualL)
  let PF : Matrix n' (Unit ⊕ (n ⊕ Unit)) A := fromCols QA.K (fromCols QA.I QA.L)
  let R : Matrix (b ⊕ (Unit ⊕ (m ⊕ Unit))) (b ⊕ m') O :=
    of fun i j ↦ ⟨QF (e i) (σ' j), QA.mem_Q _ _⟩
  let R' : Matrix (b ⊕ m') (b ⊕ (Unit ⊕ (m ⊕ Unit))) O :=
    of fun i j ↦ ⟨PF (σ' i) (e j), QA.mem_P _ _⟩
  have hRR' : R * R' = 1 := by
    ext i j
    have h := congrFun (congrFun QA.Q_mul_P (e i)) (e j)
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ'] at h
    simpa [R, R', QF, PF, Matrix.mul_apply, Matrix.one_apply, apply_ite, e.apply_eq_iff_eq,
      -Fintype.sum_sum_type] using h
  -- `R (1 ⊕ G)` has the inverse `(1 ⊕ G') R'`, so its determinant is a unit.
  have h_unit : IsUnit (R * fromBlocks 1 0 0 G).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := fromBlocks 1 0 0 G' * R') ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks 1 0 0 G), fromBlocks_multiply]
    simp [hGG', hRR']
  refine ⟨h_unit.unit, fun α c₂ c₃ r Y v ↦ ?_⟩
  set ys : Matrix b (b ⊕ m) O := of fun i j ↦ y i (σ j)
  -- The triangular form in the columns `b ⊕ (k ⊕ (m ⊕ l))`.
  set T : Matrix (Unit ⊕ (m ⊕ Unit)) (Unit ⊕ (n ⊕ Unit)) A :=
    fromRows (of fun _ : Unit ↦ Sum.elim (fun _ ↦ α) (Sum.elim r fun _ ↦ c₂))
      (fromRows (fromCols 0 (fromCols Y (of fun i _ ↦ v i)))
        (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))
  -- The point is `P_X T Q_A^∨`, multiplying out the blocks.
  have h_blocks : QX.K * of (fun _ _ ↦ α) * QA.dualK +
      (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * QA.dualI +
        (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
          QA.dualL = fromCols QX.K (fromCols QX.I QX.L) * T * QF := by
    have hT_blocks : T = fromRows (fromCols (of fun _ _ ↦ α) (fromCols (of fun _ j ↦ r j)
        (of fun _ _ ↦ c₂))) (fromRows (fromCols 0 (fromCols Y (of fun i _ ↦ v i)))
          (fromCols 0 (fromCols 0 (of fun _ _ ↦ c₃)))) := by
      ext i j
      rcases i with _ | i | _ <;> rcases j with _ | j | _ <;> simp [T]
    rw [hT_blocks]
    simp only [QF, fromCols_mul_fromRows, mul_fromCols, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hT : T.submatrix id e = fromRows (of fun _ : Unit ↦ Sum.elim (fun j ↦ r (σ (.inl j)))
      (Sum.elim (fun _ ↦ α) (Sum.elim (fun j ↦ r (σ (.inr j))) fun _ ↦ c₂)))
        (fromRows (fromCols (of fun i j ↦ Y i (σ (.inl j)))
          (fromCols 0 (fromCols (of fun i j ↦ Y i (σ (.inr j))) (of fun i _ ↦ v i))))
          (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))) := by
    ext i j
    rcases i with _ | i | _ <;> rcases j with j | _ | j | _ <;> simp [T, e]
  have h_row : (of fun i j ↦ ⟨(y.map Subtype.val * QA.dualI) i (σ' j),
      Matrix.mul_apply_mem (fun i k ↦ (y i k).property) QA.mem_dualI i (σ' j)⟩ :
        Matrix b (b ⊕ m') O) = fromCols ys.toCols₁ (fromCols 0 (fromCols ys.toCols₂ 0)) * R := by
    ext i j
    simp [R, QF, ys, e, Matrix.mul_apply, Fintype.sum_sum_type, ← Equiv.sum_comp σ]
  have h_pt : (of fun i j ↦ (QX.K * of (fun _ _ ↦ α) * QA.dualK +
      (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * QA.dualI +
        (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
          QA.dualL : Matrix m' n' A) i (σ' j)) =
        G.map Subtype.val * T.submatrix id e * R.map Subtype.val := by
    rw [h_blocks]
    have hR : R.map Subtype.val = QF.submatrix e σ' := by
      ext
      simp [R]
    have hG : G.map Subtype.val = fromCols QX.K (fromCols QX.I QX.L) := by
      ext
      simp [G]
    rw [hR, hG, Matrix.mul_assoc _ (T.submatrix id e), submatrix_mul_equiv, Matrix.mul_assoc]
    ext i j
    simp only [of_apply, Matrix.mul_apply, submatrix_apply, id_eq, QF]
  have h_core : (fromCols (of fun i j ↦ Y i (σ (.inl j))) (of fun i j ↦ Y i (σ (.inr j))) :
      Matrix m (b ⊕ m) A) = of fun i j ↦ Y i (σ j) := by
    ext i (j | j) <;> simp
  have h_cond : ((∀ j, r (σ (.inl j)) ∈ O) ∧ (∀ j, r (σ (.inr j)) ∈ O) ∧ c₂ ∈ O ∧
      ∀ i, v i ∈ O) ↔ (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O := by
    rw [← and_assoc, ← Sum.forall (p := fun j ↦ r (σ j) ∈ O), σ.forall_congr_left]
    simp only [Equiv.apply_symm_apply]
  rw [h_row, h_pt, standardRowDatum_mul_mul O χ _ hRR' hGG' hG'G, hT,
    standardRowDatum_triangular, h_core, IsUnit.unit_spec]
  simp only [h_cond]

end Subring
