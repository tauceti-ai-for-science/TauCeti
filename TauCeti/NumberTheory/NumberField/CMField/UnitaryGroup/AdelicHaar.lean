/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.CompactDual
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.MeasureTheory.Group.Measure

/-!
# The Haar measure of the adelic unitary group

Let `E` be a CM field, `s ∈ {±1}^ι` a sign vector, `G_∞(s) = U(diag s)(E_∞)` the archimedean
adelic unitary group (`TauCeti.infiniteAdelicUnitaryGroup`), `G_f = U(1_n)(𝔸_f)` the finite one
(`TauCeti.finiteAdelicUnitaryGroup`) and `G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`).

Every infinite place `w` of `E` is complex, and reading the component at `w` in `ℂ` through the
embedding of `w` turns the conjugation of `E_w` into complex conjugation. So
`g ↦ (g_w)_w` is an isomorphism of topological groups from `G_∞(s)` onto the product over the
infinite places of the complex unitary groups `U(diag s) ≅ U(p, q)`
(`TauCeti.infiniteAdelicUnitaryGroup.placeEquiv`).

The Haar measure of `G_∞(s)` (`TauCeti.infiniteAdelicUnitaryGroup.haar`) is the image of the
product of the compact-dual measures of the factors (`Matrix.unitaryGroupOf.compactDualMeasure`),
the Haar measures of `U(p, q)` normalised by the compact dual `U(p + q)`. The Haar measure of
`G(s)` (`TauCeti.adelicUnitaryGroup.haar`) is the product of that of `G_∞(s)` and of the Haar
measure of `G_f` with `vol(K₀) = 1` (`TauCeti.finiteAdelicUnitaryGroup.haar`), carried to `G(s)`
by `G(s) ≃ G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup.prodEquiv`).

## Main definitions

* `TauCeti.infiniteAdelicUnitaryGroup.proj s w`: the component `G_∞(s) → U(diag s)(ℂ)` at an
  infinite place `w`.
* `TauCeti.infiniteAdelicUnitaryGroup.placeEquiv s`: `G_∞(s) ≃ ∏_w U(diag s)(ℂ)`.
* `TauCeti.adelicUnitaryGroup.prodEquiv s`: `G(s) ≃ G_∞(s) × G_f`.
* `TauCeti.infiniteAdelicUnitaryGroup.haar E s`, `TauCeti.adelicUnitaryGroup.haar E s`: the Haar
  measures of `G_∞(s)` and `G(s)`.

## Main results

* `TauCeti.infiniteAdelicUnitaryGroup.measurePreserving_placeEquiv`,
  `TauCeti.adelicUnitaryGroup.measurePreserving_prodEquiv`: the measures are the product measures.
* The Haar measure instances, and right invariance of the Haar measure of `G_∞(s)`; the Haar
  measure of `G(s)` is right invariant when that of `G_f` is.
* `TauCeti.adelicUnitaryGroup.haar_preimage_prodEquiv_prod`: `vol(A × B) = vol(A) vol(B)`.
* `TauCeti.adelicUnitaryGroup.lintegral_haar_eq_lintegral_lintegral`,
  `TauCeti.adelicUnitaryGroup.integral_haar_eq_integral_integral`: integrals over `G(s)` as
  iterated integrals over `G_∞(s)` and `G_f`.
* `TauCeti.adelicUnitaryGroup.integrable_mul_finitePart`: `g ↦ f(g_∞) φ(g_f)` is integrable on
  `G(s)` for integrable `f` and `φ`.
* `TauCeti.infiniteAdelicUnitaryGroup.integrable_prod_norm_rpow_neg`: `∏_w ‖g_w‖^(-A)` is
  integrable on `G_∞(s)` for `A > 4 n²`, operator norms in `ℂ^n`.

## Provenance

Ported from `New.G`, `New.GInf` (`src/Lib/Adelic/Unitary/Defs.lean`) and the instance
`IsHaarMeasure (volume : Measure (G E s))` of `src/Lib/Adelic/Reduction/FiniteVolume.lean` in
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There `G_∞(s)` is by definition the product of the
complex unitary groups over the infinite places, with the product of the measures `New.haarU`;
here it is the unitary group over the infinite adeles, identified with that product.
-/

public section

noncomputable section

open MeasureTheory Measure NumberField Matrix Topology
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace infiniteAdelicUnitaryGroup

variable {s : ι → ℤˣ}

omit [Fintype ι] in
theorem isHermitian_diagonal_intCast (s : ι → ℤˣ) :
    (diagonal fun i ↦ ((s i : ℤ) : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)

instance : (unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))).IsHaarMeasure :=
  unitaryGroupOf.isHaarMeasure_compactDualMeasure (isHermitian_diagonal_intCast s)
    (isUnit_diagonal_intCast_units s)

instance : SigmaFinite (unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  IsHaarMeasure.sigmaFinite _

instance :
    (unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))).IsMulRightInvariant :=
  unitaryGroupOf.isMulRightInvariant_compactDualMeasure (isHermitian_diagonal_intCast s)
    (isUnit_diagonal_intCast_units s)

variable (E s) in
/-- The **Haar measure of `G_∞(s)`**: the image under `G_∞(s) ≃ ∏_w U(diag s)(ℂ)` of the product
over the infinite places of the compact-dual measures, the Haar measures of `U(p, q)` normalised
by the compact dual `U(p + q)`. -/
def haar : Measure (infiniteAdelicUnitaryGroup E s) :=
  (Measure.pi fun _ : InfinitePlace E ↦
    unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))).map (placeEquiv E s).symm

variable (E s) in
/-- **The Haar measure of `G_∞(s)` is the product of the compact-dual measures** of the places. -/
theorem measurePreserving_placeEquiv :
    MeasurePreserving (placeEquiv E s) (haar E s)
      (Measure.pi fun _ ↦ unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :=
  ⟨(map_continuous _).measurable, by
    rw [haar, Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
      ContinuousMulEquiv.self_comp_symm, Measure.map_id]⟩

instance : (haar E s).IsHaarMeasure :=
  have := Measure.pi.isHaarMeasure fun _ : InfinitePlace E ↦
    unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))
  ContinuousMulEquiv.isHaarMeasure_map _ (placeEquiv E s).symm

instance : SigmaFinite (haar E s) :=
  IsHaarMeasure.sigmaFinite _

instance : (haar E s).IsMulRightInvariant :=
  have := Measure.pi.isMulRightInvariant fun _ : InfinitePlace E ↦
    unitaryGroupOf.compactDualMeasure (diagonal fun i ↦ ((s i : ℤ) : ℂ))
  Measure.isMulRightInvariant_map (placeEquiv E s).symm.toMulEquiv.toMulHom
    (map_continuous (placeEquiv E s).symm).measurable (placeEquiv E s).symm.surjective

open scoped Matrix.Norms.L2Operator in
/-- **Inverse powers of norms are integrable on `G_∞(s)`**: for `A > 2 dim_ℝ M_n(ℂ) = 4 n²`, the
product over the infinite places `w` of `‖g_w‖ ^ (-A)`, operator norms in `ℂ^n`, is integrable for
the Haar measure. -/
theorem integrable_prod_norm_rpow_neg {A : ℝ} (hA : 2 * Module.finrank ℝ (Matrix ι ι ℂ) < A) :
    Integrable (fun g : infiniteAdelicUnitaryGroup E s ↦
      ∏ w, ‖((proj s w g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (-A)) (haar E s) := by
  have hJ : (diagonal fun i ↦ ((s i : ℤ) : ℂ)) ∈ unitary (Matrix ι ι ℂ) := by
    refine Matrix.mem_unitaryGroup_iff'.2 ?_
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [diagonal_apply, Matrix.one_apply, h]
  simpa [Function.comp_def] using (measurePreserving_placeEquiv E s).integrable_comp_emb
    (placeEquiv E s).toHomeomorph.measurableEmbedding |>.2 <|
    Integrable.fintype_prod fun _ ↦ unitaryGroupOf.integrable_norm_rpow_neg _ hJ hA

end infiniteAdelicUnitaryGroup

namespace adelicUnitaryGroup

variable {s : ι → ℤˣ}

variable (E s) in
/-- The **Haar measure of `G(s)`**: the product of the Haar measure of `G_∞(s)`, the product of
the compact-dual measures of the infinite places, and of the Haar measure of `G_f` with
`vol(K₀) = 1`, carried to `G(s)` by `G(s) ≃ G_∞(s) × G_f`. -/
def haar : Measure (adelicUnitaryGroup E s) :=
  ((infiniteAdelicUnitaryGroup.haar E s).prod (finiteAdelicUnitaryGroup.haar E ι)).map
    (prodEquiv E s).symm

variable (E s) in
/-- **The Haar measure of `G(s)` is the product measure** of those of `G_∞(s)` and `G_f`. -/
theorem measurePreserving_prodEquiv :
    MeasurePreserving (prodEquiv E s) (haar E s)
      ((infiniteAdelicUnitaryGroup.haar E s).prod (finiteAdelicUnitaryGroup.haar E ι)) :=
  ⟨(map_continuous _).measurable, by
    rw [haar, Measure.map_map (map_continuous _).measurable (map_continuous _).measurable,
      ContinuousMulEquiv.self_comp_symm, Measure.map_id]⟩

instance : (haar E s).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map _ (prodEquiv E s).symm

/-- The Haar measure of `G(s)` is right invariant when that of `G_f` is; that of `G_∞(s)` always
is. -/
instance [(finiteAdelicUnitaryGroup.haar E ι).IsMulRightInvariant] :
    (haar E s).IsMulRightInvariant :=
  Measure.isMulRightInvariant_map (prodEquiv E s).symm.toMulEquiv.toMulHom
    (map_continuous (prodEquiv E s).symm).measurable (prodEquiv E s).symm.surjective

/-- **Volumes of products**: the set of `g ∈ G(s)` with `g_∞ ∈ A` and `g_f ∈ B` has volume
`vol(A) vol(B)`. -/
theorem haar_preimage_prodEquiv_prod {A : Set (infiniteAdelicUnitaryGroup E s)}
    {B : Set (finiteAdelicUnitaryGroup E ι)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    haar E s (prodEquiv E s ⁻¹' A ×ˢ B) =
      infiniteAdelicUnitaryGroup.haar E s A * finiteAdelicUnitaryGroup.haar E ι B := by
  rw [(measurePreserving_prodEquiv E s).measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.prod_prod]

/-- **Tonelli on `G(s)`**: the integral of a measurable `f ≥ 0` over `G(s)` is the iterated
integral over `G_∞(s)` and `G_f`. -/
theorem lintegral_haar_eq_lintegral_lintegral {f : adelicUnitaryGroup E s → ENNReal}
    (hf : Measurable f) :
    ∫⁻ g, f g ∂haar E s = ∫⁻ x, ∫⁻ y, f ((prodEquiv E s).symm (x, y))
      ∂finiteAdelicUnitaryGroup.haar E ι ∂infiniteAdelicUnitaryGroup.haar E s := by
  rw [← (measurePreserving_prodEquiv E s).symm.lintegral_comp_emb
    (prodEquiv E s).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding]
  exact lintegral_prod _ (hf.comp (prodEquiv E s).symm.continuous.measurable).aemeasurable

/-- **Fubini on `G(s)`**: the integral of an integrable `f` over `G(s)` is the iterated integral
over `G_∞(s)` and `G_f`. -/
theorem integral_haar_eq_integral_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : adelicUnitaryGroup E s → F} (hf : Integrable f (haar E s)) :
    ∫ g, f g ∂haar E s = ∫ x, ∫ y, f ((prodEquiv E s).symm (x, y))
      ∂finiteAdelicUnitaryGroup.haar E ι ∂infiniteAdelicUnitaryGroup.haar E s := by
  have he := (prodEquiv E s).toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding
  rw [← (measurePreserving_prodEquiv E s).symm.integral_comp he]
  exact integral_prod _ (((measurePreserving_prodEquiv E s).symm.integrable_comp_emb he).2 hf)

/-- **Products of integrable functions of the two components** are integrable on `G(s)`: for
integrable `f` on `G_∞(s)` and `φ` on `G_f`, so is `g ↦ f(g_∞) φ(g_f)`. -/
theorem integrable_mul_finitePart {𝕜 : Type*} [RCLike 𝕜] {f : infiniteAdelicUnitaryGroup E s → 𝕜}
    {φ : finiteAdelicUnitaryGroup E ι → 𝕜} (hf : Integrable f (infiniteAdelicUnitaryGroup.haar E s))
    (hφ : Integrable φ (finiteAdelicUnitaryGroup.haar E ι)) :
    Integrable (fun g ↦ f (infinitePart E s g) * φ (finitePart E s g)) (haar E s) :=
  ((measurePreserving_prodEquiv E s).integrable_comp_emb
    (prodEquiv E s).toHomeomorph.measurableEmbedding).2 (hf.mul_prod hφ) |>.congr <| by
    simp [Function.comp_def]

end adelicUnitaryGroup

end TauCeti
