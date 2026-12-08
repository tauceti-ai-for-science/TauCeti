/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The compact-dual measure on the unitary group of a Hermitian form

Let `A` be an invertible Hermitian complex matrix indexed by a finite type `n`, and
`U(A) = Matrix.unitaryGroupOf A`. For an additive Haar measure `μ` on the skew-Hermitian matrices,
the Cayley measure `μ^c_A` (`Matrix.unitaryGroupOf.cayleyMeasure`) is a Haar measure on `U(A)`
which scales with `μ`. The **compact-dual measure** `Matrix.unitaryGroupOf.compactDualMeasure A`
is `μ^c_A / μ^c_1(U(n))`, where `μ^c_1(U(n))` is the total mass of the Cayley measure of the
compact group `U(n)` of the identity form. This quotient does not depend on `μ`
(`Matrix.unitaryGroupOf.compactDualMeasure_eq_inv_smul_cayleyMeasure`), so the measure is defined
for every finite index type, and for the identity form it is the Haar probability measure of
`U(n)`.

For the index type `Fin n`, `μ^c_1(U(n)) = vol U(n) = ∏_{1 ≤ i ≤ n} 2 π^i / (i - 1)!` for the
Lebesgue measure `TauCeti.skewHermitianLebesgue n` in the coordinates `Im S_aa`, `Re S_ab`,
`Im S_ab` (`a < b`), so the compact-dual measure is the image under the Cayley chart of
`|det(1 - A⁻¹ S / 2)|^(-2 n) dS / vol U(n)`
(`Matrix.unitaryGroupOf.compactDualMeasure_eq_inv_unitaryGroupVolume_smul`). For a sign vector `s`
and `A = diag(s)` this is the normalisation of Haar measure on `U(p, q)` by the compact dual
`U(p + q)`.

## Main definitions

* `Matrix.unitaryGroupOf.compactDualMeasure A`: the compact-dual measure on `U(A)`.

## Main results

* `Matrix.unitaryGroupOf.cayleyMeasure_univ`: the total mass of a Cayley measure is the integral
  of the Cayley density.
* `Matrix.unitaryGroupOf.cayleyMeasure_smul`: the Cayley measure is linear in `μ`.
* `Matrix.unitaryGroupOf.compactDualMeasure_eq_inv_smul_cayleyMeasure`: the compact-dual measure
  is `μ^c_A / μ^c_1(U(n))` for every additive Haar measure `μ`.
* `Matrix.unitaryGroupOf.compactDualMeasure_eq_inv_unitaryGroupVolume_smul`: for `Fin n`, it is
  `μ^c_A / vol U(n)` for the Lebesgue measure `TauCeti.skewHermitianLebesgue n`.
* `Matrix.unitaryGroupOf.isHaarMeasure_compactDualMeasure`,
  `Matrix.unitaryGroupOf.isMulRightInvariant_compactDualMeasure`: for an invertible Hermitian `A`
  it is a left and right Haar measure.
* `Matrix.unitaryGroupOf.isProbabilityMeasure_compactDualMeasure_one`: on `U(n)` it is a
  probability measure.

## Provenance

The normalisation follows `New.haarU` and `New.isProbabilityMeasure_haarU` in
`src/Lib/DiscreteSeries/Haar/CayleyChart.lean` and `src/Lib/DiscreteSeries/Haar/TotalMass.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where the density of the chart is divided by `vol U(n)` for
an index type of size `n`. Here the constant is the total mass of the Cayley measure of `U(n)`,
which removes the choice of coordinates on the skew-Hermitian matrices of a general index type.
-/

public section

noncomputable section

open MeasureTheory TauCeti Set
open scoped ENNReal

namespace Matrix

namespace unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n]

section CayleyMeasure

variable {A : Matrix n n ℂ} [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

/-- **The total mass of a Cayley measure** is the integral of the Cayley density:
`μ^c_A(U(A)) = ∫ |det (1 - A⁻¹ S / 2)|^(-2 n) dμ(S)`. -/
theorem cayleyMeasure_univ (hA : A.IsHermitian)
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) :
    cayleyMeasure A μ univ = ∫⁻ S, cayleyDensity A S ∂μ := by
  rw [cayleyMeasure_def, Measure.map_apply (measurable_cayleyChartUnitary hA) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **The Cayley measure is linear in the measure on the skew-Hermitian matrices**:
`(c μ)^c_A = c μ^c_A`. -/
theorem cayleyMeasure_smul (hA : A.IsHermitian) (c : ℝ≥0∞)
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) :
    cayleyMeasure A (c • μ) = c • cayleyMeasure A μ := by
  rw [cayleyMeasure_def, cayleyMeasure_def, withDensity_smul_measure,
    Measure.map_smul _ (measurable_cayleyChartUnitary hA).aemeasurable]

end CayleyMeasure

/-- **The Cayley density of the identity form has finite positive integral** against every
additive Haar measure `μ` on the skew-Hermitian matrices:
`0 < ∫ |det (1 - S / 2)|^(-2 n) dμ(S) < ∞`. This integral is the total mass of the Cayley
measure of the compact group `U(n)`. -/
theorem lintegral_cayleyDensity_one_ne_zero_and_ne_top
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure] :
    ∫⁻ S, cayleyDensity (1 : Matrix n n ℂ) S ∂μ ≠ 0 ∧
      ∫⁻ S, cayleyDensity (1 : Matrix n n ℂ) S ∂μ ≠ ∞ := by
  let : MeasurableSpace (unitaryGroupOf (1 : Matrix n n ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix n n ℂ)) := ⟨rfl⟩
  have := isHaarMeasure_cayleyMeasure μ isHermitian_one isUnit_one
  have : CompactSpace (unitaryGroupOf (1 : Matrix n n ℂ)) := isCompact_iff_compactSpace.mp <| by
    rw [unitaryGroupOf_one]
    exact GeneralLinearGroup.isCompact_unitarySubgroup
  rw [← cayleyMeasure_univ isHermitian_one]
  exact ⟨(Measure.measure_univ_pos.2 (NeZero.ne _)).ne', measure_ne_top _ _⟩

/-- The **compact-dual measure** on the unitary group `U(A)` of a complex matrix `A`: the Cayley
measure `μ^c_A` of an additive Haar measure `μ` on the skew-Hermitian matrices, divided by the total
mass `μ^c_1(U(n)) = ∫ |det (1 - S / 2)|^(-2 n) dμ(S)` of the Cayley measure of the identity form.
It does not depend on `μ` (`compactDualMeasure_eq_inv_smul_cayleyMeasure`), and for an invertible
Hermitian `A` it is a Haar measure (`isHaarMeasure_compactDualMeasure`). -/
def compactDualMeasure (A : Matrix n n ℂ) [MeasurableSpace (unitaryGroupOf A)] :
    Measure (unitaryGroupOf A) :=
  (∫⁻ S, cayleyDensity (1 : Matrix n n ℂ) S ∂Measure.addHaar)⁻¹ •
    cayleyMeasure A Measure.addHaar

variable {A : Matrix n n ℂ} [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

/-- **The compact-dual measure for any additive Haar measure** `μ` on the skew-Hermitian matrices:
it is `μ^c_A / μ^c_1(U(n))`, the Cayley measure of `A` divided by the total mass
`∫ |det (1 - S / 2)|^(-2 n) dμ(S)` of the Cayley measure of the identity form. -/
theorem compactDualMeasure_eq_inv_smul_cayleyMeasure (hA : A.IsHermitian)
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure] :
    compactDualMeasure A =
      (∫⁻ S, cayleyDensity (1 : Matrix n n ℂ) S ∂μ)⁻¹ • cayleyMeasure A μ := by
  have : SecondCountableTopology (skewAdjoint.submodule ℝ (Matrix n n ℂ)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  -- `μ = c • addHaar` with `0 < c < ∞`, and both the numerator and the normaliser scale by `c`.
  obtain ⟨c, hc0, hct, rfl⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ = c • Measure.addHaar := by
    refine ⟨_, ?_, ENNReal.coe_ne_top,
      (Measure.isAddLeftInvariant_eq_smul μ Measure.addHaar).trans (ENNReal.smul_def _ _)⟩
    simpa using (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ Measure.addHaar).ne'
  rw [compactDualMeasure, cayleyMeasure_smul hA, lintegral_smul_measure, smul_smul, smul_eq_mul,
    ENNReal.mul_inv (.inl hc0) (.inl hct), mul_right_comm, ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- **The compact-dual measure in the Lebesgue coordinates** of `TauCeti.skewHermitianLebesgue n`:
on the unitary group of a matrix `A` indexed by `Fin n`, it is the Cayley measure of `A` divided by
`vol U(n) = ∏_{1 ≤ i ≤ n} 2 π^i / (i - 1)!`. -/
theorem compactDualMeasure_eq_inv_unitaryGroupVolume_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] (hA : A.IsHermitian) :
    compactDualMeasure A =
      (ENNReal.ofReal (unitaryGroupVolume m))⁻¹ • cayleyMeasure A (skewHermitianLebesgue m) := by
  let : MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin m) (Fin m) ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix (Fin m) (Fin m) ℂ)) := ⟨rfl⟩
  rw [compactDualMeasure_eq_inv_smul_cayleyMeasure hA (skewHermitianLebesgue m),
    ← cayleyMeasure_univ isHermitian_one, cayleyMeasure_one_univ]

/-- **The compact-dual measure is a Haar measure** on the unitary group of an invertible Hermitian
matrix. -/
theorem isHaarMeasure_compactDualMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (compactDualMeasure A).IsHaarMeasure := by
  have h := lintegral_cayleyDensity_one_ne_zero_and_ne_top
    (Measure.addHaar : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)))
  have := isHaarMeasure_cayleyMeasure (Measure.addHaar : Measure (skewAdjoint.submodule ℝ
    (Matrix n n ℂ))) hA hA'
  exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 h.2) (ENNReal.inv_ne_top.2 h.1)

/-- **The compact-dual measure is right invariant** on the unitary group of an invertible
Hermitian matrix. -/
theorem isMulRightInvariant_compactDualMeasure (hA : A.IsHermitian) (hA' : IsUnit A) :
    (compactDualMeasure A).IsMulRightInvariant := by
  have := isMulRightInvariant_cayleyMeasure (Measure.addHaar : Measure (skewAdjoint.submodule ℝ
    (Matrix n n ℂ))) hA hA'
  rw [compactDualMeasure]
  infer_instance

omit [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)] in
/-- **The compact-dual measure of `U(n)` is a probability measure**: on the unitary group of the
identity form it has total mass one. -/
instance isProbabilityMeasure_compactDualMeasure_one
    [MeasurableSpace (unitaryGroupOf (1 : Matrix n n ℂ))]
    [BorelSpace (unitaryGroupOf (1 : Matrix n n ℂ))] :
    IsProbabilityMeasure (compactDualMeasure (1 : Matrix n n ℂ)) := by
  have h := lintegral_cayleyDensity_one_ne_zero_and_ne_top
    (Measure.addHaar : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ)))
  refine ⟨?_⟩
  rw [compactDualMeasure, smul_apply, cayleyMeasure_univ isHermitian_one, smul_eq_mul,
    ENNReal.inv_mul_cancel h.1 h.2]

end unitaryGroupOf

end Matrix
