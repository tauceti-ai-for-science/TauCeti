/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Images of invariant probability measures on compact commutative groups

On a compact commutative group there is exactly one invariant probability measure. Hence a
continuous surjective homomorphism `f : G → H` onto a compact commutative group carries every
invariant probability measure `μ` of `G` to the invariant probability measure `ν` of `H`
(`MeasureTheory.Measure.map_eq_of_isMulRightInvariant`), and means over `H` can be computed on `G`:
`∫ F (f x) dμ(x) = ∫ F dν` (`MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant`). This
computes means over compact quotients in stages or along a change of variables.

## Main results

* `MeasureTheory.Measure.map_eq_of_isMulRightInvariant`,
  `MeasureTheory.Measure.map_eq_of_isAddRightInvariant`: `f` carries `μ` to `ν`.
* `MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant`,
  `MeasureTheory.Measure.integral_comp_eq_of_isAddRightInvariant`: `∫ F (f x) dμ(x) = ∫ F dν`.

## Provenance

Generalises the stage and transport lemmas `New.quotMean_quotMean` and `New.quotMean_comp` for
means over quotients of the adeles in the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Set

namespace MeasureTheory.Measure

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

/-- A continuous surjective homomorphism onto a compact commutative group carries an invariant
probability measure to the invariant probability measure of the target. -/
@[to_additive /-- A continuous surjective additive homomorphism onto a compact commutative
additive group carries an invariant probability measure to the invariant probability measure of the
target. -/]
theorem map_eq_of_isMulRightInvariant (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : μ.map f = ν := by
  have : μ.IsMulLeftInvariant :=
    ⟨fun g ↦ by simpa only [mul_comm g] using map_mul_right_eq_self μ g⟩
  have : ν.IsMulLeftInvariant :=
    ⟨fun g ↦ by simpa only [mul_comm g] using map_mul_right_eq_self ν g⟩
  have : ν.IsHaarMeasure := isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
    (by simp) (by simp) (by simp)
  have : (μ.map f).IsMulLeftInvariant := isMulLeftInvariant_map f.toMulHom hf.measurable hsurj
  refine isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [map_apply hf.measurable .univ, preimage_univ, measure_univ, measure_univ]

/-- **Means along a continuous surjective homomorphism**: for invariant probability measures `μ`
on `G` and `ν` on a compact commutative group `H` and a continuous surjective homomorphism
`f : G → H`, `∫ F (f x) dμ(x) = ∫ F dν`. -/
@[to_additive /-- **Means along a continuous surjective additive homomorphism**: for invariant
probability measures `μ` on `G` and `ν` on a compact commutative additive group `H` and a
continuous surjective additive homomorphism `f : G → H`, `∫ F (f x) dμ(x) = ∫ F dν`. -/]
theorem integral_comp_eq_of_isMulRightInvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : G →* H) (hf : Continuous f) (hsurj : Function.Surjective f) {F : H → E}
    (hF : AEStronglyMeasurable F ν) : ∫ x, F (f x) ∂μ = ∫ y, F y ∂ν := by
  rw [← map_eq_of_isMulRightInvariant μ ν f hf hsurj] at hF ⊢
  exact (integral_map hf.aemeasurable hF).symm

end MeasureTheory.Measure
