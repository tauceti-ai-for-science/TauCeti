/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# The terms along a line on plane data

This file collects the local computations of the terms along a line `λ₊(α)` on plane data
(`ShortGRH/SiegelWeilAndRallisFormulasOnUnitaryGroups` §6.5 (b)). The term `λ₊(α)` on a named
vacuum is a multiple of the named vacuum of a double slice
(`TauCeti.IsotropicSplitting.lineTerm_realIntegrated_schrodingerOp_dataVacuum`); its value is an
integral over the frame variable of the first slice of the plane row datum.

* Changing variables in that integral by an integral frame `V ∈ GL_p(O)` of the frame variable,
  the slice is a product of one dimensional integrals over `O` as soon as the integrand factors in
  the new coordinates.
* The plane row datum, at a matrix written in the adapted frame `Q_A` of `A` on the right and an
  integral frame `Q_X` along a line on the left, is a constant times `χ⁻¹` of the two corner
  coefficients times the standard row datum of the core, provided the other coefficients are
  integral, and vanishes otherwise.

## Main results

* `TauCeti.IsotropicSplitting.sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec`: the slice
  of a function read through `π`, in an integral frame of the frame variable.
* `TauCeti.IsotropicSplitting.planeRowDatum_apply_integralFrame`: the plane row datum in two
  integral frames.

## References

Ported from the proof of `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the change of variables and the
evaluation of the row datum are steps of one computation on the composite splitting
`New.Exchange.lineTermSplitting`; here they are separate statements for any integral frames.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {F : Type*} [CommRing F] [TopologicalSpace F] [MeasurableSpace F]
  [BorelSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} (μ : Measure F) [μ.IsAddHaarMeasure]

open scoped Classical in
/-- **The slice of a function read through `π`, in an integral frame of the frame variable.** Let
`π` read `A`, and `μ` be an additive Haar measure on `F` with `μ O = 1`. Suppose that the
continuous function `Ψ` on `Fⁿ` factors in the finite frames `F_f` of `D` seen from `g` and scaled
by `t`, read through `π`, at the points with first part `π ∘ x`, last part `π ∘ y` and frame
variable `V u` for some `V ∈ GL_p(O)`: `Ψ(F_f^π(π ∘ x, V u, π ∘ y)) = Π_i 1_O(u_i) f_i(u_i) · c`.
Then the slice of `w ↦ Ψ (π ∘ w)` at `x` takes the value
`Π_j ∫_O ψ_F(x'_j w) f_j(w) dμ(w) · c` at `y`, where `x'_j = Σ_i π(star x_i) V_{ij}` and `ψ_F`
is the character of `F` induced by `π`. -/
theorem sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec (h : ReadsAt O A π)
    (hμ : μ O = 1) {Ψ : (n → F) → ℂ} (hΨ : Continuous Ψ) (V : GL p O) (f : p → F → ℂ)
    (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E]) (c : ℂ) (h_prod : ∀ u : p → F,
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x)
          ((GeneralLinearGroup.map O.subtype V : Matrix p p F) *ᵥ u)) (π ∘ y)) =
        (∏ i, if u i ∈ O then f i (u i) else 0) * c) :
    D.sliceDatum g t W A (fun w ↦ Ψ (π ∘ w)) x y =
      (∏ j, ∫ w in (O : Set F), (h.addChar W.selfDualAddChar
        ((∑ i, π (star (x i)) * (V i j : F)) * w) : ℂ) * f j w ∂μ) * c := by
  have := h.secondCountableTopology
  have := h.isTopologicalRing
  have : LocallyCompactSpace F := h.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (h.isOpen.mem_nhds O.zero_mem)
  set M : Matrix p p F := (GeneralLinearGroup.map O.subtype V : Matrix p p F)
  set M' : Matrix p p F := (GeneralLinearGroup.map O.subtype V⁻¹ : Matrix p p F)
  have hM'M : M' * M = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hMM' : M * M' = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  -- `u ↦ M u` is a measurable equivalence preserving `μ^p`.
  let e : (p → F) ≃ᵐ (p → F) :=
    { toFun := (M *ᵥ ·)
      invFun := (M' *ᵥ ·)
      left_inv := fun u ↦ by simp only [mulVec_mulVec, hM'M, one_mulVec]
      right_inv := fun u ↦ by simp only [mulVec_mulVec, hMM', one_mulVec]
      measurable_toFun := (continuous_const.matrix_mulVec continuous_id).measurable
      measurable_invFun := (continuous_const.matrix_mulVec continuous_id).measurable }
  have he : MeasurePreserving e (Measure.pi fun _ : p ↦ μ) (Measure.pi fun _ : p ↦ μ) :=
    measurePreserving_map_subtype_mulVec h.isCompact h.isOpen _ V
  -- The character at `M u` is the product of the characters of the coordinates of `u`.
  have h_char (u : p → F) : (∏ i, (h.addChar W.selfDualAddChar (π (star (x i)) * (M *ᵥ u) i) : ℂ)) =
      ∏ j, (h.addChar W.selfDualAddChar ((∑ i, π (star (x i)) * (V i j : F)) * u j) : ℂ) := by
    rw [← Circle.coe_prod, ← Circle.coe_prod, ← AddChar.map_sum_eq_prod,
      ← AddChar.map_sum_eq_prod]
    congr 2
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, M, mul_assoc]
    rw [Finset.sum_comm]
    simp [mul_comm]
  have h_factor (u : p → F) :
      (∏ i, (h.addChar W.selfDualAddChar (π (star (x i)) * (M *ᵥ u) i) : ℂ)) *
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x) (M *ᵥ u)) (π ∘ y)) =
        (∏ j, (O : Set F).indicator (fun a ↦
          (h.addChar W.selfDualAddChar ((∑ i, π (star (x i)) * (V i j : F)) * a) : ℂ) * f j a)
            (u j)) * c := by
    rw [h_char, h_prod]
    simp only [Set.indicator_apply, SetLike.mem_coe, mul_ite, mul_zero, ← mul_assoc,
      ← Finset.prod_mul_distrib]
  rw [sliceDatum_comp_apply_eq_integral W μ h hμ hΨ, ← he.integral_comp']
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, h_factor, integral_mul_const,
    integral_fintype_prod_eq_prod, integral_indicator h.isOpen.measurableSet]

section PlaneRow

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O) (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)

open scoped Classical in
/-- **The plane row datum in two integral frames.** Let `D` split `S′` over `S` along a line, with
adapted frame `Q_A = (K_A | I_A | L_A)` and dual frame `(K_A^∨; I_A^∨; L_A^∨)`, and let
`Q_X = (K | I | L)` be an integral frame of `O^{m′}` along a line, with core `m`. For coordinates
`σ_X : b ⊕ m ≃ n` of `S` there is a unit `u` of `O` such that the plane row datum of `y` at the
matrix `K α K_A^∨ + (K r + I Y) I_A^∨ + (K c₂ + I v + L c₃) L_A^∨` is
`χ⁻¹(u) χ⁻¹(α) χ⁻¹(c₃)` times the standard row datum of `y` at `Y` (both read in the coordinates
`σ_X`) if `r`, `c₂` and `v` are integral, and `0` otherwise. -/
theorem planeRowDatum_apply_integralFrame (QX : IntegralFrame O m' m Unit) (σX : b ⊕ m ≃ n) :
    ∃ u : Oˣ, ∀ (α c₂ c₃ : F) (r : n → F) (Y : Matrix m n F) (v : m → F),
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
          (fun q ↦ (QX.K * of (fun _ _ ↦ α) * (adaptedFrame hD h).dualK +
            (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * (adaptedFrame hD h).dualI +
              (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
                (adaptedFrame hD h).dualL : Matrix m' n' F) q.1 q.2) =
        (χ u)⁻¹ * ((if (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
          O.invExtend χ α * O.invExtend χ c₃ *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) := by
  obtain ⟨u, hu⟩ := O.standardRowDatum_integralFrame_triangular χ (adaptedFrame hD h) QX σ σX y
  -- The plane row datum is the standard row datum of `y I_A^∨`, read in the coordinates `σ`.
  refine ⟨u, fun α c₂ c₃ r Y v ↦ ?_⟩
  rw [planeRowDatum_apply, ← hu α c₂ c₃ r Y v]
  congr 1
  exact Matrix.ext fun i j ↦ Subtype.ext (coe_planeRow_apply hD h σ y i j)

end PlaneRow

end IsotropicSplitting

end TauCeti
