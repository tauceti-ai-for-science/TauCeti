/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.PiUnits
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact

/-!
# The real cone integrals

Let `A` split `S′` over `S` and `X` split `T′` over `T`, each off one hyperbolic plane and
base-adapted. For a weight `μ` on the infinite places, an exponent `z` and a Fock vector `v` of the
real coordinates of `Hom(S′, T′)`, the **cone** and the **dual cone** are the integrals
`cone_±(z, v) = ∫ ∏_τ (a_τ/|a_τ|)^{2μ_τ} · |a|^z · λ^ℝ_±(a)(Ω(1, κ) v) dκ da`
over `κ` in the maximal compact subgroup `∏_τ K_{t′}` of `G_∞(T′)`, against its Haar probability
measure (`TauCeti.haarProb`), and `a ∈ (ℂ^Φ)^×`, against the product of the multiplicative Haar
measures of the factors (`TauCeti.unitsPiMultHaar`), where
`|a| = ∏_τ |a_τ|²`, `λ^ℝ₊` and `λ^ℝ₋` are the real terms along the line
(`TauCeti.IsotropicSplitting.realLineTerm`, `TauCeti.IsotropicSplitting.realDualLineTerm`) and `Ω`
is the action `TauCeti.Fock.piPairWeil` of `G_∞(S′) × G_∞(T′)` with the weight `0` on `G_∞(S′)`
and `⌊rk S′/2⌋ − μ` on `G_∞(T′)`. The Schwartz vectors on which the cones converge are the Fock
vectors of finite moments, `TauCeti.Fock.HasFiniteMoments`.

## Main definitions

* `TauCeti.IsotropicSplitting.realScalar`: the `1 × 1` matrix over the infinite adeles with real
  coordinates `a ∈ ℂ^Φ`.
* `TauCeti.IsotropicSplitting.coneIntegrand`: the integrand, for any family of maps in place of
  the real term along the line.
* `TauCeti.IsotropicSplitting.cone`, `TauCeti.IsotropicSplitting.dualCone`: the cone and the dual
  cone.

## References

Ported from `New.Exchange.coneIntegrand`, `New.Exchange.cone` and `New.Exchange.dualCone` in
`src/Lib/SiegelWeil/Tower/RealConeIntegral.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source indexes the two line terms by a
boolean; here the integrand takes the family of maps as an argument.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ}
  {Φ : CMType E} (W : WeilData Φ) [DecidableEq (InfinitePlace E)]

/-- The `1 × 1` matrix over the infinite adeles with real coordinates `a ∈ ℂ^Φ`. -/
def realScalar (a : InfinitePlace E → ℂ) : Matrix Unit Unit (InfiniteAdeleRing E) :=
  of fun _ _ ↦ W.realCoord (fun x : InfinitePlace E × Unit ↦ a x.1) ()

/-- The **cone integrand** of a family `L` of maps between the Fock spaces of the real coordinates
of `Hom(S′, T′)` and of `Hom(S, T)`, for a weight `μ`, an exponent `z` and a Fock vector `v`, at
`(κ, a)`, `κ` in the maximal compact subgroup of `G_∞(T′)` and `a ∈ (ℂ^Φ)^×`:
`∏_τ (a_τ/|a_τ|)^{2μ_τ} · (∏_τ |a_τ|²)^z · L(a)(Ω(1, κ) v)`, where `Ω` is the action of
`G_∞(S′) × G_∞(T′)` with the weight `0` on `G_∞(S′)` and `⌊|n′|/2⌋ − μ` on `G_∞(T′)`. -/
def coneIntegrand
    (L : Matrix Unit Unit (InfiniteAdeleRing E) →
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) →L[ℂ]
        Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s')))
    (x : (InfinitePlace E → Fock.maxCompact t') × (InfinitePlace E → ℂ)ˣ) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ((∏ τ, (x.2.val τ / (‖x.2.val τ‖ : ℂ)) ^ (2 * μ τ)) *
      (((∏ τ, ‖x.2.val τ‖ ^ 2) ^ z : ℝ) : ℂ)) •
    L (realScalar W x.2.val) (Fock.piPairWeil t' s' (InfinitePlace E)
      (fun τ ↦ ((Fintype.card n' / 2 : ℕ) : ℤ) - μ τ) 0
      (fun τ ↦ ⟨(x.1 τ : GL m' ℂ), Fock.maxCompact_le_unitaryGroup t' (x.1 τ).property⟩, 1) v)

variable {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {T : FramedHermitianSpace E t} {T' : FramedHermitianSpace E t'}
  (A : IsotropicSplitting S'.gram S.gram Unit) (X : IsotropicSplitting T'.gram T.gram Unit)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

section Positive

variable
  {T₁ : ((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
  {T₂ : ((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
  (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)

/-- The **cone** `cone(z, v) = ∫ ∏_τ (a_τ/|a_τ|)^{2μ_τ} · |a|^z · λ^ℝ₊(a)(Ω(1, κ) v) dκ da` of a
Fock vector `v` of `Hom(S′, T′)`, for a weight `μ` and an exponent `z`, the integral running over
`κ` in the maximal compact subgroup of `G_∞(T′)` and `a ∈ (ℂ^Φ)^×` against their Haar measures;
`λ^ℝ₊` is the real term along the line (`TauCeti.IsotropicSplitting.realLineTerm`). -/
def cone (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ∫ x, coneIntegrand W (A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0) μ z v x
    ∂((haarProb _).prod (unitsPiMultHaar (InfinitePlace E)))

end Positive

section Negative

variable
  {T₃ : ((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
  {T₄ : ((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) →
    W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
  (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
  (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)

/-- The **dual cone** `dualCone(z, v) = ∫ ∏_τ (a_τ/|a_τ|)^{2μ_τ} · |a|^z · λ^ℝ₋(a)(Ω(1, κ) v) dκ da`
of a Fock vector `v` of `Hom(S′, T′)`, for a weight `μ` and an exponent `z`, the integral running
over `κ` in the maximal compact subgroup of `G_∞(T′)` and `a ∈ (ℂ^Φ)^×` against their Haar
measures; `λ^ℝ₋` is the real dual term along the line
(`TauCeti.IsotropicSplitting.realDualLineTerm`). -/
def dualCone (μ : InfinitePlace E → ℤ) (z : ℝ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))) :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)) :=
  ∫ x, coneIntegrand W (A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0) μ z v x
    ∂((haarProb _).prod (unitsPiMultHaar (InfinitePlace E)))

end Negative

end IsotropicSplitting

end TauCeti
