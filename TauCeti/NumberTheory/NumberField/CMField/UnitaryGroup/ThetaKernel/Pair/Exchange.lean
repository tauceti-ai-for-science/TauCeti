/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.FiniteData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.PartialLValue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTameSemilocal
public import TauCeti.NumberTheory.ThetaLift.StandardData.Tame

/-!
# The exchange identity and the equal-rank ratio of theta integrals

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, and let `ν` be a split tame character
of weight `μ` with tame part `ψ` on a finite set `S` of finite places
(`TauCeti.CMType.IsSplitTame`). Write `E_S = ∏_{v ∈ S} E_v`, `𝒪_S = ∏_{v ∈ S} 𝒪_v` and `χ` for the
integral character `t ↦ ν(t / conj t)` of `𝒪_S`
(`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`), which is `0` off the units
of `𝒪_S`. For an integral `b × (b ⊕ a)` matrix `z` over `𝒪_S`:

* the **standard row datum** (`TauCeti.CMType.IsSplitTame.standardRowDatum`) is the function
  `x ↦ χ(det (z; x))⁻¹` of the `a × (b ⊕ a)` matrices over `E_S`, extended by `0` off integral
  matrices;
* the **standard column datum** (`TauCeti.CMType.IsSplitTame.standardColDatum`) is the function
  `y ↦ χ(det (z y))⁻¹` of the `(b ⊕ a) × b` matrices over `E_S`, extended by `0` off integral
  matrices;
* the **determinant datum** (`TauCeti.CMType.IsSplitTame.determinantDatum`) is the function
  `x ↦ χ(det x)⁻¹` of the `n × n` matrices over `E_S`, extended by `0` off integral matrices.

Let `X` be a hermitian space with index set `b ⊕ a`, `V` one with index set `a` and `U` one with
index set `b`. The **exchange identity on standard data**
(`TauCeti.WeilData.RowColExchangeIdentity`) for Fock vectors `v`, `y` of the real coordinates of
`Hom(X, V)` and `Hom(X, U)` and a function `ℓ` of the split tame characters of weight `μ` holds if
`v` and `y` have finite moments and there is a real `C` such that every split tame character `ν`
of weight `μ` has a complex number `c` with

  `C |c|² = L_*(S, ν, #a − ⌊#(b ⊕ a) / 2⌋) ℓ(ν)` and
  `I_large(v, row datum of z) = c · I_small(y, column datum of z)` for every integral `z`,

where `L_*` is the product of partial L-values
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOnePartialLValueProdInt`) and `I_large`,
`I_small` are the theta integrals `TauCeti.WeilData.thetaLarge`, `TauCeti.WeilData.thetaSmall`.

For a hermitian space `X` with index set `n` and a Fock vector `v` of the real coordinates of
`Hom(X, X)`, the **equal-rank ratio** (`TauCeti.WeilData.equalRankThetaRatio`) is

  `r_X(ν, v) = |I_large(X, X; v, determinant datum)(1)|² / L_*(S, ν, ⌊#n / 2⌋)`.

The theta integrals are taken for a bounded form `θ` invariant under the rational vectors and a
measure on the adelic unitary group, and `L_*` for a family `ϖ` of elements of the completions,
meant to be uniformizers; these are parameters of the definitions.

## Main definitions

* `TauCeti.CMType.IsSplitTame.standardRowDatum`, `TauCeti.CMType.IsSplitTame.standardColDatum`,
  `TauCeti.CMType.IsSplitTame.determinantDatum`: the standard data of a split tame character.
* `TauCeti.WeilData.RowColExchangeIdentity`: the exchange identity on standard data.
* `TauCeti.WeilData.equalRankThetaRatio`: the equal-rank ratio.

## References

Adapted from `New.Exchange.RowColExchangeIdentity` and `New.Exchange.equalRankThetaRatio` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the split tame characters are bundled
and the standard data are `New.stdRowDatum` and `New.stdColDatum` of
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean`, ordered by a splitting `σ : b ⊕ a ≃ n`; here the
character is unbundled, the index set of `X` is `b ⊕ a` itself, the standard data are
`Subring.standardRowDatum` and `Subring.standardColDatum` over `𝒪_S`, and the theta form, the
measures and the uniformizers are parameters.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

namespace CMType.IsSplitTame

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {μ : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
  {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν)
  {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n]

/-- The set of places of a split tame character contains no place together with its conjugate:
`e_S · conj e_S = 0`. -/
theorem indicatorOne_mul_star_eq_zero (h : Φ.IsSplitTame μ ψ ν) :
    indicatorOne (K := E) (S : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) (S : Set (HeightOneSpectrum (𝓞 E)))) = 0 :=
  indicatorOne_mul_star_eq_zero_iff.2 h.conjPlace_notMem

/-- The **standard row datum** of a split tame character `ν` at an integral `b × (b ⊕ a)` matrix
`z` over `𝒪_S = ∏_{v ∈ S} 𝒪_v`: the function `x ↦ χ(det (z; x))⁻¹` of the entries of the
`a × (b ⊕ a)` matrices `x` over `E_S`, `0` unless `x` is integral, for the integral character
`χ` of `ν` at `S`. -/
def standardRowDatum (z : Matrix b (b ⊕ a) (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    LocallyConstant.compactlySupported ℂ
      (a × (b ⊕ a) → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardRowSchwartzBruhat
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (semilocalIntegerCharacter S.finite_toSet ν) h.isLocallyConstant_semilocalIntegerCharacter z

/-- The **standard column datum** of a split tame character `ν` at an integral `b × (b ⊕ a)`
matrix `z` over `𝒪_S = ∏_{v ∈ S} 𝒪_v`: the function `y ↦ χ(det (z y))⁻¹` of the entries of the
`(b ⊕ a) × b` matrices `y` over `E_S`, `0` unless `y` is integral, for the integral character
`χ` of `ν` at `S`. -/
def standardColDatum (z : Matrix b (b ⊕ a) (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    LocallyConstant.compactlySupported ℂ
      ((b ⊕ a) × b → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).standardColSchwartzBruhat
    (readsAt_restrictAt S.finite_toSet).isOpen (readsAt_restrictAt S.finite_toSet).isCompact
    (semilocalIntegerCharacter S.finite_toSet ν) h.isLocallyConstant_semilocalIntegerCharacter z

variable (n) in
/-- The **determinant datum** of a split tame character `ν`: the function `x ↦ χ(det x)⁻¹` of the
entries of the `n × n` matrices `x` over `E_S`, `0` unless `x` is integral, for the integral
character `χ` of `ν` at `S`. -/
def determinantDatum :
    LocallyConstant.compactlySupported ℂ
      (n × n → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ :=
  LocallyConstant.compactlySupported.congrLeftₗ ℂ ℂ
    (Homeomorph.piCongrLeft ((Equiv.sumEmpty n Empty).prodCongr (Equiv.refl n)))
    (h.standardColDatum (a := Empty) (Matrix.fromCols 1 0))

/-- The determinant datum at an integral matrix `x` over `𝒪_S` is `χ(det x)⁻¹`. -/
theorem determinantDatum_apply
    (x : Matrix n n (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))) :
    (h.determinantDatum n : LocallyConstant
        (n × n → ∀ v : (S : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ)
      (fun p ↦ (x p.1 p.2).val) = (semilocalIntegerCharacter S.finite_toSet ν x.det)⁻¹ := by
  rw [determinantDatum, LocallyConstant.compactlySupported.congrLeftₗ_apply, standardColDatum,
    Subring.standardColSchwartzBruhat_apply]
  have hx : (Matrix.of fun i j ↦ ((Homeomorph.piCongrLeft
      ((Equiv.sumEmpty n Empty).prodCongr (Equiv.refl n))).symm
        (fun p : n × n ↦ (x p.1 p.2).val) (i, j))) =
      (Matrix.fromRows x (0 : Matrix Empty n _)).map Subtype.val := by
    ext (i | i) j
    · -- `Homeomorph.piCongrLeft` reads the entry at `(i, j)` as the entry of `x` at `(i, j)`
      rfl
    · exact i.elim
  rw [hx, Subring.standardColDatum_map, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

end CMType.IsSplitTame

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)

open ReproducingModel

/-- The **exchange identity on standard data** for hermitian spaces `X` (index set `b ⊕ a`), `V`
(index set `a`) and `U` (index set `b`), Fock vectors `v` and `y` of the real coordinates of
`Hom(X, V)` and `Hom(X, U)`, and a function `ℓ` of the characters of the norm-one ideles: `v` and
`y` have finite moments, and there is a real `C` such that every split tame character `ν` of
weight `μ`, with tame part `ψ` on `S`, has a complex number `c` with
`C |c|² = L_*(S, ν, #a - ⌊#(b ⊕ a) / 2⌋) ℓ(ν)` and
`I_large(v, row datum of z) = c · I_small(y, column datum of z)` for every integral
`b × (b ⊕ a)` matrix `z` over `∏_{v ∈ S} 𝒪_v`. Here `L_*(S, ν, e)` is computed with the family
`ϖ`, and the theta integrals with the forms `θ_V`, `θ_U` and the measures `μ_V`, `μ_U`. -/
def RowColExchangeIdentity {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {s : b ⊕ a → ℤˣ} {t : a → ℤˣ} {u : b → ℤˣ} {X : FramedHermitianSpace E s}
    {V : FramedHermitianSpace E t} {U : FramedHermitianSpace E u}
    {θV : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθV : IsLatticeInvariant (X.hom V).rationalVectors θV)
    [MeasurableSpace (adelicUnitaryGroup E t)] (μV : Measure (adelicUnitaryGroup E t))
    {θU : W.spaceOfData (pairSigns u s) →L[ℂ] ℂ}
    (hθU : IsLatticeInvariant (X.hom U).rationalVectors θU)
    [MeasurableSpace (adelicUnitaryGroup E u)] (μU : Measure (adelicUnitaryGroup E u))
    (μ : InfinitePlace E → ℤ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns u s)))
    (ℓ : (normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) → ℝ) : Prop :=
  Fock.HasFiniteMoments v ∧ Fock.HasFiniteMoments y ∧
    ∃ C : ℝ, ∀ (S : Finset (HeightOneSpectrum (𝓞 E)))
      (ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle)
      (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle) (h : Φ.IsSplitTame μ ψ ν),
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 = normOnePartialLValueProdInt h.automorphicCharacter ϖ S
          ((Fintype.card a : ℤ) - (Fintype.card (b ⊕ a) / 2 : ℕ)) * ℓ ν ∧
        ∀ z : Matrix b (b ⊕ a) (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))),
          W.thetaLarge h₄ h₇ h.automorphicCharacter S.finite_toSet h.indicatorOne_mul_star_eq_zero
              hθV μV v (h.standardRowDatum z) =
            c • W.thetaSmall h₄ h₇ h.automorphicCharacter S.finite_toSet
              h.indicatorOne_mul_star_eq_zero hθU μU y (h.standardColDatum z)

/-- The **equal-rank ratio** `r_X(ν, v)` of a hermitian space `X` with index set `n` at a Fock
vector `v` of the real coordinates of `Hom(X, X)`, for a split tame character `ν` with tame part
`ψ` on `S`: `|I_large(X, X; v, determinant datum)(1)|² / L_*(S, ν, ⌊#n / 2⌋)`. Here `L_*` is
computed with the family `ϖ`, and the theta integral with the form `θ` and the measure `μ_X`. -/
def equalRankThetaRatio {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {X : FramedHermitianSpace E s} {θ : W.spaceOfData (pairSigns s s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (X.hom X).rationalVectors θ)
    [MeasurableSpace (adelicUnitaryGroup E s)] (μX : Measure (adelicUnitaryGroup E s))
    {μ : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (w : S) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.IsSplitTame μ ψ ν)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s s))) : ℝ :=
  ‖W.thetaLarge h₄ h₇ h.automorphicCharacter S.finite_toSet h.indicatorOne_mul_star_eq_zero hθ μX v
      (h.determinantDatum n) 1‖ ^ 2 /
    normOnePartialLValueProd h.automorphicCharacter ϖ S (Fintype.card n / 2)

end WeilData

end TauCeti
