/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.UnipotentPhase
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Determinant
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The mixed model of a space of maps with a split source

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs `s`
on `n` over `V₀ = (J₀, x₀)` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a
framed hermitian space of signs `s′` on `n′`. The splitting induces a splitting of the space of
maps `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`), whose adelic vectors
are adelic `n′ × n` matrices (`TauCeti.adelicUncurry`). We write `yk`, `yι` and `yl` for the
products of an adelic `n′ × n` matrix `y` with the adelic frames `x⁻¹ k`, `x⁻¹ ι x₀` and `x⁻¹ l`
of `D`. The **matrix slice** `f[X]` of `f ∈ 𝒮(Hom(V, T))` at an adelic `n′ × p` matrix `X` is the
slice of the induced splitting at the vector `x_T X`, that is the zero term of `ϱ(X kCoord x) f`.

## Main definitions

* `TauCeti.IsotropicSplitting.homSlice`: the matrix slices `f ↦ f[X]`.

## Main results

* `TauCeti.IsotropicSplitting.hasSum_apply_homSlice`: the theta expansion
  `θ(f) = ∑_{ξ ∈ M_{n′×p}(E)} θ₀(f[x_T⁻¹ ξ])`.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_swap`: the zero term of `Hom(V, T)` for the
  splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with `k`
  and `l` exchanged.
* `TauCeti.IsotropicSplitting.homSlice_dataHeisenbergRep`: the law of the matrix slices under the
  Heisenberg operators, `(ϱ(y) f)[X] = ψ(½ j · tr((yl)* ε′ (2X + yk))) · ϱ(yι) f[X + yk]`, the phase
  being the Heisenberg datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_pairWeilRep_of_smul_kVec`: if `g` acts on the
  `k`-vectors of `D` by `m` with `d = det m` and on the core vectors by `g₀` modulo `k`-vectors,
  then for the pair Weil representations of the characters `(a υ₁^p, b)` and `(a, b)`
  `(ω(g, h) f)_k = b_{n′}(d)⁻¹ |d|^{n′/2} ω₀(g₀, h) f_k`, where `b_{n′} = b υ^{-n′}` is the rank
  twist of the base change of `b`.
* `TauCeti.IsotropicSplitting.pairCharacter_mul_inv_adelicChar_of_det_eq`: the character
  identity behind it, for `det g = (d / conj d) det g₀`.
* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep`: the matrix slice `(ω(g, h) f)[X]` is the
  zero term of `ω(g, h) ϱ(h⁻¹ X kCoord x g) f`.
* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicLevi`: the Levi law of the matrix slices,
  `(ω_{a υ₁^p, b}(m(m, g₀), h) f)[X] = b_{n′}(d)⁻¹ |d|^{n′/2} ω₀(g₀, h)(f[h⁻¹ X m])`.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_pairWeilRep_adelicUnipotent`: the zero term of
  `Hom(V, T)` is invariant under the unipotent elements `n(c, z)`.
* `TauCeti.IsotropicSplitting.homSlice_pairWeilRep_adelicUnipotent`: the unipotent law of the
  matrix slices, `(ω(n(c, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) ϱ(X c* ε₀) f[X]`.

## References

Ported from `New.Space.Splitting.homSlice`, `New.Space.Splitting.homSlice_eq_slice`,
`New.Space.Splitting.hasSum_theta_homSlice`, `New.Space.Splitting.homSlice_rho`,
`New.Space.Splitting.homSource_zeroTerm_pairWeil`, `New.Space.Splitting.homSlice_levi`,
`New.Space.Splitting.homSlice_radicalElement` and the first step of
`New.Space.Splitting.symm_homSource_zeroTerm_eq_integral` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional; here `θ` is any lattice invariant form, and the measures are those of
`TauCeti.IsotropicSplitting.zeroTerm`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-! ### The matrix slices -/

section Slice

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)

/-- The **matrix slice** `f ↦ f[X]` of `Hom(V, T)` at an adelic `n′ × p` matrix `X`: the slice of
the induced splitting `TauCeti.IsotropicSplitting.homSource` at the vector `x_T X`, that is the
zero term of `ϱ(X kCoord x) f` (`TauCeti.IsotropicSplitting.homSlice_apply`). -/
def homSlice (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀) :=
  (D.homSource T).slice W μ θ θ₀ (adelicUncurry E n' p
    ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2))

/-- The matrix slice at `X` is the slice of the induced splitting at the vector `x_T X`. -/
theorem homSlice_def (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    D.homSlice T W μ θ θ₀ X = (D.homSource T).slice W μ θ θ₀ (adelicUncurry E n' p
      ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2)) :=
  (rfl)

/-- The matrix slice at `X` is the zero term of `ϱ(X kCoord x) f`. -/
theorem homSlice_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X f = (D.homSource T).zeroTerm W μ θ θ₀
      (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
        (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
          X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [homSlice_def, slice_apply, homSource_lVec]

/-- The matrix slice at `x_T⁻¹ ξ`, for a rational matrix `ξ`, is the slice of the induced
splitting at the rational vector of `ξ`. -/
theorem homSlice_inv_frame_mul_map (ξ : Matrix n' p E) :
    D.homSlice T W μ θ θ₀ (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) =
      (D.homSource T).slice W μ θ θ₀
        ((FramedHermitianSpace.standard E (n' × p)).rationalVectors (vec ξᵀ)) := by
  rw [homSlice_def, rationalVectors_standard]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, adelicUncurry_map]

variable {θ θ₀}

section Expansion

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The theta value is the sum of the theta values of the rational matrix slices**:
`θ(f) = ∑_{ξ ∈ M_{n′×p}(E)} θ₀(f[x_T⁻¹ ξ])`. Here `E` contains primitive fourth and seventh roots
of unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional
of `Hom(V₀, T)` for a right-invariant probability measure on its core quotient, and the slices are
taken against a right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem hasSum_apply_homSlice (f : W.spaceOfData (pairSigns s' s)) :
    HasSum (fun ξ : Matrix n' p E ↦ θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) (θ f) := by
  -- Wiener's bound for the slices of the induced splitting makes the theta values summable.
  have h_sum : Summable fun η : n' × p → E ↦ θ₀ ((D.homSource T).slice W μ θ θ₀
      ((FramedHermitianSpace.standard E (n' × p)).rationalVectors η) f) :=
    ((((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).summable_norm_rationalVectors W h₄ h₇
      f).mul_left ‖θ₀‖).of_norm_bounded fun _ ↦ θ₀.le_opNorm _
  -- Reindex the expansion over `n′ × p → E` by the bijection `ξ ↦ vec ξᵀ`.
  simp only [homSlice_inv_frame_mul_map]
  exact (Equiv.ofBijective _ (vec_bijective.comp (transposeAddEquiv n' p E).bijective)).hasSum_iff
    |>.2 ((D.homSource T).hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ h_sum)

include hθ h₄ h₇ hθ₀ in
/-- **Exchanging the frames commutes with inducing the splitting**: the zero term of `Hom(V, T)`
for the splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with
`k` and `l` exchanged. Here `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)`
for a right-invariant probability measure on its core quotient, and the zero terms are taken
against a right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem zeroTerm_homSource_swap :
    (D.swap.homSource T).zeroTerm W μ θ θ₀ = (D.homSource T).swap.zeroTerm W μ θ θ₀ := by
  refine (D.homSource T).swap.zeroTerm_eq_of_ι_eq W μ μ hθ h₄ h₇ hθ₀ ?_ ?_
  · rw [homSource_ι, swap_ι, homSource_ι, swap_ιCoord]
  · -- The frames are `1 ⊗ kCoordᵀ` and `J_T⁻¹ ⊗ kCoordᵀ`, orthogonal as `l` is isotropic.
    rw [swap_k, ← kCoord_def, homSource_kCoord, homSource_k, swap_lCoord, ← mul_kronecker_mul,
      ← transpose_mul, kCoord_mul_l, transpose_zero, kronecker_zero]

end Expansion

end Slice

section Law

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The Heisenberg law of the matrix slices**: for an adelic `n′ × n` matrix `y`, with
`yk = y x⁻¹ k`, `yι = y x⁻¹ ι x₀` and `yl = y x⁻¹ l`,
`(ϱ(y) f)[X] = ψ(½ j · tr((yl)* ε′ (2X + yk))) · ϱ(yι) f[X + yk]`, the phase being the Heisenberg
datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`. Here `θ` is invariant under the rational
vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite right-invariant
measure on its core quotient, and the slices are taken against a right-invariant measure `μ` on
`𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem homSlice_dataHeisenbergRep (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n Y) f) =
      adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
          (adelicUncurry E n' p
            (X + (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k))))
          (adelicUncurry E n' p (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l)) •
        W.dataHeisenbergRep (pairSigns s' s₀)
          (adelicUncurry E n' n₀ (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι))
          (D.homSlice T W μ θ θ₀
            (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k)) f) := by
  -- `y` is `l (x_T yk) + ι (yι) + k (J_T x_T yl)` in the induced splitting.
  have h_dec : adelicUncurry E n' n Y =
      (D.homSource T).lVec (adelicUncurry E n' p
          ((T.frame.1 : Matrix n' n' _) * (Y.1 * D.infiniteSplitting.k),
            (T.frame.2 : Matrix n' n' _) * (Y.2 * D.finiteSplitting.k))) +
        (D.homSource T).coreVec
          (adelicUncurry E n' n₀ (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι)) +
        (D.homSource T).kVec (adelicUncurry E n' p
          (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
              (Y.1 * D.infiniteSplitting.l),
            T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
              (Y.2 * D.finiteSplitting.l))) := by
    rw [homSource_lVec D T (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k),
      homSource_coreVec,
      homSource_kVec D T (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l),
      ← map_add, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, infiniteSplitting_k, finiteSplitting_k,
        infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_l, finiteSplitting_l]
    · exact D.eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord _ V.frame.1 V₀.frame.1 _
    · exact D.eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord _ V.frame.2 V₀.frame.2 _
  have hT := (D.homSource T).isMixedLaw_slice W μ hθ hθ₀
  rw [isMixedLaw_iff] at hT
  rw [homSlice_def, h_dec, hT]
  -- Collect the vectors `x_T X + x_T X + x_T yk = x_T (2X + yk)`.
  simp only [← map_add, Prod.mk_add_mk, ← Matrix.mul_add]
  rw [adelicHeisenbergDatum_adelicUncurry_frame_mul T _ _
      (X.1 + (X.1 + Y.1 * D.infiniteSplitting.k), X.2 + (X.2 + Y.2 * D.finiteSplitting.k))
      (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l)]
  have h_two :
      (X.1 + (X.1 + Y.1 * D.infiniteSplitting.k), X.2 + (X.2 + Y.2 * D.finiteSplitting.k)) =
        X + (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k)) :=
    Prod.ext (by simp only [Prod.fst_add]) (by simp only [Prod.snd_add])
  simp only [h_two, homSlice_def, Prod.fst_add, Prod.snd_add]

end Law

section Parabolic

open GlobalNumberFields HeckeCharacter _root_.NumberField.IsCMField
open scoped AdeleGaloisAction

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (a b : normOneAutomorphicCharacters E)

omit [DecidableEq p] in
/-- **The characters of the pair on the stabiliser of `k`**: if `det g = (d / conj d) det g₀` for an
idele `d`, then for every `h ∈ G(s′)` the character of `(a υ_1^{|p|}, b)` at `(g, h)`, divided by
`χ_𝔸((det h)^{|p|} conj(d)^{|n′|})` with `χ_𝔸 = υ |·|^{−1/2}`, is
`b_{|n′|}(d)⁻¹ · |d|^{|n′|/2}` times the character of `(a, b)` at `(g₀, h)`, where `υ_1` is the
restriction of the splitting character `υ` to the norm-one ideles and
`b_{|n′|} = b(· / conj ·) υ^{−|n′|}`. -/
theorem pairCharacter_mul_inv_adelicChar_of_det_eq {g : adelicUnitaryGroup E s}
    {g₀ : adelicUnitaryGroup E s₀} {d : IdeleGroup (𝓞 E) E}
    (hg : adelicUnitaryGroup.det E s g = ideleDivConj d * adelicUnitaryGroup.det E s₀ g₀)
    (h : adelicUnitaryGroup E s') :
    (pairCharacter s s' (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b (g, h) : ℂ) *
        (W.adelicChar (((adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p *
          (complexConj E • d) ^ Fintype.card n' : IdeleGroup (𝓞 E) E) :
            IdeleClassGroup (𝓞 E) E) : ℂ)⁻¹ =
      ((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n') d : ℂ)⁻¹ *
        (√((ideleNorm d : NNReal) : ℝ) : ℂ) ^ Fintype.card n' *
          (pairCharacter s₀ s' a b (g₀, h) : ℂ) := by
  have hNh : ideleNorm (adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) = 1 := by
    rw [← ideleNorm_ideleNormMap (K := maximalRealSubfield E),
      mem_normOneIdeles_iff.mp (adelicUnitaryGroup.det E s' h).property, map_one]
  have hχh : (W.adelicChar ((adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) :
      IdeleClassGroup (𝓞 E) E) : ℂ) = W.υ (adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) := by
    rw [adelicChar_apply, ideleClassNorm_mk, hNh]
    simp
  -- `|d|^{−1/2} = (√|d|)⁻¹`.
  have hpos : 0 < ((ideleNorm d : NNReal) : ℝ) := by
    simp
  have hsqrt : (((ideleNorm d : NNReal) : ℝ) : ℂ) ^ (-(2⁻¹ : ℂ)) =
      ((√((ideleNorm d : NNReal) : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos.le]
    norm_num
  have hsqrt₀ : ((√((ideleNorm d : NNReal) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hχd : (W.adelicChar (complexConj E • (d : IdeleClassGroup (𝓞 E) E)) : ℂ) =
      (W.υ d : ℂ)⁻¹ * ((√((ideleNorm d : NNReal) : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [adelicChar_apply, W.isSplitting.apply_conj, ideleClass_smul_mk, ideleClassNorm_mk,
      ideleNorm_smul, Units.val_inv_eq_inv_val, hsqrt]
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, ← ideleClass_smul_mk,
    pairCharacter_apply, pairCharacter_apply, hg]
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hχh, hχd,
    ← ofNormOneHom_apply_mk, Subgroup.coe_mul, SubgroupClass.coe_pow,
    _root_.mul_apply, _root_.pow_apply, _root_.inv_apply,
    normOneAutomorphicRestriction_apply, Units.val_inv_eq_inv_val]
  field_simp
  rw [← mul_pow]
  field_simp

include hθ h₄ h₇ hθ₀ in
/-- **The zero term of `Hom(V, T)` under the stabiliser of `k`**: if `g ∈ G(s)` maps the adelic
frame `k` to `k m`, that is `g (x⁻¹ k v) = x⁻¹ k (m v)` for all `v`, with `m ∈ GL_p(𝔸)`, and acts
on the core modulo `k` by `g₀`, then for every `h ∈ G(s′)`
`ev(ω_{a υ_1^{|p|}, b}(g, h) f) = b_{|n′|}(d)⁻¹ · |d|^{|n′|/2} · ω_{a,b}(g₀, h) ev(f)`,
where `ev` is the zero term of the induced splitting of `Hom(V, T)`, `d` is the idele
`(det m_∞, det m_f)`, `υ_1` is the restriction of the splitting character `υ` to the norm-one
ideles and `b_{|n′|} = b(· / conj ·) υ^{−|n′|}`. Here `θ` is invariant under the rational vectors
of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite right-invariant measure
on its core quotient, `μ` is a right-invariant measure on `𝔸^{n′ × p} / E^{n′ × p}` and `E`
contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_homSource_pairWeilRep_of_smul_kVec {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} {g₀ : adelicUnitaryGroup E s₀}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (hcore : ∀ w, ∃ c, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec c)
    (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)) :
    (D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇ (g, h) f) =
      (((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') •
        W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) ((D.homSource T).zeroTerm W μ θ θ₀ f) := by
  set d := IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2) with hd
  -- `x ↦ h x g⁻¹` maps the frame `k` of the induced splitting to `k M`, with
  -- `det M = (det h)^{|p|} conj(d)^{|n′|}`.
  obtain ⟨M, hkH, hdet₁, hdet₂⟩ := D.exists_onHom_smul_homSource_kVec T hk h
  rw [pairWeilRep_apply, map_smul, (D.homSource T).zeroTerm_dataWeilRep_of_smul_kVec W μ hθ h₄ h₇
    hθ₀ hkH (fun w ↦ D.onHom_smul_homSource_coreVec T hcore h w), pairWeilRep_apply, smul_smul,
    smul_smul]
  congr 1
  have harg : IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2) =
      (adelicUnitaryGroup.det E s' h : IdeleGroup (𝓞 E) E) ^ Fintype.card p *
        (complexConj E • d) ^ Fintype.card n' := by
    rw [hdet₁, hdet₂, hd, adelicUnitaryGroup.coe_det]
    simp only [map_mul, map_pow, ofInfiniteIdele_star, ofFiniteIdele_star, smul_mul', mul_pow]
    ac_rfl
  rw [← QuotientGroup.mk_mul, harg, ← QuotientGroup.mk_mul, ← hd]
  exact pairCharacter_mul_inv_adelicChar_of_det_eq W a b (D.det_eq_of_smul_kVec hk hcore) h

omit [μ.IsAddRightInvariant] in
/-- **The matrix slices of a translate**: for `(g, h) ∈ G(s) × G(s′)`, the matrix slice
`(ω_{a,b}(g, h) f)[X]` is the zero term of the induced splitting of `Hom(V, T)` at
`ω_{a,b}(g, h) ϱ(h⁻¹ X kCoord x g) f`. -/
theorem homSlice_pairWeilRep (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) =
      (D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s' a b h₄ h₇ (g, h)
        (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)) *
              ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)) *
              ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _))) f)) := by
  -- `x ↦ h x g⁻¹` maps `h⁻¹ X kCoord x g` to `X kCoord x`.
  have hY : adelicUncurry E n' n
      (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) =
      adelicUnitaryGroup.onHom E s s' (g, h) • adelicUncurry E n' n
        ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
            X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)) *
            ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _),
          (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
            X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)) *
            ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _)) := by
    rw [adelicUnitaryGroup.onHom_smul_adelicUncurry]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] <;>
      simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [homSlice_apply, hY, pairWeilRep_apply, pairWeilRep_apply]
  simp only [map_smul, ← dataWeilRep_dataHeisenbergRep]

include hθ h₄ h₇ hθ₀ in
/-- **The Levi law of the matrix slices of `Hom(V, T)`**: for the adelic Levi element `m(m, g₀)`
and `h ∈ G(s′)`, `(ω_{a υ_1^{|p|}, b}(m(m, g₀), h) f)[X]` is
`b_{|n′|}(d)⁻¹ · |d|^{|n′|/2} · ω_{a,b}(g₀, h)(f[h⁻¹ X m])`, where `d` is the idele
`(det m_∞, det m_f)`, `υ_1` is the restriction of the splitting character `υ` to the norm-one
ideles and `b_{|n′|} = b(· / conj ·) υ^{−|n′|}`. Here `θ` is invariant under
the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite
right-invariant measure on its core quotient, `μ` is a right-invariant measure on
`𝔸^{n′ × p} / E^{n′ × p}` and `E` contains primitive fourth and seventh roots of unity. -/
theorem homSlice_pairWeilRep_adelicLevi (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (g₀ : adelicUnitaryGroup E s₀) (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) b h₄ h₇
        (D.adelicLevi (m, g₀), h) f) =
      (((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n')
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det m.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n') •
        W.pairWeilRep s₀ s' a b h₄ h₇ (g₀, h) (D.homSlice T W μ θ θ₀
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              X.1 * (m.1 : Matrix p p _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              X.2 * (m.2 : Matrix p p _)) f) := by
  -- In each component, `kCoord x m(m, g₀) = m kCoord x`.
  have h₁ : D.kCoord.map (algebraMap E _) * ((V.frame.1 : Matrix n n (InfiniteAdeleRing E)) *
      ((D.adelicLevi (m, g₀) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _)) =
      (m.1 : Matrix p p _) * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)) := by
    rw [← Matrix.mul_assoc, ← infiniteSplitting_kCoord, adelicLevi_fst, kCoord_mul_levi]
  have h₂ : D.kCoord.map (algebraMap E _) * ((V.frame.2 : Matrix n n 𝔸ᶠ[E]) *
      ((D.adelicLevi (m, g₀) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _)) =
      (m.2 : Matrix p p _) * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)) := by
    rw [← Matrix.mul_assoc, ← finiteSplitting_kCoord, adelicLevi_snd, kCoord_mul_levi]
  rw [homSlice_pairWeilRep, zeroTerm_homSource_pairWeilRep_of_smul_kVec D T W μ hθ h₄ h₇ hθ₀ a b
      (m := m) (g₀ := g₀) (fun v ↦ D.adelicLevi_smul_kVec (m, g₀) v)
      (fun w ↦ ⟨0, by rw [adelicLevi_smul_coreVec, map_zero, add_zero]⟩),
    homSlice_apply]
  simp only [Matrix.mul_assoc, h₁, h₂]

include hθ h₄ h₇ hθ₀ in
/-- **The zero term of `Hom(V, T)` is invariant under the unipotent elements**: for the adelic
unipotent element `n(c, z)` of `D` (for the element `j` of the Weil data),
`ev(ω_{a,b}(n(c, z), 1) f) = ev(f)`, where `ev` is the zero term of the induced splitting of
`Hom(V, T)`. Here `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta
functional of `Hom(V₀, T)` for a finite right-invariant measure on its core quotient, `μ` is a
right-invariant measure on `𝔸^{n′ × p} / E^{n′ × p}` and `E` contains primitive fourth and seventh
roots of unity. -/
theorem zeroTerm_homSource_pairWeilRep_adelicUnipotent
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.homSource T).zeroTerm W μ θ θ₀ (W.pairWeilRep s s' a b h₄ h₇
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero)
          (by simpa using W.star_j) c z, 1) f) =
      (D.homSource T).zeroTerm W μ θ θ₀ f := by
  -- `n(c, z)` fixes `k` and has core block `1`, so the law of 6.9 (b) applies with `m = 1`.
  rw [← div_mul_cancel a (normOneAutomorphicRestriction W.υ ^ Fintype.card p),
    zeroTerm_homSource_pairWeilRep_of_smul_kVec D T W μ hθ h₄ h₇ hθ₀ _ b (m := 1) (g₀ := 1)
      (fun v ↦ by simp [Prod.adelicMulVec_apply])
      (fun w ↦ ⟨_, by rw [adelicUnipotent_smul_coreVec, one_smul]⟩)]
  simp [Prod.mk_one_one]

include hθ h₄ h₇ hθ₀ in
/-- **The unipotent law of the matrix slices of `Hom(V, T)`**: for the adelic unipotent element
`n(c, z)` of `D` (for the element `j` of the Weil data),
`(ω_{a,b}(n(c, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) · ϱ(X c* ε₀) f[X]`, where `ψ` is the standard
character `ψ_∞ ψ_f` of the adeles, `ε′ = diag(s′)` and `ε₀ = diag(s₀)` at the infinite places and
`ε′ = ε₀ = 1` at the finite places. Here `θ` is invariant under the rational vectors of
`Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite right-invariant measure on its
core quotient, `μ` is a right-invariant measure on `𝔸^{n′ × p} / E^{n′ × p}` and `E` contains
primitive fourth and seventh roots of unity. -/
theorem homSlice_pairWeilRep_adelicUnipotent
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero)
          (by simpa using W.star_j) c z, 1) f) =
      ((infiniteAdeleAddChar E (⅟2 * (z.1 * (X.1ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E (⅟2 * (z.2 * (X.2ᴴ * X.2)).trace) : ℂ)) •
        W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          (X.1 * c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), X.2 * c.2ᴴ))
          (D.homSlice T W μ θ θ₀ X f) := by
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) := by
    simpa using W.star_j
  -- The zero term is the matrix slice at `0`.
  have h_zero : ∀ F, (D.homSource T).zeroTerm W μ θ θ₀ F = D.homSlice T W μ θ θ₀ 0 F := fun F ↦ by
    rw [homSlice_apply, Prod.fst_zero, Prod.snd_zero, Matrix.zero_mul, Matrix.zero_mul,
      Prod.mk_zero_zero, map_zero, HeisenbergDatum.Representation.zero_apply]
  rw [homSlice_pairWeilRep, zeroTerm_homSource_pairWeilRep_adelicUnipotent D T W μ hθ h₄ h₇ hθ₀,
    h_zero]
  simp only [OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one,
    Matrix.one_mul, ← infiniteSplitting_kCoord, ← finiteSplitting_kCoord, adelicUnipotent_fst,
    adelicUnipotent_snd]
  rw [homSlice_dataHeisenbergRep D T W μ hθ hθ₀, zero_add, zero_add,
    adelicHeisenbergDatum_pairSigns_one_adelicUncurry]
  -- Reduce the projections of the pairs `(y k, y_f k)` and `(y l, y_f l)`.
  dsimp only
  -- The phase is that of the unipotent translate `y = X kCoord n(c, z)` of `X kCoord`, with the
  -- unit `j` of the unipotent element equal to the `j` of the Weil data.
  have hψ₁ := D.infiniteSplitting.map_trace_unipotent_slice
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (infiniteAdeleAddChar E)
    infiniteAdeleAddChar_star (isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ star_intCast ((s' i : ℤ)))) X.1 c.1 z.1
  have hψ₂ := D.finiteSplitting.map_trace_unipotent_slice
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (finiteAdeleAddChar E)
    finiteAdeleAddChar_star isHermitian_one X.2 c.2 z.2
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, Matrix.mul_one] at hψ₁ hψ₂
  -- `ψ(j/2 · t) = ψ(j · ⅟2 · t)`, with `⅟2` the image of `2⁻¹ ∈ E`.
  have h_half (R : Type) [CommRing R] [Algebra E R] [Invertible (2 : R)] :
      algebraMap E R (W.j / 2) = algebraMap E R W.j * ⅟2 := by
    rw [div_eq_mul_inv, map_mul, invOf_eq_right_inv (a := (2 : R)) (b := algebraMap E R 2⁻¹)
      (by rw [← map_ofNat (algebraMap E R) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one])]
  rw [h_half (InfiniteAdeleRing E), h_half 𝔸ᶠ[E], hψ₁, hψ₂]
  -- `y k = X` and `y ι = X c* ε₀`.
  simp only [Matrix.mul_assoc, Matrix.mul_add, unipotent_mul_k, unipotent_mul_ι, kCoord_mul_k,
    kCoord_mul_ι, kCoord_mul_k_mul, Matrix.mul_one, zero_add]

end Parabolic

end IsotropicSplitting

end TauCeti
