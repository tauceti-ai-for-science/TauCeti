/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SameSection
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.SectionSums
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Matched data form same-section pairs

Let `O` be an open and compact subring of a Hausdorff topological ring `A`, as the integers of a
finite product of nonarchimedean local fields, and `χ` a character of `A` whose restriction to `O`
is locally constant, as a tame character is. Matched data `(Φ, Ψ)` over `O`
(`Subring.AreMatrixPartners`) with `Ψ` locally constant form a same-section pair
(`Subring.AreMatrixPartners.mem_sameSectionPairs`): `Φ` is locally constant too, both have
compact support in the primitive matrices, and main's identity of section sums
(`Subring.AreMatrixPartners.frameSection_transpose_toRows₂_inv_eq_det_mul_frameSection_toCols₁`)
is the identity of local sections, each sum having at most one nonzero term.

## Main results

* `Matrix.subsingleton_support_mul_apply_mul`: a weighted coset sum of a datum supported on
  primitive matrices has at most one nonzero term.
* `Subring.AreMatrixPartners.isLocallyConstant_row`: the row datum matched to a locally constant
  column datum is locally constant.
* `Subring.AreMatrixPartners.mem_sameSectionPairs`: matched data are a same-section pair.

## Formalization source

Ported from `New.AreMatched.isLocallyConstant_comp_transpose` and
`New.AreMatched.mem_sameSectionPairs` in `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6`, `src/New/Determinant/Exchange/MatchingPartners.lean`, Apache 2.0, which descends
from `lsernau/grh-lean`. There the character is tame; here only the local constancy of its
restriction to `O` is used.
-/

public section

open Matrix
open TauCeti (unimodularFrames mem_unimodularFrames_iff isClopen_image_map_unimodularFrames
  sameSectionPairs mem_sameSectionPairs_iff)

/-- The units of a topological commutative monoid are open if some multiplicative character with
values in a nontrivial monoid with zero is locally constant: they are where it is nonzero. -/
theorem MulChar.isOpen_setOf_isUnit {R R' : Type*} [CommMonoid R] [TopologicalSpace R]
    [CommMonoidWithZero R'] [Nontrivial R'] {χ : MulChar R R'} (hχ : IsLocallyConstant χ) :
    IsOpen {u : R | IsUnit u} := by
  convert hχ {0}ᶜ using 1
  ext u
  by_cases hu : IsUnit u
  · simp [hu, (hu.map χ).ne_zero]
  · simpa [χ.map_nonunit hu]

namespace Matrix

variable {A m n : Type*} [CommRing A] [Fintype m] [Fintype n] [DecidableEq n]

/-- If `φ` vanishes off the primitive matrices, the images of unimodular frames over `O`, then for
representatives `r` of `GL n A ⧸ GL n O` at most one coset `q` has a nonzero term
`w (r q) * φ (X * r q)`. -/
theorem subsingleton_support_mul_apply_mul {O : Subring A} {C : Type*} [MulZeroClass C]
    {r : GL n A ⧸ (GeneralLinearGroup.map (n := n) O.subtype).range → GL n A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q) (w : GL n A → C) {φ : Matrix m n A → C}
    (hφ : ∀ Z, φ Z ≠ 0 → Z ∈ (fun U : Matrix m n O ↦ U.map O.subtype) '' unimodularFrames O m n)
    (X : Matrix m n A) :
    (Function.support fun q ↦ w (r q) * φ (X * (r q).val)).Subsingleton := by
  intro q hq q' hq'
  obtain ⟨U, hU, hUq⟩ := hφ _ (right_ne_zero_of_mul hq)
  obtain ⟨U', hU', hUq'⟩ := hφ _ (right_ne_zero_of_mul hq')
  -- Both `X r q` and `X r q'` are primitive, so `r q` and `r q'` lie in one coset.
  have h := (TauCeti.exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk O.subtype_injective hU
    hUq.symm).mp ⟨U', hU', hUq'.symm⟩
  rw [hr, hr] at h
  exact h.symm

/-- If the units of a topological commutative ring `R` are open, then the matrices that are the
last rows of the inverse of an invertible matrix form an open set: near such rows `X`, the matrix
with first rows those of the inverse and last rows `X'` stays invertible. -/
theorem isOpen_setOf_exists_toRows₂_inv_eq {R a b : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (hU : IsOpen {u : R | IsUnit u}) :
    IsOpen {X : Matrix a (b ⊕ a) R | ∃ g : GL (b ⊕ a) R, g⁻¹.val.toRows₂ = X} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨g, rfl⟩
  let M (X : Matrix a (b ⊕ a) R) : Matrix (b ⊕ a) (b ⊕ a) R := fromRows g⁻¹.val.toRows₁ X
  have hM : Continuous M := continuous_matrix fun i j ↦ by
    cases i <;> simp only [M, fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop
  have hdet : {X | IsUnit (M X).det} ∈ nhds g⁻¹.val.toRows₂ := by
    have h₀ : M g⁻¹.val.toRows₂ = g⁻¹.val := fromRows_toRows _
    refine (hU.preimage hM.matrix_det).mem_nhds ?_
    rw [Set.mem_preimage, h₀]
    exact isUnit_det_of_left_inverse g.mul_inv
  filter_upwards [hdet] with X hX
  exact ⟨(nonsingInvUnit (M X) hX)⁻¹, by simp [M, nonsingInvUnit]⟩

omit [Fintype n] [DecidableEq n] in
/-- Over an open and compact subring `O` with open units of a Hausdorff topological ring, the
primitive matrices, the images of unimodular frames over `O`, form a compact set. -/
theorem isCompact_image_map_unimodularFrames [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] {O : Subring A} (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
    (hU : IsOpen {u : O | IsUnit u}) [Finite n] [DecidableEq n] :
    IsCompact ((fun U : Matrix m n O ↦ U.map O.subtype) '' unimodularFrames O m n) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  -- A closed subset of the compact image of all integral matrices.
  exact (isCompact_univ.image (continuous_id.matrix_map continuous_subtypeVal)).of_isClosed_subset
    (isClopen_image_map_unimodularFrames hOo hOc hU).isClosed
    (Set.image_mono (Set.subset_univ _))

end Matrix

namespace Subring.AreMatrixPartners

variable {A a b : Type*} [CommRing A] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {O : Subring A} {χ : MulChar A ℂ} {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ}

/-- The transpose of a matrix where the row datum of matched data is nonzero is primitive. -/
theorem transpose_mem_image_map_of_row_ne_zero (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    {x : Matrix a (b ⊕ a) A} (hx : Φ x ≠ 0) :
    xᵀ ∈ (fun U : Matrix (b ⊕ a) a O ↦ U.map O.subtype) '' unimodularFrames O (b ⊕ a) a := by
  obtain ⟨g, rfl⟩ := h.row_support x hx
  refine ⟨g⁻¹.val.toRows₂ᵀ, mem_unimodularFrames_iff.mpr ⟨g.val.toCols₂ᵀ, ?_⟩, ?_⟩
  · -- `toRows₂` and `toCols₂` restrict the identity `g⁻¹ g = 1` along `Sum.inr`.
    have hg : g⁻¹.val.toRows₂ * g.val.toCols₂ = 1 :=
      submatrix_mul_submatrix_eq_one Sum.inr_injective (Units.inv_mul g)
    rw [← transpose_mul, hg, transpose_one]
  · simp [transpose_map]

/-- A matrix where the column datum of matched data is nonzero is primitive. -/
theorem mem_image_map_of_col_ne_zero (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    {y : Matrix (b ⊕ a) b A} (hy : Ψ y ≠ 0) :
    y ∈ (fun U : Matrix (b ⊕ a) b O ↦ U.map O.subtype) '' unimodularFrames O (b ⊕ a) b := by
  obtain ⟨g, rfl⟩ := h.col_support y hy
  exact ⟨g.val.toCols₁, mem_unimodularFrames_iff.mpr
    ⟨g⁻¹.val.toRows₁, GeneralLinearGroup.toRows₁_coe_inv_mul_toCols₁ g⟩, rfl⟩

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- Let `O` be an open and compact subring of `A` and `χ` a character of `A` whose restriction to
`O` is locally constant. If `Φ` and `Ψ` are matched over `O` and `Ψ` is locally constant, then `Φ`
is locally constant. -/
theorem isLocallyConstant_row (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
    (hχ : IsLocallyConstant (χ.domRestrict O)) (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant Φ := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hOc
  -- `Φ` at the last rows `F g` of `g⁻¹`, for `g ∈ GL (b ⊕ a) O`, is the locally constant `G g`.
  let F (g : GL (b ⊕ a) O) : Matrix a (b ⊕ a) A := g⁻¹.val.toRows₂.map O.subtype
  have hF : Continuous F :=
    ((Continuous.matrix_submatrix Units.continuous_coe_inv _ _).matrix_map continuous_subtypeVal)
  let G (g : GL (b ⊕ a) O) : ℂ := χ.domRestrict O g.val.det * Ψ (g.val.toCols₁.map O.subtype)
  have hG : IsLocallyConstant G :=
    (hχ.comp_continuous Units.continuous_val.matrix_det).mul (hΨ.comp_continuous
      ((Continuous.matrix_submatrix Units.continuous_val _ _).matrix_map continuous_subtypeVal))
  -- The range of `F` is open, as the image of an open set of integral matrices.
  have hC : IsOpen (Set.range F) := by
    have hrange : Set.range F = (fun X : Matrix a (b ⊕ a) O ↦ X.map O.subtype) ''
        {X | ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂ = X} := by
      ext x
      simp [F, eq_comm]
    rw [hrange]
    exact (hOo.isOpenEmbedding_subtypeVal.matrix_map).isOpenMap _
      (isOpen_setOf_exists_toRows₂_inv_eq (MulChar.isOpen_setOf_isUnit hχ))
  -- The points with value outside `s` form the compact image of `G⁻¹ sᶜ`; off the range of `F`
  -- the row datum vanishes.
  intro s
  have hD : IsClosed (F '' (G ⁻¹' sᶜ)) := by
    rw [Set.preimage_compl]
    exact ((hG s).isClosed_compl.isCompact.image hF).isClosed
  -- `F g` and `G g` unfold to the two sides of the matching identity at `g`.
  have hΦG (g) : Φ (F g) = G g := h.apply_toRows₂_inv_eq g
  have hD' : F '' (G ⁻¹' sᶜ) = Set.range F ∩ Φ ⁻¹' sᶜ := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, by simpa only [Set.mem_preimage, hΦG] using hg⟩
    · rintro ⟨⟨g, rfl⟩, hg⟩
      exact ⟨g, by simpa only [Set.mem_preimage, hΦG] using hg, rfl⟩
  have h_off (x) (hx : x ∉ Set.range F) : Φ x = 0 :=
    Classical.byContradiction fun hne ↦ hx (h.row_support x hne)
  have hpre : Φ ⁻¹' s = (Set.range F ∪ {_x | (0 : ℂ) ∈ s}) \ F '' (G ⁻¹' sᶜ) := by
    rw [hD']
    ext x
    by_cases hx : x ∈ Set.range F
    · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_union]
      tauto
    · simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_union, h_off x hx]
      tauto
  rw [hpre]
  exact (hC.union isOpen_const).sdiff hD

/-- Let `O` be an open and compact subring of `A` and `χ` a character of `A` whose restriction to
`O` is locally constant, as for a tame character of a finite product of nonarchimedean local
fields. If `Φ` and `Ψ` are matched over `O` and `Ψ` is locally constant, then `(Φ, Ψ)` is a
same-section pair, for any representatives `r` of `GL a A ⧸ GL a O` and `s` of
`GL b A ⧸ GL b O`. -/
theorem mem_sameSectionPairs (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
    (hχ : IsLocallyConstant (χ.domRestrict O)) (h : O.AreMatrixPartners (χ.domRestrict O) Φ Ψ)
    (hΨ : IsLocallyConstant Ψ)
    {r : GL a A ⧸ (GeneralLinearGroup.map (n := a) O.subtype).range → GL a A}
    (hr : ∀ q, QuotientGroup.mk (r q) = q)
    {s : GL b A ⧸ (GeneralLinearGroup.map (n := b) O.subtype).range → GL b A}
    (hs : ∀ q, QuotientGroup.mk (s q) = q) : (Φ, Ψ) ∈ sameSectionPairs χ r s := by
  have hU : IsOpen {u : O | IsUnit u} := MulChar.isOpen_setOf_isUnit hχ
  have hΦ_prim (x) (hx : Φ x ≠ 0) := h.transpose_mem_image_map_of_row_ne_zero hx
  have hΨ_prim (y) (hy : Ψ y ≠ 0) := h.mem_image_map_of_col_ne_zero hy
  refine mem_sameSectionPairs_iff.mpr ⟨h.isLocallyConstant_row hOo hOc hχ hΨ, ?_, fun x hx ↦ ?_, hΨ,
    ?_, fun y hy ↦ ?_,
    fun k ↦ ?_⟩
  · refine HasCompactSupport.intro ((isCompact_image_map_unimodularFrames (m := b ⊕ a) (n := a)
      hOo hOc hU).image (f := transpose) continuous_id.matrix_transpose) fun x hx ↦ ?_
    exact Classical.byContradiction fun hne ↦ hx ⟨xᵀ, hΦ_prim x hne, transpose_transpose x⟩
  · obtain ⟨U, hU, hUx⟩ := hΦ_prim x hx
    rw [← hUx]
    exact O.subtype.map_mem_unimodularFrames hU
  · exact HasCompactSupport.intro (isCompact_image_map_unimodularFrames hOo hOc hU)
      fun y hy ↦ Classical.byContradiction fun hne ↦ hy (hΨ_prim y hne)
  · obtain ⟨U, hU, hUy⟩ := hΨ_prim y hy
    rw [← hUy]
    exact O.subtype.map_mem_unimodularFrames hU
  · -- Each local section has at most one nonzero term, so it is the section sum of main.
    rw [localSection_eq_frameSection _ _ _ _ (subsingleton_support_mul_apply_mul hr
        (fun g ↦ χ g.val.det) (φ := fun Z ↦ Φ Zᵀ)
        (fun Z hZ ↦ by simpa only [transpose_transpose] using hΦ_prim Zᵀ hZ) _).finite,
      localSection_eq_frameSection _ _ _ _ (subsingleton_support_mul_apply_mul hs
        (fun g ↦ χ g.val.det) hΨ_prim _).finite]
    exact h.frameSection_transpose_toRows₂_inv_eq_det_mul_frameSection_toCols₁ k hr hs

end Subring.AreMatrixPartners
