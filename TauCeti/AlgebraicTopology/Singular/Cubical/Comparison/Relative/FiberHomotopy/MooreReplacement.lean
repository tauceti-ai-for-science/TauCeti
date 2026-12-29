/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Append.Pullback

/-!
# Appending a lift trivializes a homotopy pullback on relative cubical homology

Let `p : Z → Y` be a map with Moore-path replacement `Z' → Y`, whose fibre over `y₀` is `F'_{y₀}`,
and let `θ : B → Y`. The homotopy pullback `B ×_Y Z'` consists of the pairs of a point `b` of `B`
and a point of `Z'` over `θ b`. A map `s : D → θ^*P_{y₀} Y` over `e : D → B` gives for every `d` a
Moore path `s d` from `y₀` to `θ (e d)`. Appending it is a map

`F'_{y₀} × D → e^*(B ×_Y Z')`, `(z, d) ↦ (d, (e d, z ⋆ s d))`,

which is a fibre homotopy equivalence over `D`
(`TauCeti.MooreReplacementPullback.fiberHomotopyEquiv`, with the factors interchanged). Hence for
every subset `S` of `D` it induces isomorphisms

`H_*(F'_{y₀} × (D, S)) ≃ H_*(e^*(B ×_Y Z'), e^*(B ×_Y Z')|_S)`

of relative cubical homology. For the based path fibration of `Y` in place of `p` this is the
statement for the action of the loops on a section
(`TauCeti.MoorePathPullback.isIso_homologyMap_cubicalChainComplexMap_actionPairMap`).

In the fibration theorem of Barraud, Damian, Humilière and Oancea, `D` is the compactified unstable
manifold of a critical point and `s` evaluates it into the path fibration.

## Main definitions

* `TauCeti.MooreReplacementPullback.appendPairMap`: the map `(z, d) ↦ (d, (e d, z ⋆ s d))`, as a map
  of pairs.

## Main results

* `TauCeti.MooreReplacementPullback.isIso_homologyMap_cubicalChainComplexMap_appendPairMap`: it
  induces isomorphisms on relative cubical homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and §7.2.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.MooreReplacementPullback

open MooreReplacement

variable {D B Y Z : Type u} [TopologicalSpace D] [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace Z] {p : C(Z, Y)} {θ : C(B, Y)} {y₀ : Y} {e : TopCat.of D ⟶ TopCat.of B}
  (s : C(D, MoorePathPullback θ y₀)) (hs : ∀ d, (s d).point = e d) (S : Set D)

variable (p) in
/-- **Appending a section of a path fibration**: for a map `s : D → θ^*P_{y₀} Y` over `e : D → B`
and a subset `S` of `D`, the map of pairs `(z, d) ↦ (d, (e d, z ⋆ s d))` from `F'_{y₀} × (D, S)` to
the pullback along `e` of the homotopy pullback of `θ` and `p`, relative to its part over `S`. -/
def appendPairMap :
    (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of (Fiber p y₀)) ⟶
      TopPair.ofSubset (TopCat.pullbackFst e
        (TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p))) ⁻¹' S) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z : Fiber p y₀ × D ↦ ⟨(z.2, appendFromMap p θ y₀ (z.1, s z.2)), by
      simp [hs]⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun z : Fiber p y₀ × S ↦ ⟨⟨(z.2.val, appendFromMap p θ y₀ (z.1, s z.2.val)), by
      simp [hs]⟩, z.2.property⟩, by fun_prop⟩) rfl

/-- The append map sends `(z, d)` to `(d, (e d, z ⋆ s d))`. -/
theorem coe_appendPairMap_fst_apply (z : Fiber p y₀ × D) :
    (TopPair.Hom.fst (appendPairMap p s hs S) z :
      {q : D × MooreReplacementPullback p θ //
        e q.1 = TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p)) q.2}).val =
        (z.2, appendFromMap p θ y₀ (z.1, s z.2)) :=
  (rfl)

private theorem apply_eq_fst (q : {q : D × MooreReplacementPullback p θ //
    e q.1 = TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p)) q.2}) :
    e q.val.1 = q.val.2.fst := by
  simpa using q.property

private theorem apply_fst_eq (x : MooreReplacementPullback p (θ.comp e.hom)) :
    e x.fst = TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p))
      (⟨(e x.fst, x.snd), x.property⟩ : MooreReplacementPullback p θ) := by
  simp
  -- The first projection of an explicit pair is its first component.
  rfl

variable (p θ e) in
/-- **Pasting homotopy pullbacks**: the homotopy pullback of `θ ∘ e` and `p` is the pullback along
`e` of the homotopy pullback of `θ` and `p`. -/
private def pastingHomeomorph :
    MooreReplacementPullback p (θ.comp e.hom) ≃ₜ {q : D × MooreReplacementPullback p θ //
      e q.1 = TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p)) q.2} where
  toFun x := ⟨(x.fst, ⟨(e x.fst, x.snd), x.property⟩), apply_fst_eq x⟩
  invFun q := ⟨(q.val.1, q.val.2.snd),
    (congrArg θ (apply_eq_fst q)).trans q.val.2.property⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl (Function.Pullback.ext (apply_eq_fst q) rfl))
  continuous_toFun := (Function.Pullback.continuous_fst.prodMk
    (((e.hom.continuous.comp Function.Pullback.continuous_fst).prodMk
      Function.Pullback.continuous_snd).subtype_mk _)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
    (Function.Pullback.continuous_snd.comp
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

variable (p) in
/-- The fibre homotopy equivalence `(z, d) ↦ (d, (e d, z ⋆ s d))`. -/
private def appendFiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.snd : C(Fiber p y₀ × D, D))
      (TopCat.pullbackFst e (TopCat.ofHom (ContinuousMap.pullbackFst θ (endpoint p)))).hom :=
  (FiberHomotopyEquiv.ofHomeomorph (Homeomorph.prodComm _ _) rfl).trans
    ((fiberHomotopyEquiv (f := θ.comp e.hom) ⟨fun d ↦ (s d).path, by fun_prop⟩
      (fun _ ↦ MoorePathPullback.source_path _) fun d ↦ by simp [hs]).trans
        (FiberHomotopyEquiv.ofHomeomorph (pastingHomeomorph p θ e)
          -- Both sides send a point of the homotopy pullback to its first component.
          (ContinuousMap.ext fun _ ↦ by simp; rfl)))

private theorem coe_appendFiberHomotopyEquiv_toFun_apply (z : Fiber p y₀ × D) :
    ((appendFiberHomotopyEquiv p s hs).toFun z).val = (z.2, appendFromMap p θ y₀ (z.1, s z.2)) := by
  rw [appendFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun, FiberHomotopyEquiv.trans_toFun,
    FiberHomotopyEquiv.ofHomeomorph_toFun, FiberHomotopyEquiv.ofHomeomorph_toFun,
    fiberHomotopyEquiv_toFun]
  have h₁ := fst_trivializationMap (p := p) (f := θ.comp e.hom) ⟨fun d ↦ (s d).path, by fun_prop⟩
    (fun _ ↦ MoorePathPullback.source_path _) (fun d ↦ by simp [hs]) (z.2, z.1)
  have h₂ := snd_trivializationMap (p := p) (f := θ.comp e.hom) ⟨fun d ↦ (s d).path, by fun_prop⟩
    (fun _ ↦ MoorePathPullback.source_path _) (fun d ↦ by simp [hs]) (z.2, z.1)
  refine Prod.ext h₁ (Function.Pullback.ext ((congrArg e h₁).trans ((hs z.2).symm.trans
    (fst_appendFromMap (z.1, s z.2)).symm)) ((h₂.trans (congrArg z.1.appendFrom ?_)).trans
      (snd_appendFromMap (z.1, s z.2)).symm))
  exact MoorePathFrom.ext (by simp)

/-- **Appending a section computes the relative homology of a homotopy pullback.** For a map
`s : D → θ^*P_{y₀} Y` over `e : D → B`, appending `(z, d) ↦ (d, (e d, z ⋆ s d))` induces
isomorphisms from the relative cubical homology of `F'_{y₀} × (D, S)` to that of the pullback along
`e` of the homotopy pullback of `θ` and `p`, relative to its part over `S`. -/
theorem isIso_homologyMap_cubicalChainComplexMap_appendPairMap (k : Type u) [Ring k] (n : ℕ) :
    IsIso (homologyMap (TopPair.cubicalChainComplexMap k (appendPairMap p s hs S)) n) := by
  let i : (TopPair.ofSubset (X := TopCat.of D) S).prodLeft (TopCat.of (Fiber p y₀)) ≅
      TopPair.ofSubset (X := TopCat.of (Fiber p y₀ × D)) (ContinuousMap.snd ⁻¹' S) :=
    TopPair.isoOfHomeo (Homeomorph.refl (Fiber p y₀ × D)) fun z ↦ by
      refine TopPair.mem_range_prodLeft_map.trans ?_
      rw [TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]
      -- the identity homeomorphism sends `z` to `z` by definition
      exact Set.mem_preimage.symm
  have h : appendPairMap p s hs S = i.hom ≫ (appendFiberHomotopyEquiv p s hs).preimagePairMap S :=
    TopPair.hom_ext_of_fst _ <| by
      ext1 z
      rw [TopPair.Hom.fst_comp, FiberHomotopyEquiv.preimagePairMap_fst]
      exact Subtype.ext ((congrArg _ (congrArg (appendFiberHomotopyEquiv p s hs).toFun
        (TopPair.isoOfHomeo_hom_fst_apply _ _ z))).trans
          (coe_appendFiberHomotopyEquiv_toFun_apply s hs z)).symm
  rw [h, TopPair.cubicalChainComplexMap_comp, homologyMap_comp]
  have : IsIso (homologyMap (TopPair.cubicalChainComplexMap k
      ((appendFiberHomotopyEquiv p s hs).preimagePairMap S)) n) := by
    rw [← FiberHomotopyEquiv.relativeCubicalChainHomotopyEquiv_hom]
    infer_instance
  infer_instance

end TauCeti.MooreReplacementPullback
