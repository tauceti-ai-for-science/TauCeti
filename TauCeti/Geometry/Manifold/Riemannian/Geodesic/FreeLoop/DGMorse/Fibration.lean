/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.QuasiIso
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic

/-!
# The fibration theorem on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold, `γ₀` a free loop, and `p : Z → 𝓛M` a map to the free loop
space. The parts of the energy carriers `{E < c} ⊆ Mⁿ⁺¹` over the path component of `γ₀`
(`TauCeti.Manifold.freeLoopRegion`) approximate this component through closed broken geodesics.
This file shows that the DG Morse homology of each of them, with coefficients in the DG local system
of `p`, is the homology of the homotopy pullback of `p` to it. The coefficients live on `𝓛M`, and
the region is only a union of path components of a strict sublevel of the Morse function, so the
fibration theorem over a closed manifold does not apply; the theorem for such regions
(`TauCeti.DGMorseRegionDatum.nonempty_homology_complexFunctor_fibrationLocalSystem_iso`) does.

The compatibility of these isomorphisms with the maps between consecutive approximations, and hence
the passage to the colimit, is not proved here.

## Main results

* `TauCeti.Manifold.nonempty_homology_complexFunctor_fibrationLocalSystem_iso_freeLoopRegion`: the
  DG Morse homology of the approximation by `n + 1` vertices is the homology of a homotopy pullback.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 7.2.1 and Chapter 13.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

/-- **The fibration theorem on the finite approximations of the free loop space.** Let `D` be a DG
Morse datum of the part of the energy carrier `{E < c} ⊆ Mⁿ⁺¹` over the path component of a free
loop `γ₀`, for the closed broken geodesic map, whose Morse function has `c` as a regular value and
the energy carrier as strict sublevel at `c`. Such data exist by
`TauCeti.Manifold.exists_dgMorseRegionDatum_freeLoopRegion`. Then for every map `p : Z → 𝓛M`, the
DG Morse homology of `D` in degree `-j` with coefficients in the DG local system of `p` is the
`j`-th homology of the homotopy pullback of `p` along the evaluation map of `D`. -/
theorem nonempty_homology_complexFunctor_fibrationLocalSystem_iso_freeLoopRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}
    (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {k : Type} [CommRing k] [Subsingleton kˣ]
    {γ₀ : MooreFreeLoopSpace M} {c : ℝ} (hc : √(2 * c) < r) {n : ℕ}
    [DecidablePred (· ∈ freeLoopRegion hr hc n (pathComponent γ₀))]
    (D : DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n (pathComponent γ₀)) γ₀ k)
    (hreg : IsRegularValue 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ) D.morseFunction c)
    (hlt : {q | D.morseFunction q < c} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c)
    {Z : Type} [TopologicalSpace Z] (p : C(Z, MooreFreeLoopSpace M)) (j : ℕ) :
    Nonempty ((D.complexFunctor.obj (fibrationLocalSystem k p γ₀)).homology (-j) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology j) :=
  D.nonempty_homology_complexFunctor_fibrationLocalSystem_iso hreg
    (fun _ hq ↦ hlt.symm.subset ((mem_freeLoopRegion hr hc).1 hq).fst)
    (fun _ hq _ hq' ↦ mem_freeLoopRegion_of_joinedIn hr hc
      (fun _ hγ ↦ (pathComponent_congr hγ).subset) (hlt ▸ hq') hq) p j

end TauCeti.Manifold
