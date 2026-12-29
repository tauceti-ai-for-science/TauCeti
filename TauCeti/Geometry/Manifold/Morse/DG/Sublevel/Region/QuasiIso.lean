/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Additivity
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.FiberHomotopy.MooreReplacement
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Kunneth
import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Deformation
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import TauCeti.Geometry.Manifold.Morse.Deformation
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.CriticalLevel
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Region
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# The fibration theorem for the DG Morse complex of a region

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, and let `W` be a union of path components of a strict sublevel `{f < b}` at a
regular value `b`. Let `θ : W → Y` send the critical points in `W` to one point `y₀`, and let
`p : Z → Y` be a map, with Moore-path replacement `Z' → Y` and fibre `F'` over `y₀`. For a cell
chain system `Γ` on the Latour cells of `f`, the fibration comparison

`C_*(F') ⊗ ⟨Crit f ∩ W⟩ ⟶ C_*(W ×_Y Z')`,  `σ ⊗ x ↦ append_*(σ × Γ(x))`

(`TauCeti.IsAdaptedPseudoGradient.regionFibrationComparison`) goes from the DG Morse complex of `W`,
with coefficients in the DG local system of `p`, to the chains on the homotopy pullback of `θ` and
`p`. This file proves that it is a quasi-isomorphism when the chains of `Γ` represent the
fundamental classes of the cells. So the DG Morse homology of `W` in degree `-n` with coefficients
in `C_*(F')` is `H_n(W ×_Y Z')`.

Over a closed manifold with `θ` a weak homotopy equivalence, this is the fibration theorem of
Barraud, Damian, Humilière and Oancea, their Theorem 7.2.1. Here `θ` is arbitrary, and `Y` need not
be a CW complex. The case `W = M` is included, with `b` above the maximum of `f`. Then
`W ×_Y Z'` is the pullback to `M` of the replacement of `p`.

The hypothesis on `W` makes the gradient deformations of the sublevels of `f` in `{f < b}`, and the
cells attached to them, restrict to `W`. It holds for the finite-dimensional approximations of a
free loop space, and for the parts of them over a component of the free loop space.

## The proof

The comparison preserves the filtrations by the sublevels of `f`, by the critical points in
`{f ≤ a}` on one side and by the chains over `{f ≤ a}` on the other. It is compared on the
quotients, one critical level at a time.

* **Across a critical level** `c₀`, between `c₀ - ε` and `c₀ + ε` for small `ε`, the twisted
  differential reduces to the differential of the coefficients. The projection `W ×_Y Z' → W` is a
  fibration, so the relative homology of the homotopy pullback splits over the Latour cells of the
  level
  (`exists_nonempty_isColimit_cofan_singularHomologyMap_regionLatourCellPullbackPairMap` in
  `TauCeti.IsAdaptedPseudoGradient`). Over the cell of `x` the pullback is `F' × Ū(x)`, by appending
  the evaluated half-trajectories
  (`TauCeti.MooreReplacementPullback.appendPairMap`). The Künneth theorem then gives the claim
  (`TauCeti.exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem`).
* **Over a band without critical points** the gradient flow deforms `W ∩ {f ≤ b'}` into
  `W ∩ {f ≤ a'}`, and the deformation lifts to the homotopy pullback.
* Below the minimum of `f` there is nothing, and below `b` there is everything.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting`: every
  relative cycle of the comparison is a relative boundary.
* `quasiIso_dgMorseRegionFibrationHom_of_isRepresenting`: the comparison is a quasi-isomorphism from
  the DG Morse complex of `W` to the chains on the homotopy pullback.
* `IsMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom`: over a ring whose
  only unit is `1`, such as `ZMod 2`, a cell chain system with this property exists, and it serves
  all maps `p` at once.

For DG Morse data of regions:

* `TauCeti.DGMorseRegionDatum.nonempty_homology_complexFunctor_fibrationLocalSystem_iso`: the DG
  Morse homology of a datum, with coefficients in the DG local system of `p`, is the homology of the
  homotopy pullback along its evaluation map.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953.
-/

public section

noncomputable section

open CategoryTheory Filter HomologicalComplex Limits Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  {Y : Type u} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y))

/-! ### The Latour cells of a critical level in the homotopy pullback -/

/-- A critical point in `W` on the level `c₀`, as a critical point in `W`. -/
private def levelInclusion (f : M → ℝ) (W : Set M) (c₀ : ℝ)
    (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W)) : criticalPointsIn 𝓘(ℝ, E) f W :=
  ⟨⟨x, x.property.1.1⟩, x.property.2⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem levelInclusion_injective (c₀ : ℝ) :
    Function.Injective (levelInclusion (E := E) f W c₀) := fun _ _ hxy ↦
  Subtype.ext (congrArg (fun z : criticalPointsIn 𝓘(ℝ, E) f W ↦ z.val.val) hxy)

/-- The end point map of the Latour cell of `x`, with values in `W`. -/
private def regionEndpoint (x : criticalPointsIn 𝓘(ℝ, E) f W) :
    TopCat.of (hX.morseLatourCell c x) ⟶ TopCat.of W :=
  TopCat.ofHom ⟨fun w ↦ (hX.regionCellEvaluation hf hdense hW hc h hθ x w).point, by fun_prop⟩

variable (θ) in
/-- The projection of the homotopy pullback `W ×_Y Z'` to `W`. -/
private abbrev regionProj : TopCat.of (MooreReplacementPullback p θ) ⟶ TopCat.of W :=
  TopCat.ofHom (ContinuousMap.pullbackFst θ (MooreReplacement.endpoint p))

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The projection of the homotopy pullback to `W` is a base change of the end point fibration of
the Moore-path replacement. -/
private theorem isHurewiczFibration_regionProj :
    IsHurewiczFibration.{v} (regionProj θ p) := by
  have h := (MooreReplacement.isHurewiczFibration_endpoint.{v} p).pullback θ
  convert h using 1
  -- Both sides are the first projection of the pullback.
  exact funext fun y ↦ by simp; rfl

/-- The map `(z, w) ↦ z ⋆ ev(w)` of the Latour cell of `x`, relative to its part ending in
`{f ≤ a}`, into the homotopy pullback over `({f ≤ b}, {f ≤ a})`. -/
private def regionAppendPairMap (x : criticalPointsIn 𝓘(ℝ, E) f W) {a b : ℝ} (hab : a ≤ b)
    (hxb : f x ≤ b) :
    (TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x)) {w | f w.val.1 ≤ a}).prodLeft
        (TopCat.of (MooreReplacement.Fiber p y₀)) ⟶
      sublevelPair (fun y ↦ f (regionProj θ p y : W)) hab :=
  MooreReplacementPullback.appendPairMap p (e := hX.regionEndpoint hf hdense hW hc h hθ x)
      (hX.regionCellEvaluation hf hdense hW hc h hθ x) (fun _ ↦ rfl) _ ≫
    hX.regionLatourCellPullbackPairMap (hX.regionEndpoint hf hdense hW hc h hθ x)
      (hX.coe_point_regionCellEvaluation hf hdense hW hc h hθ x) (regionProj θ p) hab hxb

private theorem coe_regionAppendPairMap_fst_apply (x : criticalPointsIn 𝓘(ℝ, E) f W) {a b : ℝ}
    (hab : a ≤ b) (hxb : f x ≤ b)
    (z : MooreReplacement.Fiber p y₀ × hX.morseLatourCell c x) :
    (TopPair.Hom.fst (hX.regionAppendPairMap hf hdense hW hc h hθ p x hab hxb) z :
      {y | f (regionProj θ p y : W) ≤ b}).val =
        MooreReplacementPullback.appendFromMap p θ y₀
          (z.1, hX.regionCellEvaluation hf hdense hW hc h hθ x z.2) := by
  rw [regionAppendPairMap, TopPair.Hom.fst_comp]
  refine (hX.coe_regionLatourCellPullbackPairMap_fst_apply _ _ _ hab hxb _).trans ?_
  exact congrArg Prod.snd (MooreReplacementPullback.coe_appendPairMap_fst_apply _ _ _ z)

/-- **The maps of the Latour cells of a level exhibit the homology of the homotopy pullback across
it as a coproduct.** -/
private theorem eventually_nonempty_isColimit_cofan_homologyMap_regionAppendPairMap
    (hWo : IsOpen W) {c₀ b : ℝ} (hcb : c₀ < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hab : c₀ - ε ≤ c₀ + ε)
      (hb : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W), f x ≤ c₀ + ε)
      (k : Type u) [CommRing k] (n : ℕ),
      Nonempty (IsColimit (Cofan.mk
        (((sublevelPair (fun y ↦ f (regionProj θ p y : W)) hab).cubicalChainComplex k).homology n)
        fun x ↦ homologyMap (TopPair.cubicalChainComplexMap k
          (hX.regionAppendPairMap hf hdense hW hc h hθ p (levelInclusion f W c₀ x) hab (hb x)))
            n)) := by
  obtain ⟨ε₀, hε₀, H⟩ :=
    hX.exists_nonempty_isColimit_cofan_singularHomologyMap_regionLatourCellPullbackPairMap hf hc
      hWo hcb hWb (fun x ↦ hX.regionEndpoint hf hdense hW hc h hθ (levelInclusion f W c₀ x))
      fun x ↦ hX.coe_point_regionCellEvaluation hf hdense hW hc h hθ (levelInclusion f W c₀ x)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds hε₀)] with ε hε hεε₀ hab hb k _ n
  exact ⟨TopPair.isColimitCofanCubicalHomologyComp k _ (fun _ ↦
    MooreReplacementPullback.isIso_homologyMap_cubicalChainComplexMap_appendPairMap _ _ _ k n)
      (H ε hε hεε₀ (regionProj θ p) (IsHurewiczFibration.mem_serreFibrations
        (isHurewiczFibration_regionProj.{u, 0} p)) k n).some⟩

/-! ### The comparison modulo the lower levels -/

variable {R : Type u} [CommRing R]

/-- The span of the critical points of `W` in the sublevel `{f ≤ a}`. -/
private abbrev lowerVectors (f : M → ℝ) (W : Set M) (A R : Type*) [Ring R] [AddCommGroup A]
    [Module R A] (a : ℝ) : Submodule R (criticalPointsIn 𝓘(ℝ, E) f W →₀ A) :=
  Finsupp.supported A R {x | f x ≤ a}

variable (θ) in
/-- The chains of the homotopy pullback over the sublevel `{f ≤ a}`. -/
private abbrev lowerChains (f : M → ℝ) (K R : Type*) [CommRing R] (a : ℝ) :
    Submodule R (cubicalChainModule (MooreReplacementPullback p θ) K R) :=
  cubicalChainModuleSupportedIn K R {y | f y.fst ≤ a}

include hf hW in
/-- **The homotopy pullback is acyclic over a band without critical points**: the gradient flow
deforms `W ∩ {f ≤ b}` into `W ∩ {f ≤ a}`, since a saturated region is preserved by a deformation
along which `f` does not increase. -/
private theorem exists_sub_differential_mem_of_forall_notMem_Icc (K : Type*) {a b : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Icc a b)
    {w : cubicalChainModule (MooreReplacementPullback p θ) K R} (hw : w ∈ lowerChains θ p f K R b)
    (hdw : cubicalChainModuleDifferential _ K R w ∈ lowerChains θ p f K R a) :
    ∃ y ∈ lowerChains θ p f K R b,
      w - cubicalChainModuleDifferential _ K R y ∈ lowerChains θ p f K R a := by
  obtain ⟨Φ, hΦ₀, hΦ, hΦ₁⟩ := exists_ambientSublevelDeformation hf.contMDiff
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact fun y hay hyb hy ↦
      hcrit y (mem_criticalPoints_iff_mfderiv_eq_zero.2 hy) ⟨hay, hyb⟩
  have hΦW (t : unitInterval) (x : W) : Φ (t, x) ∈ W := by
    refine hW.mem_of_joinedIn x.property ((isPathConnected_range
      (f := fun s : unitInterval ↦ Φ (s, x)) (by fun_prop)).subset_pathComponentIn
        ⟨0, hΦ₀ x⟩ ?_ ⟨t, rfl⟩)
    rintro _ ⟨s, rfl⟩
    exact hΦ s x
  exact ((MooreReplacement.isHurewiczFibration_endpoint.{u} p).pullback θ
    ).exists_sub_differential_mem_cubicalChainModuleSupportedIn (S := {y : W | f y ≤ b})
      (A := {y : W | f y ≤ a}) ⟨fun z ↦ ⟨Φ (z.1, z.2), hΦW z.1 z.2⟩, by fun_prop⟩
      (fun x ↦ Subtype.ext (hΦ₀ x)) (fun t x hx ↦ (hΦ t x).trans hx)
      (fun t x hx ↦ (hΦ t x).trans hx) (fun x hx ↦ (hΦ₁ x hx).le) hw hdw

variable [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}

omit [Countable ι] in
/-- **Across one critical level the twisted differential is the differential of the coefficients**:
the Barraud–Cornea cocycle lowers the value of `f`. -/
private theorem coefficientDifferential_apply_of_lt {a b c₀ : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    {u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R}
    (hu : u ∈ lowerVectors f W _ R b) {x : criticalPointsIn 𝓘(ℝ, E) f W} (hx : a < f x) :
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u x = cubicalChainModuleDifferential _ _ R (u x) := by
  refine RowFiniteTwistingCocycle.coefficientDifferential_apply_of_forall_m_eq_zero _ _
    fun y hy ↦ ?_
  have hyb : f y ≤ b := hu (Finsupp.mem_support_iff.2 hy)
  have hyx : f y ≤ f x := by
    by_contra! hxy
    exact hxy.ne ((hcrit x x.val.property ⟨hx.le, hxy.le.trans hyb⟩).trans
      (hcrit y y.val.property ⟨(hx.trans hxy).le, hyb⟩).symm)
  have : IsEmpty (hX.morseBrokenTrajectorySpace c y x) := by
    rw [hX.morseBrokenTrajectorySpace_eq_empty_of_value_le hyx]
    infer_instance
  rw [TwistingCocycle.toRowFinite_m, regionBarraudCorneaCocycle_m,
    Subsingleton.elim (S.chain y x) 0, map_zero]

variable (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The comparison appends the chains of the Latour cells**: on the critical points of a level it
pairs a coefficient with the chain of the Latour cell along `(z, w) ↦ z ⋆ ev(w)`. -/
private theorem regionFibrationComparison_mapDomain {κ : Type*}
    (j : κ → criticalPointsIn 𝓘(ℝ, E) f W) {m : κ → ℕ}
    {e : ∀ i, NormalizedCubicalChain (hX.morseLatourCell c (j i)) R (m i)}
    (he : ∀ i, cubicalChainLof _ R (m i) (e i) = Γ.chain (j i))
    (v : κ →₀ cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p (Finsupp.mapDomain j v) =
      v.sum fun i a ↦ cubicalChainPairing (MooreLoopSpace Y y₀) K R
        ((MooreReplacementPullback.appendFromMap p θ y₀).comp
          ((ContinuousMap.id _).prodMap (hX.regionCellEvaluation hf hdense hW hc h hθ (j i))))
        a (cubicalChainModuleLof _ K R (m i) (e i)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [Finsupp.mapDomain_add, map_add, hv, hw, Finsupp.sum_add_index'] <;> simp
  | single i a =>
    rw [Finsupp.mapDomain_single, regionFibrationComparison_single,
      Finsupp.sum_single_index (by simp),
      ← cubicalChainPairing_cubicalChainModuleLinearMap_right (K := K)]
    refine congrArg _ ((cubicalChainModuleEquiv _ K R).injective ?_)
    rw [CellChainSystem.cubicalChainModuleEquiv_evaluatedChain, cubicalChainModuleEquiv_linearMap,
      cubicalChainModuleEquiv_lof, regionCellChainSystem_chain]
    exact congrArg _ (he i).symm

/-- The comparison is a quasi-isomorphism between the levels `a` and `b`: every relative cycle on
the quotients of the filtrations by the sublevels of `f` is a relative boundary. -/
private def IsRegionSublevelQuasiIso (a b : ℝ) : Prop :=
  ∀ u ∈ lowerVectors f W _ R b, ∀ w ∈ lowerChains θ p f K R b,
    (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u ∈ lowerVectors f W _ R a →
    hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u -
        cubicalChainModuleDifferential _ K R w ∈ lowerChains θ p f K R a →
    ∃ u' ∈ lowerVectors f W _ R b, ∃ w' ∈ lowerChains θ p f K R b,
      (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u' - u ∈ lowerVectors f W _ R a ∧
        hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u' +
          cubicalChainModuleDifferential _ K R w' - w ∈ lowerChains θ p f K R a

/-- Quasi-isomorphisms between successive levels compose. -/
private theorem IsRegionSublevelQuasiIso.trans {a b b' : ℝ} (hab : a ≤ b) (hbb' : b ≤ b')
    (h₁ : hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b)
    (h₂ : hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ b b') :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b' :=
  fun _ hu _ hw hdu huw ↦ exists_differential_sub_mem_and_add_sub_mem_of_le
    (hX.regionFibrationComparison_coefficientDifferential hf hdense hW hc h hθ K Γ p)
    (RowFiniteTwistingCocycle.coefficientDifferential_sq_zero _ _)
    cubicalChainModuleDifferential_cubicalChainModuleDifferential
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hab)
    (cubicalChainModuleSupportedIn_mono fun _ hx ↦ le_trans hx hab)
    (Finsupp.supported_mono fun _ hx ↦ le_trans hx hbb')
    (cubicalChainModuleSupportedIn_mono fun _ hx ↦ le_trans hx hbb') h₁ h₂ hu hw hdu huw

/-- Bands without critical points do not matter. -/
private theorem IsRegionSublevelQuasiIso.of_forall_notMem_Icc {a b : ℝ}
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∉ Icc a b) :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b := by
  intro u hu w hw _ huw
  have hua : u ∈ lowerVectors f W _ R a := fun x hx ↦
    not_lt.1 fun hax ↦ hcrit x x.val.property ⟨hax.le, hu hx⟩
  have hdw := sub_mem (hX.regionFibrationComparison_mem_cubicalChainModuleSupportedIn hf hdense hW
    hc h hθ K Γ p fun x hx ↦ hua hx) huw
  rw [sub_sub_cancel] at hdw
  obtain ⟨y, hy, hwy⟩ := exists_sub_differential_mem_of_forall_notMem_Icc hf hW p K hcrit hw hdw
  refine ⟨0, zero_mem _, y, hy, by simpa using hua, ?_⟩
  rw [map_zero, zero_add, ← neg_sub]
  exact neg_mem hwy

omit [CompactSpace M] [T2Space M] [DecidablePred (· ∈ W)] in
variable (θ) in
/-- The part of the homotopy pullback over `{f ≤ b}`. -/
private theorem range_subtypeVal_eq (b : ℝ) :
    range (Subtype.val : {y | f (regionProj θ p y : W) ≤ b} → MooreReplacementPullback p θ) =
      {y | f y.fst ≤ b} := by
  rw [Subtype.range_coe]
  ext y
  simp

omit [CompactSpace M] [T2Space M] [DecidablePred (· ∈ W)] in
variable (θ) in
/-- The part over `{f ≤ a}` of the homotopy pullback over `{f ≤ b}`. -/
private theorem image_range_sublevelPair_map {a b : ℝ} (hab : a ≤ b) :
    Subtype.val '' range (sublevelPair (fun y ↦ f (regionProj θ p y : W)) hab).map =
      {y : MooreReplacementPullback p θ | f y.fst ≤ a} := by
  rw [TopPair.range_ofInclusion_map, ← range_subtypeVal_eq θ p a, Subtype.range_coe]
  exact (Subtype.image_preimage_coe _ _).trans
    (inter_eq_right.2 fun z (hz : f _ ≤ a) ↦ hz.trans hab)

/-- **The comparison is a quasi-isomorphism across a critical level** as soon as the maps of its
Latour cells exhibit the homology of the homotopy pullback across it as a coproduct, and the chains
of these cells represent generators of their homology relative to the part ending in `{f ≤ a}`. -/
private theorem IsRegionSublevelQuasiIso.of_isColimit {a b c₀ : ℝ} (hab : a ≤ b) (hac : a < c₀)
    (hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc a b → f y = c₀)
    (hb : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W), f x ≤ b)
    {m : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W) → ℕ}
    (hP : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W),
      ∀ q ≠ m x, IsZero (((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      {w | f w.val.1 ≤ a}).cubicalChainComplex R).homology q))
    {ν : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      {w | f w.val.1 ≤ a}).cubicalChainComplex R).homology (m x)}
    (hν : ∀ x, Function.Bijective (LinearMap.toSpanSingleton R _ (ν x)))
    {e : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W),
      NormalizedCubicalChain (hX.morseLatourCell c x) R (m x)}
    (he : ∀ x, cubicalChainLof _ R (m x) (e x) = Γ.chain (levelInclusion f W c₀ x))
    (heν : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W),
      (TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      {w | f w.val.1 ≤ a}).IsCubicalRepresentative R (e x) (ν x))
    (hcol : ∀ n, Nonempty (IsColimit (Cofan.mk
      (((sublevelPair (fun y ↦ f (regionProj θ p y : W)) hab).cubicalChainComplex R).homology n)
      fun x ↦ homologyMap (TopPair.cubicalChainComplexMap R
        (hX.regionAppendPairMap hf hdense hW hc h hθ p (levelInclusion f W c₀ x) hab (hb x)))
          n))) :
    hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b := by
  intro u hu w hw hdu huw
  let j := levelInclusion (E := E) f W c₀
  have hlt (x) : a < f (j x) := hac.trans_eq (show f x = c₀ from x.property.1.2).symm
  -- Modulo the lower critical points, `u` is a combination `y` of those on the level.
  let y := u.comapDomain j (levelInclusion_injective c₀).injOn
  have hyu : Finsupp.mapDomain j y - u ∈ lowerVectors f W _ R a :=
    Finsupp.mapDomain_comapDomain_sub_mem_supported R (levelInclusion_injective c₀) fun x hx ↦
      (le_or_gt (f x) a).imp_right fun hax ↦
        ⟨⟨x, ⟨x.val.property, hcrit x x.val.property ⟨hax.le, hu hx⟩⟩, x.property⟩, rfl⟩
  -- The coefficients of `y` are cycles, since `D u` vanishes at the critical points of the level.
  have hdy : Finsupp.mapRange.linearMap (cubicalChainModuleDifferential _ _ R) y = 0 :=
    Finsupp.ext fun x ↦ (hX.coefficientDifferential_apply_of_lt hf hdense hW hc hθ p (S := S)
      hcrit hu (hlt x)).symm.trans ((Finsupp.mem_supported' R _).1 hdu _ (hlt x).not_ge)
  have hyw := add_mem (hX.regionFibrationComparison_mem_cubicalChainModuleSupportedIn hf hdense hW
    hc h hθ K Γ p fun x hx ↦ hyu hx) huw
  rw [map_sub, sub_add_sub_cancel,
    hX.regionFibrationComparison_mapDomain hf hdense hW hc h hθ p K Γ _ he y] at hyw
  let ι' : C((sublevelPair (fun y ↦ f (regionProj θ p y : W)) hab).fst,
    MooreReplacementPullback p θ) := ContinuousMap.subtypeVal {y | f (regionProj θ p y : W) ≤ b}
  have hι' : range ι' = {y | f y.fst ≤ b} := range_subtypeVal_eq θ p b
  have hιa := image_range_sublevelPair_map (f := f) θ p hab
  obtain ⟨y', w', hw', hy', hyw'⟩ :=
    exists_differential_eq_and_sum_cubicalChainPairing_add_sub_mem (MooreLoopSpace Y y₀) K hP hν
      heν hcol (ι := ι') IsEmbedding.subtypeVal
      (φ := fun x ↦ (MooreReplacementPullback.appendFromMap p θ y₀).comp
        ((ContinuousMap.id _).prodMap (hX.regionCellEvaluation hf hdense hW hc h hθ (j x))))
      (fun x z ↦ (hX.coe_regionAppendPairMap_fst_apply hf hdense hW hc h hθ p (j x) hab (hb x)
        z).symm)
      (y := y) (w := w) hdy (hι' ▸ hw) (hιa ▸ hyw)
  have hu' : Finsupp.mapDomain j y' ∈ lowerVectors f W _ R b := (Finsupp.mem_supported' R _).2
    fun x hx ↦ Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ hb z)
  rw [hι'] at hw'
  refine ⟨_, hu', w', hw', (Finsupp.mem_supported' R _).2 fun x hx ↦ ?_, ?_⟩
  · have hdj : Finsupp.mapRange.linearMap (cubicalChainModuleDifferential _ _ R)
        (Finsupp.mapDomain j y') = Finsupp.mapDomain j y := by
      rw [← hy', Finsupp.mapRange.linearMap_apply, ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
      -- `Finsupp.mapRange.linearMap` is `Finsupp.mapRange` by definition.
      rfl
    rw [sub_apply, hX.coefficientDifferential_apply_of_lt hf hdense hW hc hθ p hcrit hu'
      (not_le.1 hx)]
    exact (congrArg (· - u x) (DFunLike.congr_fun hdj x)).trans
      ((Finsupp.mem_supported' R _).1 hyu x hx)
  · rw [hX.regionFibrationComparison_mapDomain hf hdense hW hc h hθ p K Γ j he y', lowerChains,
      ← hιa]
    exact hyw'

/-- **Fundamental chains of the Latour cells give a quasi-isomorphism across every critical level**
in the strict sublevel `{f < b}` of which `W` is a union of path components. -/
private theorem eventually_isRegionSublevelQuasiIso (hWo : IsOpen W) {c₀ b : ℝ} (hcb : c₀ < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W)
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ (c₀ - ε) (c₀ + ε) := by
  let j := levelInclusion (E := E) f W c₀
  have hfin := hf.finite_criticalPoints
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W) :=
    ((hfin.inter_of_left _).inter_of_left _).to_subtype
  have hcompact := (isClosed_Icc (a := c₀ - 1) (b := c₀ + 1)).preimage hf.contMDiff.continuous
    |>.isCompact
  -- For small `ε`, the level `c₀` is the only critical one in `[c₀ - ε, c₀ + ε]`.
  have hgap := ContinuousOn.eventually_criticalPoints_inter_preimage_Icc_subset (I := 𝓘(ℝ, E))
    hf.contMDiff.continuous.continuousOn one_pos hcompact ((hfin.inter_of_left _).image f)
  have hcell := eventually_all.2 fun y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W) ↦
    eventually_isZero_homology_and_bijective_toSpanSingleton_morseLatourCell (hX := hX) (c := c)
      hf y.property.1.1 (c₀ := c₀) y.property.1.2 (m := (ind (j y)).toNat)
        (by simp [hind, j, levelInclusion])
  filter_upwards [hgap, hcell,
    hX.eventually_nonempty_isColimit_cofan_homologyMap_regionAppendPairMap hf hdense hW hc h hθ p
      hWo hcb hWb] with ε ⟨hε, _, _, hgap⟩ hcell hcol
  have hcrit : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ∈ Icc (c₀ - ε) (c₀ + ε) → f y = c₀ :=
    fun y hy hyε ↦ hgap ⟨hy, hyε⟩
  have hb (y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W)) : f y ≤ c₀ + ε :=
    (show f y = c₀ from y.property.1.2).trans_le (by linarith)
  -- The chains of the Latour cells of the level represent generators relative to the lower level.
  choose e he heν using fun y ↦ (isRepresentingChain_iff _ _).1
    ((CellChainSystem.isRepresenting_iff _ _).1 hΓ (j y) (by simp [hind]))
  have hB (y : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {c₀} ∩ W)) :
      MapsTo (𝟙 (TopCat.of (hX.morseLatourCell c y))) (hX.morseLatourCellBoundary c y)
        {w | f w.val.1 ≤ c₀ - ε} :=
    forall_mem_morseLatourCellBoundary_apply_fst_le hc (by linarith) hcrit ⟨y, y.property.1⟩
  refine .of_isColimit hX hf hdense hW hc h hθ p K Γ (by linarith) (by linarith) hcrit hb
    (fun y ↦ (hcell y (hB y) R).1) (fun y ↦ (hcell y (hB y) R).2 _ (hν (j y))) he
    (fun y ↦ (heν y).map_ofSubsetMap_id (hB y)) (hcol (by linarith) hb R)

/-! ### The fibration theorem -/

/-- **The fibration theorem for a union of path components of a sublevel, on elements.** Let `W` be
a union of path components of the strict sublevel `{f < b}` at a regular value `b`, let `θ : W → Y`
send the critical points in `W` to `y₀`, and let the chains of the cell chain system `Γ` represent
fundamental classes of the Latour cells relative to their boundaries. Then for every map
`p : Z → Y`, every relative cycle `(u, w)` of the fibration comparison `Ψ` of `W`, with `D u = 0`
and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
    {b : ℝ} (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) (hWlt : ∀ x ∈ W, f x < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W)
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology (ind x).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
    (u : criticalPointsIn 𝓘(ℝ, E) f W →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacementPullback p θ) K R)
    (hu : (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w) :
    ∃ u' w', (hX.regionBarraudCorneaCocycle hf hdense hW hc hθ
        S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.regionFibrationComparison hf hdense hW hc h hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacementPullback p θ) K R w' = w := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have hfc := hf.contMDiff.continuous
  have hWo : IsOpen W := by
    have := ChartedSpace.locallyPathConnectedSpace E M
    exact isOpen_iff_mem_nhds.2 fun x hx ↦ mem_of_superset
      (((isOpen_Iio.preimage hfc).pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self (hWlt x hx))) (hWb x hx)
  -- Some level `a ≤ b` lies below all values of `f`.
  obtain ⟨L, hL⟩ := (isCompact_range hfc).bddBelow
  obtain ⟨a, hab, ha⟩ : ∃ a ≤ b, ∀ x, a < f x := ⟨min b (L - 1), min_le_left _ _, fun x ↦
    (min_le_right _ _).trans_lt ((sub_one_lt L).trans_le (hL (mem_range_self x)))⟩
  have hQ : hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ a b := by
    refine hf.band_induction
      (P := fun s t _ ↦ hX.IsRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ s t) hab
      (isClosed_Icc.preimage hfc).isCompact
      (isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨x, _, hxa⟩ ↦ (ha x).ne' hxa) hb
      (fun s t _ _ hst ↦ .of_forall_notMem_Icc hX hf hdense hW hc h hθ p K Γ hst)
      (fun x _ _ hxb δ hδ _ ↦ ?_) fun _ _ _ hsm hmt _ ↦ .trans hX hf hdense hW hc h hθ p K Γ hsm hmt
    obtain ⟨ε, hQ, hε, hεδ⟩ := ((hX.eventually_isRegionSublevelQuasiIso hf hdense hW hc h hθ p K Γ
      hWo hxb hWb hind hν hΓ).and (Ioc_mem_nhdsGT hδ)).exists
    exact ⟨ε, hε, hεδ, hQ⟩
  -- Below `a` there is nothing, and below `b` there is everything.
  have hbot : {y : MooreReplacementPullback p θ | f y.fst ≤ a} = ∅ :=
    eq_empty_of_forall_notMem fun _ hy ↦ (ha _).not_ge hy
  have htop : {y : MooreReplacementPullback p θ | f y.fst ≤ b} = univ :=
    eq_univ_of_forall fun y ↦ (hWlt _ y.fst.property).le
  obtain ⟨u', -, w', -, hu', hw'⟩ := hQ u (fun x _ ↦ (hWlt x x.property).le) w
    (by simp [lowerChains, htop]) (hu ▸ zero_mem _) (by simp [hw])
  refine ⟨u', w', sub_eq_zero.1 ?_, sub_eq_zero.1 (by simpa [lowerChains, hbot] using hw')⟩
  exact Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx ↦
    (ha x).not_ge (hu' hx))

end IsAdaptedPseudoGradient

/-! ### The comparison of complexes and of homology -/

namespace IsAdaptedPseudoGradient

section CochainMap

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {W : Set M} (hW : IsSublevelSaturated f W)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (h : hX.IsMorseSmale)
  {Y : Type u} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidablePred (· ∈ W)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  {Z : Type u} [TopologicalSpace Z]

/-- **The fibration theorem for a union of path components of a sublevel** (for closed manifolds,
Barraud–Damian–Humilière–Oancea, Theorem 7.2.1). Let `W` be a union of path components of the strict
sublevel `{f < b}` at a regular value `b`, let `θ : W → Y` send the critical points in `W` to `y₀`,
and let the chains of the cell chain system `Γ` represent fundamental classes of the Latour cells
relative to their boundaries. Then for every map `p : Z → Y` the fibration comparison is a
quasi-isomorphism from the DG Morse complex of `W`, with coefficients in the DG local system of `p`,
to the chains on the homotopy pullback of `θ` and `p`. On homology it is then an isomorphism, by
`TauCeti.IsAdaptedPseudoGradient.isIso_dgMorseRegionFibrationHomologyMap`. -/
theorem quasiIso_dgMorseRegionFibrationHom_of_isRepresenting
    {b : ℝ} (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) (hWlt : ∀ x ∈ W, f x < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W)
    {ν : ∀ x : criticalPoints 𝓘(ℝ, E) f, ((TopPair.ofSubset
      (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν) (p : C(Z, Y)) :
    QuasiIso (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) :=
  (hX.quasiIso_dgMorseRegionFibrationHom_iff hf hdense hW hc h hθ Γ p).2
    (hX.exists_coefficientDifferential_eq_and_regionFibrationComparison_add_eq_of_isRepresenting
      hf hdense hW hc h hθ p Unit Γ hb hWlt hWb (fun _ ↦ rfl) hν hΓ)

end CochainMap

section SubsingletonUnits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}

/-- **The fibration theorem for a union of path components of a sublevel, with no hypothesis on cell
chains**, over a commutative ring `k` whose only unit is `1`, such as `ZMod 2`. Let `W` be a union
of path components of the strict sublevel `{f < b}` at a regular value `b`, let `θ : W → Y` send the
critical points in `W` to `y₀`, and let `S` be a twisting chain system representing the fundamental
classes of the trajectory spaces. Then some cell chain system `Γ` over `S` on the Latour cells makes
the fibration comparison of `W` a quasi-isomorphism for every map `p : Z → Y`. -/
theorem IsMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {W : Set M} (hW : IsSublevelSaturated f W)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {Y : Type} [TopologicalSpace Y] {θ : C(W, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E) f W, θ ⟨x, x.property⟩ = y₀)
    {k : Type} [CommRing k] [Subsingleton kˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    [DecidablePred (· ∈ W)]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S)
    {b : ℝ} (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) (hWlt : ∀ x ∈ W, f x < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W) :
    ∃ Γ : CellChainSystem (hX.morseLatourCellComp hc) S,
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)),
        QuasiIso (hX.dgMorseRegionFibrationHom hf hdense hW hc h hθ Γ p) := by
  obtain ⟨μ, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ
  exact ⟨Γ, fun p ↦ hX.quasiIso_dgMorseRegionFibrationHom_of_isRepresenting hf hdense hW hc h hθ Γ
    hb hWlt hWb hν hΓ p⟩

end SubsingletonUnits

end IsAdaptedPseudoGradient

/-- **The DG Morse homology of a datum is the homology of a homotopy pullback.** Let `D` be a DG
Morse datum of a union `W` of path components of a strict sublevel of its Morse function at a
regular value, over a ring whose only unit is `1`. Then for every map `p : Z → Y`, the DG Morse
homology of `D` in degree `-n`, with coefficients in the DG local system of `p`, is the `n`-th
homology of the homotopy pullback of `p` along the evaluation map of `D`. -/
theorem DGMorseRegionDatum.nonempty_homology_complexFunctor_fibrationLocalSystem_iso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
    [T2Space M] {W : Set M} [DecidablePred (· ∈ W)] {k : Type} [CommRing k] [Subsingleton kˣ]
    {Y : Type} [TopologicalSpace Y] {φ : C(W, Y)} {y₀ : Y} (D : DGMorseRegionDatum E φ y₀ k)
    {b : ℝ} (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) D.morseFunction b)
    (hWlt : ∀ x ∈ W, D.morseFunction x < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | D.morseFunction y < b} x ⊆ W)
    {Z : Type} [TopologicalSpace Z] (p : C(Z, Y)) (n : ℕ) :
    Nonempty ((D.complexFunctor.obj (fibrationLocalSystem k p y₀)).homology (-n) ≅
      ((normalizedCubicalChainComplex k).obj
        (TopCat.of (MooreReplacementPullback p D.eval))).homology n) := by
  obtain ⟨Γ, hΓ⟩ :=
    D.isMorseSmale.exists_cellChainSystem_forall_quasiIso_dgMorseRegionFibrationHom D.isMorse
      D.subset_closure_range_level D.isSublevelSaturated D.level_ne D.eval_eq
      D.representsFundamentalClasses hb hWlt hWb
  have := hΓ p
  have := D.isAdapted.isIso_dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ p n
  rw [D.complexFunctor_obj]
  exact ⟨asIso (D.isAdapted.dgMorseRegionFibrationHomologyMap D.isMorse D.subset_closure_range_level
    D.isSublevelSaturated D.level_ne D.isMorseSmale D.eval_eq Γ p n)⟩

end TauCeti
