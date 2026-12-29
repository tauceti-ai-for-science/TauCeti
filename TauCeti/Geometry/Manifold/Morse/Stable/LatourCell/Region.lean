/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Disc

/-!
# The Latour cells of a region carry the homology of a fibration across a critical level

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient,
and let `W` be an open union of path components of a strict sublevel `{f < b}`. The pseudo-gradient
trajectories leaving a critical point `x` in `W` stay in `W`, so the end point map `Ū(x) → M` of the
Latour cell of `x` lifts to `W`. This file proves that for every Serre fibration `p : T ⟶ W`, every
value `a < b` and all small `ε > 0`, the pullbacks of `p` to the Latour cells of the critical points
in `W` on the level `a` split the homology

`Hₖ(p⁻¹{f ≤ a + ε}, p⁻¹{f ≤ a - ε})`

as a coproduct
(`exists_nonempty_isColimit_cofan_singularHomologyMap_regionLatourCellPullbackPairMap` in
`TauCeti.IsAdaptedPseudoGradient`). The fibration need not extend to `M`, so this is not a case of
the statement for fibrations over `M` in
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology`. The proof follows the same lines, in
Morse charts restricted to `W`. Two facts reduce it to those charts.

* The deformation of `{f ≤ a + ε}` onto `{f ≤ a - ε}` with the cells of the level attached moves
  points inside `{f < b}`, so it preserves `W`.
* The cell of a critical point `x` is joined to `x` in `{f ≤ a}`. So it lies in `W` when `x` does,
  and is disjoint from `W` otherwise.

Such regions occur among the finite-dimensional approximations of the free loop space, as the parts
of an energy sublevel over a component of the free loop space; the fibrations over them are pulled
back from the free loop space.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.regionLatourCellPullbackPairMap`: the projection from the
  pullback of `p` to a Latour cell, relative to its part over a sublevel, to a pair of sublevels.

## Main results

* `exists_nonempty_isColimit_cofan_singularHomologyMap_regionLatourCellPullbackPairMap` in
  `TauCeti.IsAdaptedPseudoGradient`: the homology of a Serre fibration over `W` across a critical
  level is the coproduct of that of its pullbacks to the Latour cells of the level in `W`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (the fibration theorem).
-/

public section

noncomputable section

open CategoryTheory Function Limits Metric Set Topology
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-! ### Deformations and cells in a union of path components -/

section Topology

variable {X : Type u} [TopologicalSpace X] {W A C : Set X}

/-- **A deformation of `A` restricts to a union of path components of `A`.** Let `r` be a map from
`A` to `C ⊆ A`, homotopic in `A` to the identity relative to `C`, and let `W` contain the path
component in `A` of each of its points. Then the part of `A` in `W` is deformed in the same way
into the part `C'` of `C` in `W`. -/
private theorem exists_homotopyRel_of_forall_pathComponentIn_subset
    (hW : ∀ x ∈ W, pathComponentIn A x ⊆ W) {C' : Set W} (hC' : ∀ w : W, w ∈ C' ↔ (w : X) ∈ C)
    {r : C(A, A)} (hr : ∀ x, (r x : X) ∈ C)
    (G : (ContinuousMap.id A).HomotopyRel r {x | (x : X) ∈ C}) :
    ∃ r' : C({w : W | (w : X) ∈ A}, {w : W | (w : X) ∈ A}),
      (∀ w, (r' w : W) ∈ C') ∧
        Nonempty ((ContinuousMap.id _).HomotopyRel r' (Subtype.val ⁻¹' C')) := by
  let j : C({w : W | (w : X) ∈ A}, A) := ⟨fun w ↦ ⟨w.val, w.property⟩, by fun_prop⟩
  -- The track of a point of `W` is path connected in `A`, so it stays in `W`.
  have hG (t : unitInterval) (w : {w : W | (w : X) ∈ A}) : (G (t, j w) : X) ∈ W := by
    refine hW w.val w.val.property (((isPathConnected_range
      (f := fun s : unitInterval ↦ (G (s, j w) : X)) (by fun_prop)).subset_pathComponentIn
        ⟨0, ?_⟩ ?_) ⟨t, rfl⟩)
    · exact congrArg Subtype.val (G.apply_zero (j w))
    · rintro _ ⟨s, rfl⟩
      exact (G (s, j w)).property
  let H : C(unitInterval × {w : W | (w : X) ∈ A}, {w : W | (w : X) ∈ A}) :=
    ⟨fun z ↦ ⟨⟨G (z.1, j z.2), hG z.1 z.2⟩, (G (z.1, j z.2)).property⟩, by fun_prop⟩
  have hH (z) : ((H z : W) : X) = G (z.1, j z.2) := rfl
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (.id _)), fun w ↦ ?_,
    ⟨{ H with
      map_zero_left := fun w ↦ Subtype.ext (Subtype.ext ?_)
      map_one_left := fun _ ↦ rfl
      prop' := fun t w hw ↦ Subtype.ext (Subtype.ext ?_) }⟩⟩
  · refine (hC' _).2 ?_
    exact ((hH (1, w)).trans (congrArg Subtype.val (G.apply_one (j w)))) ▸ hr (j w)
  · exact (hH (0, w)).trans (congrArg Subtype.val (G.apply_zero (j w)))
  · exact (hH (t, w)).trans (congrArg Subtype.val (G.eq_fst t (x := j w) ((hC' w).1 hw)))

/-- The restriction of a chart of `X` to an open subset `W` containing the point `x`: Mathlib's
`OpenPartialHomeomorph.subtypeRestr`, for a set `W` in place of a bundled open set. -/
private def restrictChart {V : Type*} [TopologicalSpace V] (hWo : IsOpen W)
    (φ : OpenPartialHomeomorph X V) (x : W) : OpenPartialHomeomorph W V :=
  φ.subtypeRestr (s := ⟨W, hWo⟩) ⟨x⟩

section RestrictChart

variable {V : Type*} [TopologicalSpace V] (hWo : IsOpen W) (φ : OpenPartialHomeomorph X V) (x : W)

private theorem restrictChart_apply (w : W) : restrictChart hWo φ x w = φ w := rfl

private theorem mem_source_restrictChart {w : W} :
    w ∈ (restrictChart hWo φ x).source ↔ (w : X) ∈ φ.source :=
  (φ.subtypeRestr_source (s := ⟨W, hWo⟩) ⟨x⟩ ▸ Iff.rfl)

private theorem mem_target_restrictChart {v : V} (hv : v ∈ φ.target) (hvW : φ.symm v ∈ W) :
    v ∈ (restrictChart hWo φ x).target := by
  have h := φ.map_subtype_source (s := ⟨W, hWo⟩) ⟨x⟩ (x := ⟨φ.symm v, hvW⟩) (φ.map_target hv)
  rwa [φ.right_inv hv] at h

private theorem coe_restrictChart_symm_apply {v : V} (hv : v ∈ φ.target) (hvW : φ.symm v ∈ W) :
    ((restrictChart hWo φ x).symm v : X) = φ.symm v :=
  φ.subtypeRestr_symm_apply (U := ⟨W, hWo⟩) ⟨x⟩ (mem_target_restrictChart hWo φ x hv hvW)

end RestrictChart

/-- **The cell of a chart is joined to its centre below the critical level.** In a chart `φ` in
which `f = a - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²`, every point of the disc
`{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k}` is joined to the centre of the chart in the sublevel `{f ≤ a}`. -/
private theorem joinedIn_symm_zero_of_mem_cell {n k : ℕ} {f : X → ℝ} {a ε : ℝ}
    {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ φ.target)
    (hf : ∀ y ∈ φ.source, f y = a + ∑ j, (if j.val < k then -1 else 1) * φ y j ^ 2) {x : X}
    (hx : x ∈ φ.source) (hxε : ‖φ x‖ ^ 2 ≤ ε) (hx0 : ∀ j : Fin n, k ≤ j.val → φ x j = 0) :
    JoinedIn {y | f y ≤ a} (φ.symm 0) x := by
  let D := closedBall 0 √ε ∩ {y : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, k ≤ j.val → y j = 0}
  have hD : Convex ℝ D := by
    refine (convex_closedBall _ _).inter fun y hy z hz s t _ _ _ j hj ↦ ?_
    simp [hy j hj, hz j hj]
  have hxD : φ x ∈ D :=
    ⟨mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le hxε), hx0⟩
  have h := ((hD.isPathConnected ⟨_, hxD⟩).joinedIn 0
    ⟨mem_closedBall_self (Real.sqrt_nonneg _), fun _ _ ↦ rfl⟩ _ hxD).map
      (φ.continuousOn_symm.mono hdisc)
  rw [φ.left_inv hx] at h
  refine h.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_ofPred_eq, hf _ (φ.map_target (hdisc hy)), φ.right_inv (hdisc hy)]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j _ ↦ ?_)
  split_ifs with hj
  · linarith [sq_nonneg (y j)]
  · simp [hy.2 j (not_lt.1 hj)]

section Cell

variable {n k : ℕ} {f : X → ℝ} {a b ε : ℝ} {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
  (hWo : IsOpen W) (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W) (hab : a < b)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ φ.target)
  (hf : ∀ y ∈ φ.source, f y = a + ∑ j, (if j.val < k then -1 else 1) * φ y j ^ 2)
include hWb hab hdisc hf

/-- The cell of a chart with centre `x`, on a level below `b`, lies in a union `W` of path
components of `{f < b}` exactly when `x` does. -/
private theorem mem_iff_of_mem_cell {x y : X} (hx : φ.symm 0 = x)
    (hy : y ∈ φ.source ∩ φ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k ≤ j.val → y j = 0}) :
    y ∈ W ↔ x ∈ W := by
  have h := (hx ▸ joinedIn_symm_zero_of_mem_cell hdisc hf hy.1 hy.2.1 hy.2.2).mono
    (ofPred_subset_ofPred.2 fun z hz ↦ lt_of_le_of_lt hz hab)
  exact ⟨fun hyW ↦ hWb y hyW h.symm, fun hxW ↦ hWb x hxW h⟩

variable {x : W} (hx : φ.symm 0 = x)
include hx

/-- The characteristic map of the cell of a chart with centre in `W` is that of the restricted
chart. -/
private theorem coe_morseCellMap_restrictChart (hε : 0 < ε) (hk : k ≤ n)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    ((restrictChart hWo φ x).morseCellMap hk ε w : X) = φ.morseCellMap hk ε w := by
  have hcell := (OpenPartialHomeomorph.morseCellMap_image_closedBall hdisc hk hε).subset
    (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw))
  have hv := φ.map_source hcell.1
  rw [OpenPartialHomeomorph.apply_morseCellMap hdisc hk hw] at hv
  have hW := (mem_iff_of_mem_cell hWb hab hdisc hf hx hcell).2 x.property
  simp only [OpenPartialHomeomorph.morseCellMap_def] at hW ⊢
  exact coe_restrictChart_symm_apply hWo _ _ hv hW

/-- The restriction to `W` of a chart with centre in `W` contains the disc of the chart in its
target. -/
private theorem closedBall_inter_subset_target_restrictChart (hε : 0 ≤ ε) :
    closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆
      (restrictChart hWo φ x).target := fun y hy ↦ by
  refine mem_target_restrictChart hWo _ _ (hdisc hy)
    ((mem_iff_of_mem_cell hWb hab hdisc hf hx ⟨φ.map_target (hdisc hy), ?_⟩).2 x.property)
  rw [mem_preimage, φ.right_inv (hdisc hy)]
  exact ⟨(Real.le_sqrt (norm_nonneg _) hε).1 (mem_closedBall_zero_iff.1 hy.1), hy.2⟩

end Cell

end Topology

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hX : IsAdaptedPseudoGradient f X) {ι : Type u} {c : ι → ℝ}

variable {W : Set M}

/-- **The projection from the pullback of a fibration over a region to a Latour cell, as a map of
pairs.** Let `g : Ū(x) ⟶ W` lift the end point map of the Latour cell of `x` to `W ⊆ M`, and let
`p : T ⟶ W`. For `a ≤ b` with `f x ≤ b`, the projection `(w, t) ↦ t` maps the pullback of `p` along
`g` to the part of `T` over `{f ≤ b}`, and its part over the broken half-trajectories ending in
`{f ≤ a}` to the part of `T` over `{f ≤ a}`. -/
def regionLatourCellPullbackPairMap {x : M} (g : TopCat.of (hX.morseLatourCell c x) ⟶ TopCat.of W)
    (hg : ∀ w : hX.morseLatourCell c x, (g w : M) = (w : M × (c ⁻¹' Iio (f x) → M)).1)
    {T : TopCat.{u}} (p : T ⟶ TopCat.of W) {a b : ℝ} (hab : a ≤ b) (hxb : f x ≤ b) :
    TopPair.ofSubset (TopCat.pullbackFst g p ⁻¹'
        {w : hX.morseLatourCell c x | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a}) ⟶
      sublevelPair (fun t ↦ f (p t : W)) hab :=
  TopCat.pullbackPreimagePairMap p g (sublevel_mono (fun w : W ↦ f w) hab)
    (fun w ↦ (congrArg f (hg w)).trans_le ((hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w.property)).trans hxb)) fun w hw ↦ (congrArg f (hg w)).trans_le hw

/-- The projection from the pullback to a Latour cell sends `(w, t)` to `t`. -/
lemma coe_regionLatourCellPullbackPairMap_fst_apply {x : M}
    (g : TopCat.of (hX.morseLatourCell c x) ⟶ TopCat.of W)
    (hg : ∀ w : hX.morseLatourCell c x, (g w : M) = (w : M × (c ⁻¹' Iio (f x) → M)).1)
    {T : TopCat.{u}} (p : T ⟶ TopCat.of W) {a b : ℝ} (hab : a ≤ b) (hxb : f x ≤ b)
    (y : {y : hX.morseLatourCell c x × T // g y.1 = p y.2}) :
    (ConcreteCategory.hom (Y := TopCat.of {t : T | f (p t : W) ≤ b})
      (TopPair.Hom.fst (hX.regionLatourCellPullbackPairMap g hg p hab hxb)) y).val = y.val.2 :=
  TopCat.coe_pullbackPreimagePairMap_fst_apply _ _ _ _ _

/-! ### The charts of a level in the region -/

section Charts

/-- **Simultaneous charts at the critical points of a level**, as in
`TauCeti.IsAdaptedPseudoGradient.exists_charts_criticalPoints_inter_level`, centred at these
points. -/
private theorem exists_centred_charts (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (a : ℝ) :
    ∃ (ψ : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →
        PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞) (δ : ℝ),
      0 < δ ∧ Pairwise (Disjoint on fun x ↦ (ψ x).source) ∧
      criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc (a - δ) (a + δ) ⊆ ⋃ x, (ψ x).source ∧
      (∀ x, ∀ y ∈ (ψ x).source, f y = a +
          ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) * ψ x y i ^ 2) ∧
      (∀ x, closedBall 0 √(2 * δ) ⊆ (ψ x).target) ∧
      (∀ x, (ψ x).toOpenPartialHomeomorph.symm 0 = x) ∧
      ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}),
        (∀ y, (y ∈ hX.flow.unstableSet x ∧ a - δ < f y) ↔ y ∈ (ψ x).source ∧
          ‖ψ x y‖ ^ 2 < δ ∧ ∀ j : Fin (Module.finrank ℝ E),
            manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → ψ x y j = 0) ∧
        ∀ w ∈ hX.morseLatourCellBoundary c x,
          f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - δ := by
  obtain ⟨ψ, δ, hδ, hdisj, hcrit, h⟩ := hX.exists_charts_criticalPoints_inter_level hf hc a
  refine ⟨ψ, δ, hδ, hdisj, hcrit, fun x ↦ (h x).1, fun x ↦ (h x).2.1, fun x ↦ ?_,
    fun x ↦ (h x).2.2⟩
  have hmem := (((h x).2.2.1 x).1 ⟨hX.mem_unstableSet_self x.property.1,
    (sub_lt_self a hδ).trans_eq x.property.2.symm⟩).1
  rw [← apply_eq_zero_of_mem_criticalPoints_of_mem_source (h x).1 hmem x.property.1]
  exact (ψ x).toOpenPartialHomeomorph.left_inv hmem

variable {a b δ ε : ℝ} {ψ : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) →
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞}

variable (ψ) in
/-- The restriction to `W` of the chart at a critical point in `W`. -/
private abbrev regionChart (hWo : IsOpen W) (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W)) :
    OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  restrictChart hWo (ψ (inclusion inter_subset_left x)).toOpenPartialHomeomorph ⟨x, x.property.2⟩

variable (hWo : IsOpen W) (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W)
  (hdisj : Pairwise (Disjoint on fun x ↦ (ψ x).source))
  (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc (a - δ) (a + δ) ⊆ ⋃ x, (ψ x).source)
  (hnf : ∀ x, ∀ y ∈ (ψ x).source, f y = a +
    ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) * ψ x y i ^ 2)
  (hball : ∀ x, closedBall 0 √(2 * δ) ⊆ (ψ x).target)
  (hcentre : ∀ x, (ψ x).toOpenPartialHomeomorph.symm 0 = x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
include hball in
private theorem closedBall_inter_subset_target (hε : 0 ≤ ε) (hεδ : ε ≤ δ)
    (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a})) (k : ℕ) :
    closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆ (ψ x).target :=
  inter_subset_left.trans
    ((closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hball x))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
include hdisj in
private theorem pairwise_disjoint_source_regionChart :
    Pairwise (Disjoint on fun x ↦ (regionChart ψ hWo x).source) := fun _ _ hxy ↦
  disjoint_left.2 fun _ hwx hwy ↦ disjoint_left.1 (hdisj (fun h ↦ hxy (inclusion_injective _ h)))
    ((mem_source_restrictChart hWo _ _).1 hwx) ((mem_source_restrictChart hWo _ _).1 hwy)

include hWb hdisj hcrit hnf hball hcentre in
/-- **The upper sublevel of a region deforms onto the lower one with cells attached.** The
deformation of `{f ≤ a + ε}` onto `{f ≤ a - ε}` with the cells of the critical points on the level
`a` attached restricts to `W`, where only the cells of the critical points in `W` occur. -/
private theorem exists_region_union_cells_homotopyRel (hf : IsMorse 𝓘(ℝ, E) f) (hab : a < b)
    (hε : 0 < ε) (hεδ : ε ≤ δ / 2) (hεb : a + ε < b) :
    ∃ r : C({w : W | f w ≤ a + ε}, {w : W | f w ≤ a + ε}),
      let C : Set W := {w | f w ≤ a - ε} ∪
        ⋃ x, (regionChart ψ hWo x).source ∩ regionChart ψ hWo x ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧
          ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → y j = 0}
      (∀ w, (r w : W) ∈ C) ∧ Nonempty ((ContinuousMap.id _).HomotopyRel r (Subtype.val ⁻¹' C)) := by
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) :=
    (hf.finite_criticalPoints.inter_of_left _).to_subtype
  obtain ⟨r, -, ⟨G⟩⟩ := exists_sublevel_union_cells_deformation hf.contMDiff ψ hdisj (ε := ε)
    (fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f x) (fun x ↦ (closedBall_subset_closedBall
      (Real.sqrt_le_sqrt (by linarith))).trans (hball x)) hnf
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
    ((inter_subset_inter_right _ (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))).trans
      hcrit)
  refine exists_homotopyRel_of_forall_pathComponentIn_subset (W := W)
    (fun x hx ↦ (pathComponentIn_mono
      (ofPred_subset_ofPred.2 fun y hy ↦ hy.trans_lt hεb)).trans (hWb x hx))
    (fun w ↦ or_congr Iff.rfl ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩) (fun x ↦ (r x).property.2) G.symm
  · obtain ⟨x, hx, hy⟩ := mem_iUnion.1 hw
    exact mem_iUnion.2 ⟨inclusion inter_subset_left x, (mem_source_restrictChart hWo _ _).1 hx, hy⟩
  · obtain ⟨x, hx, hy⟩ := mem_iUnion.1 hw
    have hxW := (mem_iff_of_mem_cell hWb hab (φ := (ψ x).toOpenPartialHomeomorph)
      (closedBall_inter_subset_target hball hε.le (by linarith) x _) (hnf x) (hcentre x)
        ⟨hx, hy⟩).1 w.property
    exact mem_iUnion.2 ⟨⟨x, x.property, hxW⟩, (mem_source_restrictChart hWo _ _).2 hx, hy⟩

end Charts

/-- **The Latour cells of a region carry the homology of a fibration across a critical level.** Let
`W` be an open union of path components of the strict sublevel `{f < b}` of a Morse function `f`,
let `a < b`, and for each critical point `x` in `W` on the level `a` let `g x : Ū(x) ⟶ W` lift the
end point map of its Latour cell. Then for all small `ε > 0` and every Serre fibration `p : T ⟶ W`,
the projections from the pullbacks of `p` along the maps `g x` exhibit the homology of the part of
`T` over `{f ≤ a + ε}`, relative to the part over `{f ≤ a - ε}`, as the coproduct of the homologies
of these pullbacks relative to their parts over `{f ≤ a - ε}`. The width `ε₀` does not depend on the
fibration, which need not extend to `M`. -/
theorem exists_nonempty_isColimit_cofan_singularHomologyMap_regionLatourCellPullbackPairMap
    (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hWo : IsOpen W) {a b : ℝ} (hab : a < b)
    (hWb : ∀ x ∈ W, pathComponentIn {y | f y < b} x ⊆ W)
    (g : ∀ x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W),
      TopCat.of (hX.morseLatourCell c x) ⟶ TopCat.of W)
    (hg : ∀ (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W)) (w : hX.morseLatourCell c x),
      (g x w : M) = (w : M × (c ⁻¹' Iio (f x) → M)).1) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε ≤ ε₀ → ∀ {T : TopCat.{u}} (p : T ⟶ TopCat.of W),
      TopCat.serreFibrations p → ∀ (R : Type u) [Ring R] (k : ℕ),
        Nonempty (IsColimit (Cofan.mk
          ((sublevelPair (fun t ↦ f (p t : W)) (a := a - ε) (b := a + ε)
            (by linarith)).singularHomology (ModuleCat.of R R) k)
          fun x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W) ↦
            TopPair.singularHomologyMap (hX.regionLatourCellPullbackPairMap (g x) (hg x) p
              (a := a - ε) (b := a + ε) (by linarith) (by rw [x.property.1.2]; linarith))
              (ModuleCat.of R R) k)) := by
  obtain ⟨ψ, δ, hδ, hdisj, hcrit, hnf, hball, hcentre, hu⟩ := hX.exists_centred_charts hf hc a
  refine ⟨min (δ / 2) ((b - a) / 2), by simp [hδ, hab], fun ε hε hεδ T p hp R _ k ↦ ?_⟩
  have hεb : a + ε < b := by linarith [hεδ.trans (min_le_right _ _)]
  replace hεδ := hεδ.trans (min_le_left _ _)
  let i := inclusion (inter_subset_left (s := criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a}) (t := W))
  let φ := regionChart ψ hWo
  let ind (x : ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W)) := manifoldMorseIndex 𝓘(ℝ, E) f x
  have hk (x) : ind x ≤ Module.finrank ℝ E := manifoldMorseIndex_le_finrank
  have hdiscM (x) := closedBall_inter_subset_target hball hε.le (by linarith) (i x) (ind x)
  have hdisc (x) := closedBall_inter_subset_target_restrictChart hWo hWb hab (hdiscM x)
    (hnf (i x)) (x := ⟨x, x.property.2⟩) (hcentre (i x)) hε.le
  have hdisj' := pairwise_disjoint_source_regionChart hWo hdisj
  have hnf' (x) : ∀ y ∈ (φ x).source, f y = a +
      ∑ j, (if j.val < ind x then -1 else 1) * φ x y j ^ 2 := fun y hy ↦
    hnf (i x) y ((mem_source_restrictChart hWo _ _).1 hy)
  have : Finite ↥(criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' {a} ∩ W) :=
    ((hf.finite_criticalPoints.inter_of_left _).inter_of_left _).to_subtype
  have hfW : Continuous fun w : W ↦ f w := hf.contMDiff.continuous.comp continuous_subtypeVal
  let := morseRelCWComplex hfW φ hdisj' ind hk hε hdisc hnf'
  have := finite_morseRelCWComplex hfW φ hdisj' ind hk hε hdisc hnf'
  have hCA := sublevel_union_cells_subset_sublevel φ hk hε hdisc hnf'
  obtain ⟨r, hr, ⟨G⟩⟩ := exists_region_union_cells_homotopyRel hWo hWb hdisj hcrit hnf hball hcentre
    hf hab hε hεδ hεb
  let e := ((Equiv.sigmaCongrRight fun m ↦ morseRelCWComplexCellEquiv hfW φ hdisj' ind hk hε hdisc
    hnf' m).trans (Equiv.sigmaFiberEquiv ind)).symm
  simp only [regionLatourCellPullbackPairMap]
  refine TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap (p := p)
    (cellFrontier_morseRelCWComplex_subset hfW φ hdisj' ind hk hε hdisc hnf') hCA hp R
    (TopCat.isZero_singularHomology_preimage_of_homotopyRel hp hCA G hr (ModuleCat.of R R)) e g _
    (fun x w hw ↦ (congrArg f (hg x w)).trans_le hw) (fun x ↦ ?_) k
  -- The Latour cell of `x` is its lower part with one disc, over the cell of the chart at `x`.
  obtain ⟨cw, -, hfr, j, hj, hz⟩ := hX.exists_relCWComplex_morseLatourCell
    (ψ (i x)).toOpenPartialHomeomorph (hk x) x.property.1.1 x.property.1.2
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall
      (Real.sqrt_le_sqrt (by linarith)))).trans (hball (i x))) (hu (i x)).1 (hu (i x)).2
        (hnf (i x)) hε (by linarith)
  refine ⟨cw, j, hfr _ j, hj, fun z hz' ↦ Subtype.ext ((hg x _).trans ((hz z hz').trans ?_))⟩
  -- The cell `e x` is the cell of the chart `φ x`, as in the case of the whole manifold.
  have hE : morseRelCWComplexCellEquiv hfW φ hdisj' ind hk hε hdisc hnf' (ind x) (e x).snd =
    ⟨x, rfl⟩ := Equiv.apply_symm_apply _ _
  have hmap := congrFun (coe_map_morseRelCWComplex hfW φ hdisj' ind hk hε hdisc hnf' (ind x)
    (e x).snd) z
  rw [hE] at hmap
  refine Eq.trans ?_ (congrArg Subtype.val hmap.symm)
  exact (coe_morseCellMap_restrictChart hWo hWb hab (φ := (ψ (i x)).toOpenPartialHomeomorph)
    (x := ⟨x, x.property.2⟩) (hdiscM x) (hnf (i x)) (hcentre (i x)) hε (hk x)
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 hz'))).symm

end IsAdaptedPseudoGradient

end TauCeti
