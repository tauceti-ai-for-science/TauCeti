/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.MatchingPair
public import TauCeti.RingTheory.Hilbert90.Unitary
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.Charpoly.Congruence
import TauCeti.RingTheory.Hilbert90.SkewCayley

/-!
# Split cocycles and matching pairs at a principal congruence level

Let `O` be a profinite commutative ring with involution (`TauCeti.IsProfiniteRing O`), integrally
closed in a commutative star `O`-algebra `R`, and `τ` a ring endomorphism of `O` commuting with
`star`, tame at a `star`-fixed level `m = u * M` with exponent `p`, with an element of trace `1`
and fixing some `c` with `c - star c` a unit. Let `σ` be a ring endomorphism of `R` commuting with
`star` and extending `τ`. For `v : R` with `m * v = u` and `u * v = v`, let `L` be the
`σ`-stable group of unitary `g` over `R` such that `v • (g - 1)` has entries in `O`. Then the
cocycles of `L` split on the support of `u`, and the indicator of `L` and its pull-back along any
`j` form a matching pair, for every `D ≤ Rˣ` containing the units `1 + M * y` with `y ∈ O`.

## Main results

* `Matrix.star_smul_sub_one_mul_one_add_smul_eq_neg`: for a unitary `γ`, a self-adjoint `v` and
  `a * v * v = v`, the element `B = v • (γ - 1)` satisfies `star B * (1 + a • B) = -B`.
* `TauCeti.TameHilbert90.exists_isNormRoot_and_mem_of_congruence`: for `g ∈ L` whose lift
  `1 + m • Y` is invertible and whose characteristic polynomial `P` is fixed by `σ`, some norm root
  `z` for `P` has all its unitary root quotients at elements of `L` in `L`.
* `TauCeti.TameHilbert90.twistedCocycleSplitsOn_and_isMatchingPair_of_congruence`: the cocycles
  of `L` split on the support of `u`, and the indicator of `L` and its pull-back along `j` form a
  matching pair.

## References

* P. Scholze, *The Langlands–Kottwitz approach for some simple Shimura varieties*, Invent. Math.
  192 (2013), Prop. 2.1.
* Ported from `New.cocyclesSplit_and_isMatchingPair_of_congruence` and its auxiliary lemmas
  (`New.star_smul_sub_one_mul_one_add_smul_eq_neg`, `New.exists_twisted_root_of_smul_sub_one`,
  `New.exists_isNormRoot_and_mem_of_mem`, `New.cocyclesSplit_of_congruence`) in
  `src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` of the Riemann Hypothesis repository
  (<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0,
  descended from <https://github.com/lsernau/grh-lean>).
-/

public section

open Polynomial Matrix

namespace Matrix

/-- For a unitary `γ`, a self-adjoint `v` and `a` with `a * v * v = v`, the element
`B = v • (γ - 1)` satisfies `star B * (1 + a • B) = -B`. -/
theorem star_smul_sub_one_mul_one_add_smul_eq_neg {R A : Type*} [CommRing R] [StarRing R]
    [Ring A] [StarRing A] [Algebra R A] [StarModule R A] {a v : R} (hav : a * v * v = v)
    (hv : star v = v) (γ : unitary A) :
    star (v • ((γ : A) - 1)) * (1 + a • v • ((γ : A) - 1)) = -(v • ((γ : A) - 1)) := by
  have hvav : v * (a * v) = v := by rw [← mul_assoc, mul_comm v a, hav]
  rw [star_smul, hv, star_sub, star_one, smul_smul, mul_add, mul_one, smul_mul_smul_comm, hvav,
    ← smul_add,
    ← smul_neg, sub_mul, mul_sub, mul_sub, Unitary.coe_star_mul_self, one_mul, mul_one]
  congr 1
  noncomm_ring

end Matrix

/-- In a commutative ring, `m * v = u` and `u * v = v` make `u` idempotent. -/
theorem IsIdempotentElem.of_mul_eq_of_mul_eq {R : Type*} [CommRing R] {m u v : R}
    (hmv : m * v = u) (huv : u * v = v) : IsIdempotentElem u := by
  unfold IsIdempotentElem
  linear_combination (1 - u) * hmv + m * huv

/-- In a commutative ring, the relations `m * v = u`, `u * v = v` and `u * m = m` determine `u`
and `v` from `m`: a ring endomorphism `φ` fixing `m` fixes `u` and `v`. -/
theorem RingHom.apply_eq_self_of_mul_eq {R : Type*} [CommRing R] {m u v : R} (hmv : m * v = u)
    (huv : u * v = v) (hum : u * m = m) {φ : R →+* R} (hφ : φ m = m) : φ u = u ∧ φ v = v := by
  have hmφv : m * φ v = φ u := by rw [← hmv, map_mul, hφ]
  have hφuv : φ u * φ v = φ v := by rw [← map_mul, huv]
  have hφum : φ u * m = m := by rw [← hφ, ← map_mul, hum]
  have hu : φ u = u := by
    linear_combination (u - 1) * hmφv - φ v * hum + (1 - φ u) * hmv + v * hφum
  exact ⟨hu, by linear_combination (φ v + v) * hu - hφuv - φ v * hmv + v * hmφv + huv⟩

namespace TauCeti.TameHilbert90

open Finset

-- The index type `n` lies in `Type`, so that the matrices over `R` indexed by `n` and by `Fin k`
-- (in `Matrix.IsNormRoot`) lie in the same universe as the algebras in
-- `exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm_of_charpoly`.
variable {O R : Type*} {n : Type} [CommRing O] [StarRing O] [IsProfiniteRing O] [CommRing R]
  [StarRing R] [Algebra O R] [StarModule O R] [IsIntegrallyClosedIn O R] [Fintype n] [DecidableEq n]

/-- **Norm roots at a congruence level.** Let `O`, `τ`, `σ`, `m = u * M` and `v` be as in
`twistedCocycleSplitsOn_and_isMatchingPair_of_congruence`. Let `L` be the group of unitary `g`
over `R` with `v • (g - 1)` over `O`, and `D ≤ Rˣ` contain the units `1 + M * y`. If `g` is
unitary with `v • (g - 1) = Y` over `O` and `σ` fixes the characteristic polynomial `P` of `g`,
then some norm root `z` for `P` (`Matrix.IsNormRoot`) is such that every unitary root
quotient `a` of `u • z` at a unitary `γ ∈ L` with characteristic polynomial `P` lies in `L`. -/
theorem exists_isNormRoot_and_mem_of_congruence {τ : O →+* O} {p : ℕ} {m : O}
    (h_tame : IsTameAtLevel τ p m) {e : O} (he : ∑ i ∈ range p, (τ ^ i) e = 1)
    (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O} (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {σ : R →+* R}
    (hστ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x)) {u M : O} {v : R}
    (hm_eq : u * M = m) (hmv : algebraMap O R m * v = algebraMap O R u)
    (huv : algebraMap O R u * v = v) {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔ ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    {D : Subgroup Rˣ}
    (hD : ∀ d : Rˣ, (∃ y : O, (d : R) = 1 + algebraMap O R (M * y)) → d ∈ D)
    {g : unitary (Matrix n n R)} {Y : Matrix n n O}
    (hY : Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    (hP : (g : Matrix n n R).charpoly.map σ = (g : Matrix n n R).charpoly) :
    ∃ z : R[X], IsNormRoot n σ p (algebraMap O R u) D (g : Matrix n n R).charpoly z ∧
      ∀ γ a : unitary (Matrix n n R), (γ : Matrix n n R).charpoly = (g : Matrix n n R).charpoly →
        IsRootQuotient (algebraMap O R u • z) (γ : Matrix n n R) (a : Matrix n n R) →
        γ ∈ L → a ∈ L := by
  set ι := algebraMap O R with hι
  have h_inj : Function.Injective ι := IsIntegralClosure.algebraMap_injective O O R
  have hum : ι u * ι m = ι m := by
    rw [← hm_eq, map_mul, ← mul_assoc, (IsIdempotentElem.of_mul_eq_of_mul_eq hmv huv).eq]
  obtain ⟨hu_star, hv_star⟩ : star (ι u) = ι u ∧ star v = v := by
    simpa only [starRingEnd_apply] using RingHom.apply_eq_self_of_mul_eq hmv huv hum
      (φ := starRingEnd R) (by rw [starRingEnd_apply, ← algebraMap_star_comm, hm_star])
  have hσv : σ v = v :=
    (RingHom.apply_eq_self_of_mul_eq hmv huv hum (by rw [← hστ, h_tame.map_level])).2
  -- `ψ` applies `ι` to the entries: an injective `O`-algebra map commuting with `star`
  let ψ : Matrix n n O →ₐ[O] Matrix n n R := (Algebra.ofId O R).mapMatrix
  have hψ (Z : Matrix n n O) : ψ Z = Z.map ι := by ext; simp [ψ, hι]
  have hψ_inj : Function.Injective ψ := fun Z₁ Z₂ h ↦
    Matrix.map_injective h_inj (by rwa [hψ, hψ] at h)
  have hψ_star (Z : Matrix n n O) : ψ (star Z) = star (ψ Z) := by
    rw [hψ, hψ, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_map _
      (algebraMap_star_comm (A := R))]
  -- `Y` satisfies the relation `Yᴴ * (1 + m • Y) = -Y`, checked after applying `ψ`
  have hY_rel : Y.conjTranspose * (1 + m • Y) = -Y := by
    refine hψ_inj ?_
    rw [← star_eq_conjTranspose, map_mul, map_add, map_one, map_smul, map_neg, hψ_star, hψ Y, hY,
      ← algebraMap_smul R m]
    exact star_smul_sub_one_mul_one_add_smul_eq_neg (by rw [hmv, huv]) hv_star g
  obtain ⟨z, z', h_at⟩ := exists_aeval_mul_eq_one_and_isRootQuotient_twistedNorm_of_charpoly
    h_tame he hτ_star hc hc_unit hm_star hY_rel
    (charpoly_map_eq_self_of_map_eq_smul_sub_one h_inj hστ hσv hY hP)
  -- `qr` is `r` read in the coordinate `v • (X - 1)`; it carries `τ` on coefficients to `σ`
  let q : O[X] →+* R[X] := (compRingHom (C v * (X - 1))).comp (mapRingHom ι)
  have hq (r : O[X]) : q r = (r.map ι).comp (C v * (X - 1)) := by simp [q]
  have hq_map (r : O[X]) : q (r.map τ) = (q r).map σ := by
    have h_comp : ι.comp τ = σ.comp ι := RingHom.ext hστ
    simp [q, Polynomial.map_map, h_comp, Polynomial.map_comp, hσv]
  have h_self {γ : unitary (Matrix n n R)}
      (hγ : (γ : Matrix n n R).charpoly = (g : Matrix n n R).charpoly) :
      aeval (γ : Matrix n n R) (g : Matrix n n R).charpoly = 0 := by
    rw [← hγ, aeval_self_charpoly]
  have h_atγ {γ : unitary (Matrix n n R)}
      (hγ : (γ : Matrix n n R).charpoly = (g : Matrix n n R).charpoly) :=
    h_at (aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one hY (h_self hγ))
  -- `m • B'` is `u • (γ - 1)` for `B' = v • (γ - 1)`
  have h_smul (γ : Matrix n n R) : m • v • (γ - 1) = ι u • (γ - 1) := by
    rw [← algebraMap_smul R m, smul_smul, hmv]
  refine ⟨q (1 + m • z), ⟨?_, fun γ hγ ↦ ⟨fun k B hB ↦ ?_, ?_⟩⟩, fun γ a hγ ha hγL ↦ ?_⟩
  · -- `(1 - u) • m = 0`
    have h_um : (1 - ι u) * ι m = 0 := by rw [sub_mul, one_mul, hum, sub_self]
    simp only [map_add, map_one, smul_eq_C_mul, map_mul, smul_add, mul_one]
    simp only [hq, Polynomial.map_C, C_comp, ← mul_assoc]
    rw [← C_mul, h_um, C_0, zero_mul, add_zero]
  · -- the determinant of the root at `B` is a unit `1 + m * w`, which lies in `D`
    have h_r := aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one hY hB
    have h_prod := (h_at h_r).1
    obtain ⟨w, w', h_inv, h_det⟩ :=
      exists_det_one_add_smul_aeval_eq_of_map_eq_smul_sub_one hY hB h_prod
    let d : Rˣ := Units.mkOfMulEqOne (1 + ι (m * w)) (1 + ι (m * w')) h_inv
    have hd : (d : R) = 1 + ι (m * w) := Units.val_mkOfMulEqOne h_inv
    refine ⟨d, hD d ⟨u * w, ?_⟩, ?_⟩
    · rw [hd, ← hm_eq, mul_comm u M, mul_assoc]
    · rw [hd, ← h_det, hq, aeval_map_comp_C_mul_sub_one, map_add, map_one, map_smul]
  · -- `1 + u • (γ - 1)` is `1 + m • B'` with `B' = v • (γ - 1)`
    have h_rel : star (v • ((γ : Matrix n n R) - 1)) * (1 + m • v • ((γ : Matrix n n R) - 1)) =
        -(v • ((γ : Matrix n n R) - 1)) := by
      rw [← algebraMap_smul R m]
      exact star_smul_sub_one_mul_one_add_smul_eq_neg (by rw [hmv, huv]) hv_star γ
    have h_norm := (h_atγ hγ).2 h_rel
    rw [isRootQuotient_iff] at h_norm ⊢
    have h_tw : q (MonoidHom.twistedNorm (mapRingHom τ : O[X] →* O[X]) p (1 + m • z)) =
        MonoidHom.twistedNorm (mapRingHom σ : R[X] →* R[X]) p (q (1 + m • z)) :=
      MonoidHom.map_twistedNorm (q : O[X] →* R[X])
      (τ := (mapRingHom τ : O[X] →* O[X])) (τ' := (mapRingHom σ : R[X] →* R[X]))
      (fun r ↦ by simpa using hq_map r) p (1 + m • z)
    rwa [← h_tw, hq, aeval_map_comp_C_mul_sub_one, ← h_smul]
  · -- write `v • (a - 1)` as the image of a matrix over `O`
    obtain ⟨Yγ, hYγ⟩ := (hL γ).mp hγL
    set B := v • ((γ : Matrix n n R) - 1)
    have hB : B = ψ Yγ := by rw [hψ, hYγ]
    have h_inv : aeval B ((1 + m • z') * (1 + m • z)) = 1 := (h_atγ hγ).1
    -- `u • a = u • (Z * star Z')` with `Z = (1 + m • z)(B)`, `Z' = (1 + m • z')(B)`
    have h_ua : ι u • (a : Matrix n n R) =
        ι u • (aeval B (1 + m • z) * star (aeval B (1 + m • z'))) := by
      rw [isRootQuotient_iff, map_smul, star_smul, hu_star, mul_smul_comm, hq,
        aeval_map_comp_C_mul_sub_one] at ha
      calc ι u • (a : Matrix n n R)
          = ι u • (a : Matrix n n R) * star (aeval B ((1 + m • z') * (1 + m • z))) := by
            rw [h_inv, star_one, mul_one]
        _ = ι u • (aeval B (1 + m • z) * star (aeval B (1 + m • z'))) := by
            rw [map_mul, star_mul, ← mul_assoc, smul_mul_assoc, ha, smul_mul_assoc]
    refine (hL a).mpr
      ⟨u • (aeval Yγ z + star (aeval Yγ z') + m • (aeval Yγ z * star (aeval Yγ z'))), ?_⟩
    rw [← hψ, map_smul, map_add, map_add, map_smul, map_mul, hψ_star,
      ← aeval_algHom_apply, ← aeval_algHom_apply, ← hB]
    have hva :
        v • (a : Matrix n n R) = v • (aeval B (1 + m • z) * star (aeval B (1 + m • z'))) := by
      rw [← huv, mul_comm (ι u) v, mul_smul, mul_smul, h_ua]
    have hZ : aeval B (1 + m • z) * star (aeval B (1 + m • z')) - 1 =
        m • (aeval B z + star (aeval B z') + m • (aeval B z * star (aeval B z'))) := by
      simp only [map_add, map_one, map_smul, star_add, star_one, star_smul, hm_star, add_mul,
        mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
      abel
    rw [smul_sub, hva, ← smul_sub, hZ, ← algebraMap_smul R u, ← hmv, mul_comm (ι m) v, mul_smul,
      algebraMap_smul]

/-- **Split cocycles and matching pairs at a principal congruence level.** Let `O` be profinite
with involution and integrally closed in `R`. Let `τ` be tame on `O` at the `star`-fixed level
`m = u * M` with exponent `p`, with an element `e` of trace `1`, commuting with `star` and fixing
some `c` with `c - star c` a unit, and let `σ` be a ring endomorphism of `R` commuting with `star`
and extending `τ`. Let `v : R` with `m * v = u` and `u * v = v` (so `u` is idempotent in `R`), and
let `L` be the group of unitary matrices `g` over `R` with `v • (g - 1)` over `O`. Then (a) the
cocycles of `L` split on the support of `u`, and (b) for every `j : A → unitary (Matrix n n R)`,
the indicator of `L` and its pull-back along `j` form a matching pair for every `D ≤ Rˣ`
containing the units `1 + M * y` with `y ∈ O`. -/
theorem twistedCocycleSplitsOn_and_isMatchingPair_of_congruence {τ : O →+* O} {p : ℕ} {m : O}
    (h_tame : IsTameAtLevel τ p m) {e : O} (he : ∑ i ∈ range p, (τ ^ i) e = 1)
    (hτ_star : ∀ x : O, τ (star x) = star (τ x)) {c : O} (hc : τ c = c)
    (hc_unit : IsUnit (c - star c)) (hm_star : star m = m) {σ : R →+* R}
    (hσ : ∀ x : R, σ (star x) = star (σ x))
    (hστ : ∀ x : O, algebraMap O R (τ x) = σ (algebraMap O R x)) {u M : O} {v : R}
    (hm_eq : u * M = m) (hmv : algebraMap O R m * v = algebraMap O R u)
    (huv : algebraMap O R u * v = v) {L : Subgroup (unitary (Matrix n n R))}
    (hL : ∀ g, g ∈ L ↔ ∃ Y : Matrix n n O, Y.map (algebraMap O R) = v • ((g : Matrix n n R) - 1))
    {D : Subgroup Rˣ}
    (hD : ∀ d : Rˣ, (∃ y : O, (d : R) = 1 + algebraMap O R (M * y)) → d ∈ D)
    {A V : Type*} [Zero V] [One V] (j : A → unitary (Matrix n n R)) :
    -- (a)
    MonoidHom.TwistedCocycleSplitsOn (unitaryCuts (.of_mul_eq_of_mul_eq hmv huv))
      (unitaryMap σ hσ) p {true} L ∧
    -- (b)
    IsMatchingPair hσ p (algebraMap O R u) D j L
      ((L : Set _).indicator (1 : unitary (Matrix n n R) → V) ∘ j) ((L : Set _).indicator 1) := by
  classical
  set ι := algebraMap O R
  have h_inj : Function.Injective ι := IsIntegralClosure.algebraMap_injective O O R
  have hu : IsIdempotentElem (ι u) := .of_mul_eq_of_mul_eq hmv huv
  have hum : ι u * ι m = ι m := by rw [← hm_eq, map_mul, ← mul_assoc, hu.eq]
  -- the relations with `ι m` determine `ι u` and `v`, so `star` and `σ` fix them
  obtain ⟨hu_star, -⟩ : star (ι u) = ι u ∧ star v = v := by
    simpa only [starRingEnd_apply] using RingHom.apply_eq_self_of_mul_eq hmv huv hum
      (φ := starRingEnd R) (by rw [starRingEnd_apply, ← algebraMap_star_comm, hm_star])
  obtain ⟨hσu, hσv⟩ :=
    RingHom.apply_eq_self_of_mul_eq hmv huv hum (φ := σ) (by rw [← hστ, h_tame.map_level])
  have hmap_smul (r : O) (Z : Matrix n n O) : (r • Z).map ι = ι r • Z.map ι :=
    Matrix.map_smulₛₗ _ _ r (fun a ↦ by rw [smul_eq_mul, map_mul, smul_eq_mul]) Z
  have hcut_star (g : Matrix n n R) : star (idempotentCut hu g) = idempotentCut hu (star g) := by
    rw [idempotentCut_apply, idempotentCut_apply, star_add, star_smul, star_smul, star_sub,
      star_one, star_one, hu_star]
  -- an element `s ∈ L` has the lift `1 + m • Y`, a unitary matrix over `O` whose image over `R` is
  -- the cut of `s` at `u`
  have h_lift (s : unitary (Matrix n n R)) (hs : s ∈ L) : ∃ Y : Matrix n n O,
      Y.map ι = v • ((s : Matrix n n R) - 1) ∧
      (1 + m • Y).map ι = idempotentCut hu (s : Matrix n n R) ∧
      star (1 + m • Y) * (1 + m • Y) = 1 := by
    obtain ⟨Y, hY⟩ := (hL s).mp hs
    have h_map : (1 + m • Y).map ι = idempotentCut hu (s : Matrix n n R) := by
      rw [Matrix.map_add ι (map_add ι), Matrix.map_one ι (map_zero ι) (map_one ι), hmap_smul, hY,
        smul_smul,
        hmv, idempotentCut_apply, smul_sub, sub_smul, one_smul]
      abel
    refine ⟨Y, hY, h_map, Matrix.map_injective h_inj
      (?_ : (star (1 + m • Y) * (1 + m • Y)).map ι = (1 : Matrix n n O).map ι)⟩
    rw [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map _ (algebraMap_star_comm (A := R)),
      ← star_eq_conjTranspose, h_map, hcut_star, ← map_mul, Unitary.coe_star_mul_self, map_one,
      Matrix.map_one ι (map_zero ι) (map_one ι)]
  -- `L` is stable under `σ`, which carries `v • (k - 1) = Y` to `v • (σ k - 1) = τ Y`
  have hL_σ (k : unitary (Matrix n n R)) (hk : k ∈ L) : unitaryMap σ hσ k ∈ L := by
    obtain ⟨Y, hY⟩ := (hL k).mp hk
    refine (hL _).mpr ⟨Y.map τ, ?_⟩
    calc (Y.map τ).map ι = (Y.map ι).map σ := by simp [Matrix.map_map, Function.comp_def, hστ]
      _ = v • ((unitaryMap σ hσ k : Matrix n n R) - 1) := by
        rw [hY, coe_unitaryMap]
        ext i j
        simp [Matrix.one_apply, apply_ite σ, hσv]
  -- `L` is stable under twisted norms
  have h_norm_mem (δ : unitary (Matrix n n R)) (hδ : δ ∈ L) :
      (unitaryMap σ hσ).twistedNorm p δ ∈ L :=
    MonoidHom.twistedNorm_mem _ hL_σ hδ p
  refine ⟨?_, fun k hk δ ↦ ?_, ?_⟩
  · -- (a): the lift of a cocycle `s` has twisted norm `1`, so it splits by Hilbert 90 at level `m`
    rw [twistedCocycleSplitsOn_unitaryCuts_iff]
    intro s hs hN
    obtain ⟨Y, -, hY_cut, hY_unitary⟩ := h_lift s hs
    let S : GL n O := ⟨1 + m • Y, star (1 + m • Y), mul_eq_one_comm.mp hY_unitary, hY_unitary⟩
    have hS_mem : S ∈ unitaryGroupOf 1 := by
      rw [mem_unitaryGroupOf_iff, Matrix.mul_one]
      exact hY_unitary
    -- `f` applies `ι` to the entries; it carries the twist by `τ` to the twist by `σ`
    let f : GL n O →* Matrix n n R := (RingHom.mapMatrix (m := n) ι).toMonoidHom.comp
      (Units.coeHom _)
    have hf_inj : Function.Injective f := fun x y h ↦ Units.ext (Matrix.map_injective h_inj h)
    have hf (x : GL n O) : f x = (x : Matrix n n O).map ι := by simp [f]
    have hf_τ (x : GL n O) : f (GeneralLinearGroup.map τ x) =
        (RingHom.mapMatrix (m := n) σ).toMonoidHom (f x) := by
      ext i j
      simp [f, hστ]
    have hcut_σ (x : unitary (Matrix n n R)) : unitaryCuts hu true (unitaryMap σ hσ x) =
        (RingHom.mapMatrix (m := n) σ).toMonoidHom (unitaryCuts hu true x) := by
      ext i j
      simp [unitaryCuts, idempotentCut_apply, Matrix.one_apply, apply_ite σ, hσu]
    have hS_norm : MonoidHom.twistedNorm (GeneralLinearGroup.map τ) p S = 1 := by
      refine hf_inj ?_
      rw [MonoidHom.map_twistedNorm f hf_τ, map_one, hf, show ((S : Matrix n n O)) = 1 + m • Y
        from Units.val_mk _ _ _ _, hY_cut]
      have h := MonoidHom.map_twistedNorm (unitaryCuts hu true) hcut_σ p s
      rw [hN, map_one] at h
      exact h.symm
    obtain ⟨t, ht_mem, W, ht, hW⟩ :=
      h_tame.exists_mem_unitaryGroupOf_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing he
        hτ_star hc hc_unit hm_star hS_mem (Units.val_mk _ _ _ _) hS_norm
    have ht_unitary : (t : Matrix n n O).map ι ∈ unitary (Matrix n n R) := by
      have h_t : star (t : Matrix n n O) * t = 1 := by
        simpa only [Matrix.mul_one] using mem_unitaryGroupOf_iff.mp ht_mem
      refine Matrix.mem_unitaryGroup_iff'.mpr ?_
      rw [star_eq_conjTranspose, ← conjTranspose_map _ (algebraMap_star_comm (A := R)),
        ← Matrix.map_mul, ← star_eq_conjTranspose, h_t, Matrix.map_one ι (map_zero ι) (map_one ι)]
    let t' : unitary (Matrix n n R) := ⟨(t : Matrix n n O).map ι, ht_unitary⟩
    have ht' : (t' : Matrix n n R) = 1 + ι m • W.map ι := by
      rw [show (t' : Matrix n n R) = (t : Matrix n n O).map ι from rfl, hW,
        Matrix.map_add ι (map_add ι),
        Matrix.map_one ι (map_zero ι) (map_one ι), hmap_smul]
    have h_um : (1 - ι u) * ι m = 0 := by rw [sub_mul, one_mul, hum, sub_self]
    refine ⟨t', (hL t').mpr ⟨u • W, ?_⟩, ?_, ?_⟩
    · rw [hmap_smul, ht', add_sub_cancel_left, smul_smul, mul_comm, hmv]
    · rw [ht', smul_add, smul_smul, h_um, zero_smul, add_zero]
    · -- on the support of `u`, `s` agrees with its cut, and the cut is the coboundary of `t'`
      have h_cob : idempotentCut hu (s : Matrix n n R) * (t' : Matrix n n R).map σ = t' := by
        have h := congrArg f ht
        rwa [map_mul, hf_τ, hf, hf, show ((S : Matrix n n O)) = 1 + m • Y
          from Units.val_mk _ _ _ _, hY_cut] at h
      have h_us : ι u • idempotentCut hu (s : Matrix n n R) = ι u • (s : Matrix n n R) := by
        rw [idempotentCut_apply, smul_add, smul_smul, smul_smul, hu.eq, mul_sub, mul_one, hu.eq,
          sub_self, zero_smul, add_zero]
      have h_inv : ((t'⁻¹ : unitary (Matrix n n R)) : Matrix n n R) = star (t' : Matrix n n R) := by
        rw [← Unitary.star_eq_inv, Unitary.coe_star]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, h_inv, coe_unitaryMap, ← smul_mul_assoc,
        ← mul_smul_comm, ← h_us, mul_smul_comm, smul_mul_assoc, mul_assoc, h_cob,
        Unitary.coe_star_mul_self]
  · -- (b), invariance: twisted conjugation by `k ∈ L` preserves `L`
    have h_mem : k⁻¹ * δ * unitaryMap σ hσ k ∈ L ↔ δ ∈ L := by
      rw [mul_mem_cancel_right (hL_σ k hk), mul_mem_cancel_left (inv_mem hk)]
    simp only [Set.indicator_apply, SetLike.mem_coe, h_mem, Pi.one_apply]
  · -- (b), roots: the polynomial is that of some `g ∈ L`
    rintro _ ⟨g, hg_supp, rfl⟩ hP
    have hg : g ∈ L := by
      rcases hg_supp with ⟨x, hx, rfl⟩ | ⟨δ, hδ, rfl⟩
      · exact Set.mem_of_indicator_ne_zero hx
      · exact h_norm_mem δ (Set.mem_of_indicator_ne_zero hδ)
    obtain ⟨Y, hY⟩ := (hL g).mp hg
    obtain ⟨z, hz, hz_mem⟩ := exists_isNormRoot_and_mem_of_congruence h_tame he hτ_star hc hc_unit
      hm_star hστ hm_eq hmv huv hL hD hY hP
    refine ⟨z, hz, fun γ a hγ ha ↦ ⟨fun x hx hNa ↦ ?_, fun δ hδ hδ_supp ↦ ?_⟩⟩
    · have h_iff : (unitaryMap σ hσ).twistedNorm p a ∈ L ↔ a ∈ L :=
        ⟨fun h ↦ hz_mem γ a hγ ha (hNa ▸ h), h_norm_mem a⟩
      simp only [Function.comp_apply, hx, ← hNa, Set.indicator_apply, SetLike.mem_coe, h_iff,
        Pi.one_apply]
    · have hδL : δ ∈ L := Set.mem_of_indicator_ne_zero hδ_supp
      exact mul_mem (inv_mem (hz_mem γ a hγ ha (hδ ▸ h_norm_mem δ hδL))) hδL

end TauCeti.TameHilbert90
