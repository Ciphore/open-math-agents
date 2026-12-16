import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1
import Mathlib

/-!
# Second integral homology after puncturing a four-manifold

The theorem `puncture_second_homology` at the end proves hypothesis H2
from the reduction in Left to Solve PR 9617. It uses chart excision and
the long exact sequence of a pair. The sphere calculation is adapted from
the accepted dimension_four.R1.H3 proof. The supporting integral singular
homology library and coefficient comparison are taken from the project's
accepted dimension_four.R1.H1 and H3 proofs. Upstream PoincareLib credits
and license notices are retained below.
-/
/-!
Compactness of four-manifolds of the homotopy type of a four-sphere.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The path-connectedness argument is adapted from @marcusbuffett, merged PR 3810. The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, proves pointwise vanishing by chart-supported homotopies. The proof generalizes the sphere calculation and compact support arguments to all dimensions at least two.
-/

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev qW : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev qN :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    qW

abbrev qB (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  qN.obj (TopCat.of X)

abbrev qd (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (qB X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def qH (A : Set X) : qB A ⟶ qB X :=
  qN.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (qH                     A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (qN.map i)
  infer_instance

abbrev qQ (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (qH A)

abbrev qx (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (qQ A).homology n

abbrev qK (A : Set X) :
    qB X ⟶ qQ A :=
  cokernel.π (qH A)

abbrev qp (A : Set X) (n : Nat) :
    qd X n ⟶ qx A n :=
  HomologicalComplex.homologyMap (qK A) n

def qq (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : qQ A ⟶ qQ B :=
  cokernel.map (qH A) (qH B)
    (qN.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (qN.map                    (TopCat.ofHom f)) (by
      simp only [qH, ← Functor.map_comp]
      rfl)

theorem zA (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (qK A ) ( qq f hf)) =
      (CategoryStruct.comp (qN.map (TopCat.ofHom f) ) ( qK B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (qH A)

theorem qn (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (qH A)
  mono_f := integralSubspaceChains_mono A



def integralHomeomorphHomologyIso (e : X ≃ₜ Y) (n : Nat) :
    qd X n ≅ qd Y n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
    (qN.mapIso (TopCat.isoOfHomeo e))

theorem qf
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (qd               X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (qd (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n qW (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor qW n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (qN.map                    ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (qN.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (qN.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology
end 

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev qD (n : Nat) := stdSimplex Real (Fin (n + 1))

def qZ (n : Nat) (i : Fin (n + 2)) :
    C(qD n, qD (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def qA {n : Nat} (s : C(qD n, X)) :
    qW.{u} ⟶ (qB X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def qM (X : Type u) [TopologicalSpace X] (n : Nat) :
    (qB X).X n ≃ₗ[Int]
      (C(qD n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan qW n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem qV {n : Nat}
    (s : C(qD n, X)) (a : ULift.{u} Int) :
    qM                       X n (qA                        s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan qW n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan qW n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (qA s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (qA s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem qw {n : Nat}
    (s : C(qD (n + 1), X)) :
    (CategoryStruct.comp (qA s ) ( (qB X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        qA                        (s.comp (qZ                  n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex qW).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (qZ n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := qW) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (qZ n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem zC {n : Nat}
    (s : C(qD n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (qA s ) (
      (qN.map (TopCat.ofHom f)).f n)) =
        qA                        (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) qW).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem ze (A : Set X) (n : Nat)
    (c : (qB X).X n) :
    c ∈ LinearMap.range ((qH A).f n).hom ↔
      ∀ s ∈ (qM                       X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(qD n, A) → C(qD n, X) := fun s => v.comp s
  let i := (qH A).f n
  let EA := qM A n
  let EX := qM X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(qD n, X) => k z) h
  have hgen (s : C(qD n, A)) :
      (CategoryStruct.comp (qA s ) ( i)) = qA (f s) :=
    zC s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = qA                        s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (qV s a).symm
    have hg : i (qA s a) = qA (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, qV, Finsupp.mapDomain_single]
  have happ (a : (qB A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(qD n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem zc (n : Nat)
    (c : (qB X).X n) :
    c = ∑ s ∈ (qM X n c).support,
      qA                        s (qM                       X n c s) := by
  apply (qM X n).injective
  simp only [map_sum]
  calc
    qM X n c =
        ∑ s ∈ (qM X n c).support,
          Finsupp.single s (qM X n c s) :=
      (Finsupp.sum_single (qM X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (qV s _).symm


end Poincare.Topology
end 

end FzIntegralChainCoordinates

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def zH (U : I → Set X) {n : Nat}
    (s : C(qD n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def qG (U : I → Set X) (n : Nat) :
    Submodule Int ((qB X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(qD n, X) //
    zH U s} => qA s.val (ULift.up 1)))

def qm (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : qG U i) :
      (qB             X).d i j c.val ∈ qG                  U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : qG U (j + 1) ≤
          (qG                  U j).comap ((qB             X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (qB X).d (j + 1) j
          (qA s.val (ULift.up 1)) ∈ qG U j
        let ev : (qW.{u} ⟶ (qB X).X j) →+
            (qB X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (qw s.val)
        rw [map_sum] at he
        change (qB X).d (j + 1) j
          (qA s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (qG U j).toAddSubgroup.zsmul_mem
        change qA (s.val.comp (qZ j k))
          (ULift.up 1) ∈ qG U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (qZ j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨qZ j k z, rfl⟩
      exact hle c.property
    · rw [(qB X).shape i j hij]
      exact (qG U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (qG U n) := (qG U n).module
    ModuleCat.of Int (qG U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (qG U i) := (qG U i).module
    letI : Module Int (qG U j) := (qG U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (qG U j)
      (((qB X).d i j).hom.domRestrict (qG U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (qB X).d i j c.val = 0
    rw [(qB X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (qB X).d j k ((qB X).d i j c.val) = 0
    exact congrArg (fun f : (qB X).X i ⟶ (qB X).X k =>
      f c.val) ((qB X).d_comp_d i j k)

def qT (U : I → Set X) :
    qm U ⟶ qB X where
  f n := by
    letI : Module Int (qG U n) := (qG U n).module
    exact ModuleCat.ofHom (qG U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (qT                          U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology
end 

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (qB X).X n) :
    qM Y n ((qN.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (qM                       X n c) := by
  let EX := qM X n
  let EY := qM Y n
  let q := (qN.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = qA                        s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (qV s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (qA s a) = qA (f.comp s) a :=
      congrArg (fun k => k a) (zC s f)
    rw [hq, qV, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(qD n, X)) (hs : zH U s)
    (a : ULift.{u} Int) : qA                        s a ∈ qG                  U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (qG U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (qB X).X n)
    (hc : ∀ s ∈ (qM X n c).support, zH U s) :
    c ∈ qG                  U n := by
  rw [zc n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : qG                  U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zP (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (qT                          U) := by
  have hdeg (n : Nat) : IsIso ((qT                          U).f n) := by
    let : Mono ((qT U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((qT U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem zZ (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((qH                     A).f n).hom ≤ qG                  U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change qM X n ((qH A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem zU (A : Set X) {n : Nat}
    (s : C(qD n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    qA                        s a ∈ LinearMap.range ((qH                     A).f n).hom := by
  classical
  apply (ze A n _).mpr
  rw [qV]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs


theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (qB B).X n) :
    (qH B).f n c ∈ LinearMap.range ((qH A).f n).hom ↔
      c ∈ LinearMap.range
        ((qH                     ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(qD n, B) → C(qD n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(qD n, X) => q z) h
  rw [ze, ze]
  have hcoord := integralChainCoordinates_map v n c
  change qM X n ((qH B).f n c) =
    Finsupp.mapDomain g (qM B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (qM                       B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (qM                       B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    qG (fun b : Bool => if b then A else B) n =
      LinearMap.range ((qH A).f n).hom ⊔
        LinearMap.range ((qH                     B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (zU B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (zU A s.val hb _)
  · apply sup_le
    · exact zZ _ A true (fun _ h => h) n
    · exact zZ _ B false (fun _ h => h) n

end Poincare.Topology
end 

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


section
open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev qO (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def qC (V : Type u) (k : Nat) :
    qO V (k + 1) →ₗ[Int] qO V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def qU {V : Type u} (k : Nat) (b : V) :
    qO V k →ₗ[Int] qO V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def qS {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    qO V k →ₗ[Int] qO W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem qY {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    qC V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [qC, Finsupp.lmapDomain_apply]

theorem qj {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    qU k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [qU, Finsupp.lmapDomain_apply]

theorem qe {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    qS                 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [qS, Finsupp.lmapDomain_apply]

theorem zn {V : Type u} (b : V)
    (c : qO V 0) :
    qC                      V 0 (qU                  0 b c) = c := by
  have h : (qC V 0).comp (qU 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change qC V 0 (qU 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [qj, qY, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem qi {V : Type u} (k : Nat) (b : V)
    (c : qO V (k + 1)) :
    qC V (k + 1) (qU (k + 1) b c) =
      c - qU                  k b (qC                      V k c) := by
  have h : (qC V (k + 1)).comp (qU (k + 1) b) =
      LinearMap.id - (qU                  k b).comp (qC                      V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change qC V (k + 1)
        (qU (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - qU k b
        (qC V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [qj, qY,
      qY, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, qj,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem zs {V : Type u} (k : Nat)
    (c : qO V (k + 2)) :
    qC                      V k (qC                      V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (qC                      V 0).comp (qC                      V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change qC V 0
          (qC V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            qU                  1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [qj, Fin.cons_self_tail]
        rw [hv, qi, map_sub,
          zn, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qC V (k + 1)).comp
          (qC                      V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change qC V (k + 1)
          (qC V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            qU                  (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [qj, Fin.cons_self_tail]
        rw [hv, qi, map_sub,
          qi, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : qO V (k + 1)) :
    qS k f (qC V k c) =
      qC                      W k (qS                 (k + 1) f c) := by
  have h : (qS k f).comp (qC V k) =
      (qC                      W k).comp (qS                 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change qS k f (qC V k (Finsupp.single v a)) =
      qC W k (qS (k + 1) f (Finsupp.single v a))
    rw [qY, map_sum, qe,
      qY]
    simp only [map_smul, qe, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : qO V k) :
    qS (k + 1) f (qU k b c) =
      qU                  k (f b) (qS                 k f c) := by
  have h : (qS (k + 1) f).comp (qU k b) =
      (qU                  k (f b)).comp (qS                 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change qS (k + 1) f (qU k b (Finsupp.single v a)) =
      qU k (f b) (qS k f (Finsupp.single v a))
    rw [qj, qe,
      qe, qj]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c



end Poincare.Topology
end 

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


section
open scoped BigOperators

universe u v

namespace Poincare.Topology

def qE {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    qO V k →ₗ[Int] qO V k :=
  Nat.rec (motive := fun k => qO V k →ₗ[Int] qO V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (qU k (b k v)
          (S (qC V k (Finsupp.single v 1)))))) k

def qR {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    qO V k →ₗ[Int] qO V (k + 1) :=
  Nat.rec (motive := fun k =>
      qO V k →ₗ[Int] qO V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (qU (k + 1) (b k v)
          (Finsupp.single v 1 -
            qE b (k + 1) (Finsupp.single v 1) -
            T (qC V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem zv :
    qE b 0 = LinearMap.id := rfl

theorem qc (k : Nat)
    (v : Fin (k + 1) → V) :
    qE b (k + 1) (Finsupp.single v 1) =
      qU k (b k v)
        (qE b k
          (qC                      V k (Finsupp.single v 1))) := by
  simp [qE, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem zq : qR b 0 = 0 := rfl

theorem qr (k : Nat)
    (v : Fin (k + 1) → V) :
    qR b (k + 1) (Finsupp.single v 1) =
      qU (k + 1) (b k v)
        (Finsupp.single v 1 -
          qE b (k + 1) (Finsupp.single v 1) -
          qR b k
            (qC                      V k (Finsupp.single v 1))) := by
  simp [qR, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    qE                         b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change qE b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [qc, zv]
  change qU 0 (b 0 v)
    (qC V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [qY, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, qj, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    qR                   b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change qR b 1 (Finsupp.single v 1) = 0
  rw [qr, integralOrderedSubdivision_one b hb,
    zq]
  simp

theorem zE (k : Nat)
    (c : qO V (k + 1)) :
    qC V k (qE b (k + 1) c) =
      qE                         b k (qC                      V k c) := by
  induction k with
  | zero =>
      have h : (qC V 0).comp (qE b 1) =
          (qE                         b 0).comp (qC                      V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qC V 0
          (qE b 1 (Finsupp.single v 1)) =
            qE b 0
              (qC V 0 (Finsupp.single v 1))
        rw [qc, zn]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qC V (k + 1)).comp
          (qE b (k + 2)) =
          (qE b (k + 1)).comp
            (qC                      V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qC V (k + 1)
          (qE b (k + 2) (Finsupp.single v 1)) =
            qE b (k + 1)
              (qC V (k + 1) (Finsupp.single v 1))
        rw [qc, qi,
          ih, zs, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : qO V (k + 1)) :
    qC V (k + 1) (qR b (k + 1) c) +
      qR b k (qC V k c) =
        c - qE                         b (k + 1) c := by
  induction k with
  | zero =>
      have h : (qC V 1).comp (qR b 1) +
          (qR b 0).comp (qC V 0) =
          LinearMap.id - qE                         b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qC V 1
            (qR b 1 (Finsupp.single v 1)) +
          qR b 0 (qC V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - qE b 1 (Finsupp.single v 1)
        rw [qr, zq]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : qC V 0
            (Finsupp.single v 1 - qE b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zE, zv]
          exact sub_self _
        rw [qi, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qC V (k + 2)).comp
          (qR b (k + 2)) +
          (qR b (k + 1)).comp (qC V (k + 1)) =
          LinearMap.id - qE                         b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qC V (k + 2)
            (qR b (k + 2) (Finsupp.single v 1)) +
          qR b (k + 1)
            (qC V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - qE b (k + 2) (Finsupp.single v 1)
        have ht := ih (qC V (k + 1) (Finsupp.single v 1))
        rw [zs, map_zero, add_zero] at ht
        have hz : qC V (k + 1)
            (Finsupp.single v 1 - qE b (k + 2) (Finsupp.single v 1) -
              qR b (k + 1)
                (qC                      V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zE, ht, sub_self]
        rw [qr, qi,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem zT {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : qO V k) :
    qS k f (qE b k c) =
      qE                         bW k (qS                 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (qS (k + 1) f).comp (qE b (k + 1)) =
          (qE                         bW (k + 1)).comp (qS                 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qS (k + 1) f
            (qE b (k + 1) (Finsupp.single v 1)) =
          qE bW (k + 1)
            (qS (k + 1) f (Finsupp.single v 1))
        rw [qc, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, qe,
          qc, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : qO V k) :
    qS (k + 1) f (qR b k c) =
      qR                   bW k (qS                 k f c) := by
  induction k with
  | zero => simp only [zq, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (qS (k + 2) f).comp (qR b (k + 1)) =
          (qR                   bW (k + 1)).comp (qS                 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qS (k + 2) f
            (qR b (k + 1) (Finsupp.single v 1)) =
          qR bW (k + 1)
            (qS (k + 1) f (Finsupp.single v 1))
        rw [qr, integralOrderedMap_cone,
          (qS (k + 1) f).map_sub,
          (qS (k + 1) f).map_sub,
          qe, zT b bW f hb,
          ih, integralOrderedMap_boundary, qe,
          qr, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : qO V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (qE                         b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (qC V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [qY] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • qU k (b k v)
        (qE b k
          (qC V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (qE b k
          (qC V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩


end Poincare.Topology
end 

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


section
open scoped BigOperators

namespace Poincare.Topology

def qL (n : Nat) : Fin (n + 1) → qD n :=
  fun i => stdSimplex.vertex (S := Real) i

def qF (d n : Nat)
    (v : Fin (n + 1) → qD              d) : qD              d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def qI {d n : Nat}
    (v : Fin (n + 1) → qD d) :
    C(qD n, qD d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem zD (d n : Nat)
    (v : Fin (n + 1) → qD d) :
    (qF d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → qD d) :
    qF                        d 0 v = v 0 := by
  apply Subtype.ext
  simp [zD]

theorem zI {d n : Nat}
    (v : Fin (n + 1) → qD d) (x : qD n) :
    (qI v x).val = ∑ i, x.val i • (v i).val := rfl

theorem zF {d n : Nat}
    (v : Fin (n + 1) → qD d) (i : Fin (n + 1)) :
    qI                    v (qL                      n i) = v i := by
  apply Subtype.ext
  funext j
  simp [qI, qL, stdSimplex.vertex,
    Pi.single_apply]

theorem qv (n : Nat) :
    qI                    (qL                      n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [qI, qL, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → qD d)
    (w : Fin (k + 1) → qD n) :
    (qI v).comp (qI w) =
      qI                    (fun i => qI                    v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zI]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zM {d n k : Nat}
    (v : Fin (n + 1) → qD d)
    (w : Fin (k + 1) → qD n) :
    qI v (qF n k w) =
      qF                        d k (fun i => qI                    v (w i)) := by
  apply Subtype.ext
  simp only [zI, zD]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zh {d n : Nat}
    (v : Fin (n + 2) → qD d) (i : Fin (n + 2)) :
    (qI v).comp (qZ n i) =
      qI                    (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zI]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → qD d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : qD d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (qF                        d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (qF d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [zD]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (qF d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (qF d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (qF d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → qD d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : qD n) : dist (qI v x)
      (qI                    v y) ≤ D := by
  have _ := hD
  have hmem (z : qD n) :
      (qI v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zI]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → qD d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → qD d)
    (hw : w ∈ (qE (qF d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [qc] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → qD d =>
          Fin.cons (α := fun _ : Fin (n + 2) => qD d)
            (qF d (n + 1) v) t)
        (qE (qF d) (n + 1)
          (qC (qD d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [qY, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (qD d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → qD d)
          (hu : Set.range u ⊆ A) : qF                        d m u ∈ A := by
        change (qF d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [zD, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        integralOrderedSubdivision_support (qF d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (qF d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → qD d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → qD d)
    (hw : w ∈ (((qE (qF d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((qE (qF d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • qU n
        (qF d n u)
        (qE (qF d) n
          (qC (qD d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (qE (qF d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [qc]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology
end 

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


section
open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def qJ (d n : Nat) (s : C(qD d, X)) :
    qO (qD d) (n + 1) →ₗ[Int]
      (qB X).X n :=
  letI : MulAction Int ((qB X).X n) :=
    ((qB X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (qB X).X n) Int
    (fun v : Fin (n + 1) → qD d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (qB X).X n)
        (qA (s.comp (qI v)) (ULift.up 1)))

theorem qa (d n : Nat)
    (s : C(qD d, X))
    (v : Fin (n + 1) → qD d) (a : Int) :
    qJ d n s (Finsupp.single v a) =
      a • qA                        (s.comp (qI                    v)) (ULift.up 1) := by
  simp only [qJ, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((qB X).X n).isModule a _

theorem zm (d n : Nat)
    (s : C(qD d, X))
    (c : qO (qD d) (n + 2)) :
    (qB X).d (n + 1) n (qJ d (n + 1) s c) =
      qJ d n s
        (qC                      (qD              d) (n + 1) c) := by
  have h : ((qB X).d (n + 1) n).hom.comp
        (qJ d (n + 1) s) =
      (qJ d n s).comp
        (qC                      (qD              d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (qB X).d (n + 1) n
        (qJ d (n + 1) s (Finsupp.single v 1)) =
      qJ d n s
        (qC (qD d) (n + 1) (Finsupp.single v 1))
    rw [qa, one_smul,
      qY, map_sum]
    simp only [map_zsmul, qa, one_smul]
    let ev : (qW.{u} ⟶ (qB X).X n) →+
        (qB X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (qw (s.comp (qI v)))
    rw [map_sum] at hg
    change (qB X).d (n + 1) n
      (qA (s.comp (qI v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (qB X).X n => ((-1 : Int) ^ i.val) • x)
    change qA
        (s.comp ((qI v).comp (qZ n i)))
          (ULift.up 1) =
      qA (s.comp (qI (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [zh]
  exact LinearMap.congr_fun h c

theorem zQ {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → qD e) (s : C(qD e, X))
    (c : qO (qD d) (n + 1)) :
    qJ d n (s.comp (qI v)) c =
      qJ e n s
        (qS                 (n + 1) (qI                    v) c) := by
  have h : qJ d n (s.comp (qI v)) =
      (qJ e n s).comp
        (qS                 (n + 1) (qI                    v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change qJ d n (s.comp (qI v))
        (Finsupp.single w a) =
      qJ e n s
        (qS (n + 1) (qI v) (Finsupp.single w a))
    rw [qe, qa,
      qa]
    apply congrArg (fun x : (qB X).X n => a • x)
    change qA
        (s.comp ((qI v).comp (qI w)))
          (ULift.up 1) =
      qA
        (s.comp (qI ((qI v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c


theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(qD d, X)) (hs : zH U s)
    (c : qO (qD d) (n + 1)) :
    qJ                       d n s c ∈ qG                  U n := by
  classical
  have hgen (v : Fin (n + 1) → qD d) (a : Int) :
      qJ d n s (Finsupp.single v a) ∈
        qG                  U n := by
    rw [qa]
    apply (qG U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (qI v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨qI v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change qJ d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ qG U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology
end 

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def qP (X : Type u) [TopologicalSpace X] :
    qB             X ⟶ qB             X := by
  classical
  let R (n : Nat) (s : C(qD n, X)) :=
    qJ n n s
      (qE (qF n) (n + 1)
        (Finsupp.single (qL n) 1))
  let F (n : Nat) : (qB X).X n ⟶ (qB X).X n :=
    letI : MulAction Int ((qB X).X n) :=
      ((qB X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (qB X).X n) Int
        (fun s : C(qD n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qB X).X n) (R n s))).comp
        (qM X n).toLinearMap)
  have hF (n : Nat) (s : C(qD n, X)) (a : ULift.{u} Int) :
      F n (qA                        s a) = a.down • R n s := by
    let : MulAction Int ((qB X).X n) :=
      ((qB X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qB X).X n) Int
      (fun t : C(qD n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qB X).X n) (R n t)))
      (qM X n (qA s a)) = _
    rw [qV, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((qB X).X n).isModule a.down _
  have hface (n : Nat) (s : C(qD (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (qZ n i)) =
        qJ (n + 1) n s
          (qE (qF (n + 1)) (n + 1)
            (Finsupp.single (qL                      (n + 1) ∘ i.succAbove) 1)) := by
    let w := qL (n + 1) ∘ i.succAbove
    have hw : qI                    w = qZ                  n i := by
      simpa only [w, qv, ContinuousMap.id_comp] using
        (zh (qL (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → qD n) :
        qI w (qF n k v) =
          qF (n + 1) k (qI w ∘ v) :=
      zM w v
    have hvertex : qI                    w ∘ qL                      n = w := by
      funext j
      exact zF w j
    dsimp only [R]
    rw [← hw, zQ,
      zT (qF n)
        (qF (n + 1)) (qI w) hb,
      qe, hvertex]
  have hunit (n : Nat) (s : C(qD (n + 1), X)) :
      (qB X).d (n + 1) n
          (F (n + 1) (qA s (ULift.up 1))) =
        F n ((qB X).d (n + 1) n
          (qA                        s (ULift.up 1))) := by
    let ev : (qW.{u} ⟶ (qB X).X n) →+
        (qB X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (qw s)
    rw [map_sum] at hd
    change (qB X).d (n + 1) n
      (qA s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [zm, zE,
      qY, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (qA (s.comp (qZ n i)))) =
        R n (s.comp (qZ                  n i)) := by
      change F n (qA (s.comp (qZ n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (qB X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (qA s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (qB X).d (j + 1) j))))) =
    (CategoryStruct.comp (qA s ) ( ((CategoryStruct.comp ((qB X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (qB X).d (j + 1) j (F (j + 1) (qA s a)) =
    F j ((qB X).d (j + 1) j (qA s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (qB X).X j => a.down • c) (hunit j s)

def qo (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (qB             X)) (qP                             X) := by
  classical
  let R (n : Nat) (s : C(qD n, X)) :=
    qJ n (n + 1) s
      (qR (qF n) (n + 1)
        (Finsupp.single (qL n) 1))
  let T (n : Nat) : (qB X).X n ⟶ (qB X).X (n + 1) :=
    letI : MulAction Int ((qB X).X (n + 1)) :=
      ((qB X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (qB X).X (n + 1)) Int
        (fun s : C(qD n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qB X).X (n + 1)) (R n s))).comp
        (qM X n).toLinearMap)
  let P (i j : Nat) : (qB X).X i ⟶ (qB X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (qB X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(qD n, X)) (a : ULift.{u} Int) :
      T n (qA                        s a) = a.down • R n s := by
    let : MulAction Int ((qB X).X (n + 1)) :=
      ((qB X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qB X).X (n + 1)) Int
      (fun t : C(qD n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qB X).X (n + 1)) (R n t)))
      (qM X n (qA s a)) = _
    rw [qV, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((qB X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(qD n, X)) :
      (qP X).f n (qA s (ULift.up 1)) =
        qJ n n s
          (qE (qF n) (n + 1)
            (Finsupp.single (qL                      n) 1)) := by
    let Q (t : C(qD n, X)) :=
      qJ n n t
        (qE (qF n) (n + 1)
          (Finsupp.single (qL n) 1))
    let : MulAction Int ((qB X).X n) :=
      ((qB X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qB X).X n) Int
      (fun t : C(qD n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qB X).X n) (Q t)))
      (qM X n (qA s (ULift.up 1))) = Q s
    rw [qV, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((qB X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(qD (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (qZ n i)) =
        qJ (n + 1) (n + 1) s
          (qR (qF (n + 1)) (n + 1)
            (Finsupp.single (qL                      (n + 1) ∘ i.succAbove) 1)) := by
    let w := qL (n + 1) ∘ i.succAbove
    have hw : qI                    w = qZ                  n i := by
      simpa only [w, qv, ContinuousMap.id_comp] using
        (zh (qL (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → qD n) :
        qI w (qF n k v) =
          qF (n + 1) k (qI w ∘ v) :=
      zM w v
    have hvertex : qI                    w ∘ qL                      n = w := by
      funext j
      exact zF w j
    dsimp only [R]
    rw [← hw, zQ,
      integralOrderedPrism_map (qF n)
        (qF (n + 1)) (qI w) hb,
      qe, hvertex]
  have hunit (n : Nat) (s : C(qD n, X)) :
      qA s (ULift.up 1) =
        (dNext n P + prevD n P + (qP X).f n)
          (qA                        s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (qA                        s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change qA s (ULift.up 1) =
          0 + (qB X).d 1 0 (T 0 (qA s (ULift.up 1))) +
            (qP X).f 0 (qA s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, qa,
          one_smul, qv, ContinuousMap.comp_id]
    | succ n =>
        let ev : (qW.{u} ⟶ (qB X).X n) →+
            (qB X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (qw s)
        rw [map_sum] at hd
        change (qB X).d (n + 1) n
          (qA s (ULift.up 1)) = _ at hd
        have htd : T n ((qB X).d (n + 1) n
            (qA s (ULift.up 1))) =
          qJ (n + 1) (n + 1) s
            (qR (qF (n + 1)) (n + 1)
              (qC (qD (n + 1)) (n + 1)
                (Finsupp.single (qL                      (n + 1)) 1))) := by
          rw [hd, map_sum, qY, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (qA (s.comp (qZ n i)))) =
              R n (s.comp (qZ                  n i)) := by
            change T n
              (qA (s.comp (qZ n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (qB X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (qJ (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (qF (n + 1))
            (n + 1) (Finsupp.single (qL (n + 1)) 1))
        rw [map_add, map_sub, qa, one_smul,
          qv, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change qA s (ULift.up 1) =
          T n ((qB X).d (n + 1) n (qA s (ULift.up 1))) +
            (qB X).d (n + 2) (n + 1)
              (T (n + 1) (qA s (ULift.up 1))) +
            (qP X).f (n + 1)
              (qA s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [zm]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (qA s ) ( 𝟙 ((qB X).X n))) =
      (CategoryStruct.comp (qA s ) (
        (dNext n P + prevD n P + (qP X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change qA s a =
      (dNext n P + prevD n P + (qP X).f n)
        (qA s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (qB X).X n => a.down • c) (hunit n s)

def zK (X : Type u) [TopologicalSpace X] (k : Nat) :
    qB X ⟶ qB X :=
  let S : CategoryTheory.End (qB X) :=
    CategoryTheory.End.of (qP X)
  CategoryTheory.End.asHom (S ^ k)

def zN (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (qB             X)) (zK                         X k) := by
  classical
  let S : CategoryTheory.End (qB X) :=
    CategoryTheory.End.of (qP X)
  let T := qo X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((qB X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}




theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (qB X).X n) (hc : c ∈ qG U n) :
    (qP                             X).f n c ∈ qG                  U n := by
  have hle : qG U n ≤
      (qG                  U n).comap ((qP                             X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (qP X).f n
      (qA s.val (ULift.up 1)) ∈ qG U n
    have hS : (qP X).f n
        (qA s.val (ULift.up 1)) =
      qJ n n s.val
        (qE (qF n) (n + 1)
          (Finsupp.single (qL                      n) 1)) := by
      let Q (t : C(qD n, X)) :=
        qJ n n t
          (qE (qF n) (n + 1)
            (Finsupp.single (qL n) 1))
      let : MulAction Int ((qB X).X n) :=
        ((qB X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (qB X).X n) Int
        (fun t : C(qD n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qB X).X n) (Q t)))
        (qM X n (qA s.val (ULift.up 1))) = Q s.val
      rw [qV, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((qB X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (qB X).X i) (hc : c ∈ qG U i) :
    (zN                               X k).hom i j c ∈ qG                  U j := by
  let S : CategoryTheory.End (qB X) :=
    CategoryTheory.End.of (qP X)
  have hpow (r n : Nat) (c : (qB X).X n)
      (hc : c ∈ qG U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ qG                  U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (qB X).X a)
      (hc : c ∈ qG U a) :
      (qo                       X).hom a b c ∈ qG                  U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : qG U a ≤ (qG U (a + 1)).comap
          ((qo                       X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (qo X).hom a (a + 1)
          (qA s.val (ULift.up 1)) ∈ qG U (a + 1)
        have hgen : (qo X).hom a (a + 1)
            (qA s.val (ULift.up 1)) =
          qJ a (a + 1) s.val
            (qR (qF a) (a + 1)
              (Finsupp.single (qL                      a) 1)) := by
          let Q (t : C(qD a, X)) :=
            qJ a (a + 1) t
              (qR (qF a) (a + 1)
                (Finsupp.single (qL a) 1))
          let : MulAction Int ((qB X).X (a + 1)) :=
            ((qB X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [qo, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (qB X).X (a + 1)) Int
            (fun t : C(qD a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (qB X).X (a + 1)) (Q t)))
            (qM X a (qA s.val (ULift.up 1))) = Q s.val
          rw [qV, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((qB X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(qo X).zero a b hab]
      exact (qG U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (qo X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem zX (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (qB X).X n) :
    ∃ k : Nat, (zK                         X k).f n c ∈ qG                  U n := by
  let S : CategoryTheory.End (qB X) :=
    CategoryTheory.End.of (qP X)
  have hS (m : Nat) (s : C(qD m, X)) :
      (qP X).f m (qA s (ULift.up 1)) =
        qJ m m s
          (qE (qF m) (m + 1)
            (Finsupp.single (qL                      m) 1)) := by
    let Q (t : C(qD m, X)) :=
      qJ m m t
        (qE (qF m) (m + 1)
          (Finsupp.single (qL m) 1))
    let : MulAction Int ((qB X).X m) :=
      ((qB X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qB X).X m) Int
      (fun t : C(qD m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qB X).X m) (Q t)))
      (qM X m (qA s (ULift.up 1))) = Q s
    rw [qV, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((qB X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(qD d, X))
      (b : qO (qD d) (m + 1)) :
      (qP X).f m (qJ d m s b) =
        qJ d m s
          (qE                         (qF                        d) (m + 1) b) := by
    have he : ((qP X).f m).hom.comp
          (qJ d m s) =
        (qJ d m s).comp
          (qE                         (qF                        d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (qP X).f m
          (qJ d m s (Finsupp.single w 1)) =
        qJ d m s
          (qE (qF d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → qD m) :
          qI w (qF m k v) =
            qF d k (qI w ∘ v) :=
        zM w v
      have hvertex : qI                    w ∘ qL                      m = w := by
        funext i
        exact zF w i
      rw [qa, one_smul, hS,
        zQ,
        zT (qF m)
          (qF d) (qI w) hb,
        qe, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(qD d, X))
      (b : qO (qD d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (qJ d m s b) =
        qJ d m s
          ((qE                         (qF                        d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (qP X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (qJ d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (qB X).X m)
      (hb : b ∈ qG U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ qG                  U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(qD n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (qA                        s (ULift.up 1)) ∈ qG                  U n := by
    cases n with
    | zero =>
        have hx : s (qL                      0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zH                   U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (qL 0 0)] using hi
        refine ⟨0, ?_⟩
        change qA s (ULift.up 1) ∈ qG U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (qD (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (qE (qF (m + 1))
          (m + 2) ^ r) (Finsupp.single (qL (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (qL (m + 1) i)
              (qL                      (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (qL (m + 1) i).property
            (qL (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → qD (m + 1)) (hw : w ∈ b.support) :
            zH                   U (s.comp (qI                    w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (qL (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (qI w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (qL (m + 1) 0)
          rw [zF] at hd
          exact hd.trans_lt hr
        have hbase : qJ (m + 1) (m + 1) s
            (Finsupp.single (qL (m + 1)) 1) =
              qA                        s (ULift.up 1) := by
          rw [qa, one_smul,
            qv, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change qJ (m + 1) (m + 1) s b ∈ qG U (m + 1)
        rw [← Finsupp.sum_single b]
        change qJ (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ qG U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [qa]
        apply (qG U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (qM X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ qG U n
  rw [zc n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := qM X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (qA s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (qG U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology
end 

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem integralHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (qB X).X n)
    (hc : (qB X).d n (n - 1) c = 0)
    (hsmall : c ∈ qG U n)
    (b : (qB X).X (n + 1))
    (hb : (qB X).d (n + 1) n b = c) :
    ∃ b' : (qB X).X (n + 1),
      b' ∈ qG U (n + 1) ∧
      (qB             X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := zX U hU hcover (n + 1) b
  let K := qB X
  let S := zK X k
  let H := zN X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (qG U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (qT                          U) n) := by
  let K := qB X
  let L := qm U
  let f := qT U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := zX U hU hcover n (K.iCycles n z)
    let S := zK X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (zN X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem zd
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (qT                          U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology
end 

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


section
open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (qB A).X n)
    (hc : c ∈ qG (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (qH                     A).f n c ∈ qG                  U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : qG V n ≤
      (qG                  U n).comap ((qH                     A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (zC s.val v)
    change (qH A).f n (qA s.val (ULift.up 1)) =
      qA (v.comp s.val) (ULift.up 1) at he
    change (qH A).f n (qA s.val (ULift.up 1))
      ∈ qG U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def qh (U : I → Set X) (A : Set X) :
    qm (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      qm U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (qG V n) := (qG V n).module
    letI : Module Int (qG U n) := (qG U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (qG U n)
      (((qH A).f n).hom.domRestrict (qG V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((qH A).comm i j)

theorem qt (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (qh U A ) ( qT U)) =
      (CategoryStruct.comp (qT (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        qH                     A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (qh                          U A) := by
  let : Mono (qH A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((qH A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (qh U A)

abbrev zt (U : I → Set X) (A : Set X) :
    qm U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (qh U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def qu (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ qQ A :=
  cokernel.map (qh U A) (qH A)
    (qT (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (qT U) (qt U A)

theorem zL (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (zt U A ) ( qu U A)) =
      (CategoryStruct.comp (qT U ) ( qK A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (qu                              U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (qh U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := qT V
      τ₂ := qT U
      τ₃ := qu U A
      comm₁₂ := qt U A
      comm₂₃ := (zL U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (qn A)
    (zd V hV hcoverV)
    (zd U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (qu                              U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology
end 

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem integralCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem zb
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (qq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := qT UA
  let jB := qT UB
  let j := qT U
  let : IsIso jA := zP UA true hUA
  let : IsIso jB := zP UB false hUB
  let f := qH AB
  let g := qh U A
  let q := (CategoryStruct.comp (inv jB ) ( qh U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := qN.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( qH A)) :=
    qt U A
  have hq : (CategoryStruct.comp (q ) ( j)) = qH                     B := by
    dsimp only [q]
    rw [Category.assoc, qt U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( qH                     B)) = (CategoryStruct.comp (t ) ( qH                     A)) := by
    change (CategoryStruct.comp (qN.map _ ) ( qN.map _)) =
      (CategoryStruct.comp (qN.map _ ) ( qN.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (qB B).X m) :
      j.f m (q.f m b) = (qH B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (qm UA).X m) :
      j.f m (g.f m a') = (qH A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (qm U).X m) :
      ∃ (b : (qB B).X m) (c : (qm UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((qH A).f m).hom ⊔
        LinearMap.range ((qH                     B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (qB B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := qu U A
  have hr : (CategoryStruct.comp (qK AB ) ( r)) = (CategoryStruct.comp (q ) ( zt U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = qq
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (qK AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zL, ← Category.assoc, hq]
    exact (zA
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology
end 

end FzIntegralExcision

noncomputable section FzIntegralMayerVietoris

/-!
# Relative Mayer--Vietoris chain algebra

For two subsets `A,B` of a space, this file builds the actual intermediate
quotient

`C(B)/C(A ∩ B) -> C(X)/C(A) -> Q(A,B)`

and the signed map from the two relative complexes into `Q(A,B)`.  The
degreewise exactness is proved from the free singular-chain support
identities.  The subsequent comparison of `Q(A,B)` with the relative complex
of `A ∪ B` is an excision theorem and is deliberately kept separate.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralNestedInclusion {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨a.val, h a.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def zG {A B : Set X} (h : A ⊆ B) :
    qB A ⟶ qB B :=
  qN.map (integralNestedInclusion h)

@[simp]
theorem zf {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (zG                   h ) ( qH                     B)) = qH                     A := by
  rw [zG, qH, ← qN.map_comp]
  rfl

abbrev integralNestedQuotient {A B : Set X} (h : A ⊆ B) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zG h)

def integralNestedToRelative {A B : Set X} (h : A ⊆ B) :
    integralNestedQuotient h ⟶ qQ A :=
  cokernel.desc (zG h)
    ((CategoryStruct.comp (qH                     B ) ( qK                         A))) (by
      rw [← Category.assoc, zf,
        cokernel.condition])

@[simp]
theorem integralNestedToRelative_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (cokernel.π (zG h) ) ( integralNestedToRelative h)) =
      (CategoryStruct.comp (qH B ) ( qK A)) :=
  cokernel.π_desc _ _ _

def zJ {A B : Set X} (h : A ⊆ B) :
    qQ A ⟶ qQ B :=
  qq (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)

@[simp]
theorem qz {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (qK A ) ( zJ h)) =
      qK                         B := by
  change (CategoryStruct.comp (qK A ) (
    qq (ContinuousMap.id X) _)) = qK B
  have hm := zA (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change (CategoryStruct.comp (qN.map (𝟙 (TopCat.of X)) ) ( qK B)) = _
  simp

def zS (A B : Set X) :
    qQ ((Subtype.val : B → X) ⁻¹' A) ⟶
      qQ A :=
  qq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
      (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)

@[simp]
theorem zr (A B : Set X) :
    (CategoryStruct.comp (qK ((Subtype.val : B → X) ⁻¹' A) ) (
        zS A B)) =
      (CategoryStruct.comp (qH                     B ) ( qK                         A)) := by
  change (CategoryStruct.comp (qK ((Subtype.val : B → X) ⁻¹' A) ) (
    qq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) _)) = _
  have hm := zA
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
    (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
  rw [hm]
  rfl

abbrev zO (A B : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zS A B)

abbrev zk (A B : Set X) :
    qQ A ⟶ zO A B :=
  cokernel.π (zS A B)

def ql (A B : Set X) :
    qB X ⟶ zO A B :=
  (CategoryStruct.comp (qK A ) ( zk A B))

@[simp]
theorem integralSubspace_sumAmbientProjection_left (A B : Set X) :
    (CategoryStruct.comp (qH                     A ) ( ql                           A B)) = 0 := by
  simp [ql, ← Category.assoc]

@[simp]
theorem integralSubspace_sumAmbientProjection_right (A B : Set X) :
    (CategoryStruct.comp (qH                     B ) ( ql                           A B)) = 0 := by
  rw [ql, ← Category.assoc,
    ← zr, Category.assoc,
    cokernel.condition, comp_zero]






def zg (A B : Set X) :
    qQ B ⟶ zO A B :=
  cokernel.desc (qH B) (ql A B)
    (integralSubspace_sumAmbientProjection_right A B)

@[simp]
theorem integralProjection_sumRightProjection (A B : Set X) :
    (CategoryStruct.comp (qK B ) ( zg A B)) =
      ql A B :=
  cokernel.π_desc _ _ _


def integralSumDifference (A B : Set X) :
    qQ A ⊞ qQ B ⟶
      zO A B :=
  biprod.desc (zk A B) (-zg A B)







def integralSumComparison (A B : Set X) :
    zO A B ⟶ qQ (A ∪ B) :=
  cokernel.desc (zS A B)
    (zJ                          (Set.subset_union_left : A ⊆ A ∪ B)) (by
      apply (cancel_epi
        (qK ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, zr, Category.assoc,
        qz,
        ← zf
          (Set.subset_union_right : B ⊆ A ∪ B), Category.assoc,
        cokernel.condition]
      simp
    )

@[simp]
theorem integralSumProjection_comparison (A B : Set X) :
    (CategoryStruct.comp (zk A B ) ( integralSumComparison A B)) =
      zJ (Set.subset_union_left : A ⊆ A ∪ B) :=
  cokernel.π_desc _ _ _

end Poincare.Topology
end 

end FzIntegralMayerVietoris

noncomputable section FzIntegralMayerVietorisExcision

/-!
# The nested relative short exact sequence

For `A ⊆ B ⊆ X`, the actual relative chains of `B` modulo the chains in `A`
map into `C(X)/C(A)`, followed by the identity-induced map to `C(X)/C(B)`.
This sequence is proved degreewise from singular-chain representatives.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]






def integralUnionLeftComparison (A B : Set X) :
    qQ ((Subtype.val : B → X) ⁻¹' A) ⟶
      qQ ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) :=
  qq
    (⟨fun b => ⟨b.val, Or.inr b.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(B, ↥(A ∪ B)))
    (show Set.MapsTo _ ((Subtype.val : B → X) ⁻¹' A)
      ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) from fun _ hx => hx)

@[simp]
theorem integralUnionLeftComparison_projection (A B : Set X) :
    (CategoryStruct.comp (qK ((Subtype.val : B → X) ⁻¹' A) ) (
      integralUnionLeftComparison A B)) =
        (CategoryStruct.comp (zG (Set.subset_union_right : B ⊆ A ∪ B) ) (
          qK                         ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A))) := by
  exact zA _ _






end Poincare.Topology
end 

end FzIntegralMayerVietorisExcision

noncomputable section FzIntegralSupportMayerVietoris

/-!
# Integral relative homology with closed supports

The support restriction maps are induced by the identity of the ambient
space.  The intermediate relative chain sequence and the canonical excision
comparison give the Mayer--Vietoris exactness used to glue support classes.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

abbrev qk (K : Set X) := qQ Kᶜ

abbrev qy (K : Set X) (n : Nat) :=
  qx Kᶜ n

def qb {K L : Set X} (h : K ⊆ L) :
    qk L ⟶ qk K :=
  zJ (Set.compl_subset_compl.mpr h)

@[simp]
theorem qs {K L : Set X} (h : K ⊆ L) :
    (CategoryStruct.comp (qK Lᶜ ) ( qb h)) =
      qK Kᶜ :=
  qz _

@[simp]
theorem integralSupportRestriction_comp {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) :
    (CategoryStruct.comp (qb hLD ) ( qb hKL)) =
      qb                         (hKL.trans hLD) := by
  apply (cancel_epi (qK Dᶜ)).mp
  simp only [← Category.assoc, qs]

def qX {K L : Set X} (h : K ⊆ L) (n : Nat) :
    qy L n ⟶ qy K n :=
  homologyMap (qb h) n

@[simp]
theorem integralSupportHomologyRestriction_comp {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat) :
    (CategoryStruct.comp (qX hLD n ) ( qX hKL n)) =
      qX                                 (hKL.trans hLD) n := by
  rw [qX, qX,
    ← homologyMap_comp, integralSupportRestriction_comp]
  rfl

def integralRelativeSetIso {A B : Set X} (h : A = B) :
    qQ A ≅ qQ B :=
  eqToIso (congrArg qQ h)

@[simp]
theorem integralRelativeSetIso_projection {A B : Set X} (h : A = B) :
    (CategoryStruct.comp (qK A ) ( (integralRelativeSetIso h).hom)) =
      qK                         B := by
  subst B
  simp [integralRelativeSetIso]

def zY (K L : Set X) :
    qk (K ∪ L) ⟶ qk K ⊞ qk L :=
  biprod.lift (qb (Set.subset_union_left : K ⊆ K ∪ L))
    (qb (Set.subset_union_right : L ⊆ K ∪ L))

def zp (K L : Set X) :
    qk K ⊞ qk L ⟶
      qk (K ∩ L) :=
  biprod.desc (qb (Set.inter_subset_left : K ∩ L ⊆ K))
    (-qb (Set.inter_subset_right : K ∩ L ⊆ L))

def zR (K L : Set X) :
    zO Kᶜ Lᶜ ⟶ qk (K ∩ L) :=
  (CategoryStruct.comp (integralSumComparison Kᶜ Lᶜ ) ( (integralRelativeSetIso (Set.compl_inter K L).symm).hom))

@[simp]
theorem integralSupportComparison_left (K L : Set X) :
    (CategoryStruct.comp (zk Kᶜ Lᶜ ) ( zR K L)) =
      qb                         (Set.inter_subset_left : K ∩ L ⊆ K) := by
  apply (cancel_epi (qK Kᶜ)).mp
  simp only [zR, ← Category.assoc,
    integralSumProjection_comparison, qz,
    integralRelativeSetIso_projection, qs]

@[simp]
theorem integralSupportComparison_right (K L : Set X) :
    (CategoryStruct.comp (zg Kᶜ Lᶜ ) ( zR K L)) =
      qb                         (Set.inter_subset_right : K ∩ L ⊆ L) := by
  apply (cancel_epi (qK Lᶜ)).mp
  rw [← Category.assoc, integralProjection_sumRightProjection,
    ql, Category.assoc, integralSupportComparison_left,
    qs, qs]

@[simp]
theorem integralSupportComparison_difference (K L : Set X) :
    (CategoryStruct.comp (integralSumDifference Kᶜ Lᶜ ) ( zR K L)) =
      zp                        K L := by
  apply biprod.hom_ext'
  · simp [integralSumDifference, zp]
  · simp [integralSumDifference, zp, Preadditive.neg_comp]







@[simp]
theorem integralSupportUnionMap_homology_fst (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (zY K L) n ) ( homologyMap biprod.fst n)) =
      qX                                 (Set.subset_union_left : K ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, zY, biprod.lift_fst]
  rfl

@[simp]
theorem integralSupportUnionMap_homology_snd (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (zY K L) n ) ( homologyMap biprod.snd n)) =
      qX                                 (Set.subset_union_right : L ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, zY, biprod.lift_snd]
  rfl





end Poincare.Topology
end 

end FzIntegralSupportMayerVietoris

noncomputable section FzIntegralChartSupport

/-!
# Transporting integral support homology through an open chart

The chart's source and target homeomorphism gives an isomorphism of actual
relative chain complexes. Open excision compares each of these pairs with
its ambient space. These comparisons commute with support restriction.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralOpenSupportMap (K U : Set X) :
    qQ ((Subtype.val : U → X) ⁻¹' Kᶜ) ⟶ qk K :=
  zS Kᶜ U

theorem integralOpenSupportMap_homology_isIso
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    IsIso (homologyMap (integralOpenSupportMap K U) n) := by
  apply zb Kᶜ U hK.isOpen_compl hU ?_ n
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKU hx)
  · exact Or.inl hx

def integralOpenSupportHomologyIso
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    qx ((Subtype.val : U → X) ⁻¹' Kᶜ) n ≅
      qy                      K n := by
  let := integralOpenSupportMap_homology_isIso K U hK hU hKU n
  exact asIso (homologyMap (integralOpenSupportMap K U) n)


def zV (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : qQ A ≅ qQ B :=
  cokernel.mapIso _ _
    (qN.mapIso (TopCat.isoOfHomeo (e.subtype h)))
    (qN.mapIso                    (TopCat.isoOfHomeo e)) (by
      simp only [Functor.mapIso_hom, qH, ← Functor.map_comp]
      rfl)

@[simp]
theorem integralRelativeHomeomorphIso_projection
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    (CategoryStruct.comp (qK A ) ( (zV e A B h).hom)) =
      (CategoryStruct.comp (qN.map (TopCat.ofHom (e : C(X, Y))) ) (
        qK                         B)) := by
  simp only [zV, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc, Functor.mapIso_hom]
  rfl


def integralChartRelativeChainsIso (e : OpenPartialHomeomorph X Y)
    (K : Set X) (hK : K ⊆ e.source) :
    qQ ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ≅
      qQ ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) :=
  zV                            e.toHomeomorphSourceTarget _ _ (by
    intro p
    change p.val ∉ K ↔ e p.val ∉ e '' K
    constructor
    · intro hp he
      obtain ⟨k, hk, hkp⟩ := he
      exact hp ((e.injOn (hK hk) p.property hkp) ▸ hk)
    · intro hp hk
      exact hp ⟨p.val, hk, rfl⟩)

@[simp]
theorem integralChartRelativeChainsIso_projection
    (e : OpenPartialHomeomorph X Y) (K : Set X) (hK : K ⊆ e.source) :
    (CategoryStruct.comp (qK ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ) (
      (integralChartRelativeChainsIso e K hK).hom)) =
        (CategoryStruct.comp (qN.map (TopCat.ofHom
          (e.toHomeomorphSourceTarget : C(e.source, e.target))) ) (
            qK ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ))) :=
  integralRelativeHomeomorphIso_projection _ _ _ _


def integralChartSupportHomologyIso [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X)
    (hK : IsCompact K) (hKs : K ⊆ e.source) (n : Nat) :
    qy K n ≅ qy (e '' K) n :=
  (integralOpenSupportHomologyIso K e.source hK.isClosed e.open_source hKs n).symm ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (integralChartRelativeChainsIso e K hKs) ≪≫
    integralOpenSupportHomologyIso (e '' K) e.target
      (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n


end Poincare.Topology
end 

end FzIntegralChartSupport

noncomputable section FzIntegralFiniteSupport

/-!
# Finite unions of supports

Mayer--Vietoris transfers simultaneous higher-degree vanishing from all
finite intersections to their union.  The same induction detects a top
class by its restrictions to points once the intersection groups above
that degree vanish.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]




end Poincare.Topology
end 

end FzIntegralFiniteSupport

noncomputable section FzIntegralCompactGluing

/-!
# Compact support detection and gluing

Finite closed refinements of a neighborhood cover transfer local support
calculations to a compact set. Compatible locally represented families of
point classes then glue by the actual support Mayer--Vietoris sequence.
-/


section
open CategoryTheory Limits HomologicalComplex Set

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]




@[simp]
theorem integralSupportHomologyRestriction_apply_comp
    {K L D : Set X} (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat)
    (a : qy D n) :
    qX hKL n (qX hLD n a) =
      qX (hKL.trans hLD) n a :=
  congrArg (fun f => f a) (integralSupportHomologyRestriction_comp hKL hLD n)



end Poincare.Topology
end 

end FzIntegralCompactGluing

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def zl
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem zo
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem za (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := zo (n + 1) p
  obtain ⟨hB, _⟩ := zo (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (zl (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology
end 

end FzSphereOpenCover

noncomputable section FzClosedBallComplement

/-!
# A closed-ball complement and its center puncture

Radial interpolation stays outside the closed ball because its endpoint
radii are both larger than the ball radius. The resulting equivalence has
the literal inclusion into the center puncture as its forward map.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

section
variable {E : Type u} [NormedAddCommGroup E]

theorem closedBallComplement_subset_puncture (c : E) (r : Real) (hr : 0 ≤ r) :
    (closedBall c r)ᶜ ⊆ ({c}ᶜ : Set E) := by
  apply Set.compl_subset_compl.mpr
  exact singleton_subset_iff.mpr (mem_closedBall_self hr)

def closedBallComplementInclusion (c : E) (r : Real) (hr : 0 ≤ r) :
    C(((closedBall c r)ᶜ : Set E), ({c}ᶜ : Set E)) :=
  ⟨fun x => ⟨x.val, closedBallComplement_subset_puncture c r hr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

variable [NormedSpace Real E]

def closedBallComplementPunctureHomotopyEquiv (c : E) (r : Real) (hr : 0 ≤ r) :
    ((closedBall c r)ᶜ : Set E) ≃ₕ ({c}ᶜ : Set E) := by
  let P : Set E := {c}ᶜ
  let O : Set E := (closedBall c r)ᶜ
  let R : Real := r + 1
  have hR : r < R := by dsimp [R]; linarith
  have hRpos : 0 < R := hr.trans_lt hR
  have hn (x : P) : ‖x.val - c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.property)
  let v : C(P, E) :=
    ⟨fun x => ‖x.val - c‖⁻¹ • (x.val - c),
      (((continuous_subtype_val.sub continuous_const).norm.inv₀ hn).smul
        (continuous_subtype_val.sub continuous_const))⟩
  have hv (x : P) : ‖v x‖ = 1 := by
    change ‖‖x.val - c‖⁻¹ • (x.val - c)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hn x)]
  have hvrecover (x : P) : ‖x.val - c‖ • v x = x.val - c := by
    change ‖x.val - c‖ • (‖x.val - c‖⁻¹ • (x.val - c)) = x.val - c
    rw [smul_smul, mul_inv_cancel₀ (hn x), one_smul]
  have hj (x : P) : c + R • v x ∈ O := by
    change ¬dist (c + R • v x) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hRpos.le, hv, mul_one]
    exact not_le_of_gt hR
  let j : C(P, O) :=
    ⟨fun x => ⟨c + R • v x, hj x⟩,
      (continuous_const.add (continuous_const.smul v.continuous)).subtype_mk hj⟩
  let i : C(O, P) := closedBallComplementInclusion c r hr
  let radius (z : unitInterval × P) : Real :=
    AffineMap.lineMap R ‖z.2.val - c‖ (z.1 : Real)
  have hrad : Continuous radius := by
    dsimp [radius]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  have hradpos (z : unitInterval × P) : 0 < radius z :=
    (convex_Ioi (0 : Real)).lineMap_mem hRpos
      (norm_pos_iff.mpr (sub_ne_zero.mpr z.2.property)) z.1.property
  let K : C(unitInterval × P, E) :=
    ⟨fun z => c + radius z • v z.2,
      continuous_const.add (hrad.smul (v.continuous.comp continuous_snd))⟩
  have hKnorm (z : unitInterval × P) : ‖K z - c‖ = radius z := by
    change ‖c + radius z • v z.2 - c‖ = radius z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hradpos z).le,
      hv, mul_one]
  have hKpoint (z : unitInterval × P) : K z ∈ P := by
    intro h
    have he : K z = c := h
    have hnorm := hKnorm z
    rw [he, sub_self, norm_zero] at hnorm
    exact (ne_of_gt (hradpos z)) hnorm.symm
  have hKout (t : unitInterval) (x : O) : K (t, i x) ∈ O := by
    have hx : r < ‖(i x).val - c‖ := by
      change r < ‖x.val - c‖
      have hx' : ¬dist x.val c ≤ r := x.property
      simpa only [not_le, dist_eq_norm] using hx'
    have hradius : r < radius (t, i x) :=
      (convex_Ioi r).lineMap_mem hR hx t.property
    change ¬dist (K (t, i x)) c ≤ r
    rw [dist_eq_norm, hKnorm]
    exact not_le_of_gt hradius
  have hK0 (x : P) : K (0, x) = (j x).val := by
    change c + AffineMap.lineMap R ‖x.val - c‖ 0 • v x = c + R • v x
    rw [AffineMap.lineMap_apply_zero]
  have hK1 (x : P) : K (1, x) = x.val := by
    change c + AffineMap.lineMap R ‖x.val - c‖ 1 • v x = x.val
    rw [AffineMap.lineMap_apply_one, hvrecover]
    abel
  let HO : (j.comp i).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => ⟨K (z.1, i z.2), hKout z.1 z.2⟩
      continuous_toFun :=
        (K.continuous.comp (continuous_fst.prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left x := Subtype.ext (hK0 (i x))
      map_one_left x := Subtype.ext (hK1 (i x)) }
  let HP : (i.comp j).Homotopy (ContinuousMap.id P) :=
    { toFun := fun z => ⟨K z, hKpoint z⟩
      continuous_toFun := K.continuous.subtype_mk hKpoint
      map_zero_left x := Subtype.ext (hK0 x)
      map_one_left x := Subtype.ext (hK1 x) }
  exact ⟨i, j, ⟨HO⟩, ⟨HP⟩⟩


def punctureTranslationHomeomorph (c : E) :
    ({c}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) := by
  have hf (x : ({c}ᶜ : Set E)) : x.val - c ∈ ({0}ᶜ : Set E) :=
    sub_ne_zero.mpr x.property
  have hg (x : ({0}ᶜ : Set E)) : c + x.val ∈ ({c}ᶜ : Set E) := by
    intro h
    have he : c + x.val = c := h
    exact x.property (add_left_cancel (he.trans (add_zero c).symm))
  exact {
    toFun := fun x => ⟨x.val - c, hf x⟩
    invFun := fun x => ⟨c + x.val, hg x⟩
    left_inv := fun x => Subtype.ext (by dsimp; abel)
    right_inv := fun x => Subtype.ext (by dsimp; abel)
    continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk hf
    continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk hg }


end

end Poincare.Topology

end FzClosedBallComplement

noncomputable section FzCompactConvexComplement

/-!
# Complements of compact convex sets

The literal inclusion of the complement of a compact convex set into the
puncture at any of its points is a homotopy equivalence. The inverse expands
radially past a bounding sphere. Outward radial motion cannot enter the
convex set, including when that set has empty interior.
-/


section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]





end Poincare.Topology
end 

end FzCompactConvexComplement

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (qH                     A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor qW n
  change HomologicalComplex.homologyMap (qN.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (qN.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem zB
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (qp                         A (n + 1)) := by
  let S := qn A
  have hA := qf                                    A (n + 1) (by omega)
  let : Mono (qp A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (qH A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (qH A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (qp A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    qd X (n + 2) ≅
      qd               ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := qq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (qp A (n + 2)) :=
    zB A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    zb A B hA hB hcover (n + 2)
  exact asIso (qp A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (qn AB).δIso (n + 2) (n + 1) rfl
      (qf                                    B (n + 2) (by omega))
      (qf                                    B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    qd X 1 ≅ kernel (HomologicalComplex.homologyMap
      (qH                     ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := qq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (qp A 1) :=
    zB A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    zb A B hA hB hcover 1
  let S := qn AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (qf                                    B 1 (by omega))
  exact asIso (qp A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology
end 

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def zj
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : qd X n ≅ qd Y n where
  hom := HomologicalComplex.homologyMap
    (qN.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (qN.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor qW n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor qW n

end Poincare.Topology
end 

end FzIntegralHomologyEquiv

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop


end Poincare.Topology
end 

end FzIntegralSphereHomology

noncomputable section FzIntegralAmbientRelative

/-!
# Relative homology of a contractible ambient space

The connecting map in the integral pair sequence identifies the positive
relative groups of a contractible ambient space with the homology of the
subspace. This is the algebraic local-homology shift used for punctured
Euclidean neighborhoods.
-/


section
open CategoryTheory

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralContractibleAmbientRelativeBoundaryIso
    (A : Set X) [ContractibleSpace X] (n : Nat) :
    qx                       A (n + 2) ≅ qd               A (n + 1) := by
  let S := qn A
  exact S.δIso (n + 2) (n + 1) rfl
    (qf                                    X (n + 2) (by omega))
    (qf                                    X (n + 1) (by omega))

end Poincare.Topology
end 

end FzIntegralAmbientRelative

noncomputable section GnIntegralSphereVanishing

/-!
# Integral homology above the dimension of the two-sphere

Two contractible sphere covers reduce degree three on the two-sphere to
positive-degree homology of the finite zero-sphere. The relative connecting
isomorphism then gives degree-four vanishing for punctured Euclidean space.
-/


open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

namespace Poincare.Topology

section



end

end Poincare.Topology

end GnIntegralSphereVanishing

noncomputable section FzIntegralHomologyZero

/-!
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


section
open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def qg (X : Type u) [TopologicalSpace X] :
    qd X 0 ⟶ qW :=
  (TopCat.of X).singularHomology₀ε qW

def zi (x : X) : qW ⟶ qd X 0 :=
  (CategoryStruct.comp ((qB X).liftCycles
    (qA (ContinuousMap.const (qD 0) x))
    0 (by simp) (by simp) ) ( (qB X).homologyπ 0))

theorem zu (x : X) :
    (CategoryStruct.comp (zi                 x ) ( qg                               X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    qW _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : qd X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (zi                 x ) ( f)) = (CategoryStruct.comp (zi                 x ) ( g))) : f = g := by
  let K := qB X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (qD              0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (qA s ) ( e.inv)) =
      K.liftCycles (qA                        s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (qA s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (qA s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (qA s), hl,
    ← Category.assoc (qA s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (zi x ) ( HomologicalComplex.homologyMap
        (qN.map                    (TopCat.ofHom f)) 0)) = zi                 (f x) := by
  let F := qN.map (TopCat.ofHom f)
  let sx := qA (ContinuousMap.const (qD 0) x)
  let sy := qA (ContinuousMap.const (qD 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact zC (ContinuousMap.const (qD 0) x) f
  have hl : (qB             Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (qB             Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((qB Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((qB             X).liftCycles sx 0 (by simp) (by simp) ) (
      (qB X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((qB             Y).liftCycles sy 0 (by simp) (by simp) ) (
      (qB Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (qN.map (TopCat.ofHom f)) 0 ) (
      qg                               Y)) = qg                               X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    zu, zu]

theorem zW (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (qg                               X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε qW)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (qN.map (TopCat.ofHom f)) 0) ≅
      kernel (qg                               X) := by
  let := zW Y
  exact (kernelCompMono _ (qg Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

end Poincare.Topology
end 

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-!
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


section
open CategoryTheory Limits

universe u

namespace Poincare.Topology








end Poincare.Topology
end 

end FzIntegralZeroSphere

noncomputable section FzIntegralSphereBase

/-!
# The first integral sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/


section
open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology




end Poincare.Topology
end 

end FzIntegralSphereBase

noncomputable section CoeffBridge

open CategoryTheory Limits AlgebraicTopology
section
namespace IntegralComparison
abbrev U := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
abbrev R := ModuleCat.of ℤ (ULift.{0} ℤ)
abbrev coeff : U.obj R ≅ AddCommGrpCat.of ℤ := (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso

def freeIso : sigmaConst.{0}.obj (U.obj R) ≅ sigmaConst.obj R ⋙ U := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso U (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (CategoryStruct.comp (Sigma.ι _ i) (CategoryStruct.comp (Sigma.map' f (fun _ => 𝟙 _))
    (sigmaComparison U (fun _ : J => R)))) = CategoryStruct.comp (Sigma.ι _ i)
    (CategoryStruct.comp (sigmaComparison U (fun _ : I => R)) (U.map (Sigma.map' f (fun _ => 𝟙 _))))
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← U.map_comp, Sigma.ι_comp_map', Category.id_comp]

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor AddCommGrpCat).obj (U.obj R)).obj X ≅
    (U.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex AddCommGrpCat).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex U) A
  exact e ≪≫ (eqToIso q).symm

def homologyIso (X : TopCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj X ≅
    U.obj (((singularHomologyFunctor (ModuleCat ℤ) n).obj R).obj X) := by
  let C := ((singularChainComplexFunctor (ModuleCat ℤ)).obj R).obj X
  let e := ((singularHomologyFunctor AddCommGrpCat n).mapIso coeff.symm).app X
  let q := (HomologicalComplex.homologyFunctor AddCommGrpCat _ n).mapIso (chainIso X)
  exact e ≪≫ q ≪≫ (C.sc n).mapHomologyIso U

end IntegralComparison
end 

end CoeffBridge
open AlgebraicTopology CategoryTheory Limits Poincare.Topology
open scoped ContinuousMap

theorem sphere_three_second_homology : IsZero (qd               (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  let SphereOne := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let SphereThree := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  have h3 : IsZero (qd               SphereTwo 1) := by
    obtain ⟨A,B,hA,hB,hc,hcA,hcB,⟨h⟩⟩ := za 1
    let : ContractibleSpace A := hcA
    let : ContractibleSpace B := hcB
    let AB : Set B := (Subtype.val : B → SphereTwo) ⁻¹' A
    let e : AB ≃ₕ SphereOne := (intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv.trans h
    let : PathConnectedSpace SphereOne := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
    obtain ⟨H⟩ := e.left_inv
    let : PathConnectedSpace AB :=
      ⟨⟨e.invFun (Classical.choice (inferInstance : Nonempty SphereOne))⟩,fun x y =>
        ((show Joined (e.invFun (e x)) x from ⟨H.evalAt x⟩).symm.trans
          ((PathConnectedSpace.joined (e x : SphereOne) (e y)).map e.invFun.continuous)).trans
          (show Joined (e.invFun (e y)) y from ⟨H.evalAt y⟩)⟩
    let := zW AB
    let f : C(AB,B) := ⟨Subtype.val,continuous_subtype_val⟩
    exact (isZero_kernel_of_mono (qg AB)).of_iso
      (integralContractibleCoverHomologyOneIso A B hA hB hc ≪≫ integralHomologyZeroMapKernelIso f)
  obtain ⟨A,B,hA,hB,hc,hcA,hcB,⟨h⟩⟩ := za 2
  let : ContractibleSpace A := hcA
  let : ContractibleSpace B := hcB
  let e := ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans h
  have h4 : IsZero (qd SphereThree 2) := h3.of_iso
    (integralContractibleCoverHomologyIso A B hA hB hc 0 ≪≫ zj e 1)
  exact h4

/-- Excision at the puncture and the long exact sequence of the pair in
degrees three and two. The Euclidean local group in degree three vanishes
because the punctured chart retracts onto the three-sphere. -/
theorem puncture_second_homology (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (p : M)
    (hM : IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M))) :
    IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of (↥(({p} : Set M)ᶜ)))) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let e := chartAt E p
  let A : Set M := {p}ᶜ
  have ambient : IsZero (qd               M 2) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact AddCommGrpCat.isZero_iff_subsingleton.mp
      (hM.of_iso (IntegralComparison.homologyIso (TopCat.of M) 2).symm)
  have hs : ({p} : Set M) ⊆ e.source := Set.singleton_subset_iff.mpr (mem_chart_source E p)
  have localIso := integralChartSupportHomologyIso e {p} isCompact_singleton hs 3
  rw [Set.image_singleton] at localIso
  have he := (punctureTranslationHomeomorph (e p)).toHomotopyEquiv.trans
    (zl E)
  have hz : IsZero (qx ({e p}ᶜ : Set E) 3) :=
    sphere_three_second_homology.of_iso
      (integralContractibleAmbientRelativeBoundaryIso _ 1 ≪≫ zj he 2)
  have rel : IsZero (qx A 3) := hz.of_iso localIso
  let S := qn A
  have hm := (S.homology_exact₁ 3 2 rfl).mono_g (rel.eq_zero_of_src _)
  let f := HomologicalComplex.homologyMap (qH A) 2
  have inj := (ModuleCat.mono_iff_injective f).mp hm
  have hA : IsZero (qd A 2) := ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y => inj (ModuleCat.isZero_iff_subsingleton.mp ambient |>.allEq _ _)⟩
  exact (IntegralComparison.U.map_isZero hA).of_iso (IntegralComparison.homologyIso (TopCat.of A) 2)


theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1.H2 := puncture_second_homology
