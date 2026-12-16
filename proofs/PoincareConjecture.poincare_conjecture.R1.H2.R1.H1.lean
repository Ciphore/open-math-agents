import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H2_R1
import Mathlib

/-!
Detection of absolute top-degree homology by restrictions to punctured pairs of a manifold.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups, and compares the actual absolute-to-relative projections under this transport. The proof generalizes the sphere calculation and compact support arguments to all dimensions at least two.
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

abbrev ql : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev qS :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    ql

abbrev qC (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  qS.obj (TopCat.of X)

abbrev qt (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (qC X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def qB (A : Set X) : qC A ⟶ qC X :=
  qS.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (qB                     A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (qS.map i)
  infer_instance

abbrev qE (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (qB A)

abbrev qr (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (qE A).homology n

abbrev qA (A : Set X) :
    qC X ⟶ qE A :=
  cokernel.π (qB A)

abbrev qa (A : Set X) (n : Nat) :
    qt X n ⟶ qr A n :=
  HomologicalComplex.homologyMap (qA A) n

def zP (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : qE A ⟶ qE B :=
  cokernel.map (qB A) (qB B)
    (qS.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (qS.map                    (TopCat.ofHom f)) (by
      simp only [qB, ← Functor.map_comp]
      rfl)

theorem zZ (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (qA A ) ( zP f hf)) =
      (CategoryStruct.comp (qS.map (TopCat.ofHom f) ) ( qA B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (qB A)

theorem zC (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (qB A)
  mono_f := integralSubspaceChains_mono A

theorem qz
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (qt               X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (qt (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n ql (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor ql n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (qS.map                    ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (qS.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (qS.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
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

abbrev qH (n : Nat) := stdSimplex Real (Fin (n + 1))

def qk (n : Nat) (i : Fin (n + 2)) :
    C(qH n, qH (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def qD {n : Nat} (s : C(qH n, X)) :
    ql.{u} ⟶ (qC X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def qQ (X : Type u) [TopologicalSpace X] (n : Nat) :
    (qC X).X n ≃ₗ[Int]
      (C(qH n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan ql n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem qd {n : Nat}
    (s : C(qH n, X)) (a : ULift.{u} Int) :
    qQ                       X n (qD                        s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan ql n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan ql n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (qD s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (qD s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem zV {n : Nat}
    (s : C(qH (n + 1), X)) :
    (CategoryStruct.comp (qD s ) ( (qC X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        qD                        (s.comp (qk                  n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex ql).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (qk n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := ql) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (qk n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(qH n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (qD s ) (
      (qS.map (TopCat.ofHom f)).f n)) =
        qD                        (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) ql).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem qu (A : Set X) (n : Nat)
    (c : (qC X).X n) :
    c ∈ LinearMap.range ((qB A).f n).hom ↔
      ∀ s ∈ (qQ                       X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(qH n, A) → C(qH n, X) := fun s => v.comp s
  let i := (qB A).f n
  let EA := qQ A n
  let EX := qQ X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(qH n, X) => k z) h
  have hgen (s : C(qH n, A)) :
      (CategoryStruct.comp (qD s ) ( i)) = qD (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = qD                        s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (qd s a).symm
    have hg : i (qD s a) = qD (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, qd, Finsupp.mapDomain_single]
  have happ (a : (qC A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(qH n, X)) :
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

theorem integral_chain_finite_representation (n : Nat)
    (c : (qC X).X n) :
    c = ∑ s ∈ (qQ X n c).support,
      qD                        s (qQ                       X n c s) := by
  apply (qQ X n).injective
  simp only [map_sum]
  calc
    qQ X n c =
        ∑ s ∈ (qQ X n c).support,
          Finsupp.single s (qQ X n c s) :=
      (Finsupp.sum_single (qQ X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (qd s _).symm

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

def zk (U : I → Set X) {n : Nat}
    (s : C(qH n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def qK (U : I → Set X) (n : Nat) :
    Submodule Int ((qC X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(qH n, X) //
    zk U s} => qD s.val (ULift.up 1)))

def zB (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : qK U i) :
      (qC             X).d i j c.val ∈ qK                  U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : qK U (j + 1) ≤
          (qK                  U j).comap ((qC             X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (qC X).d (j + 1) j
          (qD s.val (ULift.up 1)) ∈ qK U j
        let ev : (ql.{u} ⟶ (qC X).X j) →+
            (qC X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (zV s.val)
        rw [map_sum] at he
        change (qC X).d (j + 1) j
          (qD s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (qK U j).toAddSubgroup.zsmul_mem
        change qD (s.val.comp (qk j k))
          (ULift.up 1) ∈ qK U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (qk j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨qk j k z, rfl⟩
      exact hle c.property
    · rw [(qC X).shape i j hij]
      exact (qK U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (qK U n) := (qK U n).module
    ModuleCat.of Int (qK U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (qK U i) := (qK U i).module
    letI : Module Int (qK U j) := (qK U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (qK U j)
      (((qC X).d i j).hom.domRestrict (qK U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (qC X).d i j c.val = 0
    rw [(qC X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (qC X).d j k ((qC X).d i j c.val) = 0
    exact congrArg (fun f : (qC X).X i ⟶ (qC X).X k =>
      f c.val) ((qC X).d_comp_d i j k)

def qX (U : I → Set X) :
    zB U ⟶ qC X where
  f n := by
    letI : Module Int (qK U n) := (qK U n).module
    exact ModuleCat.ofHom (qK U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (qX                          U) := by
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
    (c : (qC X).X n) :
    qQ Y n ((qS.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (qQ                       X n c) := by
  let EX := qQ X n
  let EY := qQ Y n
  let q := (qS.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = qD                        s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (qd s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (qD s a) = qD (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, qd, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(qH n, X)) (hs : zk U s)
    (a : ULift.{u} Int) : qD                        s a ∈ qK                  U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (qK U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (qC X).X n)
    (hc : ∀ s ∈ (qQ X n c).support, zk U s) :
    c ∈ qK                  U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : qK                  U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem zt (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (qX                          U) := by
  have hdeg (n : Nat) : IsIso ((qX                          U).f n) := by
    let : Mono ((qX U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((qX U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((qB                     A).f n).hom ≤ qK                  U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change qQ X n ((qB A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(qH n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    qD                        s a ∈ LinearMap.range ((qB                     A).f n).hom := by
  classical
  apply (qu A n _).mpr
  rw [qd]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_inf (A B : Set X) (n : Nat) :
    LinearMap.range ((qB A).f n).hom ⊓
        LinearMap.range ((qB B).f n).hom =
      LinearMap.range ((qB                     (A ∩ B)).f n).hom := by
  ext c
  simp only [Submodule.mem_inf, qu]
  constructor
  · rintro ⟨hA, hB⟩ s hs x hx
    exact ⟨hA s hs hx, hB s hs hx⟩
  · intro h
    exact ⟨fun s hs x hx => (h s hs hx).1, fun s hs x hx => (h s hs hx).2⟩

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (qC B).X n) :
    (qB B).f n c ∈ LinearMap.range ((qB A).f n).hom ↔
      c ∈ LinearMap.range
        ((qB                     ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(qH n, B) → C(qH n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(qH n, X) => q z) h
  rw [qu, qu]
  have hcoord := integralChainCoordinates_map v n c
  change qQ X n ((qB B).f n c) =
    Finsupp.mapDomain g (qQ B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (qQ                       B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (qQ                       B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    qK (fun b : Bool => if b then A else B) n =
      LinearMap.range ((qB A).f n).hom ⊔
        LinearMap.range ((qB                     B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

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

abbrev qT (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def qG (V : Type u) (k : Nat) :
    qT V (k + 1) →ₗ[Int] qT V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def qY {V : Type u} (k : Nat) (b : V) :
    qT V k →ₗ[Int] qT V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def qW {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    qT V k →ₗ[Int] qT W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem qh {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    qG V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [qG, Finsupp.lmapDomain_apply]

theorem qy {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    qY k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [qY, Finsupp.lmapDomain_apply]

theorem qq {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    qW                 k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [qW, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : qT V 0) :
    qG                      V 0 (qY                  0 b c) = c := by
  have h : (qG V 0).comp (qY 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change qG V 0 (qY 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [qy, qh, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem qx {V : Type u} (k : Nat) (b : V)
    (c : qT V (k + 1)) :
    qG V (k + 1) (qY (k + 1) b c) =
      c - qY                  k b (qG                      V k c) := by
  have h : (qG V (k + 1)).comp (qY (k + 1) b) =
      LinearMap.id - (qY                  k b).comp (qG                      V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change qG V (k + 1)
        (qY (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - qY k b
        (qG V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [qy, qh,
      qh, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, qy,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : qT V (k + 2)) :
    qG                      V k (qG                      V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (qG                      V 0).comp (qG                      V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change qG V 0
          (qG V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            qY                  1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [qy, Fin.cons_self_tail]
        rw [hv, qx, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qG V (k + 1)).comp
          (qG                      V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change qG V (k + 1)
          (qG V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            qY                  (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [qy, Fin.cons_self_tail]
        rw [hv, qx, map_sub,
          qx, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : qT V (k + 1)) :
    qW k f (qG V k c) =
      qG                      W k (qW                 (k + 1) f c) := by
  have h : (qW k f).comp (qG V k) =
      (qG                      W k).comp (qW                 (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change qW k f (qG V k (Finsupp.single v a)) =
      qG W k (qW (k + 1) f (Finsupp.single v a))
    rw [qh, map_sum, qq,
      qh]
    simp only [map_smul, qq, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : qT V k) :
    qW (k + 1) f (qY k b c) =
      qY                  k (f b) (qW                 k f c) := by
  have h : (qW (k + 1) f).comp (qY k b) =
      (qY                  k (f b)).comp (qW                 k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change qW (k + 1) f (qY k b (Finsupp.single v a)) =
      qY k (f b) (qW k f (Finsupp.single v a))
    rw [qy, qq,
      qq, qy]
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

def qI {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    qT V k →ₗ[Int] qT V k :=
  Nat.rec (motive := fun k => qT V k →ₗ[Int] qT V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (qY k (b k v)
          (S (qG V k (Finsupp.single v 1)))))) k

def qV {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    qT V k →ₗ[Int] qT V (k + 1) :=
  Nat.rec (motive := fun k =>
      qT V k →ₗ[Int] qT V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (qY (k + 1) (b k v)
          (Finsupp.single v 1 -
            qI b (k + 1) (Finsupp.single v 1) -
            T (qG V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    qI b 0 = LinearMap.id := rfl

theorem qo (k : Nat)
    (v : Fin (k + 1) → V) :
    qI b (k + 1) (Finsupp.single v 1) =
      qY k (b k v)
        (qI b k
          (qG                      V k (Finsupp.single v 1))) := by
  simp [qI, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : qV b 0 = 0 := rfl

theorem zI (k : Nat)
    (v : Fin (k + 1) → V) :
    qV b (k + 1) (Finsupp.single v 1) =
      qY (k + 1) (b k v)
        (Finsupp.single v 1 -
          qI b (k + 1) (Finsupp.single v 1) -
          qV b k
            (qG                      V k (Finsupp.single v 1))) := by
  simp [qV, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    qI                         b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change qI b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [qo, integralOrderedSubdivision_zero]
  change qY 0 (b 0 v)
    (qG V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [qh, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, qy, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    qV                   b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change qV b 1 (Finsupp.single v 1) = 0
  rw [zI, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem zc (k : Nat)
    (c : qT V (k + 1)) :
    qG V k (qI b (k + 1) c) =
      qI                         b k (qG                      V k c) := by
  induction k with
  | zero =>
      have h : (qG V 0).comp (qI b 1) =
          (qI                         b 0).comp (qG                      V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qG V 0
          (qI b 1 (Finsupp.single v 1)) =
            qI b 0
              (qG V 0 (Finsupp.single v 1))
        rw [qo, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qG V (k + 1)).comp
          (qI b (k + 2)) =
          (qI b (k + 1)).comp
            (qG                      V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qG V (k + 1)
          (qI b (k + 2) (Finsupp.single v 1)) =
            qI b (k + 1)
              (qG V (k + 1) (Finsupp.single v 1))
        rw [qo, qx,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : qT V (k + 1)) :
    qG V (k + 1) (qV b (k + 1) c) +
      qV b k (qG V k c) =
        c - qI                         b (k + 1) c := by
  induction k with
  | zero =>
      have h : (qG V 1).comp (qV b 1) +
          (qV b 0).comp (qG V 0) =
          LinearMap.id - qI                         b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qG V 1
            (qV b 1 (Finsupp.single v 1)) +
          qV b 0 (qG V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - qI b 1 (Finsupp.single v 1)
        rw [zI, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : qG V 0
            (Finsupp.single v 1 - qI b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, zc, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [qx, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (qG V (k + 2)).comp
          (qV b (k + 2)) +
          (qV b (k + 1)).comp (qG V (k + 1)) =
          LinearMap.id - qI                         b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qG V (k + 2)
            (qV b (k + 2) (Finsupp.single v 1)) +
          qV b (k + 1)
            (qG V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - qI b (k + 2) (Finsupp.single v 1)
        have ht := ih (qG V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : qG V (k + 1)
            (Finsupp.single v 1 - qI b (k + 2) (Finsupp.single v 1) -
              qV b (k + 1)
                (qG                      V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, zc, ht, sub_self]
        rw [zI, qx,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : qT V k) :
    qW k f (qI b k c) =
      qI                         bW k (qW                 k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (qW (k + 1) f).comp (qI b (k + 1)) =
          (qI                         bW (k + 1)).comp (qW                 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qW (k + 1) f
            (qI b (k + 1) (Finsupp.single v 1)) =
          qI bW (k + 1)
            (qW (k + 1) f (Finsupp.single v 1))
        rw [qo, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, qq,
          qo, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : qT V k) :
    qW (k + 1) f (qV b k c) =
      qV                   bW k (qW                 k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (qW (k + 2) f).comp (qV b (k + 1)) =
          (qV                   bW (k + 1)).comp (qW                 (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change qW (k + 2) f
            (qV b (k + 1) (Finsupp.single v 1)) =
          qV bW (k + 1)
            (qW (k + 1) f (Finsupp.single v 1))
        rw [zI, integralOrderedMap_cone,
          (qW (k + 1) f).map_sub,
          (qW (k + 1) f).map_sub,
          qq, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, qq,
          zI, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : qT V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (qI                         b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (qG V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [qh] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • qY k (b k v)
        (qI b k
          (qG V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (qI b k
          (qG V k (Finsupp.single v 1)))).support at hwcone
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

def qR (n : Nat) : Fin (n + 1) → qH n :=
  fun i => stdSimplex.vertex (S := Real) i

def qJ (d n : Nat)
    (v : Fin (n + 1) → qH              d) : qH              d := by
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

def qL {d n : Nat}
    (v : Fin (n + 1) → qH d) :
    C(qH n, qH d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem za (d n : Nat)
    (v : Fin (n + 1) → qH d) :
    (qJ d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → qH d) :
    qJ                        d 0 v = v 0 := by
  apply Subtype.ext
  simp [za]

theorem zl {d n : Nat}
    (v : Fin (n + 1) → qH d) (x : qH n) :
    (qL v x).val = ∑ i, x.val i • (v i).val := rfl

theorem ze {d n : Nat}
    (v : Fin (n + 1) → qH d) (i : Fin (n + 1)) :
    qL                    v (qR                      n i) = v i := by
  apply Subtype.ext
  funext j
  simp [qL, qR, stdSimplex.vertex,
    Pi.single_apply]

theorem zR (n : Nat) :
    qL                    (qR                      n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [qL, qR, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → qH d)
    (w : Fin (k + 1) → qH n) :
    (qL v).comp (qL w) =
      qL                    (fun i => qL                    v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zl]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem zr {d n k : Nat}
    (v : Fin (n + 1) → qH d)
    (w : Fin (k + 1) → qH n) :
    qL v (qJ n k w) =
      qJ                        d k (fun i => qL                    v (w i)) := by
  apply Subtype.ext
  simp only [zl, za]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → qH d) (i : Fin (n + 2)) :
    (qL v).comp (qk n i) =
      qL                    (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, zl]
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
    (v : Fin (n + 1) → qH d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : qH d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (qJ                        d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (qJ d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [za]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (qJ d n v).val (v j).val ≤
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
      Metric.closedBall (qJ d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (qJ d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → qH d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : qH n) : dist (qL v x)
      (qL                    v y) ≤ D := by
  have _ := hD
  have hmem (z : qH n) :
      (qL v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [zl]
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
    (v : Fin (n + 1) → qH d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → qH d)
    (hw : w ∈ (qI (qJ d)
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
      rw [qo] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → qH d =>
          Fin.cons (α := fun _ : Fin (n + 2) => qH d)
            (qJ d (n + 1) v) t)
        (qI (qJ d) (n + 1)
          (qG (qH d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [qh, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (qH d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → qH d)
          (hu : Set.range u ⊆ A) : qJ                        d m u ∈ A := by
        change (qJ d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [za, Finset.smul_sum]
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
        integralOrderedSubdivision_support (qJ d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (qJ d (n + 1) v) (t j) ≤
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
    (r : Nat) (v : Fin (n + 1) → qH d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → qH d)
    (hw : w ∈ (((qI (qJ d)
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
      let c := ((qI (qJ d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • qY n
        (qJ d n u)
        (qI (qJ d) n
          (qG (qH d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (qI (qJ d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [qo]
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

def qM (d n : Nat) (s : C(qH d, X)) :
    qT (qH d) (n + 1) →ₗ[Int]
      (qC X).X n :=
  letI : MulAction Int ((qC X).X n) :=
    ((qC X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (qC X).X n) Int
    (fun v : Fin (n + 1) → qH d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (qC X).X n)
        (qD (s.comp (qL v)) (ULift.up 1)))

theorem qm (d n : Nat)
    (s : C(qH d, X))
    (v : Fin (n + 1) → qH d) (a : Int) :
    qM d n s (Finsupp.single v a) =
      a • qD                        (s.comp (qL                    v)) (ULift.up 1) := by
  simp only [qM, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((qC X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(qH d, X))
    (c : qT (qH d) (n + 2)) :
    (qC X).d (n + 1) n (qM d (n + 1) s c) =
      qM d n s
        (qG                      (qH              d) (n + 1) c) := by
  have h : ((qC X).d (n + 1) n).hom.comp
        (qM d (n + 1) s) =
      (qM d n s).comp
        (qG                      (qH              d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (qC X).d (n + 1) n
        (qM d (n + 1) s (Finsupp.single v 1)) =
      qM d n s
        (qG (qH d) (n + 1) (Finsupp.single v 1))
    rw [qm, one_smul,
      qh, map_sum]
    simp only [map_zsmul, qm, one_smul]
    let ev : (ql.{u} ⟶ (qC X).X n) →+
        (qC X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (zV (s.comp (qL v)))
    rw [map_sum] at hg
    change (qC X).d (n + 1) n
      (qD (s.comp (qL v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (qC X).X n => ((-1 : Int) ^ i.val) • x)
    change qD
        (s.comp ((qL v).comp (qk n i)))
          (ULift.up 1) =
      qD (s.comp (qL (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem zv {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → qH e) (s : C(qH e, X))
    (c : qT (qH d) (n + 1)) :
    qM d n (s.comp (qL v)) c =
      qM e n s
        (qW                 (n + 1) (qL                    v) c) := by
  have h : qM d n (s.comp (qL v)) =
      (qM e n s).comp
        (qW                 (n + 1) (qL                    v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change qM d n (s.comp (qL v))
        (Finsupp.single w a) =
      qM e n s
        (qW (n + 1) (qL v) (Finsupp.single w a))
    rw [qq, qm,
      qm]
    apply congrArg (fun x : (qC X).X n => a • x)
    change qD
        (s.comp ((qL v).comp (qL w)))
          (ULift.up 1) =
      qD
        (s.comp (qL ((qL v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(qH d, X)) (hs : zk U s)
    (c : qT (qH d) (n + 1)) :
    qM                       d n s c ∈ qK                  U n := by
  classical
  have hgen (v : Fin (n + 1) → qH d) (a : Int) :
      qM d n s (Finsupp.single v a) ∈
        qK                  U n := by
    rw [qm]
    apply (qK U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (qL v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨qL v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change qM d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ qK U n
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

def qU (X : Type u) [TopologicalSpace X] :
    qC             X ⟶ qC             X := by
  classical
  let R (n : Nat) (s : C(qH n, X)) :=
    qM n n s
      (qI (qJ n) (n + 1)
        (Finsupp.single (qR n) 1))
  let F (n : Nat) : (qC X).X n ⟶ (qC X).X n :=
    letI : MulAction Int ((qC X).X n) :=
      ((qC X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (qC X).X n) Int
        (fun s : C(qH n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qC X).X n) (R n s))).comp
        (qQ X n).toLinearMap)
  have hF (n : Nat) (s : C(qH n, X)) (a : ULift.{u} Int) :
      F n (qD                        s a) = a.down • R n s := by
    let : MulAction Int ((qC X).X n) :=
      ((qC X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qC X).X n) Int
      (fun t : C(qH n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qC X).X n) (R n t)))
      (qQ X n (qD s a)) = _
    rw [qd, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((qC X).X n).isModule a.down _
  have hface (n : Nat) (s : C(qH (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (qk n i)) =
        qM (n + 1) n s
          (qI (qJ (n + 1)) (n + 1)
            (Finsupp.single (qR                      (n + 1) ∘ i.succAbove) 1)) := by
    let w := qR (n + 1) ∘ i.succAbove
    have hw : qL                    w = qk                  n i := by
      simpa only [w, zR, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (qR (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → qH n) :
        qL w (qJ n k v) =
          qJ (n + 1) k (qL w ∘ v) :=
      zr w v
    have hvertex : qL                    w ∘ qR                      n = w := by
      funext j
      exact ze w j
    dsimp only [R]
    rw [← hw, zv,
      integralOrderedSubdivision_map (qJ n)
        (qJ (n + 1)) (qL w) hb,
      qq, hvertex]
  have hunit (n : Nat) (s : C(qH (n + 1), X)) :
      (qC X).d (n + 1) n
          (F (n + 1) (qD s (ULift.up 1))) =
        F n ((qC X).d (n + 1) n
          (qD                        s (ULift.up 1))) := by
    let ev : (ql.{u} ⟶ (qC X).X n) →+
        (qC X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (zV s)
    rw [map_sum] at hd
    change (qC X).d (n + 1) n
      (qD s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, zc,
      qh, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (qD (s.comp (qk n i)))) =
        R n (s.comp (qk                  n i)) := by
      change F n (qD (s.comp (qk n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (qC X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (qD s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (qC X).d (j + 1) j))))) =
    (CategoryStruct.comp (qD s ) ( ((CategoryStruct.comp ((qC X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (qC X).d (j + 1) j (F (j + 1) (qD s a)) =
    F j ((qC X).d (j + 1) j (qD s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (qC X).X j => a.down • c) (hunit j s)

def zE (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (qC             X)) (qU                             X) := by
  classical
  let R (n : Nat) (s : C(qH n, X)) :=
    qM n (n + 1) s
      (qV (qJ n) (n + 1)
        (Finsupp.single (qR n) 1))
  let T (n : Nat) : (qC X).X n ⟶ (qC X).X (n + 1) :=
    letI : MulAction Int ((qC X).X (n + 1)) :=
      ((qC X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (qC X).X (n + 1)) Int
        (fun s : C(qH n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qC X).X (n + 1)) (R n s))).comp
        (qQ X n).toLinearMap)
  let P (i j : Nat) : (qC X).X i ⟶ (qC X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (qC X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(qH n, X)) (a : ULift.{u} Int) :
      T n (qD                        s a) = a.down • R n s := by
    let : MulAction Int ((qC X).X (n + 1)) :=
      ((qC X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qC X).X (n + 1)) Int
      (fun t : C(qH n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qC X).X (n + 1)) (R n t)))
      (qQ X n (qD s a)) = _
    rw [qd, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((qC X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(qH n, X)) :
      (qU X).f n (qD s (ULift.up 1)) =
        qM n n s
          (qI (qJ n) (n + 1)
            (Finsupp.single (qR                      n) 1)) := by
    let Q (t : C(qH n, X)) :=
      qM n n t
        (qI (qJ n) (n + 1)
          (Finsupp.single (qR n) 1))
    let : MulAction Int ((qC X).X n) :=
      ((qC X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qC X).X n) Int
      (fun t : C(qH n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qC X).X n) (Q t)))
      (qQ X n (qD s (ULift.up 1))) = Q s
    rw [qd, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((qC X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(qH (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (qk n i)) =
        qM (n + 1) (n + 1) s
          (qV (qJ (n + 1)) (n + 1)
            (Finsupp.single (qR                      (n + 1) ∘ i.succAbove) 1)) := by
    let w := qR (n + 1) ∘ i.succAbove
    have hw : qL                    w = qk                  n i := by
      simpa only [w, zR, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (qR (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → qH n) :
        qL w (qJ n k v) =
          qJ (n + 1) k (qL w ∘ v) :=
      zr w v
    have hvertex : qL                    w ∘ qR                      n = w := by
      funext j
      exact ze w j
    dsimp only [R]
    rw [← hw, zv,
      integralOrderedPrism_map (qJ n)
        (qJ (n + 1)) (qL w) hb,
      qq, hvertex]
  have hunit (n : Nat) (s : C(qH n, X)) :
      qD s (ULift.up 1) =
        (dNext n P + prevD n P + (qU X).f n)
          (qD                        s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (qD                        s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change qD s (ULift.up 1) =
          0 + (qC X).d 1 0 (T 0 (qD s (ULift.up 1))) +
            (qU X).f 0 (qD s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, qm,
          one_smul, zR, ContinuousMap.comp_id]
    | succ n =>
        let ev : (ql.{u} ⟶ (qC X).X n) →+
            (qC X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (zV s)
        rw [map_sum] at hd
        change (qC X).d (n + 1) n
          (qD s (ULift.up 1)) = _ at hd
        have htd : T n ((qC X).d (n + 1) n
            (qD s (ULift.up 1))) =
          qM (n + 1) (n + 1) s
            (qV (qJ (n + 1)) (n + 1)
              (qG (qH (n + 1)) (n + 1)
                (Finsupp.single (qR                      (n + 1)) 1))) := by
          rw [hd, map_sum, qh, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (qD (s.comp (qk n i)))) =
              R n (s.comp (qk                  n i)) := by
            change T n
              (qD (s.comp (qk n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (qC X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (qM (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (qJ (n + 1))
            (n + 1) (Finsupp.single (qR (n + 1)) 1))
        rw [map_add, map_sub, qm, one_smul,
          zR, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change qD s (ULift.up 1) =
          T n ((qC X).d (n + 1) n (qD s (ULift.up 1))) +
            (qC X).d (n + 2) (n + 1)
              (T (n + 1) (qD s (ULift.up 1))) +
            (qU X).f (n + 1)
              (qD s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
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
    change (CategoryStruct.comp (qD s ) ( 𝟙 ((qC X).X n))) =
      (CategoryStruct.comp (qD s ) (
        (dNext n P + prevD n P + (qU X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change qD s a =
      (dNext n P + prevD n P + (qU X).f n)
        (qD s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (qC X).X n => a.down • c) (hunit n s)

def zp (X : Type u) [TopologicalSpace X] (k : Nat) :
    qC X ⟶ qC X :=
  let S : CategoryTheory.End (qC X) :=
    CategoryTheory.End.of (qU X)
  CategoryTheory.End.asHom (S ^ k)

def zs (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (qC             X)) (zp                         X k) := by
  classical
  let S : CategoryTheory.End (qC X) :=
    CategoryTheory.End.of (qU X)
  let T := zE X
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
  have hc (r i : Nat) : 𝟙 ((qC X).X i) =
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
    (c : (qC X).X n) (hc : c ∈ qK U n) :
    (qU                             X).f n c ∈ qK                  U n := by
  have hle : qK U n ≤
      (qK                  U n).comap ((qU                             X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (qU X).f n
      (qD s.val (ULift.up 1)) ∈ qK U n
    have hS : (qU X).f n
        (qD s.val (ULift.up 1)) =
      qM n n s.val
        (qI (qJ n) (n + 1)
          (Finsupp.single (qR                      n) 1)) := by
      let Q (t : C(qH n, X)) :=
        qM n n t
          (qI (qJ n) (n + 1)
            (Finsupp.single (qR n) 1))
      let : MulAction Int ((qC X).X n) :=
        ((qC X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (qC X).X n) Int
        (fun t : C(qH n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (qC X).X n) (Q t)))
        (qQ X n (qD s.val (ULift.up 1))) = Q s.val
      rw [qd, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((qC X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (qC X).X i) (hc : c ∈ qK U i) :
    (zs                               X k).hom i j c ∈ qK                  U j := by
  let S : CategoryTheory.End (qC X) :=
    CategoryTheory.End.of (qU X)
  have hpow (r n : Nat) (c : (qC X).X n)
      (hc : c ∈ qK U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ qK                  U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (qC X).X a)
      (hc : c ∈ qK U a) :
      (zE                       X).hom a b c ∈ qK                  U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : qK U a ≤ (qK U (a + 1)).comap
          ((zE                       X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (zE X).hom a (a + 1)
          (qD s.val (ULift.up 1)) ∈ qK U (a + 1)
        have hgen : (zE X).hom a (a + 1)
            (qD s.val (ULift.up 1)) =
          qM a (a + 1) s.val
            (qV (qJ a) (a + 1)
              (Finsupp.single (qR                      a) 1)) := by
          let Q (t : C(qH a, X)) :=
            qM a (a + 1) t
              (qV (qJ a) (a + 1)
                (Finsupp.single (qR a) 1))
          let : MulAction Int ((qC X).X (a + 1)) :=
            ((qC X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [zE, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (qC X).X (a + 1)) Int
            (fun t : C(qH a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (qC X).X (a + 1)) (Q t)))
            (qQ X a (qD s.val (ULift.up 1))) = Q s.val
          rw [qd, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((qC X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(zE X).zero a b hab]
      exact (qK U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (zE X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (qC X).X n) :
    ∃ k : Nat, (zp                         X k).f n c ∈ qK                  U n := by
  let S : CategoryTheory.End (qC X) :=
    CategoryTheory.End.of (qU X)
  have hS (m : Nat) (s : C(qH m, X)) :
      (qU X).f m (qD s (ULift.up 1)) =
        qM m m s
          (qI (qJ m) (m + 1)
            (Finsupp.single (qR                      m) 1)) := by
    let Q (t : C(qH m, X)) :=
      qM m m t
        (qI (qJ m) (m + 1)
          (Finsupp.single (qR m) 1))
    let : MulAction Int ((qC X).X m) :=
      ((qC X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (qC X).X m) Int
      (fun t : C(qH m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (qC X).X m) (Q t)))
      (qQ X m (qD s (ULift.up 1))) = Q s
    rw [qd, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((qC X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(qH d, X))
      (b : qT (qH d) (m + 1)) :
      (qU X).f m (qM d m s b) =
        qM d m s
          (qI                         (qJ                        d) (m + 1) b) := by
    have he : ((qU X).f m).hom.comp
          (qM d m s) =
        (qM d m s).comp
          (qI                         (qJ                        d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (qU X).f m
          (qM d m s (Finsupp.single w 1)) =
        qM d m s
          (qI (qJ d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → qH m) :
          qL w (qJ m k v) =
            qJ d k (qL w ∘ v) :=
        zr w v
      have hvertex : qL                    w ∘ qR                      m = w := by
        funext i
        exact ze w i
      rw [qm, one_smul, hS,
        zv,
        integralOrderedSubdivision_map (qJ m)
          (qJ d) (qL w) hb,
        qq, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(qH d, X))
      (b : qT (qH d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (qM d m s b) =
        qM d m s
          ((qI                         (qJ                        d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (qU X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (qM d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (qC X).X m)
      (hb : b ∈ qK U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ qK                  U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(qH n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (qD                        s (ULift.up 1)) ∈ qK                  U n := by
    cases n with
    | zero =>
        have hx : s (qR                      0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : zk                   U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (qR 0 0)] using hi
        refine ⟨0, ?_⟩
        change qD s (ULift.up 1) ∈ qK U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (qH (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (qI (qJ (m + 1))
          (m + 2) ^ r) (Finsupp.single (qR (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (qR (m + 1) i)
              (qR                      (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (qR (m + 1) i).property
            (qR (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → qH (m + 1)) (hw : w ∈ b.support) :
            zk                   U (s.comp (qL                    w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (qR (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (qL w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (qR (m + 1) 0)
          rw [ze] at hd
          exact hd.trans_lt hr
        have hbase : qM (m + 1) (m + 1) s
            (Finsupp.single (qR (m + 1)) 1) =
              qD                        s (ULift.up 1) := by
          rw [qm, one_smul,
            zR, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change qM (m + 1) (m + 1) s b ∈ qK U (m + 1)
        rw [← Finsupp.sum_single b]
        change qM (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ qK U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [qm]
        apply (qK U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (qQ X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ qK U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := qQ X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (qD s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (qK U n).toAddSubgroup.zsmul_mem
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
    (c : (qC X).X n)
    (hc : (qC X).d n (n - 1) c = 0)
    (hsmall : c ∈ qK U n)
    (b : (qC X).X (n + 1))
    (hb : (qC X).d (n + 1) n b = c) :
    ∃ b' : (qC X).X (n + 1),
      b' ∈ qK U (n + 1) ∧
      (qC             X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := qC X
  let S := zp X k
  let H := zs X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (qK U (n + 1)).add_mem hk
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
    IsIso (HomologicalComplex.homologyMap (qX                          U) n) := by
  let K := qC X
  let L := zB U
  let f := qX U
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
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := zp X k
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
        (zs X k).homologyMap_eq n |>.symm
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
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (qX                          U) := by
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
    (n : Nat) (c : (qC A).X n)
    (hc : c ∈ qK (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (qB                     A).f n c ∈ qK                  U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : qK V n ≤
      (qK                  U n).comap ((qB                     A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (qB A).f n (qD s.val (ULift.up 1)) =
      qD (v.comp s.val) (ULift.up 1) at he
    change (qB A).f n (qD s.val (ULift.up 1))
      ∈ qK U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def qv (U : I → Set X) (A : Set X) :
    zB (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      zB U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (qK V n) := (qK V n).module
    letI : Module Int (qK U n) := (qK U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (qK U n)
      (((qB A).f n).hom.domRestrict (qK V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((qB A).comm i j)

theorem zJ (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (qv U A ) ( qX U)) =
      (CategoryStruct.comp (qX (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        qB                     A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (qv                          U A) := by
  let : Mono (qB A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((qB A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (qv U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    zB U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (qv U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def zL (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ qE A :=
  cokernel.map (qv U A) (qB A)
    (qX (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (qX U) (zJ U A)

theorem zq (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( zL U A)) =
      (CategoryStruct.comp (qX U ) ( qA A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (zL                              U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (qv U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := qX V
      τ₂ := qX U
      τ₃ := zL U A
      comm₁₂ := zJ U A
      comm₂₃ := (zq U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (zC A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zL                              U A) n) := by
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
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (zP (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := qX UA
  let jB := qX UB
  let j := qX U
  let : IsIso jA := zt UA true hUA
  let : IsIso jB := zt UB false hUB
  let f := qB AB
  let g := qv U A
  let q := (CategoryStruct.comp (inv jB ) ( qv U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := qS.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( qB A)) :=
    zJ U A
  have hq : (CategoryStruct.comp (q ) ( j)) = qB                     B := by
    dsimp only [q]
    rw [Category.assoc, zJ U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( qB                     B)) = (CategoryStruct.comp (t ) ( qB                     A)) := by
    change (CategoryStruct.comp (qS.map _ ) ( qS.map _)) =
      (CategoryStruct.comp (qS.map _ ) ( qS.map _))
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
  have hqval (m : Nat) (b : (qC B).X m) :
      j.f m (q.f m b) = (qB B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (zB UA).X m) :
      j.f m (g.f m a') = (qB A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (zB U).X m) :
      ∃ (b : (qC B).X m) (c : (zB UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((qB A).f m).hom ⊔
        LinearMap.range ((qB                     B).f m).hom := by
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
  have hinter (m : Nat) (b : (qC B).X m)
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
  let c := zL U A
  have hr : (CategoryStruct.comp (qA AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = zP
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (qA AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      zq, ← Category.assoc, hq]
    exact (zZ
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

def zi {A B : Set X} (h : A ⊆ B) :
    qC A ⟶ qC B :=
  qS.map (integralNestedInclusion h)

@[simp]
theorem zd {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (zi                   h ) ( qB                     B)) = qB                     A := by
  rw [zi, qB, ← qS.map_comp]
  rfl

abbrev integralNestedQuotient {A B : Set X} (h : A ⊆ B) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (zi h)

def integralNestedToRelative {A B : Set X} (h : A ⊆ B) :
    integralNestedQuotient h ⟶ qE A :=
  cokernel.desc (zi h)
    ((CategoryStruct.comp (qB                     B ) ( qA                         A))) (by
      rw [← Category.assoc, zd,
        cokernel.condition])

@[simp]
theorem integralNestedToRelative_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (cokernel.π (zi h) ) ( integralNestedToRelative h)) =
      (CategoryStruct.comp (qB B ) ( qA A)) :=
  cokernel.π_desc _ _ _

def qO {A B : Set X} (h : A ⊆ B) :
    qE A ⟶ qE B :=
  zP (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)

@[simp]
theorem qP {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (qA A ) ( qO h)) =
      qA                         B := by
  change (CategoryStruct.comp (qA A ) (
    zP (ContinuousMap.id X) _)) = qA B
  have hm := zZ (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change (CategoryStruct.comp (qS.map (𝟙 (TopCat.of X)) ) ( qA B)) = _
  simp

def qc (A B : Set X) :
    qE ((Subtype.val : B → X) ⁻¹' A) ⟶
      qE A :=
  zP (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
      (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)

@[simp]
theorem qg (A B : Set X) :
    (CategoryStruct.comp (qA ((Subtype.val : B → X) ⁻¹' A) ) (
        qc A B)) =
      (CategoryStruct.comp (qB                     B ) ( qA                         A)) := by
  change (CategoryStruct.comp (qA ((Subtype.val : B → X) ⁻¹' A) ) (
    zP (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) _)) = _
  have hm := zZ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := (Subtype.val : B → X) ⁻¹' A) (B := A)
    (show Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      ((Subtype.val : B → X) ⁻¹' A) A from fun ⦃x⦄ hx => by exact hx)
  rw [hm]
  rfl

abbrev zW (A B : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (qc A B)

abbrev zH (A B : Set X) :
    qE A ⟶ zW A B :=
  cokernel.π (qc A B)

def qn (A B : Set X) :
    qC X ⟶ zW A B :=
  (CategoryStruct.comp (qA A ) ( zH A B))

@[simp]
theorem integralSubspace_sumAmbientProjection_left (A B : Set X) :
    (CategoryStruct.comp (qB                     A ) ( qn                           A B)) = 0 := by
  simp [qn, ← Category.assoc]

@[simp]
theorem zo (A B : Set X) :
    (CategoryStruct.comp (qB                     B ) ( qn                           A B)) = 0 := by
  rw [qn, ← Category.assoc,
    ← qg, Category.assoc,
    cokernel.condition, comp_zero]

theorem qj {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem qb
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) (x : D.X n) :
    (cokernel.π f).f n x = 0 ↔ ∃ y, f.f n y = x := by
  have h := (ShortComplex.cokernelSequence_exact f).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun q => q.f n y) (cokernel.condition f)

theorem integralPairInclusion_injective (A B : Set X) (n : Nat) :
    Function.Injective ((qc                    A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨b, rfl⟩ := qj
    (qB ((Subtype.val : B → X) ⁻¹' A)) n x
  have hn := congrArg (fun f => f.f n b) (qg A B)
  change (qc A B).f n
      ((qA ((Subtype.val : B → X) ⁻¹' A)).f n b) =
    (qA A).f n ((qB B).f n b) at hn
  rw [hn] at hx
  obtain ⟨a, ha⟩ := (qb
    (qB A) n _).mp hx
  have hb : (qB B).f n b ∈
      LinearMap.range ((qB A).f n).hom := ⟨a, ha⟩
  have hb' : b ∈ LinearMap.range
      ((qB ((Subtype.val : B → X) ⁻¹' A)).f n).hom :=
    (integralSubspaceChains_range_preimage A B n b).mp hb
  exact (qb
    (qB ((Subtype.val : B → X) ⁻¹' A)) n _).mpr hb'

instance integralPairInclusion_mono (A B : Set X) :
    Mono (qc A B) :=
  HomologicalComplex.mono_of_mono_f _ (fun n =>
    (ModuleCat.mono_iff_injective _).mpr (integralPairInclusion_injective A B n))

theorem integralSumAmbientProjection_eq_zero_iff (A B : Set X) (n : Nat)
    (x : (qC X).X n) :
    (qn A B).f n x = 0 ↔
      ∃ a : (qC A).X n, ∃ b : (qC B).X n,
        x = (qB A).f n a +
          (qB                     B).f n b := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (qb
      (qc A B) n _).mp hx
    obtain ⟨b, rfl⟩ := qj
      (qB ((Subtype.val : B → X) ⁻¹' A)) n y
    have hn := congrArg (fun f => f.f n b) (qg A B)
    change (qc A B).f n
        ((qA ((Subtype.val : B → X) ⁻¹' A)).f n b) =
      (qA A).f n ((qB B).f n b) at hn
    rw [hn] at hy
    have hz : (qA A).f n
        (x - (qB                     B).f n b) = 0 := by
      rw [map_sub, hy]
      exact sub_self _
    obtain ⟨a, ha⟩ := (qb
      (qB A) n _).mp hz
    exact ⟨a, b, (sub_eq_iff_eq_add.mp ha.symm)⟩
  · rintro ⟨a, b, rfl⟩
    rw [map_add]
    have ha := congrArg (fun f => f.f n a)
      (integralSubspace_sumAmbientProjection_left A B)
    have hb := congrArg (fun f => f.f n b)
      (zo A B)
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add 0)

def zQ (A B : Set X) :
    qE B ⟶ zW A B :=
  cokernel.desc (qB B) (qn A B)
    (zo A B)

@[simp]
theorem zK (A B : Set X) :
    (CategoryStruct.comp (qA B ) ( zQ A B)) =
      qn A B :=
  cokernel.π_desc _ _ _

def qe (A B : Set X) :
    qE (A ∩ B) ⟶
      qE A ⊞ qE B :=
  biprod.lift
    (qO (Set.inter_subset_left : A ∩ B ⊆ A))
    (qO (Set.inter_subset_right : A ∩ B ⊆ B))

def qp (A B : Set X) :
    qE A ⊞ qE B ⟶
      zW A B :=
  biprod.desc (zH A B) (-zQ A B)

theorem integralUnionRestriction_sumDifference (A B : Set X) :
    (CategoryStruct.comp (qe                       A B ) ( qp                    A B)) = 0 := by
  rw [qe, qp, biprod.lift_desc,
    Preadditive.comp_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  apply (cancel_epi (qA (A ∩ B))).mp
  simp only [← Category.assoc, qP,
    zK]
  rfl

def integralRelativeMayerVietoris (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (qe A B) (qp A B)
    (integralUnionRestriction_sumDifference A B)

theorem integralBiprod_component_ext {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    {n : Nat} {x y : (C ⊞ D).X n}
    (h₁ : (biprod.fst : C ⊞ D ⟶ C).f n x =
      (biprod.fst : C ⊞ D ⟶ C).f n y)
    (h₂ : (biprod.snd : C ⊞ D ⟶ D).f n x =
      (biprod.snd : C ⊞ D ⟶ D).f n y) :
    x = y := by
  have ht (z : (C ⊞ D).X n) := congrArg (fun f => f z) (biprod_total_f C D n)
  exact (ht x).symm.trans ((congrArg₂ (· + ·)
    (congrArg ((biprod.inl : C ⟶ C ⊞ D).f n) h₁)
    (congrArg ((biprod.inr : D ⟶ C ⊞ D).f n) h₂)).trans (ht y))

theorem integralSumDifference_apply (A B : Set X) (n : Nat)
    (y : (qE A ⊞ qE B).X n) :
    (qp A B).f n y =
      (zH A B).f n
        ((biprod.fst : qE A ⊞ qE B ⟶
          qE A).f n y) -
      (zQ A B).f n
        ((biprod.snd : qE A ⊞ qE B ⟶
          qE                     B).f n y) := by
  have h : qp A B =
      (CategoryStruct.comp (biprod.fst ) ( zH A B)) -
        (CategoryStruct.comp (biprod.snd ) ( zQ                         A B)) := by
    apply biprod.hom_ext' <;> simp [qp, Preadditive.comp_sub]
  exact congrArg (fun f => f.f n y) h

theorem integralUnionRestriction_injective (A B : Set X) (n : Nat) :
    Function.Injective ((qe                       A B).f n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨c, rfl⟩ := qj
    (qB (A ∩ B)) n x
  have hA : (qA                         A).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show (CategoryStruct.comp (qA (A ∩ B) ) ( (CategoryStruct.comp (qe A B ) (
        biprod.fst)))) = qA                         A by
        rw [qe, biprod.lift_fst,
          qP])
    exact h.symm.trans ((congrArg
      ((biprod.fst : qE A ⊞ qE B ⟶
        qE A).f n) hx).trans (map_zero _))
  have hB : (qA                         B).f n c = 0 := by
    have h := congrArg (fun f => f.f n c)
      (show (CategoryStruct.comp (qA (A ∩ B) ) ( (CategoryStruct.comp (qe A B ) (
        biprod.snd)))) = qA                         B by
        rw [qe, biprod.lift_snd,
          qP])
    exact h.symm.trans ((congrArg
      ((biprod.snd : qE A ⊞ qE B ⟶
        qE B).f n) hx).trans (map_zero _))
  obtain ⟨a, ha⟩ := (qb
    (qB A) n _).mp hA
  obtain ⟨b, hb⟩ := (qb
    (qB B) n _).mp hB
  have hc : c ∈ LinearMap.range ((qB A).f n).hom ⊓
      LinearMap.range ((qB B).f n).hom :=
    ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [integralSubspaceChains_range_inf] at hc
  exact (qb
    (qB (A ∩ B)) n c).mpr hc

theorem integralRelativeMayerVietoris_shortExact (A B : Set X) :
    (integralRelativeMayerVietoris A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    let y' : (qE A ⊞ qE B).X n := y
    obtain ⟨u, hu⟩ := qj
      (qB A) n
      ((biprod.fst : qE A ⊞ qE B ⟶
        qE A).f n y')
    obtain ⟨v, hv⟩ := qj
      (qB B) n
      ((biprod.snd : qE A ⊞ qE B ⟶
        qE B).f n y')
    have hdiff : (qn                           A B).f n (u - v) = 0 := by
      change (qp A B).f n y' = 0 at hy
      have happly := integralSumDifference_apply A B n y'
      rw [happly, ← hu, ← hv] at hy
      have hA : (zH A B).f n
          ((qA A).f n u) =
          (qn A B).f n u := rfl
      have hB := congrArg (fun f => f.f n v)
        (zK A B)
      change (zQ A B).f n
          ((qA B).f n v) =
        (qn A B).f n v at hB
      rw [map_sub, ← hA, ← hB]
      exact hy
    obtain ⟨a, b, hab⟩ :=
      (integralSumAmbientProjection_eq_zero_iff A B n (u - v)).mp hdiff
    let w := u - (qB A).f n a
    have hw : w = v + (qB                     B).f n b := by
      dsimp [w]
      rw [sub_eq_iff_eq_add.mp hab]
      abel
    refine ⟨(qA (A ∩ B)).f n w, ?_⟩
    apply integralBiprod_component_ext
    · have h := congrArg (fun f => f.f n w)
        (show (CategoryStruct.comp (qA (A ∩ B) ) ( (CategoryStruct.comp (qe A B ) (
          biprod.fst)))) = qA                         A by
          rw [qe, biprod.lift_fst,
            qP])
      change (biprod.fst : qE A ⊞ qE B ⟶
        qE A).f n
        ((qe A B).f n
          ((qA (A ∩ B)).f n w)) = _
      refine h.trans ?_
      change (qA A).f n
        (u - (qB A).f n a) = _
      rw [map_sub,
        (qb (qB A) n _).mpr ⟨a, rfl⟩,
        sub_zero, hu]
    · have h := congrArg (fun f => f.f n w)
        (show (CategoryStruct.comp (qA (A ∩ B) ) ( (CategoryStruct.comp (qe A B ) (
          biprod.snd)))) = qA                         B by
          rw [qe, biprod.lift_snd,
            qP])
      change (biprod.snd : qE A ⊞ qE B ⟶
        qE B).f n
        ((qe A B).f n
          ((qA (A ∩ B)).f n w)) = _
      refine h.trans ?_
      rw [hw, map_add,
        (qb (qB B) n _).mpr ⟨b, rfl⟩,
        add_zero, hv]
  · exact (ModuleCat.mono_iff_injective _).mpr
      (integralUnionRestriction_injective A B n)
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨a, rfl⟩ := qj (qc A B) n z
    refine ⟨(biprod.inl : qE A ⟶ _).f n a, ?_⟩
    exact congrArg (fun f => f.f n a)
      (show (CategoryStruct.comp (biprod.inl ) ( qp                    A B)) = zH                    A B by
        simp [qp])

def zN (A B : Set X) :
    zW A B ⟶ qE (A ∪ B) :=
  cokernel.desc (qc A B)
    (qO                          (Set.subset_union_left : A ⊆ A ∪ B)) (by
      apply (cancel_epi
        (qA ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, qg, Category.assoc,
        qP,
        ← zd
          (Set.subset_union_right : B ⊆ A ∪ B), Category.assoc,
        cokernel.condition]
      simp
    )

@[simp]
theorem integralSumProjection_comparison (A B : Set X) :
    (CategoryStruct.comp (zH A B ) ( zN A B)) =
      qO (Set.subset_union_left : A ⊆ A ∪ B) :=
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

def integralNestedRelativePairSequence (A B : Set X) (h : A ⊆ B) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (qc A B) (qO h)
    (by
      apply (cancel_epi
        (qA ((Subtype.val : B → X) ⁻¹' A))).mp
      rw [← Category.assoc, qg, Category.assoc,
        qP,
        cokernel.condition]
      simp)

theorem integralNestedRelativePairSequence_shortExact
    (A B : Set X) (h : A ⊆ B) :
    (integralNestedRelativePairSequence A B h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    obtain ⟨c, hc⟩ := qj
      (qB A) n y
    have hz : (qA                         B).f n c = 0 := by
      have hp := congrArg (fun f => f.f n c)
        (qP h)
      change (qO h).f n
          ((qA A).f n c) =
        (qA B).f n c at hp
      rw [hc] at hp
      exact hp.symm.trans (by
        change (qO h).f n y = 0 at hy
        exact hy)
    obtain ⟨b, hb⟩ := (qb
      (qB B) n c).mp hz
    refine ⟨(qA
      ((Subtype.val : B → X) ⁻¹' A)).f n b, ?_⟩
    · have hp := congrArg (fun f => f.f n b)
        (qg A B)
      change (qc A B).f n
          ((qA
            ((Subtype.val : B → X) ⁻¹' A)).f n b) = y
      change (qc A B).f n
          ((qA
            ((Subtype.val : B → X) ⁻¹' A)).f n b) =
        (qA A).f n ((qB B).f n b) at hp
      rw [hp, hb]
      exact hc
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact integralPairInclusion_injective A B n
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨c, hc⟩ := qj
      (qB B) n y
    refine ⟨(qA A).f n c, ?_⟩
    have hp := congrArg (fun f => f.f n c)
      (qP h)
    change (qO h).f n
        ((qA A).f n c) =
      (qA B).f n c at hp
    exact hp.trans hc

def zT (A B : Set X) :
    B ≃ₜ ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) where
  toFun b := ⟨⟨b.val, Or.inr b.property⟩, b.property⟩
  invFun b := ⟨b.val.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def integralUnionIntersectionHomeomorph (A B : Set X) :
    ((Subtype.val : B → X) ⁻¹' A) ≃ₜ
      ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
        ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) where
  toFun a := ⟨zT A B a.val, a.property⟩
  invFun a := ⟨(zT A B).symm a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((zT A B).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((zT A B).symm.continuous.comp
    continuous_subtype_val).subtype_mk _

def integralUnionExcisionSourceIso (A B : Set X) :
    qE ((Subtype.val : B → X) ⁻¹' A) ≅
      qE
        ((Subtype.val : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' B) → ↥(A ∪ B)) ⁻¹'
          ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A)) :=
  cokernel.mapIso _ _
    (qS.mapIso
      (TopCat.isoOfHomeo (integralUnionIntersectionHomeomorph A B)))
    (qS.mapIso
      (TopCat.isoOfHomeo (zT                            A B))) (by
      simp only [Functor.mapIso_hom, qB, ← Functor.map_comp]
      rfl)

def zD (A B : Set X) :
    qE ((Subtype.val : B → X) ⁻¹' A) ⟶
      qE ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) :=
  zP
    (⟨fun b => ⟨b.val, Or.inr b.property⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(B, ↥(A ∪ B)))
    (show Set.MapsTo _ ((Subtype.val : B → X) ⁻¹' A)
      ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A) from fun _ hx => hx)

@[simp]
theorem integralUnionLeftComparison_projection (A B : Set X) :
    (CategoryStruct.comp (qA ((Subtype.val : B → X) ⁻¹' A) ) (
      zD A B)) =
        (CategoryStruct.comp (zi (Set.subset_union_right : B ⊆ A ∪ B) ) (
          qA                         ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' A))) := by
  exact zZ _ _

theorem integralUnionLeftComparison_toRelative (A B : Set X) :
    (CategoryStruct.comp (zD A B ) ( qc A (A ∪ B))) =
      qc                    A B := by
  apply (cancel_epi (qA ((Subtype.val : B → X) ⁻¹' A))).mp
  rw [← Category.assoc, integralUnionLeftComparison_projection,
    Category.assoc, qg,
    ← Category.assoc, zd,
    qg]

theorem integralUnionLeftComparison_homology_isIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zD                          A B) n) := by
  let UA : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' A
  let UB : Set ↥(A ∪ B) := (Subtype.val : ↥(A ∪ B) → X) ⁻¹' B
  let e := qc UA UB
  have hcover : UA ∪ UB = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact x.property
  let : IsIso (HomologicalComplex.homologyMap e n) :=
    integral_open_cover_excision UA UB (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val) hcover n
  have hfactor : (CategoryStruct.comp ((integralUnionExcisionSourceIso A B).hom ) ( e)) =
      zD                          A B := by
    apply (cancel_epi
      (qA ((Subtype.val : B → X) ⁻¹' A))).mp
    simp only [integralUnionExcisionSourceIso, cokernel.mapIso_hom, cokernel.map,
      cokernel.π_desc_assoc, Functor.mapIso_hom]
    dsimp only [e, UA, UB]
    rw [Category.assoc, qg,
      integralUnionLeftComparison_projection, ← Category.assoc]
    dsimp only [qB]
    rw [← qS.map_comp]
    rfl
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

def integralSumComparisonDiagram (A B : Set X) :
    ShortComplex.cokernelSequence (qc A B) ⟶
      integralNestedRelativePairSequence A (A ∪ B) Set.subset_union_left where
  τ₁ := zD A B
  τ₂ := 𝟙 _
  τ₃ := zN A B
  comm₁₂ := by
    change (CategoryStruct.comp (zD A B ) ( qc A (A ∪ B))) =
      (CategoryStruct.comp (qc A B ) ( 𝟙 _))
    rw [Category.comp_id, integralUnionLeftComparison_toRelative]
  comm₂₃ := by
    change (CategoryStruct.comp (𝟙 _ ) ( qO Set.subset_union_left)) =
      (CategoryStruct.comp (zH A B ) ( zN A B))
    rw [Category.id_comp, integralSumProjection_comparison]

/-- The intermediate quotient computes the relative homology of the union. -/
theorem integralSumComparison_quasiIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (zN                    A B) := by
  have hS : (ShortComplex.cokernelSequence (qc A B)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralPairInclusion_mono A B }
  have hleft : QuasiIso (zD                          A B) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact integralUnionLeftComparison_homology_isIso A B hA hB n
  have hid : QuasiIso (𝟙 (qE                     A)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (integralSumComparisonDiagram A B) hS
    (integralNestedRelativePairSequence_shortExact A (A ∪ B) Set.subset_union_left)
    hleft hid

theorem integralSumComparison_homology_isIso
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (zN                    A B) n) := by
  let := integralSumComparison_quasiIso A B hA hB
  infer_instance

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

abbrev zA (K : Set X) := qE Kᶜ

abbrev qN (K : Set X) (n : Nat) :=
  qr Kᶜ n

def qZ {K L : Set X} (h : K ⊆ L) :
    zA L ⟶ zA K :=
  qO (Set.compl_subset_compl.mpr h)

@[simp]
theorem qf {K L : Set X} (h : K ⊆ L) :
    (CategoryStruct.comp (qA Lᶜ ) ( qZ h)) =
      qA Kᶜ :=
  qP _

@[simp]
theorem integralSupportRestriction_comp {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) :
    (CategoryStruct.comp (qZ hLD ) ( qZ hKL)) =
      qZ                         (hKL.trans hLD) := by
  apply (cancel_epi (qA Dᶜ)).mp
  simp only [← Category.assoc, qf]

def qF {K L : Set X} (h : K ⊆ L) (n : Nat) :
    qN L n ⟶ qN K n :=
  homologyMap (qZ h) n

@[simp]
theorem qi {K L D : Set X}
    (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat) :
    (CategoryStruct.comp (qF hLD n ) ( qF hKL n)) =
      qF                                 (hKL.trans hLD) n := by
  rw [qF, qF,
    ← homologyMap_comp, integralSupportRestriction_comp]
  rfl

def zY {A B : Set X} (h : A = B) :
    qE A ≅ qE B :=
  eqToIso (congrArg qE h)

@[simp]
theorem zn {A B : Set X} (h : A = B) :
    (CategoryStruct.comp (qA A ) ( (zY h).hom)) =
      qA                         B := by
  subst B
  simp [zY]

def qs (K L : Set X) :
    zA (K ∪ L) ⟶ zA K ⊞ zA L :=
  biprod.lift (qZ (Set.subset_union_left : K ⊆ K ∪ L))
    (qZ (Set.subset_union_right : L ⊆ K ∪ L))

def integralSupportDifference (K L : Set X) :
    zA K ⊞ zA L ⟶
      zA (K ∩ L) :=
  biprod.desc (qZ (Set.inter_subset_left : K ∩ L ⊆ K))
    (-qZ (Set.inter_subset_right : K ∩ L ⊆ L))

def integralSupportComparison (K L : Set X) :
    zW Kᶜ Lᶜ ⟶ zA (K ∩ L) :=
  (CategoryStruct.comp (zN Kᶜ Lᶜ ) ( (zY (Set.compl_inter K L).symm).hom))

@[simp]
theorem integralSupportComparison_left (K L : Set X) :
    (CategoryStruct.comp (zH Kᶜ Lᶜ ) ( integralSupportComparison K L)) =
      qZ                         (Set.inter_subset_left : K ∩ L ⊆ K) := by
  apply (cancel_epi (qA Kᶜ)).mp
  simp only [integralSupportComparison, ← Category.assoc,
    integralSumProjection_comparison, qP,
    zn, qf]

@[simp]
theorem integralSupportComparison_right (K L : Set X) :
    (CategoryStruct.comp (zQ Kᶜ Lᶜ ) ( integralSupportComparison K L)) =
      qZ                         (Set.inter_subset_right : K ∩ L ⊆ L) := by
  apply (cancel_epi (qA Lᶜ)).mp
  rw [← Category.assoc, zK,
    qn, Category.assoc, integralSupportComparison_left,
    qf, qf]

@[simp]
theorem integralSupportComparison_difference (K L : Set X) :
    (CategoryStruct.comp (qp Kᶜ Lᶜ ) ( integralSupportComparison K L)) =
      integralSupportDifference K L := by
  apply biprod.hom_ext'
  · simp [qp, integralSupportDifference]
  · simp [qp, integralSupportDifference, Preadditive.neg_comp]

def zb (K L : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.mk (qs                      K L) (qp                    Kᶜ Lᶜ) (by
    rw [qs, qp, biprod.lift_desc,
      Preadditive.comp_neg, ← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    apply (cancel_epi (qA (K ∪ L)ᶜ)).mp
    simp only [← Category.assoc, qf,
      zK]
    rfl)

def integralSupportIntermediateSequenceIso (K L : Set X) :
    integralRelativeMayerVietoris Kᶜ Lᶜ ≅ zb K L :=
  ShortComplex.isoMk (zY (Set.compl_union K L).symm)
    (Iso.refl _) (Iso.refl _) (by
      change (CategoryStruct.comp ((zY (Set.compl_union K L).symm).hom ) (
          qs K L)) = (CategoryStruct.comp (qe Kᶜ Lᶜ ) ( 𝟙 _))
      rw [Category.comp_id]
      apply (cancel_epi (qA (Kᶜ ∩ Lᶜ))).mp
      apply biprod.hom_ext
      · simp only [Category.assoc, qe,
          qs, biprod.lift_fst, qP]
        rw [← Category.assoc, zn,
          qf]
      · simp only [Category.assoc, qe,
          qs, biprod.lift_snd, qP]
        rw [← Category.assoc, zn,
          qf                                   ]) (by
      simp [zb, integralRelativeMayerVietoris])

theorem integralSupportIntermediateSequence_shortExact (K L : Set X) :
    (zb K L).ShortExact :=
  ShortComplex.shortExact_of_iso (integralSupportIntermediateSequenceIso K L)
    (integralRelativeMayerVietoris_shortExact Kᶜ Lᶜ)

def integralSupportIntersectionHomologyIso
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat) :
    (zW                  Kᶜ Lᶜ).homology n ≅ qN                      (K ∩ L) n := by
  let : IsIso (homologyMap (zN Kᶜ Lᶜ) n) :=
    integralSumComparison_homology_isIso Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl n
  exact asIso (homologyMap (zN Kᶜ Lᶜ) n) ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (zY (Set.compl_inter K L).symm)

theorem integralHomologyBiprod_ext
    (C D : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat)
    {a b : (C ⊞ D).homology n}
    (h₁ : homologyMap (biprod.fst : C ⊞ D ⟶ C) n a =
      homologyMap (biprod.fst : C ⊞ D ⟶ C) n b)
    (h₂ : homologyMap (biprod.snd : C ⊞ D ⟶ D) n a =
      homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) : a = b := by
  have ht : (CategoryStruct.comp (homologyMap (biprod.fst : C ⊞ D ⟶ C) n ) ( homologyMap biprod.inl n)) +
      (CategoryStruct.comp (homologyMap (biprod.snd : C ⊞ D ⟶ D) n ) ( homologyMap biprod.inr n)) = 𝟙 _ := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod.total, homologyMap_id]
  have he : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n a) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n a) = a :=
    congrArg (fun f => f a) ht
  have hf : homologyMap (biprod.inl : C ⟶ C ⊞ D) n
        (homologyMap (biprod.fst : C ⊞ D ⟶ C) n b) +
      homologyMap (biprod.inr : D ⟶ C ⊞ D) n
        (homologyMap (biprod.snd : C ⊞ D ⟶ D) n b) = b :=
    congrArg (fun f => f b) ht
  rw [h₁, h₂] at he
  exact he.symm.trans hf

@[simp]
theorem integralSupportUnionMap_homology_fst (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (qs K L) n ) ( homologyMap biprod.fst n)) =
      qF                                 (Set.subset_union_left : K ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, qs, biprod.lift_fst]
  rfl

@[simp]
theorem integralSupportUnionMap_homology_snd (K L : Set X) (n : Nat) :
    (CategoryStruct.comp (homologyMap (qs K L) n ) ( homologyMap biprod.snd n)) =
      qF                                 (Set.subset_union_right : L ⊆ K ∪ L) n := by
  rw [← homologyMap_comp, qs, biprod.lift_snd]
  rfl

theorem integralSupportUnionMap_homology_mono
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (qN (K ∩ L) (n + 1))) :
    Mono (homologyMap (qs                      K L) n) := by
  have hQ : IsZero ((zW Kᶜ Lᶜ).homology (n + 1)) :=
    IsZero.of_iso hI (integralSupportIntersectionHomologyIso K L hK hL (n + 1))
  exact ((integralSupportIntermediateSequence_shortExact K L).homology_exact₁
    (n + 1) n rfl).mono_g (hQ.eq_zero_of_src _)

theorem zm
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (qN (K ∩ L) (n + 1)))
    {a b : qN (K ∪ L) n}
    (h₁ : qF (Set.subset_union_left : K ⊆ K ∪ L) n a =
      qF (Set.subset_union_left : K ⊆ K ∪ L) n b)
    (h₂ : qF (Set.subset_union_right : L ⊆ K ∪ L) n a =
      qF                                 (Set.subset_union_right : L ⊆ K ∪ L) n b) : a = b := by
  let := integralSupportUnionMap_homology_mono K L hK hL n hI
  apply (ModuleCat.mono_iff_injective (homologyMap (qs K L) n)).mp
    inferInstance
  apply integralHomologyBiprod_ext
  · simpa only [← ConcreteCategory.comp_apply,
      integralSupportUnionMap_homology_fst] using h₁
  · simpa only [← ConcreteCategory.comp_apply,
      integralSupportUnionMap_homology_snd] using h₂

theorem integralSupportHomology_union_isZero
    (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : Nat)
    (hI : IsZero (qN (K ∩ L) (n + 1)))
    (hK₀ : IsZero (qN K n))
    (hL₀ : IsZero (qN L n)) :
    IsZero (qN                      (K ∪ L) n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => zm K L hK hL n hI ?_ ?_⟩
  · exact (ModuleCat.isZero_iff_subsingleton.mp hK₀).elim _ _
  · exact (ModuleCat.isZero_iff_subsingleton.mp hL₀).elim _ _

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

def qw (K U : Set X) :
    qE ((Subtype.val : U → X) ⁻¹' Kᶜ) ⟶ zA K :=
  qc Kᶜ U

theorem integralOpenSupportMap_homology_isIso
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    IsIso (homologyMap (qw                     K U) n) := by
  apply integral_open_cover_excision Kᶜ U hK.isOpen_compl hU ?_ n
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKU hx)
  · exact Or.inl hx

def zF
    (K U : Set X) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : Nat) :
    qr ((Subtype.val : U → X) ⁻¹' Kᶜ) n ≅
      qN                      K n := by
  let := integralOpenSupportMap_homology_isIso K U hK hU hKU n
  exact asIso (homologyMap (qw K U) n)

theorem integralOpenSupportMap_naturality
    {K L : Set X} (hLK : L ⊆ K) (U : Set X) :
    (CategoryStruct.comp (qw K U ) ( qZ hLK)) =
      (CategoryStruct.comp (qO
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK)) ) ( qw                     L U)) := by
  apply (cancel_epi (qA ((Subtype.val : U → X) ⁻¹' Kᶜ))).mp
  rw [← Category.assoc, qw, qg,
    Category.assoc, qf,
    ← Category.assoc, qP,
    qw, qg]

def zU (e : X ≃ₜ Y) (A : Set X) (B : Set Y)
    (h : ∀ x, x ∈ A ↔ e x ∈ B) : qE A ≅ qE B :=
  cokernel.mapIso _ _
    (qS.mapIso (TopCat.isoOfHomeo (e.subtype h)))
    (qS.mapIso                    (TopCat.isoOfHomeo e)) (by
      simp only [Functor.mapIso_hom, qB, ← Functor.map_comp]
      rfl)

@[simp]
theorem zX
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    (CategoryStruct.comp (qA A ) ( (zU e A B h).hom)) =
      (CategoryStruct.comp (qS.map (TopCat.ofHom (e : C(X, Y))) ) (
        qA                         B)) := by
  simp only [zU, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc, Functor.mapIso_hom]
  rfl

theorem integralRelativeHomeomorphIso_naturality
    (e : X ≃ₜ Y) {A A' : Set X} {B B' : Set Y}
    (h : ∀ x, x ∈ A ↔ e x ∈ B) (h' : ∀ x, x ∈ A' ↔ e x ∈ B')
    (hA : A ⊆ A') (hB : B ⊆ B') :
    (CategoryStruct.comp ((zU e A B h).hom ) ( qO hB)) =
      (CategoryStruct.comp (qO                          hA ) ( (zU                            e A' B' h').hom)) := by
  apply (cancel_epi (qA A)).mp
  rw [← Category.assoc, zX,
    Category.assoc, qP,
    ← Category.assoc, qP,
    zX]

def zG (e : OpenPartialHomeomorph X Y)
    (K : Set X) (hK : K ⊆ e.source) :
    qE ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ≅
      qE ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ) :=
  zU                            e.toHomeomorphSourceTarget _ _ (by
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
    (CategoryStruct.comp (qA ((Subtype.val : e.source → X) ⁻¹' Kᶜ) ) (
      (zG e K hK).hom)) =
        (CategoryStruct.comp (qS.map (TopCat.ofHom
          (e.toHomeomorphSourceTarget : C(e.source, e.target))) ) (
            qA ((Subtype.val : e.target → Y) ⁻¹' (e '' K)ᶜ))) :=
  zX _ _ _ _

theorem integralChartRelativeChainsIso_naturality
    (e : OpenPartialHomeomorph X Y) {K L : Set X}
    (hK : K ⊆ e.source) (hL : L ⊆ e.source) (hLK : L ⊆ K) :
    (CategoryStruct.comp ((zG e K hK).hom ) (
        qO
          (Set.preimage_mono (Set.compl_subset_compl.mpr (Set.image_mono hLK))))) =
      (CategoryStruct.comp (qO
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK)) ) (
          (zG e L hL).hom)) :=
  integralRelativeHomeomorphIso_naturality _ _ _ _ _

def zM [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) (K : Set X)
    (hK : IsCompact K) (hKs : K ⊆ e.source) (n : Nat) :
    qN K n ≅ qN (e '' K) n :=
  (zF K e.source hK.isClosed e.open_source hKs n).symm ≪≫
    (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
      (zG e K hKs) ≪≫
    zF (e '' K) e.target
      (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n

theorem integralChartSupportHomologyIso_naturality [T2Space X] [T2Space Y]
    (e : OpenPartialHomeomorph X Y) {K L : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (hKs : K ⊆ e.source)
    (hLs : L ⊆ e.source) (hLK : L ⊆ K) (n : Nat) :
    (CategoryStruct.comp ((zM e K hK hKs n).hom ) (
        qF (Set.image_mono hLK) n)) =
      (CategoryStruct.comp (qF hLK n ) (
        (zM                              e L hL hLs n).hom)) := by
  let SK := zF K e.source hK.isClosed e.open_source hKs n
  let SL := zF L e.source hL.isClosed e.open_source hLs n
  let TK := zF (e '' K) e.target
    (hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hKs hx)) n
  let TL := zF (e '' L) e.target
    (hL.image_of_continuousOn (e.continuousOn.mono hLs)).isClosed e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hLs hx)) n
  let f := homologyMap (zG e K hKs).hom n
  let g := homologyMap (zG e L hLs).hom n
  let r := homologyMap (qO
    (Set.preimage_mono (f := (Subtype.val : e.source → X))
      (Set.compl_subset_compl.mpr hLK))) n
  let s := homologyMap (qO
    (Set.preimage_mono (f := (Subtype.val : e.target → Y))
      (Set.compl_subset_compl.mpr (Set.image_mono (f := e) hLK)))) n
  have hS : (CategoryStruct.comp (SK.hom ) ( qF                                 hLK n)) = (CategoryStruct.comp (r ) ( SL.hom)) := by
    change (CategoryStruct.comp (homologyMap (qw K e.source) n ) (
        homologyMap (qZ hLK) n)) =
      (CategoryStruct.comp (homologyMap (qO
        (Set.preimage_mono (Set.compl_subset_compl.mpr hLK))) n ) (
        homologyMap (qw L e.source) n))
    rw [← homologyMap_comp, ← homologyMap_comp, integralOpenSupportMap_naturality]
  have hT : (CategoryStruct.comp (TK.hom ) ( qF (Set.image_mono hLK) n)) =
      (CategoryStruct.comp (s ) ( TL.hom)) := by
    change (CategoryStruct.comp (homologyMap (qw (e '' K) e.target) n ) (
        homologyMap (qZ (Set.image_mono hLK)) n)) =
      (CategoryStruct.comp (homologyMap (qO
        (Set.preimage_mono (Set.compl_subset_compl.mpr (Set.image_mono hLK)))) n ) (
        homologyMap (qw (e '' L) e.target) n))
    rw [← homologyMap_comp, ← homologyMap_comp, integralOpenSupportMap_naturality]
  have hchart : (CategoryStruct.comp (f ) ( s)) = (CategoryStruct.comp (r ) ( g)) := by
    dsimp only [f, g, s, r]
    rw [← homologyMap_comp, ← homologyMap_comp,
      integralChartRelativeChainsIso_naturality e hKs hLs hLK]
  change (CategoryStruct.comp (((CategoryStruct.comp (SK.inv ) ( (CategoryStruct.comp (f ) ( TK.hom))))) ) ( _)) = (CategoryStruct.comp (_ ) ( ((CategoryStruct.comp (SL.inv ) ( (CategoryStruct.comp (g ) ( TL.hom)))))))
  apply (cancel_epi SK.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc SK.hom, hS]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hT, ← Category.assoc f, hchart, Category.assoc]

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

theorem zO (n : Nat) :
    IsZero (qN                      (∅ : Set X) n) := by
  let e : TopCat.of (Set.univ : Set X) ≅ TopCat.of X :=
    TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have : IsIso (qB                     (Set.univ : Set X)) := by
    change IsIso (qS.map e.hom)
    infer_instance
  change IsZero ((qE (∅ : Set X)ᶜ).homology n)
  rw [Set.compl_empty]
  exact (homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).map_isZero
    (isZero_cokernel_of_epi (qB (Set.univ : Set X)))

theorem zS
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (qN (⋂ i ∈ t, F i) (n + d))) :
    ∀ n : Nat, IsZero (qN                      (⋃ i ∈ s, F i) (n + d)) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      intro n
      simpa using (zO (X := X) (n + d))
  | @insert a s ha ih =>
      intro n
      have hrest : ∀ i ∈ s, IsClosed (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hrestI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (qN (⋂ i ∈ t, F i) (m + d)) :=
        fun t ht htn m => hI t (ht.trans (Finset.subset_insert a s)) htn m
      have hG : ∀ i ∈ s, IsClosed (F a ∩ F i) :=
        fun i hi => (hF a (Finset.mem_insert_self a s)).inter (hrest i hi)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ m : Nat,
          IsZero (qN                      (⋂ i ∈ t, F a ∩ F i) (m + d)) := by
        intro t ht htn m
        have h := hI (insert a t) (Finset.insert_subset_insert a ht)
          (Finset.insert_nonempty a t) m
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ i ∈ t, F a ∩ F i) = F a ∩ ⋂ i ∈ t, F i :=
          Set.inter_biInter htn.to_set F (F a)
        rw [he]
        exact h
      have hoverlap : IsZero
          (qN                      (F a ∩ ⋃ i ∈ s, F i) ((n + d) + 1)) := by
        have h := ih (fun i => F a ∩ F i) hG hGI (n + 1)
        simpa only [Set.inter_iUnion, Nat.add_right_comm n 1 d] using h
      have ha₀ : IsZero (qN                      (F a) (n + d)) := by
        simpa using hI {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s))
          (Finset.singleton_nonempty a) n
      rw [Finset.set_biUnion_insert]
      exact integralSupportHomology_union_isZero (F a) (⋃ i ∈ s, F i)
        (hF a (Finset.mem_insert_self a s)) (isClosed_biUnion_finset hrest) (n + d)
        hoverlap ha₀ (ih F hrest hrestI n)

theorem zf
    {ι : Type v} (s : Finset ι) (F : ι → Set X) (d : Nat)
    (hF : ∀ i ∈ s, IsClosed (F i))
    (hI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (qN (⋂ i ∈ t, F i) (n + (d + 1))))
    (hD : ∀ i ∈ s, ∀ a : qN (F i) d,
      (∀ x : X, ∀ hx : x ∈ F i,
        qF (Set.singleton_subset_iff.mpr hx) d a = 0) →
      a = 0)
    (a : qN (⋃ i ∈ s, F i) d)
    (ha : ∀ x : X, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      qF (Set.singleton_subset_iff.mpr hx) d a = 0) :
    a = 0 := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
      have h := zO (X := X) d
      have h' : IsZero (qN                      (⋃ i ∈ (∅ : Finset ι), F i) d) := by
        simpa using h
      exact (ModuleCat.isZero_iff_subsingleton.mp h').elim _ _
  | @insert i s hi ih =>
      revert a
      rw [Finset.set_biUnion_insert]
      intro a ha
      have hrest : ∀ j ∈ s, IsClosed (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
      have hrestI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (qN (⋂ j ∈ t, F j) (n + (d + 1))) :=
        fun t ht htn n => hI t (ht.trans (Finset.subset_insert i s)) htn n
      have hG : ∀ j ∈ s, IsClosed (F i ∩ F j) :=
        fun j hj => (hF i (Finset.mem_insert_self i s)).inter (hrest j hj)
      have hGI : ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∀ n : Nat,
          IsZero (qN                      (⋂ j ∈ t, F i ∩ F j) (n + (d + 1))) := by
        intro t ht htn n
        have h := hI (insert i t) (Finset.insert_subset_insert i ht)
          (Finset.insert_nonempty i t) n
        rw [Finset.set_biInter_insert] at h
        have he : (⋂ j ∈ t, F i ∩ F j) = F i ∩ ⋂ j ∈ t, F j :=
          Set.inter_biInter htn.to_set F (F i)
        rw [he]
        exact h
      have hoverlap : IsZero
          (qN                      (F i ∩ ⋃ j ∈ s, F j) (d + 1)) := by
        have h := zS s
          (fun j => F i ∩ F j) (d + 1) hG hGI 0
        simpa only [Set.inter_iUnion, Nat.zero_add] using h
      apply zm (F i) (⋃ j ∈ s, F j)
        (hF i (Finset.mem_insert_self i s)) (isClosed_biUnion_finset hrest) d hoverlap
      · rw [map_zero]
        apply hD i (Finset.mem_insert_self i s)
        intro x hx
        rw [← ConcreteCategory.comp_apply, qi]
        exact ha x (Set.mem_union_left _ hx)
      · rw [map_zero]
        apply ih F hrest hrestI (fun j hj => hD j (Finset.mem_insert_of_mem hj))
        intro x hx
        rw [← ConcreteCategory.comp_apply, qi]
        exact ha x (Set.mem_union_right _ hx)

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

def IntegralSupportDetected (K : Set X) (d : Nat) : Prop :=
  ∀ a : qN K d,
    (∀ x : X, ∀ hx : x ∈ K,
      qF (singleton_subset_iff.mpr hx) d a = 0) → a = 0

theorem exists_finite_compact_support_refinement [T2Space X] [RegularSpace X]
    (K : Set X) (hK : IsCompact K) (U : K → Set X)
    (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x : K, (x : X) ∈ U x) :
    ∃ s : Finset K, ∃ F : K → Set X,
      (∀ x, IsCompact (F x) ∧ F x ⊆ K ∩ U x) ∧ (⋃ x ∈ s, F x) = K := by
  have hN : ∀ x : K, ∃ N : Set X,
      N ∈ nhds (x : X) ∧ IsClosed N ∧ N ⊆ U x :=
    fun x => exists_mem_nhds_isClosed_subset ((hU x).mem_nhds (hxU x))
  choose N hxN hNclosed hNU using hN
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (N x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hxN ⟨x, hx⟩)⟩)
  refine ⟨s, fun x => K ∩ N x,
    (fun x => ⟨hK.inter_right (hNclosed x), inter_subset_inter_right K (hNU x)⟩), ?_⟩
  apply subset_antisymm (iUnion₂_subset (fun _ _ => inter_subset_left))
  intro y hy
  obtain ⟨x, hxs, hyN⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨x, hxs, hy, interior_subset hyN⟩

/-- Higher-degree vanishing and point detection on local compact supports
imply the corresponding statements on a compact union. -/
theorem integralCompactSupport_local_to_global [T2Space X] [RegularSpace X]
    (K : Set X) (hK : IsCompact K) (d : Nat)
    (hlocal : ∀ x : X, x ∈ K → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ L : Set X, IsCompact L → L ⊆ U →
        (∀ n : Nat, IsZero (qN L (n + (d + 1)))) ∧
          IntegralSupportDetected L d) :
    (∀ n : Nat, IsZero (qN K (n + (d + 1)))) ∧
      IntegralSupportDetected K d := by
  classical
  choose U hU hxU hcalc using fun x : K => hlocal x x.property
  obtain ⟨s, F, hF, hFK⟩ := exists_finite_compact_support_refinement K hK U hU hxU
  have hclosed : ∀ x ∈ s, IsClosed (F x) := fun x _ => (hF x).1.isClosed
  have hI : ∀ t : Finset K, t ⊆ s → t.Nonempty → ∀ n : Nat,
      IsZero (qN                      (⋂ x ∈ t, F x) (n + (d + 1))) := by
    intro t ht htn n
    obtain ⟨x, hxt⟩ := htn
    have hcompact : IsCompact (⋂ y ∈ t, F y) :=
      (hF x).1.of_isClosed_subset
        (isClosed_iInter (fun y => isClosed_iInter (fun _ => (hF y).1.isClosed)))
        (fun z hz => mem_iInter.mp (mem_iInter.mp hz x) hxt)
    have hsub : (⋂ y ∈ t, F y) ⊆ U x := fun z hz =>
      ((hF x).2 (mem_iInter.mp (mem_iInter.mp hz x) hxt)).2
    exact (hcalc x _ hcompact hsub).1 n
  constructor
  · intro n
    simpa only [hFK] using
      zS s F (d + 1) hclosed hI n
  · have hd : IntegralSupportDetected (⋃ x ∈ s, F x) d := by
      intro a ha
      apply zf s F d hclosed hI ?_ a ha
      intro x hx
      exact (hcalc x (F x) (hF x).1 (fun z hz => ((hF x).2 hz).2)).2
    simpa only [hFK] using hd

@[simp]
theorem integralSupportHomologyRestriction_apply_comp
    {K L D : Set X} (hKL : K ⊆ L) (hLD : L ⊆ D) (n : Nat)
    (a : qN D n) :
    qF hKL n (qF hLD n a) =
      qF (hKL.trans hLD) n a :=
  congrArg (fun f => f a) (qi hKL hLD n)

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
def puncturedSpaceSphereHomotopyEquiv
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
theorem exists_sphere_puncture_homeomorph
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
theorem exists_sphere_contractible_open_cover (n : Nat) :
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
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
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
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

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

variable [NormedSpace Real E]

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

theorem convex_complement_outward (K : Set E) (hK : Convex Real K)
    (x : E) (hx : x ∈ K) (y : E) (hy : y ∉ K) (a : Real) (ha : 1 ≤ a) :
    x + a • (y - x) ∉ K := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hm := hK.add_smul_sub_mem hx h
    (show a⁻¹ ∈ Icc (0 : Real) 1 from
      ⟨inv_nonneg.mpr ha0.le, inv_le_one_of_one_le₀ ha⟩)
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul,
    add_sub_cancel] at hm
  exact hy hm

def compactConvexComplementInclusion (K : Set E) (x : E) (hx : x ∈ K) :
    C((Kᶜ : Set E), ({x}ᶜ : Set E)) :=
  ⟨fun y => ⟨y.val, fun h => y.property (h ▸ hx)⟩,
    continuous_subtype_val.subtype_mk _⟩

def zj
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) : (Kᶜ : Set E) ≃ₕ ({x}ᶜ : Set E) := by
  let R := (hK.isBounded.subset_ball_lt 0 x).choose
  have hKR : K ⊆ ball x R := (hK.isBounded.subset_ball_lt 0 x).choose_spec.2
  let P : Set E := {x}ᶜ
  let O : Set E := Kᶜ
  have hn (y : P) : ‖y.val - x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.property)
  have hnpos (y : P) : 0 < ‖y.val - x‖ := lt_of_le_of_ne (norm_nonneg _) (hn y).symm
  let alpha : C(P, Real) :=
    ⟨fun y => max 1 (R / ‖y.val - x‖),
      continuous_const.max
        (continuous_const.div (continuous_subtype_val.sub continuous_const).norm hn)⟩
  have ha (y : P) : 1 ≤ alpha y := le_max_left _ _
  have hj (y : P) : x + alpha y • (y.val - x) ∈ O := by
    intro hy
    have hnorm : ‖x + alpha y • (y.val - x) - x‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hKR hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha y))]
      at hnorm
    have hle : R ≤ alpha y * ‖y.val - x‖ :=
      (div_le_iff₀ (hnpos y)).mp (le_max_right 1 _)
    exact (not_lt_of_ge hle) hnorm
  let j : C(P, O) :=
    ⟨fun y => ⟨x + alpha y • (y.val - x), hj y⟩,
      (continuous_const.add (alpha.continuous.smul
        (continuous_subtype_val.sub continuous_const))).subtype_mk hj⟩
  let i : C(O, P) := compactConvexComplementInclusion K x hx
  let beta (z : unitInterval × P) : Real :=
    AffineMap.lineMap (alpha z.2) 1 (z.1 : Real)
  have hbeta : Continuous beta := by
    dsimp [beta]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  have hb (z : unitInterval × P) : 1 ≤ beta z :=
    (convex_Ici (1 : Real)).lineMap_mem (ha z.2)
      (show (1 : Real) ∈ Ici 1 from by simp) z.1.property
  let H : C(unitInterval × P, E) :=
    ⟨fun z => x + beta z • (z.2.val - x),
      continuous_const.add (hbeta.smul
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
  have hHP (z : unitInterval × P) : H z ∈ P := by
    intro h
    have hzero : beta z • (z.2.val - x) = 0 := by
      have he : x + beta z • (z.2.val - x) = x := h
      exact add_left_cancel (he.trans (add_zero x).symm)
    have hb0 : beta z ≠ 0 := (zero_lt_one.trans_le (hb z)).ne'
    exact (sub_ne_zero.mpr z.2.property) ((smul_eq_zero.mp hzero).resolve_left hb0)
  have hHO (t : unitInterval) (y : O) : H (t, i y) ∈ O :=
    convex_complement_outward K hconv x hx y.val y.property (beta (t, i y)) (hb _)
  have hH0 (y : P) : H (0, y) = (j y).val := by
    change x + AffineMap.lineMap (alpha y) 1 0 • (y.val - x) =
      x + alpha y • (y.val - x)
    rw [AffineMap.lineMap_apply_zero]
  have hH1 (y : P) : H (1, y) = y.val := by
    change x + AffineMap.lineMap (alpha y) 1 1 • (y.val - x) = y.val
    rw [AffineMap.lineMap_apply_one, one_smul, add_sub_cancel]
  let HO : (j.comp i).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => ⟨H (z.1, i z.2), hHO z.1 z.2⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left y := Subtype.ext (hH0 (i y))
      map_one_left y := Subtype.ext (hH1 (i y)) }
  let HP : (i.comp j).Homotopy (ContinuousMap.id P) :=
    { toFun := fun z => ⟨H z, hHP z⟩
      continuous_toFun := H.continuous.subtype_mk hHP
      map_zero_left y := Subtype.ext (hH0 y)
      map_one_left y := Subtype.ext (hH1 y) }
  exact ⟨i, j, ⟨HO⟩, ⟨HP⟩⟩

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
    Mono (HomologicalComplex.homologyMap (qB                     A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor ql n
  change HomologicalComplex.homologyMap (qS.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (qS.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (qa                         A (n + 1)) := by
  let S := zC A
  have hA := qz                                    A (n + 1) (by omega)
  let : Mono (qa A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (qB A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (qB A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (qa A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    qt X (n + 2) ≅
      qt               ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := zP (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (qa A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (qa A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (zC AB).δIso (n + 2) (n + 1) rfl
      (qz                                    B (n + 2) (by omega))
      (qz                                    B (n + 1) (by omega))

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

def zh
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : qt X n ≅ qt Y n where
  hom := HomologicalComplex.homologyMap
    (qS.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (qS.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor ql n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor ql n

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
    qr                       A (n + 2) ≅ qt               A (n + 1) := by
  let S := zC A
  exact S.δIso (n + 2) (n + 1) rfl
    (qz                                    X (n + 2) (by omega))
    (qz                                    X (n + 1) (by omega))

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
private theorem zeroSphere_positive_homology_isZero (n : Nat) (hn : n ≠ 0) :
    IsZero (qt               (sphere (0 : EuclideanSpace Real (Fin 1)) 1) n) := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  have hfinite : (sphere (0 : Real) 1).Finite := by
    rw [Real.sphere_eq_pair 0 (by norm_num)]
    exact Set.toFinite _
  let : Fintype (sphere (0 : Real) 1) := hfinite.fintype
  let : Finite (sphere (0 : EuclideanSpace Real (Fin 1)) 1) :=
    Finite.of_equiv (sphere (0 : Real) 1) eS.symm
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat Int) n ql
      (TopCat.of (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) hn

private def sphereHomologyDegreeShiftIso (m n : Nat) :
    qt (sphere (0 : EuclideanSpace Real (Fin (m + 2))) 1) (n + 2) ≅
      qt               (sphere (0 : EuclideanSpace Real (Fin (m + 1))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    zh
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

theorem sphereHomologyAbove_isZero (k n : Nat) :
    IsZero (qt               (sphere (0 : EuclideanSpace Real (Fin (k + 1))) 1) (n + k + 1)) := by
  induction k with
  | zero => exact zeroSphere_positive_homology_isZero (n + 1) (by omega)
  | succ k ih => exact ih.of_iso (sphereHomologyDegreeShiftIso k (n + k))

end

end Poincare.Topology

end GnIntegralSphereVanishing

noncomputable section GnIntegralConvexSupport

/-!
# Integral homology supported on a compact convex set

The canonical restriction to any point of a compact convex set is a
quasi-isomorphism. In Euclidean three-space this computes the top support
group and proves vanishing in every larger degree, including for convex
sets with empty interior.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]

theorem integralCompactConvexSupportRestriction_quasiIso
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) :
    QuasiIso (qZ                         (Set.singleton_subset_iff.mpr hx)) := by
  let O : Set E := Kᶜ
  let P : Set E := {x}ᶜ
  let incl : qC O ⟶ qC P := qS.map
    (TopCat.ofHom (compactConvexComplementInclusion K x hx))
  have hI : QuasiIso incl := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (zh
      (zj K hK hconv x hx) n).hom
    infer_instance
  let F : integralPairSequence O ⟶ integralPairSequence P :=
    { τ₁ := incl
      τ₂ := 𝟙 (qC E)
      τ₃ := qZ (Set.singleton_subset_iff.mpr hx)
      comm₁₂ := by
        change (CategoryStruct.comp (incl ) ( qB P)) = (CategoryStruct.comp (qB O ) ( 𝟙 _))
        rw [Category.comp_id]
        dsimp only [incl, qB]
        rw [← Functor.map_comp]
        rfl
      comm₂₃ := by
        change (CategoryStruct.comp (𝟙 _ ) ( qA P)) =
          (CategoryStruct.comp (qA O ) ( qZ _))
        rw [Category.id_comp, qf] }
  exact HomologySequence.quasiIso_τ₃ F
    (zC O) (zC P) hI
      (by change QuasiIso (𝟙 (qC E)); infer_instance)

theorem integralCompactConvexSupportRestriction_homology_isIso
    (K : Set E) (hK : IsCompact K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) (n : Nat) :
    IsIso (qF                                 (Set.singleton_subset_iff.mpr hx) n) := by
  let := integralCompactConvexSupportRestriction_quasiIso K hK hconv x hx
  change IsIso (homologyMap (qZ _) n)
  infer_instance

theorem integralEuclideanCompactConvexSupportAbove_isZero {k : Nat}
    (K : Set (EuclideanSpace Real (Fin (k + 2)))) (hK : IsCompact K)
    (hconv : Convex Real K) (x : EuclideanSpace Real (Fin (k + 2))) (hx : x ∈ K) (n : Nat) :
    IsZero (qN K (n + (k + 3))) :=
  (sphereHomologyAbove_isZero (k + 1) n).of_iso
    (integralContractibleAmbientRelativeBoundaryIso Kᶜ (n + k + 1) ≪≫
      zh
        ((zj K hK hconv x hx).trans
          ((punctureTranslationHomeomorph x).toHomotopyEquiv.trans
            (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (k + 2)))))) (n + k + 2))

end Poincare.Topology
end 

end GnIntegralConvexSupport

noncomputable section FzIntegralSupportLocalization

/-!
# Localization of relative singular homology near a point

The finitely many simplex images in a singular chain form a compact set.
In a Hausdorff space, a chain vanishing relative to a puncture therefore
vanishes relative to the complement of an open neighborhood of that point.
Lifting a relative boundary to ambient chains gives the corresponding
statement for actual relative homology classes, in every degree.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

@[simp]
theorem integralRelativeRestriction_comp {A B D : Set X}
    (hAB : A ⊆ B) (hBD : B ⊆ D) :
    (CategoryStruct.comp (qO hAB ) ( qO hBD)) =
      qO                          (hAB.trans hBD) := by
  apply (cancel_epi (qA A)).mp
  rw [← Category.assoc, qP,
    qP, qP]

theorem exists_open_integralRelativeProjection_eq_zero [T2Space X]
    (n : Nat) (c : (qC X).X n) (x : X)
    (hc : (qA ({x}ᶜ : Set X)).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (qA                         Uᶜ).f n c = 0 := by
  classical
  let F := (qQ X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : IsCompact S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range
      ((qB ({x}ᶜ : Set X)).f n).hom :=
    (qb (qB ({x}ᶜ : Set X)) n c).mp hc
  have hs := (qu ({x}ᶜ : Set X) n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro hx
    obtain ⟨s, hsf, hx⟩ := Set.mem_iUnion₂.mp hx
    exact hs s hsf hx rfl
  · rw [compl_compl]
    apply (qb (qB S) n c).mpr
    apply (qu S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩

private theorem homologyClass_zero_iff_boundary
    (C : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : C.cycles n) :
    C.homologyπ n z = 0 ↔
      ∃ b : C.X (n + 1), C.d (n + 1) n b = C.iCycles n z := by
  let S := ShortComplex.mk (C.toCycles (n + 1) n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ (n + 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z hz
    refine ⟨b, ?_⟩
    have he := congrArg (C.iCycles n) hb
    simpa only [S, ← ConcreteCategory.comp_apply, toCycles_i] using he
  · rintro ⟨b, hb⟩
    have he : C.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, toCycles_i] using hb
    rw [← he]
    exact congrArg (fun f => f b) (C.toCycles_comp_homologyπ (n + 1) n)

/-- A class trivial at a point is trivial after restriction to a neighborhood
of that point inside its original support. -/
theorem exists_open_integralRelativeHomology_restriction_eq_zero [T2Space X]
    (K : Set X) (n : Nat) (a : qr Kᶜ n)
    (x : X) (hx : x ∈ K)
    (ha : homologyMap (qO
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))) n a = 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      homologyMap (qO
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))) n a = 0 := by
  let C := qC X
  let R := qE Kᶜ
  let P := qE ({x}ᶜ : Set X)
  let f : R ⟶ P := qO
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := qj (qB Kᶜ) n
    (R.iCycles n z)
  have hlocal : P.homologyπ n (cyclesMap f n z) = 0 := by
    have he := congrArg (fun g => g z) (homologyπ_naturality (φ := f) (i := n))
    change homologyMap f n (R.homologyπ n z) = P.homologyπ n (cyclesMap f n z) at he
    rw [hz] at he
    exact he.symm.trans ha
  obtain ⟨b, hb⟩ := (homologyClass_zero_iff_boundary P n _).mp hlocal
  obtain ⟨d, hd⟩ := qj
    (qB ({x}ᶜ : Set X)) (n + 1) b
  have hp : (qA ({x}ᶜ : Set X)).f n c =
      P.iCycles n (cyclesMap f n z) := by
    have he := congrArg (fun g => g.f n c)
      (qP
        (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx)))
    change f.f n ((qA Kᶜ).f n c) =
      (qA ({x}ᶜ : Set X)).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun g => g z) (cyclesMap_i f n)).symm
  have hres : (qA ({x}ᶜ : Set X)).f n
      (c - C.d (n + 1) n d) = 0 := by
    rw [map_sub, hp]
    have he := congrArg (fun g => g d)
      ((qA ({x}ᶜ : Set X)).comm (n + 1) n)
    change P.d (n + 1) n ((qA ({x}ᶜ : Set X)).f (n + 1) d) =
      (qA ({x}ᶜ : Set X)).f n (C.d (n + 1) n d) at he
    rw [hd, hb] at he
    exact sub_eq_zero.mpr he
  obtain ⟨U, hU, hxU, hresU⟩ :=
    exists_open_integralRelativeProjection_eq_zero n (c - C.d (n + 1) n d) x hres
  refine ⟨U, hU, hxU, ?_⟩
  let Q := qE (K ∩ U)ᶜ
  let g : R ⟶ Q := qO
    (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K))
  have hresQ : (qA (K ∩ U)ᶜ).f n
      (c - C.d (n + 1) n d) = 0 := by
    have he := congrArg (fun k => k.f n (c - C.d (n + 1) n d))
      (qP
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U)))
    change (qO
        (Set.compl_subset_compl.mpr (Set.inter_subset_right : K ∩ U ⊆ U))).f n
        ((qA Uᶜ).f n (c - C.d (n + 1) n d)) =
      (qA (K ∩ U)ᶜ).f n
        (c - C.d (n + 1) n d) at he
    rw [hresU, map_zero] at he
    exact he.symm
  have hboundary : Q.homologyπ n (cyclesMap g n z) = 0 := by
    apply (homologyClass_zero_iff_boundary Q n _).mpr
    refine ⟨(qA (K ∩ U)ᶜ).f (n + 1) d, ?_⟩
    have hdQ := congrArg (fun k => k d)
      ((qA (K ∩ U)ᶜ).comm (n + 1) n)
    change Q.d (n + 1) n ((qA (K ∩ U)ᶜ).f (n + 1) d) =
      (qA (K ∩ U)ᶜ).f n (C.d (n + 1) n d) at hdQ
    rw [hdQ]
    rw [map_sub, sub_eq_zero] at hresQ
    rw [← hresQ]
    have he := congrArg (fun k => k.f n c)
      (qP
        (Set.compl_subset_compl.mpr (Set.inter_subset_left : K ∩ U ⊆ K)))
    change g.f n ((qA Kᶜ).f n c) =
      (qA (K ∩ U)ᶜ).f n c at he
    rw [hc] at he
    exact he.symm.trans
      (congrArg (fun k => k z) (cyclesMap_i g n)).symm
  have he := congrArg (fun k => k z) (homologyπ_naturality (φ := g) (i := n))
  change homologyMap g n (R.homologyπ n z) = Q.homologyπ n (cyclesMap g n z) at he
  rw [hz] at he
  exact he.trans hboundary

end Poincare.Topology
end 

end FzIntegralSupportLocalization

noncomputable section FzIntegralSupportContinuity

/-!
# Enlarging the support of a relative singular class

Every relative class lifts to an open neighborhood of its support. An ambient
representative has a boundary with finitely many simplex images outside that
support. Their closed union can be removed, so the same representative is
already a relative cycle on an open neighborhood. No compactness assumption
on the original support is needed.
-/


section
open CategoryTheory Limits HomologicalComplex

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem exists_open_integralRelativeProjection_support [T2Space X]
    (K : Set X) (n : Nat) (c : (qC X).X n)
    (hc : (qA Kᶜ).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      (qA                         Uᶜ).f n c = 0 := by
  classical
  let F := (qQ X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : IsCompact S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range ((qB Kᶜ).f n).hom :=
    (qb (qB Kᶜ) n c).mp hc
  have hs := (qu Kᶜ n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxS
    obtain ⟨s, hsf, hxs⟩ := Set.mem_iUnion₂.mp hxS
    exact hs s hsf hxs hx
  · rw [compl_compl]
    apply (qb (qB S) n c).mpr
    apply (qu S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩

/-- A relative class is the restriction of a class with open support. -/
theorem zu [T2Space X]
    (K : Set X) (n : Nat) (a : qr Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ ∃ hKU : K ⊆ U,
      ∃ b : qr Uᶜ n,
        homologyMap (qO                          (Set.compl_subset_compl.mpr hKU)) n b = a := by
  let C := qC X
  let R := qE Kᶜ
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := qj (qB Kᶜ) n
    (R.iCycles n z)
  let m := (ComplexShape.down Nat).next n
  have hdc : (qA                         Kᶜ).f m (C.d n m c) = 0 := by
    have he := congrArg (fun g => g c) ((qA Kᶜ).comm n m)
    change R.d n m ((qA Kᶜ).f n c) =
      (qA Kᶜ).f m (C.d n m c) at he
    rw [hc] at he
    exact he.symm.trans (congrArg (fun g => g z) (R.iCycles_d n m))
  obtain ⟨U, hU, hKU, hdU⟩ :=
    exists_open_integralRelativeProjection_support K m (C.d n m c) hdc
  let Q := qE Uᶜ
  let f : Q ⟶ R := qO (Set.compl_subset_compl.mpr hKU)
  let q : Q.X n := (qA Uᶜ).f n c
  have hq : (Q.sc n).g q = 0 := by
    have he := congrArg (fun g => g c) ((qA Uᶜ).comm n m)
    change Q.d n m q = (qA Uᶜ).f m (C.d n m c) at he
    exact he.trans hdU
  let w : Q.cycles n := (Q.sc n).cyclesMk q hq
  have hw : Q.iCycles n w = q := (Q.sc n).i_cyclesMk q hq
  have hwz : cyclesMap f n w = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles n)).mp inferInstance
    have hi := congrArg (fun g => g w) (cyclesMap_i f n)
    change R.iCycles n (cyclesMap f n w) = f.f n (Q.iCycles n w) at hi
    rw [hi, hw]
    have hp := congrArg (fun g => g.f n c)
      (qP (Set.compl_subset_compl.mpr hKU))
    change f.f n q = (qA Kᶜ).f n c at hp
    exact hp.trans hc
  refine ⟨U, hU, hKU, Q.homologyπ n w, ?_⟩
  have he := congrArg (fun g => g w) (homologyπ_naturality (φ := f) (i := n))
  change homologyMap f n (Q.homologyπ n w) = R.homologyπ n (cyclesMap f n w) at he
  rw [hwz, hz] at he
  exact he

/-- Every intermediate support in a sufficiently small open neighborhood
admits a class restricting to the given class. -/
theorem exists_open_integralRelativeHomology_lift_forall [T2Space X]
    (K : Set X) (n : Nat) (a : qr Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ (L : Set X) (hKL : K ⊆ L), L ⊆ U →
        ∃ b : qr Lᶜ n,
          homologyMap (qO
            (Set.compl_subset_compl.mpr hKL)) n b = a := by
  obtain ⟨U, hU, hKU, b, hb⟩ := zu K n a
  refine ⟨U, hU, hKU, ?_⟩
  intro L hKL hLU
  refine ⟨homologyMap (qO (Set.compl_subset_compl.mpr hLU)) n b, ?_⟩
  have hc : (CategoryStruct.comp (qO (Set.compl_subset_compl.mpr hLU) ) (
      qO (Set.compl_subset_compl.mpr hKL))) =
        qO                          (Set.compl_subset_compl.mpr hKU) := by
    rw [integralRelativeRestriction_comp]
  have he := congrArg (fun g : qE Uᶜ ⟶ qE Kᶜ =>
    homologyMap g n b) hc
  rw [homologyMap_comp] at he
  exact he.trans hb

end Poincare.Topology
end 

end FzIntegralSupportContinuity

noncomputable section GnIntegralCompactSupport

/-!
# Integral homology supported on compact Euclidean sets

Compact supports admit finite closed-ball neighborhoods.  Outward continuity
of relative cycles and the finite Mayer--Vietoris induction therefore pass
the convex calculations to arbitrary compact subsets of Euclidean space.
-/


section
open CategoryTheory Limits HomologicalComplex Metric Set

universe u v

namespace Poincare.Topology

theorem zg
    {X : Type u} [PseudoMetricSpace X]
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : Real, 0 < r ∧ ∃ s : Finset K,
      K ⊆ interior (⋃ x ∈ s, closedBall (x : X) r) ∧
      (⋃ x ∈ s, closedBall (x : X) r) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) r)
    (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr⟩)
  refine ⟨r, hr, s, ?_, ?_⟩
  · apply hs.trans
    apply (isOpen_biUnion (fun x _ => isOpen_ball)).subset_interior_iff.mpr
    exact iUnion₂_mono (fun _ _ => ball_subset_closedBall)
  · exact iUnion₂_subset (fun x _ => (closedBall_subset_cthickening x.property r).trans hrU)

variable {k : Nat}

private theorem euclidean_compact_convex_above
    (K : Set (EuclideanSpace Real (Fin (k + 2)))) (hK : IsCompact K)
    (hc : Convex Real K) (n : Nat) :
    IsZero (qN                      K (n + (k + 3))) := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact zO (n + (k + 3))
  · exact integralEuclideanCompactConvexSupportAbove_isZero K hK hc x hx n

private theorem euclidean_convex_intersection_above
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 2))))
    (hs : s.Nonempty) (hF : ∀ i ∈ s, IsCompact (F i))
    (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (qN                      (⋂ i ∈ s, F i) (n + (k + 3))) := by
  obtain ⟨j, hj⟩ := hs
  apply euclidean_compact_convex_above
  · exact (hF j hj).of_isClosed_subset
      (isClosed_iInter (fun i => isClosed_iInter (fun hi => (hF i hi).isClosed)))
      (fun x hx => mem_iInter.mp (mem_iInter.mp hx j) hj)
  · exact convex_iInter (fun i => convex_iInter (fun hi => hc i hi))

theorem integralEuclideanFiniteConvexSupportAbove_isZero
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 2))))
    (hF : ∀ i ∈ s, IsCompact (F i)) (hc : ∀ i ∈ s, Convex Real (F i)) (n : Nat) :
    IsZero (qN                      (⋃ i ∈ s, F i) (n + (k + 3))) := by
  apply zS s F (k + 3) (fun i hi => (hF i hi).isClosed)
  intro t ht htn m
  exact euclidean_convex_intersection_above t F htn
    (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) m

theorem integralEuclideanFiniteConvexSupportTop_detected
    {ι : Type v} (s : Finset ι) (F : ι → Set (EuclideanSpace Real (Fin (k + 2))))
    (hF : ∀ i ∈ s, IsCompact (F i)) (hc : ∀ i ∈ s, Convex Real (F i))
    (a : qN (⋃ i ∈ s, F i) (k + 2))
    (ha : ∀ x, ∀ hx : x ∈ ⋃ i ∈ s, F i,
      qF (singleton_subset_iff.mpr hx) (k + 2) a = 0) :
    a = 0 := by
  apply zf s F (k + 2)
    (fun i hi => (hF i hi).isClosed) ?_ ?_ a ha
  · intro t ht htn n
    exact euclidean_convex_intersection_above t F htn
      (fun i hi => hF i (ht hi)) (fun i hi => hc i (ht hi)) n
  · intro i hi b hb
    rcases (F i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hz : IsZero (qN                      (F i) (k + 2)) := by
        rw [h]
        exact zO (k + 2)
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    · let := integralCompactConvexSupportRestriction_homology_isIso
        (F i) (hF i hi) (hc i hi) x hx (k + 2)
      apply (ModuleCat.mono_iff_injective
        (qF (singleton_subset_iff.mpr hx) (k + 2))).mp inferInstance
      rw [map_zero]
      exact hb x hx

/-- Relative integral homology above the dimension vanishes for every
compact support in Euclidean space. -/
theorem integralEuclideanCompactSupportAbove_isZero
    (K : Set (EuclideanSpace Real (Fin (k + 2)))) (hK : IsCompact K) (n : Nat) :
    IsZero (qN                      K (n + (k + 3))) := by
  have hz : ∀ a : qN                      K (n + (k + 3)), a = 0 := by
    intro a
    obtain ⟨U, hU, hKU, hlift⟩ := exists_open_integralRelativeHomology_lift_forall K (n + (k + 3)) a
    obtain ⟨r, hr, s, hKs, hsU⟩ :=
      zg K U hK hU hKU
    let L := ⋃ x ∈ s, closedBall (x : EuclideanSpace Real (Fin (k + 2))) r
    have hKL : K ⊆ L := hKs.trans interior_subset
    obtain ⟨b, hb⟩ := hlift L hKL hsU
    have hb₀ : b = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (integralEuclideanFiniteConvexSupportAbove_isZero s
          (fun x : K => closedBall (x : EuclideanSpace Real (Fin (k + 2))) r)
          (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _) n)).elim _ _
    rw [hb₀, map_zero] at hb
    exact hb.symm
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- A top-degree class with compact Euclidean support is determined by its
restrictions at all points of that support. -/
theorem integralEuclideanCompactSupportTop_detected
    (K : Set (EuclideanSpace Real (Fin (k + 2)))) (hK : IsCompact K)
    (a : qN K (k + 2))
    (ha : ∀ x, ∀ hx : x ∈ K,
      qF (singleton_subset_iff.mpr hx) (k + 2) a = 0) :
    a = 0 := by
  obtain ⟨U, hU, hKU, b, hb⟩ := zu K (k + 2) a
  change qF hKU (k + 2) b = a at hb
  have hlocal : ∀ x : K,
      qF
        (singleton_subset_iff.mpr (hKU x.property)) (k + 2) b = 0 := by
    intro x
    have he := congrArg (fun f => f b)
      (qi
        (singleton_subset_iff.mpr x.property) hKU (k + 2))
    change qF (singleton_subset_iff.mpr x.property) (k + 2)
        (qF hKU (k + 2) b) =
      qF
        (singleton_subset_iff.mpr (hKU x.property)) (k + 2) b at he
    rw [hb] at he
    exact he.symm.trans (ha x x.property)
  have hnear : ∀ x : K, ∃ V : Set (EuclideanSpace Real (Fin (k + 2))),
      IsOpen V ∧ (x : EuclideanSpace Real (Fin (k + 2))) ∈ V ∧
        qF                                 (inter_subset_left : U ∩ V ⊆ U) (k + 2) b = 0 := by
    intro x
    exact exists_open_integralRelativeHomology_restriction_eq_zero
      U (k + 2) b x (hKU x.property) (hlocal x)
  choose V hV hxV hbV using hnear
  let W := U ∩ ⋃ x : K, V x
  have hW : IsOpen W := hU.inter (isOpen_iUnion hV)
  have hKW : K ⊆ W := fun x hx => ⟨hKU hx, mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩⟩
  have hWlocal : ∀ y, ∀ hy : y ∈ W,
      qF                                 (singleton_subset_iff.mpr hy.1) (k + 2) b = 0 := by
    intro y hy
    obtain ⟨x, hyV⟩ := mem_iUnion.mp hy.2
    have hsmall : {y} ⊆ U ∩ V x := singleton_subset_iff.mpr ⟨hy.1, hyV⟩
    have he := congrArg (fun f => f b)
      (qi hsmall inter_subset_left (k + 2))
    change qF hsmall (k + 2)
        (qF inter_subset_left (k + 2) b) =
      qF (singleton_subset_iff.mpr hy.1) (k + 2) b at he
    rw [hbV x, map_zero] at he
    exact he.symm
  obtain ⟨r, hr, s, hKs, hsW⟩ :=
    zg K W hK hW hKW
  let L := ⋃ x ∈ s, closedBall (x : EuclideanSpace Real (Fin (k + 2))) r
  have hKL : K ⊆ L := hKs.trans interior_subset
  have hLU : L ⊆ U := hsW.trans inter_subset_left
  let c : qN L (k + 2) := qF hLU (k + 2) b
  have hc : c = 0 := by
    apply integralEuclideanFiniteConvexSupportTop_detected s
      (fun x : K => closedBall (x : EuclideanSpace Real (Fin (k + 2))) r)
      (fun _ _ => isCompact_closedBall _ _) (fun _ _ => convex_closedBall _ _)
    intro y hy
    have he := congrArg (fun f => f b)
      (qi (singleton_subset_iff.mpr hy) hLU (k + 2))
    change qF (singleton_subset_iff.mpr hy) (k + 2) c =
      qF (singleton_subset_iff.mpr (hLU hy)) (k + 2) b at he
    exact he.trans (hWlocal y (hsW hy))
  have hca : qF                                 hKL (k + 2) c = a := by
    dsimp only [c]
    rw [← ConcreteCategory.comp_apply, qi]
    exact hb
  rw [hc, map_zero] at hca
  exact hca.symm

end Poincare.Topology
end 

end GnIntegralCompactSupport

noncomputable section GnIntegralManifoldSupport

/-!
# Compact support homology on three-manifolds

Open charts transport the Euclidean compact-support calculation, including
its singleton restriction maps. Finite compact support gluing then proves
higher-degree vanishing and top-degree point detection on the manifold.
-/


section
open CategoryTheory Limits
open Set

universe u

namespace Poincare.Topology

variable {k : Nat}

theorem integralManifoldCompactSupport
    {M : Type} [TopologicalSpace M] [T2Space M] [RegularSpace M]
    [ChartedSpace (EuclideanSpace Real (Fin (k + 2))) M]
    (K : Set M) (hK : IsCompact K) :
    (∀ n : Nat, IsZero (qN K (n + (k + 3)))) ∧
      IntegralSupportDetected K (k + 2) := by
  apply integralCompactSupport_local_to_global K hK (k + 2)
  intro x hx
  let e := chartAt (EuclideanSpace Real (Fin (k + 2))) x
  refine ⟨e.source, e.open_source, mem_chart_source _ x, ?_⟩
  intro L hL hLs
  have himage : IsCompact (e '' L) :=
    hL.image_of_continuousOn (e.continuousOn.mono hLs)
  constructor
  · intro n
    let E := (zM e L hL hLs (n + (k + 3))).toLinearEquiv
    have hz := ModuleCat.isZero_iff_subsingleton.mp
      (integralEuclideanCompactSupportAbove_isZero (e '' L) himage n)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun a b => E.injective (hz.elim (E a) (E b))⟩
  · intro a ha
    let E := (zM e L hL hLs (k + 2)).toLinearEquiv
    apply E.injective
    rw [map_zero]
    apply integralEuclideanCompactSupportTop_detected (e '' L) himage (E a)
    rintro y ⟨z, hz, rfl⟩
    have he := (ConcreteCategory.congr_hom (integralChartSupportHomologyIso_naturality e hL isCompact_singleton hLs
      (singleton_subset_iff.mpr (hLs hz)) (singleton_subset_iff.mpr hz) (k + 2)) a).symm
    change (zM e {z} isCompact_singleton _ (k + 2)).hom
      (qF (singleton_subset_iff.mpr hz) (k + 2) a) =
      qF (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 2) (E a) at he
    rw [ha z hz, map_zero] at he
    have himg : e '' ({z} : Set M) = ({e z} : Set (EuclideanSpace Real (Fin (k + 2)))) :=
      Set.image_singleton
    have hs : ({e z} : Set (EuclideanSpace Real (Fin (k + 2)))) ⊆ e '' ({z} : Set M) := by
      rw [himg]
    have hm := congrArg (fun f => f (E a))
      (qi hs
        (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 2))
    change qF hs (k + 2)
        (qF
          (Set.image_mono (f := e) (singleton_subset_iff.mpr hz)) (k + 2) (E a)) =
      qF
        (hs.trans (Set.image_mono (f := e) (singleton_subset_iff.mpr hz))) (k + 2) (E a) at hm
    rw [← he, map_zero] at hm
    exact hm.symm

end Poincare.Topology
end 

end GnIntegralManifoldSupport

noncomputable section FzIntegralSupportUniv

/-!
# Absolute homology as homology supported on the whole space

The singular chains of the empty subspace vanish in every degree. Thus the
actual quotient projection for the pair with empty subspace is an isomorphism.
-/


section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_empty : qB                     (∅ : Set X) = 0 := by
  classical
  have hzero (n : Nat) (a : (qC             (∅ : Set X)).X n) : a = 0 := by
    apply (qQ (∅ : Set X) n).injective
    ext s
    exact (s ⟨Pi.single (0 : Fin (n + 1)) 1, single_mem_stdSimplex Real 0⟩).property.elim
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [hzero n a]
  simp

theorem integralRelativeProjection_empty_isIso :
    IsIso (qA                         (∅ : Set X)) := by
  change IsIso (cokernel.π (qB (∅ : Set X)))
  rw [integralSubspaceChains_empty]
  infer_instance

end Poincare.Topology
end 

end FzIntegralSupportUniv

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

end IntegralComparison
end 

end CoeffBridge

noncomputable section RelBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
section
namespace IntegralComparison
abbrev J := U.mapHomologicalComplex (ComplexShape.down ℕ)
abbrev absZ := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)

def chainNat : absZ ≅ qS                    ⋙ J := by
  let w := (SimplicialObject.whiskering (Type 0) AddCommGrpCat).mapIso freeIso
  let u := Functor.isoWhiskerLeft TopCat.toSSet (Functor.isoWhiskerRight w (alternatingFaceMapComplex _))
  let v := TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)
  let b := Functor.isoWhiskerLeft v (eqToIso (map_alternatingFaceMapComplex U)).symm
  exact (singularChainComplexFunctor AddCommGrpCat).mapIso coeff.symm ≪≫ u ≪≫ b

abbrev sub {X : Type} [TopologicalSpace X] (A : Set X) : TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def pairIso {X : Type} [TopologicalSpace X] (A : Set X) :
    cokernel (absZ.map (sub A)) ≅ J.obj (qE                     A) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  exact cokernel.mapIso _ (J.map (qB A)) (chainNat.app (TopCat.of A))
    (chainNat.app (TopCat.of X)) (chainNat.hom.naturality (sub A)) ≪≫ (PreservesCokernel.iso J _).symm

lemma pairIso_π {X : Type} [TopologicalSpace X] (A : Set X) :
    CategoryStruct.comp (cokernel.π (absZ.map (sub A))) (pairIso A).hom =
    CategoryStruct.comp (chainNat.app (TopCat.of X)).hom (J.map (qA                         A)) := by
  letI : J.IsEquivalence := (U.asEquivalence.mapHomologicalComplex (ComplexShape.down ℕ)).isEquivalence_functor
  let i := absZ.map (sub A)
  let j := J.map (qB A)
  let a := (chainNat.app (TopCat.of A)).hom
  let b := (chainNat.app (TopCat.of X)).hom
  have comm : CategoryStruct.comp i b = CategoryStruct.comp a j := chainNat.hom.naturality (sub A)
  change CategoryStruct.comp (cokernel.π i) (CategoryStruct.comp (cokernel.map i j a b comm)
    (PreservesCokernel.iso J (qB A)).inv) = _
  have eq : CategoryStruct.comp (cokernel.π i) (cokernel.map i j a b comm) =
    CategoryStruct.comp b (cokernel.π j) := cokernel.π_desc _ _ _
  rw [←Category.assoc,eq,Category.assoc,PreservesCokernel.iso_inv]
  exact congrArg (CategoryStruct.comp b) (π_comp_cokernelComparison (qB A) J)

end IntegralComparison
end 

end RelBridge

noncomputable section HomBridge

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Poincare.Topology
section
namespace IntegralComparison

def absHIso (X : Type) [TopologicalSpace X] (n : Nat) :
    (absZ.obj (TopCat.of X)).homology n ≅ U.obj (qt X n) :=
  (homologyFunctor AddCommGrpCat _ n).mapIso (chainNat.app (TopCat.of X)) ≪≫
    ((qC X).sc n).mapHomologyIso U

def relHIso {X : Type} [TopologicalSpace X] (A : Set X) (n : Nat) :
    (cokernel (absZ.map (sub A))).homology n ≅ U.obj (qr A n) :=
  (homologyFunctor AddCommGrpCat _ n).mapIso (pairIso A) ≪≫
    ((qE A).sc n).mapHomologyIso U

lemma forget_homology_natural {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : C ⟶ D) (n : Nat) :
    CategoryStruct.comp (homologyMap (J.map f) n) ((D.sc n).mapHomologyIso U).hom =
    CategoryStruct.comp ((C.sc n).mapHomologyIso U).hom (U.map (homologyMap f n)) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ n).map f) U

lemma proj_natural {X : Type} [TopologicalSpace X] (A : Set X) (n : Nat) :
    CategoryStruct.comp (homologyMap (cokernel.π (absZ.map (sub A))) n) (relHIso A n).hom =
    CategoryStruct.comp (absHIso X n).hom (U.map (qa                         A n)) := by
  have h := congrArg (fun f => homologyMap f n) (pairIso_π A)
  rw [homologyMap_comp,homologyMap_comp] at h
  let a : (J.obj (qC X)).homology n ⟶ U.obj (qt X n) :=
    ((qC X).sc n).mapHomologyIso U |>.hom
  let b : (J.obj (qE A)).homology n ⟶ U.obj (qr A n) :=
    ((qE A).sc n).mapHomologyIso U |>.hom
  have hn : CategoryStruct.comp (homologyMap (J.map (qA A)) n) b =
      CategoryStruct.comp a (U.map (qa A n)) :=
    forget_homology_natural _ n
  change CategoryStruct.comp _ (CategoryStruct.comp (homologyMap (pairIso A).hom n) b) =
    CategoryStruct.comp (CategoryStruct.comp (homologyMap (chainNat.app (TopCat.of X)).hom n) a) _
  rw [←Category.assoc,h,Category.assoc,hn,Category.assoc]

end IntegralComparison
end 

end HomBridge

noncomputable section CarrierOnly

open Set Filter CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
open scoped Topology
section
namespace VanishTop

lemma compact_carrier {M : Type} [TopologicalSpace M] (n : ℕ) (a : qt M n) :
    ∃ K : Set M, IsCompact K ∧ ∀ L : Set M, Disjoint K L → qa                         Lᶜ n a = 0 := by
  classical
  let C := qC M
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance a
  let c := C.iCycles n z
  let S := (qQ M n c).support
  let K : Set M := ⋃ s ∈ S, Set.range s
  refine ⟨K,S.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range s.continuous),?_⟩
  intro L hL
  have support : c ∈ LinearMap.range ((qB                     Lᶜ).f n).hom := by
    apply (qu _ _ _).mpr
    intro s hs p hp hpl
    exact Set.disjoint_left.mp hL (Set.mem_iUnion₂.mpr ⟨s,hs,hp⟩) hpl
  obtain ⟨u,hu⟩ := support
  let f := qA Lᶜ
  let D := qE Lᶜ
  have zero : f.f n c = 0 := by
    rw [←hu]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (cokernel.condition (qB Lᶜ)) n) u
  have hz : cyclesMap f n z = 0 := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (cyclesMap_i f n) z).trans zero
  exact (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).trans
    (by change D.homologyπ n (cyclesMap f n z) = 0; rw [hz,map_zero])

end VanishTop
end 

end CarrierOnly

open Set CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Poincare.Topology
noncomputable section
namespace VanishTop

variable {k : Nat}

lemma region_restrict {M : Type} [TopologicalSpace M] (a : qt M (k + 2))
    {K L : Set M} (h : K ⊆ L) :
    qF h (k + 2) (qa Lᶜ (k + 2) a) =
      qa                         Kᶜ (k + 2) a := by
  have eq := congrArg (fun f => homologyMap f (k + 2)) (qf h)
  rw [homologyMap_comp] at eq
  exact ConcreteCategory.congr_hom eq a

lemma detect (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) M] [ConnectedSpace M]
    (a : qt               M (k + 2)) (ha : ∀ x : M, qa                         ({x}ᶜ : Set M) (k + 2) a = 0) : a = 0 := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 2))) M
  obtain ⟨K,hK,hs⟩ := compact_carrier (k + 2) a
  obtain ⟨D,hD,hKD⟩ := exists_compact_superset hK
  let L := (interior D)ᶜ
  have hL : IsClosed L := isOpen_interior.isClosed_compl
  have hI : IsCompact (D ∩ L) := hD.inter_right hL
  have h₄ : IsZero (qN                      (D ∩ L) ((k + 2)+1)) := by
    simpa only [Nat.zero_add] using (integralManifoldCompactSupport (k := k) _ hI).1 0
  have hcover : D ∪ L = univ := Set.eq_univ_of_forall fun x => by
    by_cases hx : x ∈ interior D
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  have dval : qa                         Dᶜ (k + 2) a = 0 := by
    apply (integralManifoldCompactSupport (k := k) D hD).2
    intro z hz
    exact (region_restrict (k := k) a _).trans (ha z)
  have lval : qa Lᶜ (k + 2) a = 0 :=
    hs L (Set.disjoint_left.mpr (fun _ hk hl => hl (hKD hk)))
  have union_zero : qa                         (D ∪ L)ᶜ (k + 2) a = 0 := by
    apply zm D L hD.isClosed hL (k + 2) h₄
    · rw [map_zero]
      exact (region_restrict (k := k) a _).trans dval
    · rw [map_zero]
      exact (region_restrict (k := k) a _).trans lval
  rw [hcover,Set.compl_univ] at union_zero
  letI := integralRelativeProjection_empty_isIso (X := M)
  haveI : IsIso (qa                         (∅ : Set M) (k + 2)) := by
    change IsIso ((homologyFunctor (ModuleCat ℤ) _ (k + 2)).map (qA (∅ : Set M)))
    infer_instance
  apply (ModuleCat.mono_iff_injective (qa (∅ : Set M) (k + 2))).mp inferInstance
  rwa [map_zero]

end VanishTop
end

open IntegralComparison

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1.H1 := by
  intro M _ _ _ _
  dsimp only
  intro a ha
  let e := absHIso M 3
  apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  rw [map_zero]
  apply VanishTop.detect (k := 1) M (e.hom a)
  intro x
  let A := ({x}ᶜ : Set M)
  have eq := ConcreteCategory.congr_hom (proj_natural A 3) a
  change (relHIso A 3).hom (homologyMap (cokernel.π (absZ.map (sub A))) 3 a) =
    qa A 3 (e.hom a) at eq
  have hzero : homologyMap (cokernel.π (absZ.map (sub A))) 3 a = 0 := ha x
  rw [hzero, map_zero] at eq
  exact eq.symm
