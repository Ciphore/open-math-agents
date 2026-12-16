import OMAStatements.S_mo_466015
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.FieldTheory.Galois.Infinite

/- Crux (finite covers of the cubic family).
For every field K of characteristic two and every a : ℕ → K such that,
for all i j : ℕ with i ≠ j and every s : K, s⁴ + s ≠ (a i)² - (a j)²,
for every n : ℕ, every reps : Fin n → CommGrp (Over (Spec (.of K))),
and every index : ℕ → Fin n, it is impossible that for every i : ℕ
there is a group object isomorphism cubicCommGrp (a i) ≅ reps (index i).
The group object cubicCommGrp b has underlying cubic
Y²Z + YZ² = X³ + bXZ² and unit [0:1:0].
-/

namespace OMA.Mo466015

open AlgebraicGeometry CategoryTheory OMA.S_mo_466015
open Multiplicative WithZero
open scoped Classical DirectSum

universe u v

noncomputable section

private def equation {R : Type u} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨0, 0, 1, a, 0⟩


private def zd {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) (I : Ideal A) (n : ℕ) : Submodule R (A ⧸ I) :=
  (G n).map (Ideal.Quotient.mkₐ R I).toLinearMap

private instance quotientGradingMonoid {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G] (I : Ideal A) :
    SetLike.GradedMonoid (zd G I) where
  one_mem := ⟨1, SetLike.one_mem_graded G, map_one (Ideal.Quotient.mkₐ R I)⟩
  mul_mem {i j a b} := by
    rintro ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
    exact ⟨a' * b', SetLike.mul_mem_graded ha' hb',
      map_mul (Ideal.Quotient.mkₐ R I) _ _⟩

private noncomputable def quotientGradedAlgebra
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G] (I : Ideal A)
    (hI : I.IsHomogeneous G) : GradedAlgebra (zd              G I) := by
  let q := (Ideal.Quotient.mkₐ R I).toLinearMap
  let f (n : ℕ) : G n →ₗ[R] zd G I n :=
    (q.comp (G n).subtype).codRestrict _ (fun z => Submodule.mem_map_of_mem z.2)
  let d := DirectSum.decomposeLinearEquiv G
  let g := (DirectSum.lmap f).comp d.toLinearMap
  let c := DirectSum.coeLinearMap (zd G I)
  have hf (n : ℕ) : Function.Surjective (f n) := by
    rintro ⟨x, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hg : Function.Surjective g :=
    ((DirectSum.lmap_surjective f).mpr hf).comp d.surjective
  have hcomp : c.comp g = q := by
    apply DirectSum.decompose_lhom_ext G
    intro i
    ext x
    change c (DirectSum.lmap f (DirectSum.decomposeLinearEquiv G x)) = q x
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]
    change c (DirectSum.of _ i (f i x)) = q x
    exact DirectSum.coeLinearMap_of _ _ _
  have h : DirectSum.IsInternal (zd              G I) := by
    change Function.Bijective c
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hg x
      obtain ⟨b, rfl⟩ := hg y
      have hq : q a = q b := by
        rw [← hcomp]
        exact hxy
      have hab : a - b ∈ I := Ideal.Quotient.eq.mp hq
      ext n
      change Ideal.Quotient.mk I (DirectSum.decompose G a n : A) =
        Ideal.Quotient.mk I (DirectSum.decompose G b n : A)
      apply Ideal.Quotient.eq.mpr
      have hm := hI n hab
      change ((d (a - b)) n : A) ∈ I at hm
      rwa [map_sub, DFinsupp.sub_apply, Submodule.coe_sub] at hm
    · intro x
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨g a, (DFunLike.congr_fun hcomp a).trans ha⟩
  exact h.gradedAlgebra

open MvPolynomial in
private def cubic {R : Type u} [CommRing R] (a : R) : MvPolynomial (Fin 3) R :=
  X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 - X 0 ^ 3 - C a * (X 0 * X 2 ^ 2)

private theorem cubic_homogeneous {R : Type u} [CommRing R] (a : R) :
    (cubic a).IsHomogeneous 3 := by
  have hX (i : Fin 3) : (MvPolynomial.X (R := R) i).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  exact ((((hX 1).pow 2).mul (hX 2)).add ((hX 1).mul ((hX 2).pow 2))).sub
    ((hX 0).pow 3) |>.sub (((hX 0).mul ((hX 2).pow 2)).C_mul a)

private abbrev cubicIdeal {R : Type u} [CommRing R] (a : R) :
    Ideal (MvPolynomial (Fin 3) R) := Ideal.span {cubic a}

private abbrev qU {R : Type u} [CommRing R] (a : R) :=
  MvPolynomial (Fin 3) R ⧸ cubicIdeal a

private def qD {R : Type u} [CommRing R] (a : R) :
    ℕ → Submodule R (qU a) :=
  zd (MvPolynomial.homogeneousSubmodule (Fin 3) R) (cubicIdeal a)

private instance cubicGradedAlgebra {R : Type u} [CommRing R] (a : R) :
    GradedAlgebra (qD           a) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
    MvPolynomial.gradedAlgebra
  apply quotientGradedAlgebra
  refine Ideal.homogeneous_span _ _ ?_
  intro p hp
  rw [Set.mem_singleton_iff] at hp
  exact ⟨3, hp.symm ▸ cubic_homogeneous a⟩

private def cubicOrigin {R : Type u} [CommRing R] (a : R) : qU a →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => 0) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubic])

private def qV {R : Type u} [CommRing R] (a : R) :
    R →+* qD a 0 := algebraMap R (qD a 0)

private def cubicConstantsEquiv {R : Type u} [CommRing R] (a : R) :
    R ≃+* qD           a 0 := by
  refine RingEquiv.ofBijective (qV a) ⟨?_, ?_⟩
  · have h (x : R) : cubicOrigin a (qV             a x : qU        a) = x := by
      change MvPolynomial.eval (fun _ => 0) (MvPolynomial.C x : MvPolynomial (Fin 3) R) = x
      simp
    intro x y hxy
    exact (h x).symm.trans ((congrArg (fun z : qD a 0 =>
      cubicOrigin a (z : qU a)) hxy).trans (h y))
  · rintro ⟨z, ⟨p, hp, rfl⟩⟩
    change p ∈ MvPolynomial.homogeneousSubmodule _ R 0 at hp
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    exact ⟨r, rfl⟩

private def qK {R : Type u} [CommRing R] (a : R) : Scheme.{u} :=
  Proj (qD a)

private def qA {R : Type u} [CommRing R] (a : R) :
    qK a ⟶ Spec (.of R) :=
  Proj.toSpecZero (qD a) ≫ Spec.map (CommRingCat.ofHom (qV a))

private theorem cubicScalarTower {R : Type u} [CommRing R] (a : R) :
    IsScalarTower R (qD a 0) (qU a) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := qD a 0) (A := qU a) rfl

private theorem cubicProper {R : Type u} [CommRing R] (a : R) :
    IsProper (qA             a) := by
  haveI : IsIso (CommRingCat.ofHom (qV a)) :=
    (cubicConstantsEquiv a).toCommRingCatIso.isIso_hom
  letI := cubicScalarTower a
  letI : Algebra.FiniteType (qD a 0) (qU a) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (qD a 0) (qU a)
  have hp : IsProper (Proj.toSpecZero (qD a)) := inferInstance
  haveI : IsIso (Spec.map (CommRingCat.ofHom (qV             a))) := by
    change IsIso (Scheme.Spec.map (CommRingCat.ofHom (qV a)).op)
    infer_instance
  exact MorphismProperty.RespectsIso.postcomp
    (@IsProper : MorphismProperty Scheme.{u}) _ _ hp

private def qB {R : Type u} [CommRing R] (a : R) (i : Fin 3) : qU a :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private theorem qM {R : Type u} [CommRing R] (a : R) (i : Fin 3) :
    qB a i ∈ qD a 1 :=
  ⟨_, MvPolynomial.isHomogeneous_X _ _, rfl⟩

set_option maxHeartbeats 800000 in
private theorem cubicCoord_adjoin {R : Type u} [CommRing R] (a : R) :
    Algebra.adjoin (qD           a 0) (Set.range (qB         a)) = ⊤ := by
  letI := cubicScalarTower a
  have h : Algebra.adjoin R (Set.range (qB         a)) = ⊤ := by
    let q := Ideal.Quotient.mkₐ R (cubicIdeal a)
    change Algebra.adjoin R (Set.range (q ∘ MvPolynomial.X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin,
      MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective
  apply top_unique
  change ⊤ ≤ (Algebra.adjoin (qD a 0) (Set.range (qB a))).restrictScalars R
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  change x ∈ Algebra.adjoin (qD a 0) (Set.range (qB a))
  exact Algebra.subset_adjoin hx

private theorem cubicCoord_cover {R : Type u} [CommRing R] (a : R) :
    ⨆ i, Proj.basicOpen (qD a) (qB a i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (qD a) (qB a)
    (fun i => ⟨1, qM a i⟩) (cubicCoord_adjoin a)

open HomogeneousLocalization

private def cubicInfinityEval {R : Type u} [CommRing R] (a : R) : qU a →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval fun i => if i = 1 then 1 else 0) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubic])

private def qI {R : Type u} [CommRing R] (a : R) :
    Away (qD a) (qB a 1) →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away (qB a 1)) (g := cubicInfinityEval a)
    (qB         a 1) (by change IsUnit (MvPolynomial.eval _ (MvPolynomial.X 1)); simp)).comp
      (algebraMap _ _)

private def zg {R : Type u} [CommRing R] (a : R) :
    Spec (.of R) ⟶ qK a :=
  Spec.map (CommRingCat.ofHom (qI a)) ≫
    Proj.awayι (qD           a) (qB         a 1) (qM             a 1) (by decide)

private theorem cubicRelation {R : Type u} [CommRing R] (a : R) :
    qB a 1 ^ 2 * qB a 2 + qB a 1 * qB a 2 ^ 2 -
      qB a 0 ^ 3 - algebraMap R (qU a) a * (qB a 0 * qB a 2 ^ 2)
      = 0 := by
  have h : Ideal.Quotient.mk (cubicIdeal a) (cubic a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hc : Ideal.Quotient.mk (cubicIdeal a) (MvPolynomial.C a) =
      algebraMap R (qU a) a := rfl
  simpa only [cubic, map_add, map_sub, map_mul, map_pow, qB, hc] using h

private theorem cubicTwoChart_cover {R : Type u} [CommRing R] (a : R) :
    Proj.basicOpen (qD a) (qB a 1) ⊔
      Proj.basicOpen (qD           a) (qB         a 2) = ⊤ := by
  rw [← cubicCoord_cover a]
  apply le_antisymm
  · exact sup_le
      (le_iSup (fun i : Fin 3 => Proj.basicOpen (qD a) (qB a i)) (1 : Fin 3))
      (le_iSup (fun i : Fin 3 => Proj.basicOpen (qD a) (qB a i)) (2 : Fin 3))
  · apply iSup_le
    intro i
    fin_cases i
    · intro x hx
      by_contra hn
      have hy : qB a 1 ∈ x.asHomogeneousIdeal.toIdeal :=
        Classical.not_not.mp (fun hy => hn (Or.inl hy))
      have hz : qB a 2 ∈ x.asHomogeneousIdeal.toIdeal :=
        Classical.not_not.mp (fun hz => hn (Or.inr hz))
      apply hx
      apply x.isPrime.mem_of_pow_mem 3
      have h := cubicRelation a
      have he :
          qB a 0 ^ 3 =
            qB a 1 ^ 2 * qB a 2 + qB a 1 * qB a 2 ^ 2 -
              algebraMap R (qU        a) a * (qB         a 0 * qB         a 2 ^ 2) := by
        linear_combination -h
      let P := x.asHomogeneousIdeal.toIdeal
      have hz₂ := P.pow_mem_of_mem hz 2 (by decide)
      change qB a 0 ^ 3 ∈ P
      rw [he]
      exact P.sub_mem
        (P.add_mem (P.mul_mem_left _ hz) (P.mul_mem_left _ hz₂))
        (P.mul_mem_left _ (P.mul_mem_left _ hz₂))
    · exact le_sup_left
    · exact le_sup_right

section

open Polynomial

private theorem zX {R : Type u} [CommRing R]
    (p : R[X]) (hp : p.derivative = 1) : Algebra.Smooth R (AdjoinRoot p) where
  formallySmooth := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hI f
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root p))
    change (Ideal.Quotient.mkₐ R I) x = f (AdjoinRoot.root p) at hx
    have he : p.aeval x ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (Ideal.Quotient.mkₐ R I) (p.aeval x) = 0
      rw [← Polynomial.aeval_algHom_apply, hx]
      exact AdjoinRoot.aeval_algHom_eq_zero p f
    have hsq : (-p.aeval x) ^ 2 = 0 := by
      rw [sq]
      have hm := Ideal.mul_mem_mul (I.neg_mem he) (I.neg_mem he)
      rwa [← pow_two, hI, Submodule.mem_bot] at hm
    have hz : p.aeval (x + -p.aeval x) = 0 := by
      rw [Polynomial.aeval_add_of_sq_eq_zero p x _ hsq, hp, map_one, one_mul, add_neg_cancel]
    let φ := AdjoinRoot.liftAlgHom p (Algebra.ofId R B) (x + -p.aeval x)
      (show p.eval₂ (Algebra.ofId R B) (x + -p.aeval x) = 0 from hz)
    have hφ : φ (AdjoinRoot.root p) = x + -p.aeval x :=
      AdjoinRoot.liftAlgHom_root p (Algebra.ofId R B) _ _
    refine ⟨φ, AdjoinRoot.algHom_ext ?_⟩
    rw [AlgHom.comp_apply, hφ, map_add, map_neg,
      show (Ideal.Quotient.mkₐ R I) (p.aeval x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr he,
      neg_zero, add_zero]
    exact hx

private def zJ {R : Type u} [CommRing R] (a : R) : R[X][X] :=
  X ^ 2 + X - C (X ^ 3 + C a * X)

private def qv {R : Type u} [CommRing R] (a : R) : R[X][X] :=
  X + X ^ 2 - C (X ^ 3) - C (C a * X) * X ^ 2

private theorem zSmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Algebra.Smooth R (AdjoinRoot (zJ        a)) := by
  have h₂ : (2 : R[X]) = 0 := CharP.cast_eq_zero _ 2
  letI : Algebra.Smooth R[X] (AdjoinRoot (zJ a)) :=
    zX                                  _ (by simp [zJ, derivative_pow, h₂])
  letI : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R R[X] _

private theorem ySmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Algebra.Smooth R (AdjoinRoot (qv        a)) := by
  have h₂ : (2 : R[X]) = 0 := CharP.cast_eq_zero _ 2
  letI : Algebra.Smooth R[X] (AdjoinRoot (qv a)) :=
    zX                                  _ (by simp [qv, derivative_pow, derivative_mul, h₂])
  letI : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R R[X] _

end

private abbrev qF {R : Type u} [CommRing R] (a : R) (k : Fin 3) :=
  Away (qD a) (qB a k)

private def qC {R : Type u} [CommRing R] (a : R) (k i : Fin 3) :
    qF a k :=
  Away.isLocalizationElem (qM a k) (qM a i)

private def ze {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) : qU a →+* B :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval v).toRingHom (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change MvPolynomial.aeval v (cubic a * q) = 0
    rw [map_mul, hv, zero_mul])

private def qk {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) : qF a k →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away (qB a k)) (g := ze v hv)
    (qB         a k) (by
      change IsUnit (MvPolynomial.aeval v (MvPolynomial.X k))
      simp [hk])).comp (algebraMap _ _)

private theorem qr {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) (x : R) :
    qk k v hk hv
      (fromZeroRingHom (qD a) (Submonoid.powers (qB a k))
        (qV             a x)) = algebraMap R B x := by
  unfold qk
  rw [RingHom.comp_apply]
  change (IsLocalization.Away.lift _ _) (Localization.mk
      (qV a x : qU a) 1) = algebraMap R B x
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v x

private theorem zF {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) (i : Fin 3) :
    qk             k v hk hv (qC         a k i) = v i := by
  unfold qk
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  unfold qC Away.isLocalizationElem
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  change ze v hv (qB a i ^ 1) =
    ze v hv (qB a k ^ 1) * v i
  simp only [pow_one]
  change MvPolynomial.aeval v (MvPolynomial.X i : MvPolynomial (Fin 3) R) =
    MvPolynomial.aeval v (MvPolynomial.X k : MvPolynomial (Fin 3) R) * v i
  simp [hk]

private theorem cubicRatio_adjoin {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Algebra.adjoin (qD           a 0) (Set.range (qC         a k)) = ⊤ := by
  rw [← top_le_iff, ← Away.adjoin_mk_prod_pow_eq_top (qM a k)
    (Fin 3) (qB a) (cubicCoord_adjoin a) (fun _ => 1) (qM a),
    Algebra.adjoin_le_iff]
  rintro _ ⟨n, exps, hn, _, rfl⟩
  have hn' : ∑ i, exps i = n := by simpa using hn
  have he : (∏ i, qC a k i ^ exps i) =
      Away.mk (qD a) (qM a k) n (∏ i, qB a i ^ exps i)
        (hn ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ => qM             a i) := by
    apply (show Function.Injective (algebraMap (qF a k)
      (Localization.Away (qB a k))) from HomogeneousLocalization.val_injective _)
    simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply,
      qC, Away.isLocalizationElem, Away.val_mk, pow_one,
      Localization.mk_pow, Localization.mk_prod]
    congr 1
    apply Subtype.ext
    change (∏ i, (qB a k) ^ exps i) = (qB a k) ^ n
    rw [Finset.prod_pow_eq_pow_sum, hn']
  rw [← he]
  exact Subalgebra.prod_mem _ fun i _ =>
    pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

private def qE {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    R →+* qF a k :=
  (fromZeroRingHom (qD a) (Submonoid.powers (qB a k))).comp
    (qV a)

private instance chartAlgebra {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Algebra R (qF a k) := (qE a k).toAlgebra

private theorem chartAlgebraMap_val {R : Type u} [CommRing R]
    (a : R) (k : Fin 3) (x : R) :
    (algebraMap R (qF a k) x).val =
      algebraMap (qU a) (Localization.Away (qB a k))
        (algebraMap R (qU        a) x) := by
  change Localization.mk (algebraMap R (qU a) x) 1 = _
  exact Localization.mk_one_eq_algebraMap _

private theorem cubicRatio_mul {R : Type u} [CommRing R] (a : R) (k i : Fin 3) :
    algebraMap (qU a) (Localization.Away (qB a k)) (qB a k) *
      (qC a k i).val =
    algebraMap (qU        a) (Localization.Away (qB         a k)) (qB         a i) := by
  unfold qC Away.isLocalizationElem
  rw [Away.val_mk, Localization.mk_eq_mk']
  simpa only [pow_one] using
    IsLocalization.mk'_spec' (Localization.Away (qB a k))
      (qB a i) ⟨qB a k, Submonoid.mem_powers _⟩

private theorem zL {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    qC         a k k = 1 := by
  apply HomogeneousLocalization.val_injective
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (qB a k)) (qB a k)
  apply hu.mul_left_cancel
  rw [cubicRatio_mul, val_one, mul_one]

private theorem zK {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    (qC a k 1) ^ 2 * qC a k 2 +
      qC a k 1 * (qC a k 2) ^ 2 -
      (qC a k 0) ^ 3 -
      algebraMap R (qF             a k) a * (qC         a k 0 * (qC         a k 2) ^ 2) = 0 := by
  let L := Localization.Away (qB a k)
  let f := algebraMap (qU a) L
  let d := f (qB a k)
  let x := (qC a k 0).val
  let y := (qC a k 1).val
  let z := (qC a k 2).val
  let A := f (algebraMap R (qU a) a)
  have hu : IsUnit d := IsLocalization.Away.algebraMap_isUnit (S := L) (qB a k)
  have he := congrArg f (cubicRelation a)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at he
  change (f (qB a 1)) ^ 2 * f (qB a 2) +
    f (qB a 1) * (f (qB a 2)) ^ 2 -
    (f (qB a 0)) ^ 3 - A * (f (qB a 0) * (f (qB a 2)) ^ 2) = 0 at he
  rw [← cubicRatio_mul a k 0, ← cubicRatio_mul a k 1, ← cubicRatio_mul a k 2] at he
  change (d * y) ^ 2 * (d * z) + (d * y) * (d * z) ^ 2 -
    (d * x) ^ 3 - A * ((d * x) * (d * z) ^ 2) = 0 at he
  apply HomogeneousLocalization.val_injective
  simp only [val_add, val_sub, val_mul, val_pow, val_zero, chartAlgebraMap_val]
  change y ^ 2 * z + y * z ^ 2 - x ^ 3 - A * (x * z ^ 2) = 0
  apply (hu.pow 3).mul_left_cancel
  rw [mul_zero]
  linear_combination he

private theorem qu {R B : Type u} [CommRing R] [CommRing B]
    {a : R} {k : Fin 3} (f g : qF a k →+* B)
    (hc : ∀ x : R, f (algebraMap R (qF a k) x) =
      g (algebraMap R (qF a k) x))
    (hx : ∀ i, f (qC         a k i) = g (qC         a k i)) : f = g := by
  apply RingHom.ext
  intro t
  have ht : t ∈ Algebra.adjoin (qD           a 0) (Set.range (qC         a k)) := by
    rw [cubicRatio_adjoin]
    trivial
  induction ht using Algebra.adjoin_induction with
  | mem t h =>
    obtain ⟨i, rfl⟩ := h
    exact hx i
  | algebraMap t =>
    obtain ⟨x, rfl⟩ := (cubicConstantsEquiv a).surjective t
    exact hc x
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

section

open Polynomial

private def qW {R : Type u} [CommRing R] (p : R[X][X])
    (j : Fin 3) (i : Fin 3) : AdjoinRoot p :=
  if i = 0 then AdjoinRoot.of p X else if i = j then AdjoinRoot.root p else 1

private theorem adjoinRoot_ext_two {R B : Type u} [CommRing R] [CommRing B]
    {p : R[X][X]} {f g : AdjoinRoot p →+* B}
    (hc : ∀ x : R, f (algebraMap R (AdjoinRoot p) x) =
      g (algebraMap R (AdjoinRoot p) x))
    (hx : f (AdjoinRoot.of p X) = g (AdjoinRoot.of p X))
    (hy : f (AdjoinRoot.root p) = g (AdjoinRoot.root p)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hy
  apply Polynomial.ringHom_ext
  · intro x
    exact hc x
  · exact hx

private def chartEquiv {R : Type u} [CommRing R] {a : R}
    (k j : Fin 3) (hk₀ : k ≠ 0) (hj₀ : j ≠ 0) (hkj : k ≠ j)
    (p : R[X][X])
    (hv : MvPolynomial.aeval (qW p j) (cubic a) = 0)
    (hp : p.eval₂ (Polynomial.aeval (R := R) (qC a k 0)).toRingHom
      (qC         a k j) = 0) : qF             a k ≃ₐ[R] AdjoinRoot p := by
  have hk : qW             p j k = 1 := by simp [qW, hk₀, hkj]
  let f : qF a k →ₐ[R] AdjoinRoot p :=
    { __ := qk k (qW p j) hk hv
      commutes' := qr k (qW p j) hk hv }
  let g : AdjoinRoot p →ₐ[R] qF a k :=
    AdjoinRoot.liftAlgHom p (Polynomial.aeval (qC a k 0)) (qC a k j) hp
  have hf (i : Fin 3) : f (qC a k i) = qW p j i :=
    zF k (qW p j) hk hv i
  have gx : g (AdjoinRoot.of p X) = qC         a k 0 := by
    change AdjoinRoot.lift (Polynomial.aeval (R := R) (qC a k 0)).toRingHom
      (qC a k j) hp (AdjoinRoot.of p X) = _
    rw [AdjoinRoot.lift_of]
    exact Polynomial.aeval_X _
  have gy : g (AdjoinRoot.root p) = qC a k j :=
    AdjoinRoot.lift_root hp
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply adjoinRoot_ext_two
    · intro x
      exact (f.comp g).commutes x
    · change f (g _) = _
      rw [gx, hf]
      simp [qW]
    · change f (g _) = _
      rw [gy, hf]
      simp [qW, hj₀]
  · apply AlgHom.coe_ringHom_injective
    apply qu
    · intro x
      exact (g.comp f).commutes x
    · intro i
      change g (f _) = _
      rw [hf]
      by_cases hi₀ : i = 0
      · subst i
        simpa [qW] using gx
      by_cases hij : i = j
      · subst i
        simpa [qW, hj₀] using gy
      have hik : i = k := by omega
      subst i
      rw [hk, map_one, zL]
      rfl

private theorem zEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (x y : B) :
    (zJ a).eval₂ (Polynomial.aeval (R := R) x).toRingHom y =
      y ^ 2 + y - (x ^ 3 + algebraMap R B a * x) := by
  simp [zJ, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]

private theorem yEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (x z : B) :
    (qv a).eval₂ (Polynomial.aeval (R := R) x).toRingHom z =
      z + z ^ 2 - x ^ 3 - algebraMap R B a * x * z ^ 2 := by
  simp [qv, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]

private theorem cubicEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (v : Fin 3 → B) :
    MvPolynomial.aeval v (cubic a) =
      v 1 ^ 2 * v 2 + v 1 * v 2 ^ 2 - v 0 ^ 3 -
        algebraMap R B a * (v 0 * v 2 ^ 2) := by simp [cubic]

private def zChartEquiv {R : Type u} [CommRing R] (a : R) :
    qF             a 2 ≃ₐ[R] AdjoinRoot (zJ        a) := by
  let p := zJ a
  refine chartEquiv 2 1 (by decide) (by decide) (by decide) p ?_ ?_
  · rw [cubicEval_equation]
    have h := AdjoinRoot.eval₂_root p
    change p.eval₂ (algebraMap R[X] (AdjoinRoot p)) (AdjoinRoot.root p) = 0 at h
    have he : (Polynomial.aeval (R := R) (AdjoinRoot.of p X)).toRingHom =
        algebraMap R[X] (AdjoinRoot p) := by
      apply Polynomial.ringHom_ext
      · intro x
        exact (Polynomial.aeval (AdjoinRoot.of p X)).commutes x
      · simp [AdjoinRoot.algebraMap_eq]
    rw [← he, zEval_equation] at h
    simp only [qW            , show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      if_false, if_true, one_pow, mul_one]
    linear_combination h
  · rw [zEval_equation]
    have h := zK a 2
    rw [zL a 2] at h
    simp only [one_pow, mul_one] at h
    linear_combination h

private def yChartEquiv {R : Type u} [CommRing R] (a : R) :
    qF             a 1 ≃ₐ[R] AdjoinRoot (qv        a) := by
  let p := qv a
  refine chartEquiv 1 2 (by decide) (by decide) (by decide) p ?_ ?_
  · rw [cubicEval_equation]
    have h := AdjoinRoot.eval₂_root p
    change p.eval₂ (algebraMap R[X] (AdjoinRoot p)) (AdjoinRoot.root p) = 0 at h
    have he : (Polynomial.aeval (R := R) (AdjoinRoot.of p X)).toRingHom =
        algebraMap R[X] (AdjoinRoot p) := by
      apply Polynomial.ringHom_ext
      · intro x
        exact (Polynomial.aeval (AdjoinRoot.of p X)).commutes x
      · simp [AdjoinRoot.algebraMap_eq]
    rw [← he, yEval_equation] at h
    simp only [qW            , show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      if_false, if_true, one_pow, one_mul]
    linear_combination h
  · rw [yEval_equation]
    have h := zK a 1
    rw [zL a 1] at h
    simp only [one_pow, one_mul] at h
    linear_combination h

end

private def cubicChartι {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Spec (.of (qF a k)) ⟶ qK a :=
  Proj.awayι (qD           a) (qB         a k) (qM             a k) (by decide)

private instance {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    IsOpenImmersion (cubicChartι a k) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (qD a) (qB a k)
    (qM             a k) (by decide)))

private theorem zE {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    (cubicChartι a k).opensRange = Proj.basicOpen (qD a) (qB a k) :=
  Proj.opensRange_awayι _ _ _ _

private theorem qm {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    cubicChartι a k ≫ qA             a = Spec.map (CommRingCat.ofHom (qE              a k)) := by
  change Proj.awayι (qD           a) (qB         a k) (qM             a k) (by decide) ≫
    Proj.toSpecZero (qD a) ≫ Spec.map (CommRingCat.ofHom (qV a)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private def qP (y : Bool) : Fin 3 := if y then 1 else 2

private def zm {R : Type u} [CommRing R] (a : R) : (qK a).OpenCover where
  I₀ := Bool
  X i := Spec (.of (qF a (qP i)))
  f i := cubicChartι a (qP i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    have hx : x ∈ Proj.basicOpen (qD a) (qB a 1) ⊔
        Proj.basicOpen (qD a) (qB a 2) :=
      (cubicTwoChart_cover a).symm ▸ (show x ∈ (⊤ : (qK a).Opens) from trivial)
    rcases hx with hy | hz
    · refine ⟨true, ?_⟩
      change x ∈ (cubicChartι a 1).opensRange
      rwa [zE]
    · refine ⟨false, ?_⟩
      change x ∈ (cubicChartι a 2).opensRange
      rwa [zE]

private theorem cubicSmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Smooth (qA             a) := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Smooth.{u}
  letI : HasRingHomProperty P RingHom.Smooth :=
    inferInstanceAs (HasRingHomProperty (@AlgebraicGeometry.Smooth.{u}) RingHom.Smooth)
  letI : IsZariskiLocalAtSource P := inferInstance
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (f := qA a) (zm a)).mpr fun i => ?_
  change Smooth (cubicChartι a (qP i) ≫ qA a)
  rw [qm, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  change Algebra.Smooth R (qF a (qP i))
  cases i
  · letI := zSmooth a
    exact Algebra.Smooth.of_equiv (zChartEquiv a).symm
  · letI := ySmooth a
    exact Algebra.Smooth.of_equiv (yChartEquiv a).symm

open CategoryTheory.Limits

private theorem cubic_map {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : MvPolynomial.map f (cubic a) = cubic (f a) := by
  simp [cubic]

private def cubicRingMap {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : qU a →+* qU (f a) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map f)) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp [cubic_map])

private def qz {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : qD a →+*ᵍ qD (f a) where
  __ := cubicRingMap f a
  map_mem {i} := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨MvPolynomial.map f p, (show p.IsHomogeneous i from hp).map f, rfl⟩

private theorem zQ {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (i : Fin 3) :
    qz             f a (qB         a i) = qB         (f a) i := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]
  rfl

private theorem cubicGradedMap_const {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a x : R) :
    qz             f a (algebraMap R (qU        a) x) = algebraMap T (qU        (f a)) (f x) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.C x)) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem zc {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    HomogeneousIdeal.irrelevant (qD (f a)) ≤
      (HomogeneousIdeal.irrelevant (qD           a)).map (qz             f a) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn x hx
  rcases hx with ⟨p, hp, rfl⟩
  let q : MvPolynomial (Fin 3) T →+* qU (f a) := Ideal.Quotient.mk _
  let I := (HomogeneousIdeal.irrelevant (qD a)).map (qz f a)
  change p ∈ I.toIdeal.comap q
  have hgen : MvPolynomial.idealOfVars (Fin 3) T ≤ I.toIdeal.comap q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change qB (f a) i ∈ I.toIdeal
    rw [← zQ f a i]
    apply Ideal.mem_map_of_mem
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (qM a i)
  apply hgen
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) T), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have he := (show p.IsHomogeneous n from hp) (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one]
  change 1 ≤ d.weight 1
  rw [he]
  exact hn

private def zU {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : qK (f a) ⟶ qK a :=
  Proj.map (qz f a) (zc f a)

private theorem cubicMap_preimage_chart {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    zU       f a ⁻¹ᵁ (cubicChartι a k).opensRange = (cubicChartι (f a) k).opensRange := by
  rw [zE, zE]
  change Proj.map (qz f a) (zc f a) ⁻¹ᵁ
    Proj.basicOpen (qD a) (qB a k) = _
  rw [Proj.map_preimage_basicOpen, zQ]

private def qf {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) : qF a k →+* qF (f a) k :=
  HomogeneousLocalization.map (qz             f a) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp [zQ]⟩)

private theorem zi {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k i : Fin 3) :
    qf            f a k (qC         a k i) = qC         (f a) k i := by
  unfold qf qC Away.isLocalizationElem Away.mk
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, map_pow, zQ]

private theorem zW {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) (x : R) :
    qf            f a k (qE              a k x) = qE              (f a) k (f x) := by
  unfold qf qE fromZeroRingHom
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change HomogeneousLocalization.map (qz f a) _
    (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, qV]
  congr 1
  · exact cubicGradedMap_const f a x
  · apply Subtype.ext
    exact map_one (qz f a)

private theorem cubicChartMap_comm {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    cubicChartι (f a) k ≫ zU f a =
      Spec.map (CommRingCat.ofHom (qf            f a k)) ≫ cubicChartι a k := by
  let q := qz f a
  have aux (t : qU (f a)) (ht : q (qB a k) = t)
      (hdeg : t ∈ qD (f a) 1)
      (hpow : Submonoid.powers (qB a k) ≤ (Submonoid.powers t).comap q) :
      Proj.awayι (qD           (f a)) t hdeg (by decide) ≫ zU f a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map q hpow)) ≫ cubicChartι a k := by
    subst t
    exact Proj.awayι_comp_map q (zc f a)
      (by decide : 0 < 1) (qB a k) (qM a k)
  exact aux _ (zQ f a k) (qM (f a) k) _

private theorem cubicChartMap_pushout {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    IsPushout (CommRingCat.ofHom (qE a k)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (qf            f a k)) (CommRingCat.ofHom (qE              (f a) k)) := by
  let l := CommRingCat.ofHom (qE a k)
  let r := CommRingCat.ofHom f
  let l' := CommRingCat.ofHom (qf f a k)
  let r' := CommRingCat.ofHom (qE (f a) k)
  have he : l ≫ l' = r ≫ r' := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (zW f a k)
  let desc (s : PushoutCocone l r) :
      { m : CommRingCat.of (qF (f a) k) ⟶ s.pt //
        (∀ x, m.hom (qE (f a) k x) = s.inr.hom x) ∧
        (∀ i, m.hom (qC         (f a) k i) = s.inl.hom (qC         a k i)) } := by
    letI : Algebra T s.pt := s.inr.hom.toAlgebra
    let v (i : Fin 3) : s.pt := s.inl.hom (qC a k i)
    have hk : v k = 1 := by simp [v, zL]
    have hv : MvPolynomial.aeval v (cubic (f a)) = 0 := by
      rw [cubicEval_equation]
      have hc : algebraMap T s.pt (f a) = s.inl.hom (qE a k a) :=
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a).symm
      rw [hc]
      change v 1 ^ 2 * v 2 + v 1 * v 2 ^ 2 - v 0 ^ 3 -
        s.inl.hom (algebraMap R (qF a k) a) * (v 0 * v 2 ^ 2) = 0
      have h := congrArg s.inl.hom (zK a k)
      simpa only [v, map_add, map_sub, map_mul, map_pow, map_zero] using h
    exact ⟨CommRingCat.ofHom (qk k v hk hv),
      qr k v hk hv, zF k v hk hv⟩
  apply IsPushout.of_isColimit' (w := ⟨he⟩)
  refine PushoutCocone.IsColimit.mk he (fun s => (desc s).1) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply qu
    · intro x
      change (desc s).1.hom (qf f a k (qE a k x)) =
        s.inl.hom (qE a k x)
      rw [zW]
      exact ((desc s).2.1 (f x)).trans
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x).symm
    · intro i
      change (desc s).1.hom (qf f a k (qC a k i)) =
        s.inl.hom (qC a k i)
      rw [zi]
      exact (desc s).2.2 i
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext (desc s).2.1
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply qu
    · intro x
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) x).trans
        ((desc s).2.1 x).symm
    · intro i
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (qC a k i)
      change m.hom (qf f a k (qC a k i)) = _ at h
      rw [zi] at h
      exact h.trans ((desc s).2.2 i).symm

private theorem isPullback_of_chartSquares {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (w : W ⟶ Y) (x : X ⟶ Z) (b : Y ⟶ Z)
    (𝒰 : X.OpenCover) (V : 𝒰.I₀ → Scheme.{u})
    (j : ∀ i, V i ⟶ W) [∀ i, IsOpenImmersion (j i)]
    (g : ∀ i, V i ⟶ 𝒰.X i)
    (hcomm : ∀ i, j i ≫ f = g i ≫ 𝒰.f i)
    (hrange : ∀ i, (j i).opensRange = f ⁻¹ᵁ (𝒰.f i).opensRange)
    (hsq : ∀ i, IsPullback (g i) (j i ≫ w) (𝒰.f i ≫ x) b) :
    IsPullback f w x b := by
  apply Scheme.isPullback_of_openCover f w x b 𝒰
  intro i
  change IsPullback (pullback.snd f (𝒰.f i)) (pullback.fst f (𝒰.f i) ≫ w) (𝒰.f i ≫ x) b
  let e : V i ≅ pullback f (𝒰.f i) :=
    IsOpenImmersion.isoOfRangeEq (j i) (pullback.fst f (𝒰.f i)) (by
      rw [IsOpenImmersion.range_pullbackFst, ← hrange i]
      rfl)
  have hj : e.hom ≫ pullback.fst f (𝒰.f i) = j i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hg : e.hom ≫ pullback.snd f (𝒰.f i) = g i := by
    rw [← cancel_mono (𝒰.f i), Category.assoc, ← pullback.condition, ← Category.assoc, hj, hcomm]
  exact (hsq i).of_iso e (.refl _) (.refl _) (.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hg.symm)
    (by simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc, hj])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

private theorem qs {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    IsPullback (zU f a) (qA (f a)) (qA a)
      (Spec.map (CommRingCat.ofHom f)) := by
  let 𝒰 := zm a
  let V (i : 𝒰.I₀) := Spec (.of (qF (f a) (qP i)))
  let j (i : 𝒰.I₀) : V i ⟶ qK (f a) := cubicChartι (f a) (qP i)
  letI (i : 𝒰.I₀) : IsOpenImmersion (j i) := inferInstanceAs
    (IsOpenImmersion (cubicChartι (f a) (qP i)))
  let g (i : 𝒰.I₀) : V i ⟶ 𝒰.X i := Spec.map (CommRingCat.ofHom (qf f a (qP i)))
  refine isPullback_of_chartSquares _ _ _ _ 𝒰 V j g ?_ ?_ ?_
  · exact fun i => cubicChartMap_comm f a (qP i)
  · exact fun i => (cubicMap_preimage_chart f a (qP i)).symm
  · intro i
    let k := qP i
    change IsPullback (Spec.map (CommRingCat.ofHom (qf f a k)))
      (cubicChartι (f a) k ≫ qA (f a)) (cubicChartι a k ≫ qA a) _
    rw [qm, qm]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (cubicChartMap_pushout f a k)


section

open Polynomial

private theorem noRationalPointAboveX {F : Type u} [Field F] (a : F) (y : RatFunc F) :
    y ^ 2 + y ≠ RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X := by
  classical
  intro h
  let v := RatFunc.inftyValuation F
  have hx (n : ℕ) : v (RatFunc.X ^ n) = exp (n : ℤ) := by
    simpa only [zpow_natCast] using RatFunc.inftyValuation.X_zpow F (n : ℤ)
  have hcoef : v (RatFunc.C a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha, v]
    · exact (RatFunc.inftyValuation.C F ha).le
  have hlt : v (RatFunc.C a * RatFunc.X) < v (RatFunc.X ^ 3) := by
    have hx₁ : v (RatFunc.X : RatFunc F) = exp (1 : ℤ) := by simpa using hx 1
    rw [map_mul, hx₁, hx]
    exact (mul_le_of_le_one_left' hcoef).trans_lt (by rw [exp_lt_exp]; decide)
  have hval : v (y ^ 2 + y) = exp (3 : ℤ) := by
    rw [h, add_comm, v.map_add_eq_of_lt_right hlt, hx]
    rfl
  have hpos : 1 < v (y ^ 2 + y) := by
    rw [hval, ← exp_zero, exp_lt_exp]
    decide
  have hy : 1 < v y := by
    by_contra! hle
    exact (not_le_of_gt hpos) ((v.map_add _ _).trans
      (max_le (by rw [map_pow]; exact pow_le_one' hle 2) hle))
  have hnon : y ≠ 0 := by
    intro e
    simp [e] at hy
  have hdom : v (y ^ 2 + y) = (v y) ^ 2 := by
    rw [v.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ hy (by decide)
  have hm : v y = exp y.intDegree := RatFunc.inftyValuation_of_nonzero F hnon
  rw [hdom, hm, ← exp_nsmul, exp_inj] at hval
  change (2 : ℕ) • y.intDegree = (3 : ℤ) at hval
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hval
  omega

private theorem cubicQuadraticIrreducible {F : Type u} [Field F] (a : F) :
    Irreducible (X ^ 2 + X - C (RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X)
      : (RatFunc F)[X]) := by
  let b := RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X
  apply irreducible_of_degree_le_three_of_not_isRoot
  · change (X ^ 2 + X - C b).natDegree ∈ Finset.Icc 1 3
    have hdeg : (X ^ 2 + X - C b).natDegree = 2 := by
      rw [sub_eq_add_neg, add_assoc, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · have hl : (X + -C b).natDegree ≤ 1 :=
          natDegree_add_le_of_degree_le (by simp) (by simpa using (natDegree_C_le (a := b)).trans (by decide))
        simpa using hl.trans_lt (show 1 < 2 by decide)
    simp [hdeg]
  · intro y e
    exact noRationalPointAboveX a y (sub_eq_zero.mp (by simpa [IsRoot] using e))

private theorem zEquation_monic {F : Type u} [Field F] (a : F) :
    (zJ        a).Monic := by
  unfold zJ
  rw [sub_eq_add_neg, add_assoc]
  apply monic_X_pow_add
  apply (degree_add_le _ _).trans_lt
  rw [degree_neg, max_lt_iff, degree_X]
  exact ⟨by decide, degree_C_le.trans_lt (by decide)⟩

private theorem zEquation_irreducible {F : Type u} [Field F] (a : F) :
    Irreducible (zJ        a) := by
  apply ((zEquation_monic a).irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mpr
  simpa [zJ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    using cubicQuadraticIrreducible a

private theorem yEquation_constant {F : Type u} [Field F] (a : F) :
    (qv        a).coeff 0 = -((X : F[X]) ^ 3) := by
  simp [qv, coeff_zero_eq_eval_zero]

private theorem yEquation_root_regular {F : Type u} [Field F] (a : F) :
    AdjoinRoot.root (qv        a) ∈ nonZeroDivisors (AdjoinRoot (qv        a)) := by
  let p := qv a
  rw [mem_nonZeroDivisors_iff_left]
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    intro hz
    change AdjoinRoot.mk p X * AdjoinRoot.mk p q = 0 at hz
    rw [← map_mul, AdjoinRoot.mk_eq_zero] at hz
    obtain ⟨r, hr⟩ := hz
    have hXp : ¬ X ∣ p := by
      rw [X_dvd_iff]
      change (qv a).coeff 0 ≠ 0
      rw [yEquation_constant]
      exact neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)
    have hXpr : X ∣ p * r := ⟨q, hr.symm⟩
    obtain ⟨b, rfl⟩ := (prime_X.dvd_mul.mp hXpr).resolve_left hXp
    exact AdjoinRoot.mk_eq_zero.mpr ⟨b, mul_left_cancel₀ X_ne_zero
      (hr.trans (by ring))⟩

end

section

open Polynomial

private theorem zChart_isDomain {F : Type u} [Field F] (a : F) :
    IsDomain (qF             a 2) := by
  letI := AdjoinRoot.isDomain_of_prime (zEquation_irreducible a).prime
  exact (zChartEquiv a).toRingEquiv.isDomain_iff.mpr inferInstance

private theorem yChart_z_regular {F : Type u} [Field F] (a : F) :
    qC         a 1 2 ∈ nonZeroDivisors (qF             a 1) := by
  let e := yChartEquiv a
  have he : e (qC         a 1 2) = AdjoinRoot.root (qv        a) := by
    unfold e yChartEquiv chartEquiv
    simp only [AlgEquiv.ofAlgHom_apply]
    have aux (hk : qW (qv a) 2 1 = 1)
        (hv : MvPolynomial.aeval (qW (qv a) 2) (cubic a) = 0) :
        qk 1 (qW (qv a) 2) hk hv (qC a 1 2) =
          AdjoinRoot.root (qv a) :=
      (zF 1 (qW (qv a) 2) hk hv 2).trans
        (by simp [qW            , show (2 : Fin 3) ≠ 0 by decide])
    exact aux (by simp [qW            , show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide]) _
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply (map_eq_zero_iff e e.injective).mp
  apply (mem_nonZeroDivisors_iff_left.mp (yEquation_root_regular a))
  simpa only [map_mul, map_zero, he] using congrArg e hx

private theorem dense_basicOpen_of_regular {R : Type u} [CommRing R] (r : R)
    (h : r ∈ nonZeroDivisors R) : Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  have hi : Function.Injective (algebraMap R (Localization.Away r)) :=
    IsLocalization.injective (M := Submonoid.powers r) (Localization.Away r) (by
      rintro _ ⟨n, rfl⟩
      exact pow_mem h n)
  rw [(map_eq_zero_iff _ hi).mp (RingHom.mem_ker.mp hx)]
  exact Ideal.zero_mem _

private theorem cubic_irreducibleSpace {F : Type u} [Field F] (a : F) :
    IrreducibleSpace (qK          a) := by
  let Z : (qK a).Opens := Proj.basicOpen (qD a) (qB a 2)
  let Y : (qK a).Opens := Proj.basicOpen (qD a) (qB a 1)
  letI := zChart_isDomain a
  have hZ : IsIrreducible (Z : Set (qK          a)) := by
    rw [show Z = Proj.basicOpen (qD a) (qB a 2) from rfl, ← zE a 2]
    change IsIrreducible (Set.range (cubicChartι a 2))
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (cubicChartι a 2).continuous.continuousOn
  have hopen : cubicChartι a 1 ⁻¹ᵁ Z = PrimeSpectrum.basicOpen (qC a 1 2) :=
    Proj.awayι_preimage_basicOpen (qD           a) (qM             a 1) (by decide)
      (qM             a 2) (by decide)
  have hopen' : (cubicChartι a 1) ⁻¹' (Z : Set (qK a)) =
      (PrimeSpectrum.basicOpen (qC a 1 2) : Set (PrimeSpectrum (qF a 1))) :=
    congrArg (fun U : (Spec (.of (qF a 1))).Opens => U.1) hopen
  have hd : Dense ((cubicChartι a 1) ⁻¹' (Z : Set (qK          a))) := by
    rw [hopen']
    exact dense_basicOpen_of_regular _ (yChart_z_regular a)
  have hY : (Y : Set (qK          a)) ⊆ closure (Z : Set (qK          a)) := by
    rw [show Y = (cubicChartι a 1).opensRange from (zE a 1).symm]
    change Set.range (cubicChartι a 1) ⊆ _
    rintro _ ⟨x, rfl⟩
    change x ∈ (cubicChartι a 1) ⁻¹' closure (Z : Set (qK a))
    rw [(cubicChartι a 1).isOpenMap.preimage_closure_eq_closure_preimage
      (cubicChartι a 1).continuous]
    exact hd x
  have htop : closure (Z : Set (qK          a)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ Y ⊔ Z := (cubicTwoChart_cover a).symm ▸ (show x ∈ (⊤ : (qK a).Opens) from trivial)
    exact hx.elim (fun hy => hY hy) (fun hz => subset_closure hz)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (qK a))
  rw [← htop]
  exact hZ.closure

end

section

open Polynomial

private theorem zEquation_natDegree {F : Type u} [Field F] (a : F) :
    (zJ        a).natDegree = 2 := by
  unfold zJ
  rw [sub_eq_add_neg, add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h : (X + -C ((X : F[X]) ^ 3 + C a * X)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp)
        (by rw [natDegree_neg, natDegree_C]; decide)
    simpa using h.trans_lt (show 1 < 2 by decide)

private theorem adjoinRoot_dim_le {F : Type u} [Field F] (p : F[X][X]) (hp : p ≠ 0) :
    ringKrullDim (AdjoinRoot p) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at h
  exact ENat.WithBot.add_le_add_one_right_iff.mp h

private theorem zChart_dim_ge {F : Type u} [Field F] (a : F) :
    1 ≤ topologicalKrullDim (Spec (.of (qF             a 2))) := by
  change 1 ≤ topologicalKrullDim (PrimeSpectrum (qF a 2))
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, (zChartEquiv a).toRingEquiv.ringKrullDim]
  let p := zJ a
  letI := AdjoinRoot.isDomain_of_prime (zEquation_irreducible a).prime
  let ev : AdjoinRoot p →+* F := AdjoinRoot.lift (constantCoeff : F[X] →+* F) 0 (by
    change (zJ a).eval₂ (constantCoeff : F[X] →+* F) 0 = 0
    simp [zJ, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C])
  have hdeg : p.degree ≠ 0 := by
    rw [degree_eq_natDegree (zEquation_monic a).ne_zero, zEquation_natDegree]
    decide
  let q : PrimeSpectrum (AdjoinRoot p) := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  change 1 ≤ Order.krullDim (PrimeSpectrum (AdjoinRoot p))
  refine Order.one_le_krullDim_iff.mpr ⟨⟨⊥, Ideal.isPrime_bot⟩, q, lt_of_le_of_ne bot_le ?_⟩
  intro hq
  have hx : AdjoinRoot.of p X ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker]
    simp [ev, AdjoinRoot.lift_of]
  have hz : AdjoinRoot.of p X = 0 := by
    have hb : (⊥ : Ideal (AdjoinRoot p)) = RingHom.ker ev := congrArg PrimeSpectrum.asIdeal hq
    exact Ideal.mem_bot.mp (by rw [hb]; exact hx)
  exact X_ne_zero ((map_eq_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero hdeg)).mp hz)

private theorem cubicChart_dim_le {F : Type u} [Field F] (a : F) (i : Bool) :
    topologicalKrullDim (Spec (.of (qF             a (qP         i)))) ≤ 1 := by
  change topologicalKrullDim (PrimeSpectrum (qF a (qP i))) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  cases i
  · change ringKrullDim (qF a 2) ≤ 1
    rw [(zChartEquiv a).toRingEquiv.ringKrullDim]
    exact adjoinRoot_dim_le _ (zEquation_monic a).ne_zero
  · change ringKrullDim (qF a 1) ≤ 1
    rw [(yChartEquiv a).toRingEquiv.ringKrullDim]
    apply adjoinRoot_dim_le
    intro h
    have h' := congrArg (fun q : F[X][X] => q.coeff 0) h
    rw [yEquation_constant, coeff_zero, neg_eq_zero] at h'
    exact pow_ne_zero _ X_ne_zero h'

private theorem cubic_dimension {F : Type u} [Field F] (a : F) :
    topologicalKrullDim (qK          a) = 1 := by
  apply le_antisymm
  · change Order.krullDim (TopologicalSpace.IrreducibleCloseds (qK a)) ≤ 1
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro W
    obtain ⟨x, hx⟩ := W.isIrreducible.nonempty
    let i := (zm a).idx x
    let j := cubicChartι a (qP i)
    have hin : x ∈ Set.range j := (zm a).covers x
    have hj : Topology.IsOpenEmbedding j := j.isOpenEmbedding
    have hne : (j ⁻¹' (W : Set (qK          a))).Nonempty := by
      obtain ⟨y, hy⟩ := hin
      refine ⟨y, ?_⟩
      change j y ∈ (W : Set _)
      rwa [hy]
    let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding j hj
    let Z := e.symm ⟨W, hne⟩
    have he : TopologicalSpace.IrreducibleCloseds.map j hj.continuous Z = W :=
      congrArg Subtype.val (e.apply_symm_apply ⟨W, hne⟩)
    rw [← he, hj.coheight_map Z]
    exact (Order.coheight_le_krullDim Z).trans (cubicChart_dim_le a i)
  · exact (zChart_dim_ge a).trans (cubicChartι a 2).isOpenEmbedding.isInducing.topologicalKrullDim_le

end

private theorem cubic_geometricallyConnected {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    GeometricallyConnected (qA             a) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let f : R →+* K := φ.hom
  letI := cubic_irreducibleSpace (f a)
  exact (qs f a).isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance


private def zH {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) :
    qU a →+* Γ(Spec (.of B), ⊤) :=
  (Scheme.ΓSpecIso (.of B)).inv.hom.comp (ze v hv)

private theorem zM {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (i : Fin 3) :
    ze v hv (qB a i) = v i :=
  MvPolynomial.aeval_X v i

private theorem zh {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (qD           a)).toIdeal.map (zH                v hv) = ⊤ := by
  have h : (HomogeneousIdeal.irrelevant (qD           a)).toIdeal.map (ze        v hv) = ⊤ := by
    apply top_unique
    rw [← hgen, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← zM v hv i]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (qM a i))
  rw [zH, ← Ideal.map_map, h, Ideal.map_top]

private def qa {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) : Spec (.of B) ⟶ qK a :=
  Proj.fromOfGlobalSections (qD a) (zH v hv)
    (zh v hv hgen)

private theorem zN {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) (k : Fin 3) :
    qa         v hv hgen ⁻¹ᵁ (cubicChartι a k).opensRange = PrimeSpectrum.basicOpen (v k) := by
  rw [zE]
  change (Proj.fromOfGlobalSections (qD a) (zH v hv)
    (zh v hv hgen)) ⁻¹ᵁ
      Proj.basicOpen (qD a) (qB a k) = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (by decide : 0 < 1) (qM a k)]
  change (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv.hom
    (ze v hv (qB a k))) = _
  rw [zM]
  exact basicOpen_eq_of_affine (R := CommRingCat.of B) (v k)

private theorem cubicPoint_structure {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) :
    qa v hv hgen ≫ qA a =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  change Proj.fromOfGlobalSections (qD a) (zH v hv) _ ≫
    (Proj.toSpecZero (qD a) ≫ Spec.map (CommRingCat.ofHom (qV a))) = _
  rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  have h : (CommRingCat.ofHom (qV a)) ≫
      CommRingCat.ofHom ((zH v hv).comp (algebraMap _ _)) =
      CommRingCat.ofHom (algebraMap R B) ≫ (Scheme.ΓSpecIso (.of B)).inv := by
    apply CommRingCat.hom_ext
    ext x
    change (Scheme.ΓSpecIso (.of B)).inv.hom (MvPolynomial.aeval v (MvPolynomial.C x)) =
      (Scheme.ΓSpecIso (.of B)).inv.hom (algebraMap R B x)
    rw [MvPolynomial.aeval_C]
  rw [h, Spec.map_comp, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

private theorem zo {R : Type u} [CommRing R] (a : R) :
    qI a =
      qk             1 (fun i => if i = 1 then 1 else 0) (by simp)
        (show MvPolynomial.aeval (fun i => if i = 1 then 1 else 0 : Fin 3 → R) (cubic a) = 0
          by simp [cubic]) := by
  unfold qI qk
  congr 1

private theorem cubicInfinity_structure {R : Type u} [CommRing R] (a : R) :
    zg            a ≫ qA             a = 𝟙 (Spec (.of R)) := by
  change (Spec.map (CommRingCat.ofHom (qI a)) ≫ cubicChartι a 1) ≫
    qA a = _
  rw [Category.assoc, qm, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext z
  change qI a (qE a 1 z) = z
  rw [zo]
  exact qr _ _ _ _ z

private theorem zD {R : Type u} [CommRing R] (a x : R) :
    qI                 a (qE              a 1 x) = x := by
  rw [zo]
  exact qr _ _ _ _ x

private theorem zV {R : Type u} [CommRing R] (a : R) (i : Fin 3) :
    qI                 a (qC         a 1 i) = if i = 1 then 1 else 0 := by
  rw [zo]
  exact zF _ _ _ _ i

private theorem cubicInfinity_map {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    zg (f a) ≫ zU f a =
      Spec.map (CommRingCat.ofHom f) ≫ zg            a := by
  change (Spec.map (CommRingCat.ofHom (qI (f a))) ≫ cubicChartι (f a) 1) ≫
    zU f a = Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom (qI a)) ≫ cubicChartι a 1
  rw [Category.assoc, cubicChartMap_comm, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply qu
  · intro x
    change qI (f a) (qf f a 1 (qE a 1 x)) =
      f (qI a (qE a 1 x))
    rw [zW, zD, zD]
  · intro i
    change qI (f a) (qf f a 1 (qC a 1 i)) =
      f (qI a (qC a 1 i))
    rw [zi, zV, zV]
    split <;> simp


namespace Addition

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

private theorem triple_ext {A : Type u} {P Q : Fin 3 → A}
    (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1) (h₂ : P 2 = Q 2) : P = Q := by
  rw [← fin3_def P, ← fin3_def Q, h₀, h₁, h₂]

private theorem zf {A : Type u} (x y z : A) : ![x,y,z] (2 : Fin 3) = z := rfl

private def equation {R : Type u} [CommRing R] (a : R) : WeierstrassCurve.Projective R :=
  ⟨0, 0, 1, a, 0⟩

private def qN {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Fin 3 → R :=
  let x := P 0
  let y := P 1
  let z := P 2
  let b := Q 0
  let c := Q 1
  let e := Q 2
  ![(a ^ 2 * c * e * z ^ 2 + a ^ 2 * e ^ 2 * y * z + a ^ 2 * e ^ 2 * z ^ 2 + a * b ^ 2 * y * z + a * b ^ 2 * z ^ 2 + a * c * e * x ^ 2 + b * c * y ^ 2 + b * e * y ^ 2 + b * e * z ^ 2 + c ^ 2 * x * y + e ^ 2 * x * y + e ^ 2 * x * z),
    (a ^ 3 * e ^ 2 * z ^ 2 + a ^ 2 * b ^ 2 * z ^ 2 + a ^ 2 * e ^ 2 * x ^ 2 + a * b ^ 2 * x ^ 2 + a * e ^ 2 * x * y + a * e ^ 2 * x * z + b ^ 2 * x * y + b * e * x ^ 2 + c ^ 2 * y ^ 2 + c * e * y ^ 2 + e ^ 2 * y * z + e ^ 2 * z ^ 2),
    (a * b * c * z ^ 2 + a * e ^ 2 * x * y + a * e ^ 2 * x * z + b ^ 2 * x * y + b ^ 2 * x * z + b * c * x ^ 2 + c ^ 2 * y * z + c * e * y ^ 2 + c * e * z ^ 2 + e ^ 2 * y ^ 2 + e ^ 2 * z ^ 2)]

private def qY {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Fin 3 → R :=
  let x := P 0
  let y := P 1
  let z := P 2
  let b := Q 0
  let c := Q 1
  let e := Q 2
  let d := x * e + b * z
  let h := y * e + c * z
  let k := x * c + b * y
  ![k * (h + z * e) + d * (y * c + h) + a * d ^ 2,
    x * b * (k + d) + y * c * h + a * (k * z * e + d * h) + h * z * e + a * d * z * e,
    x * b * d + h ^ 2 + h * z * e + a * d * z * e]

private theorem cubicAddFirst_eq {R : Type u} [CommRing R] [CharP R 2] (a : R)
    (P Q : Fin 3 → R) : qY            a P Q = (equation a).addXYZ P Q := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  have h₃ : (3 : R) = 1 := by linear_combination h₂
  have hn (r : R) : -r = r := by linear_combination -r * h₂
  have h₄ : (4 : R) = 0 := by linear_combination 2 * h₂
  apply triple_ext <;>
    simp only [qY, addXYZ_X, addXYZ_Y, addXYZ_Z, addX, addY, addZ, negY_eq,
      negAddY, equation, zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_one,
      one_mul, h₂, h₃, hn, Matrix.cons_val_zero, Matrix.cons_val_one, zf]
  all_goals ring_nf
  all_goals simp only [h₂, h₄, mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, hn]
  all_goals ring

private theorem cubicAddSecond_smul_right {R : Type u} [CommRing R] (a : R)
    (P Q : Fin 3 → R) (v : R) :
    qN             a P (v • Q) = v ^ 2 • qN             a P Q := by
  apply triple_ext <;> simp [qN, Pi.smul_apply, smul_eq_mul, zf] <;> ring

private theorem cubicAddSecond_smul_left {R : Type u} [CommRing R] (a : R)
    (P Q : Fin 3 → R) (v : R) :
    qN             a (v • P) Q = v ^ 2 • qN             a P Q := by
  apply triple_ext <;> simp [qN, Pi.smul_apply, smul_eq_mul, zf] <;> ring

private theorem cubicAddSecond_diagonal_explicit {R : Type u} [CommRing R] [CharP R 2]
    (a x y z : R) (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2) :
    qN a ![x,y,z] ![x,y,z] =
      ![x ^ 4 + a ^ 2 * z ^ 4, y ^ 4 + a * x ^ 4 + a ^ 3 * z ^ 4 + z ^ 4, z ^ 4] := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  apply triple_ext <;> simp only [qN, Matrix.cons_val_zero, Matrix.cons_val_one,
    zf]
  · linear_combination x * hP + (a ^ 2 * y * z ^ 3 + a * x ^ 2 * y * z + a * x ^ 2 * z ^ 2 + x * y ^ 3 + x * z ^ 3) * h₂
  · linear_combination (y + z) * hP + (a ^ 2 * x ^ 2 * z ^ 2 + a * x * y * z ^ 2 + a * x * z ^ 3 + x ^ 3 * y + x ^ 3 * z - y ^ 2 * z ^ 2) * h₂
  · linear_combination z * hP + (a * x * y * z ^ 2 + a * x * z ^ 3 + x ^ 3 * y + x ^ 3 * z + y ^ 3 * z) * h₂

private theorem cubicAddSecond_diagonal {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (P : Fin 3 → R) (hP : (equation a).Equation P) :
    qN             a P P = (equation a).dblXYZ P := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  have h₃ : (3 : R) = 1 := by linear_combination h₂
  have h₄ : (4 : R) = 0 := by linear_combination 2 * h₂
  have h₆ : (6 : R) = 0 := by linear_combination 3 * h₂
  have h₈ : (8 : R) = 0 := by linear_combination 4 * h₂
  have h₉ : (9 : R) = 1 := by linear_combination 4 * h₂
  have h₁₂ : (12 : R) = 0 := by linear_combination 6 * h₂
  have hn (r : R) : -r = r := by linear_combination -r * h₂
  have hp : P 1 ^ 2 * P 2 + P 1 * P 2 ^ 2 = P 0 ^ 3 + a * P 0 * P 2 ^ 2 := by
    simpa [equation_iff, equation, sub_eq_zero] using hP
  nth_rw 1 2 [← fin3_def P]
  rw [cubicAddSecond_diagonal_explicit a _ _ _ hp]
  apply triple_ext <;>
    simp only [dblXYZ_X, dblXYZ_Y, dblXYZ_Z, dblY, dblX, dblZ, negY_eq, negY, negDblY,
      equation, zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_one,
      one_mul, zero_pow (by decide : 2 ≠ 0), one_pow, h₂, h₃, h₄, h₆, h₈, h₉, h₁₂, hn,
      Matrix.cons_val_zero, Matrix.cons_val_one, zf]
  all_goals try ring
  all_goals linear_combination (norm := (ring_nf; simp [h₂, h₄, h₆, h₈, h₁₂, sub_eq_add_neg, hn]; try ring)) (P 1 + P 2 + a * P 0) * hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_01 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    qY a ![x,y,z] ![b,c,e] 0 * qN a ![x,y,z] ![b,c,e] 1 =
      qY            a ![x,y,z] ![b,c,e] 1 * qN             a ![x,y,z] ![b,c,e] 0 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [qY, qN, Matrix.cons_val_zero, Matrix.cons_val_one,
    zf]
  linear_combination (a ^ 3 * e ^ 4 * x + a ^ 2 * b ^ 2 * e ^ 2 * x + a ^ 2 * c ^ 2 * e ^ 2 * z + a ^ 2 * c * e ^ 3 * y + a ^ 2 * c * e ^ 3 * z + a ^ 2 * e ^ 4 * z + a * b ^ 2 * c ^ 2 * z + a * b ^ 2 * c * e * y + a * b ^ 2 * c * e * z + a * b * c ^ 2 * e * x + a * b * c * e ^ 2 * x + a * b * e ^ 3 * x + b * c ^ 3 * y + b * c ^ 2 * e * y + b * c ^ 2 * e * z + b * c * e ^ 2 * y + b * c * e ^ 2 * z + b * e ^ 3 * z) * hP + (a ^ 3 * b * z ^ 4 + a ^ 2 * b * x ^ 2 * z ^ 2 + a ^ 2 * c * y * z ^ 3 + a ^ 2 * e * y ^ 2 * z ^ 2 + a ^ 2 * e * y * z ^ 3 + a ^ 2 * e * z ^ 4 + a * b * x * y ^ 2 * z + a * b * x * y * z ^ 2 + a * b * x * z ^ 3 + a * c * x ^ 2 * y * z + a * e * x ^ 2 * y ^ 2 + a * e * x ^ 2 * y * z + c * x * y ^ 3 + c * x * y ^ 2 * z + c * x * y * z ^ 2 + e * x * y ^ 2 * z + e * x * y * z ^ 2 + e * x * z ^ 3) * hQ + (a ^ 4 * b ^ 2 * e ^ 2 * z ^ 4 + a ^ 4 * b * e ^ 3 * x * z ^ 3 + a ^ 4 * e ^ 4 * x ^ 2 * z ^ 2 + a ^ 3 * b ^ 4 * z ^ 4 + a ^ 3 * b ^ 3 * e * x * z ^ 3 + 2 * a ^ 3 * b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 - a ^ 3 * b * c ^ 2 * e * z ^ 4 - a ^ 3 * b * c * e ^ 2 * z ^ 4 + a ^ 3 * b * e ^ 3 * x ^ 3 * z + a ^ 3 * e ^ 4 * x ^ 4 - a ^ 3 * e ^ 4 * x * y ^ 2 * z - a ^ 3 * e ^ 4 * x * y * z ^ 2 + a ^ 2 * b ^ 4 * x ^ 2 * z ^ 2 + a ^ 2 * b ^ 3 * c * y * z ^ 3 + a ^ 2 * b ^ 3 * e * x ^ 3 * z + a ^ 2 * b ^ 2 * c ^ 2 * x * z ^ 3 + a ^ 2 * b ^ 2 * e ^ 2 * x ^ 4 - a ^ 2 * b ^ 2 * e ^ 2 * x * y ^ 2 * z - a ^ 2 * b ^ 2 * e ^ 2 * x * y * z ^ 2 - a ^ 2 * b * c ^ 2 * e * x ^ 2 * z ^ 2 - a ^ 2 * b * c * e ^ 2 * x ^ 2 * z ^ 2 + a ^ 2 * b * e ^ 3 * x ^ 2 * y ^ 2 + 2 * a ^ 2 * b * e ^ 3 * x ^ 2 * y * z + a ^ 2 * b * e ^ 3 * x ^ 2 * z ^ 2 - a ^ 2 * c ^ 3 * e * y * z ^ 3 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y * z ^ 3 - a ^ 2 * c ^ 2 * e ^ 2 * z ^ 4 + a ^ 2 * c * e ^ 3 * x ^ 3 * y + a ^ 2 * c * e ^ 3 * x ^ 3 * z - a ^ 2 * c * e ^ 3 * y ^ 3 * z - 2 * a ^ 2 * c * e ^ 3 * y ^ 2 * z ^ 2 - 2 * a ^ 2 * c * e ^ 3 * y * z ^ 3 - a ^ 2 * c * e ^ 3 * z ^ 4 + a ^ 2 * e ^ 4 * x ^ 3 * y + a ^ 2 * e ^ 4 * x ^ 3 * z - a ^ 2 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 2 * e ^ 4 * y * z ^ 3 + a * b ^ 3 * c * x ^ 2 * y * z + a * b ^ 3 * e * x ^ 2 * y ^ 2 + 2 * a * b ^ 3 * e * x ^ 2 * y * z + a * b ^ 2 * c ^ 2 * x ^ 3 * z - a * b ^ 2 * c ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * c ^ 2 * y * z ^ 3 + a * b ^ 2 * c * e * x ^ 3 * y + a * b ^ 2 * c * e * x ^ 3 * z - 2 * a * b ^ 2 * c * e * y ^ 3 * z - 2 * a * b ^ 2 * c * e * y ^ 2 * z ^ 2 - a * b ^ 2 * c * e * y * z ^ 3 - a * b ^ 2 * c * e * z ^ 4 + a * b ^ 2 * e ^ 2 * x ^ 3 * y + a * b ^ 2 * e ^ 2 * x ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * e ^ 2 * y * z ^ 3 - 2 * a * b * c ^ 2 * e * x * y ^ 2 * z - a * b * c ^ 2 * e * x * y * z ^ 2 + a * b * c * e ^ 2 * x * y * z ^ 2 - a * b * c * e ^ 2 * x * z ^ 3 + a * b * e ^ 3 * x ^ 4 + a * b * e ^ 3 * x * z ^ 3 - 2 * a * c ^ 3 * e * x ^ 2 * y * z - a * c ^ 2 * e ^ 2 * x ^ 2 * y ^ 2 - a * c ^ 2 * e ^ 2 * x ^ 2 * y * z + a * c * e ^ 3 * x ^ 2 * y ^ 2 + b ^ 3 * c * x * y ^ 2 * z + b ^ 3 * c * x * y * z ^ 2 + b ^ 3 * e * x * y ^ 2 * z - b ^ 2 * c ^ 2 * x ^ 2 * y ^ 2 + 2 * b ^ 2 * c * e * x ^ 2 * y * z - b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + b * c ^ 2 * e * x ^ 3 * z + b * c ^ 2 * e * y ^ 3 * z - b * c ^ 2 * e * y ^ 2 * z ^ 2 - b * c ^ 2 * e * y * z ^ 3 + b * c * e ^ 2 * x ^ 3 * y + b * c * e ^ 2 * x ^ 3 * z - b * c * e ^ 2 * y ^ 2 * z ^ 2 + b * c * e ^ 2 * y * z ^ 3 + b * e ^ 3 * y ^ 2 * z ^ 2 + c ^ 3 * e * x * y ^ 2 * z - c ^ 3 * e * x * y * z ^ 2 + c ^ 2 * e ^ 2 * x * y ^ 3 - c ^ 2 * e ^ 2 * x * y ^ 2 * z - c ^ 2 * e ^ 2 * x * y * z ^ 2 + c * e ^ 3 * x * y * z ^ 2) * h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_02 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    qY a ![x,y,z] ![b,c,e] 0 * qN a ![x,y,z] ![b,c,e] 2 =
      qY            a ![x,y,z] ![b,c,e] 2 * qN             a ![x,y,z] ![b,c,e] 0 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [qY, qN, Matrix.cons_val_zero, Matrix.cons_val_one,
    zf]
  linear_combination (a ^ 2 * c * e ^ 3 * z + a ^ 2 * e ^ 4 * y + a ^ 2 * e ^ 4 * z + a * b ^ 2 * c * e * z + a * b ^ 2 * e ^ 2 * y + a * b ^ 2 * e ^ 2 * z + b * c ^ 3 * z + b * c ^ 2 * e * y + b * c * e ^ 2 * y + b * e ^ 3 * y + b * e ^ 3 * z) * hP + (a ^ 2 * c * z ^ 4 + a ^ 2 * e * y * z ^ 3 + a ^ 2 * e * z ^ 4 + a * c * x ^ 2 * z ^ 2 + a * e * x ^ 2 * y * z + a * e * x ^ 2 * z ^ 2 + c * x * y ^ 2 * z + c * x * y * z ^ 2 + c * x * z ^ 3 + e * x * y ^ 3 + e * x * z ^ 3) * hQ + (a ^ 2 * b ^ 3 * c * z ^ 4 + a ^ 2 * b ^ 2 * c * e * x * z ^ 3 + a ^ 2 * b * e ^ 3 * x ^ 2 * y * z + a ^ 2 * b * e ^ 3 * x ^ 2 * z ^ 2 - a ^ 2 * c ^ 3 * e * z ^ 4 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y * z ^ 3 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * z ^ 4 - 2 * a ^ 2 * c * e ^ 3 * y ^ 2 * z ^ 2 - 3 * a ^ 2 * c * e ^ 3 * y * z ^ 3 - a ^ 2 * c * e ^ 3 * z ^ 4 + a ^ 2 * e ^ 4 * x ^ 3 * y + a ^ 2 * e ^ 4 * x ^ 3 * z - a ^ 2 * e ^ 4 * y ^ 3 * z - 2 * a ^ 2 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 2 * e ^ 4 * y * z ^ 3 + a * b ^ 3 * c * x ^ 2 * z ^ 2 + a * b ^ 3 * e * x ^ 2 * y * z + a * b ^ 3 * e * x ^ 2 * z ^ 2 + a * b ^ 2 * c ^ 2 * y * z ^ 3 + a * b ^ 2 * c * e * x ^ 3 * z - a * b ^ 2 * c * e * y ^ 2 * z ^ 2 - a * b ^ 2 * c * e * y * z ^ 3 + a * b ^ 2 * e ^ 2 * x ^ 3 * y + a * b ^ 2 * e ^ 2 * x ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 3 * z - 2 * a * b ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * e ^ 2 * y * z ^ 3 + a * b * c ^ 3 * x * z ^ 3 + 2 * a * b * c ^ 2 * e * x * y * z ^ 2 + a * b * c ^ 2 * e * x * z ^ 3 + 2 * a * b * c * e ^ 2 * x * y ^ 2 * z + 3 * a * b * c * e ^ 2 * x * y * z ^ 2 + 2 * a * b * c * e ^ 2 * x * z ^ 3 + a * b * e ^ 3 * x * y ^ 3 + 2 * a * b * e ^ 3 * x * y ^ 2 * z + a * b * e ^ 3 * x * y * z ^ 2 + a * b * e ^ 3 * x * z ^ 3 - a * c ^ 3 * e * x ^ 2 * z ^ 2 - a * c ^ 2 * e ^ 2 * x ^ 2 * y * z - a * c ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * c * e ^ 3 * x ^ 2 * y ^ 2 + a * c * e ^ 3 * x ^ 2 * y * z + a * c * e ^ 3 * x ^ 2 * z ^ 2 + a * e ^ 4 * x ^ 2 * y ^ 2 + b ^ 3 * c * x * y ^ 2 * z + 2 * b ^ 3 * c * x * y * z ^ 2 + b ^ 3 * c * x * z ^ 3 + b ^ 3 * e * x * y ^ 3 + b ^ 3 * e * x * y ^ 2 * z + b ^ 3 * e * x * y * z ^ 2 + b ^ 2 * c ^ 2 * x ^ 2 * y * z + b ^ 2 * c ^ 2 * x ^ 2 * z ^ 2 + b ^ 2 * c * e * x ^ 2 * y ^ 2 + 3 * b ^ 2 * c * e * x ^ 2 * y * z + b ^ 2 * c * e * x ^ 2 * z ^ 2 - b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + b * c ^ 3 * x ^ 3 * z + b * c ^ 2 * e * x ^ 3 * y + b * c ^ 2 * e * x ^ 3 * z + b * c ^ 2 * e * y * z ^ 3 + b * c * e ^ 2 * x ^ 3 * y + b * c * e ^ 2 * y * z ^ 3 - b * e ^ 3 * y ^ 2 * z ^ 2 + c ^ 2 * e ^ 2 * x * y ^ 2 * z + c * e ^ 3 * x * y ^ 3 - e ^ 4 * x * y ^ 2 * z) * h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_12 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    qY a ![x,y,z] ![b,c,e] 1 * qN a ![x,y,z] ![b,c,e] 2 =
      qY            a ![x,y,z] ![b,c,e] 2 * qN             a ![x,y,z] ![b,c,e] 1 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [qY, qN, Matrix.cons_val_zero, Matrix.cons_val_one,
    zf]
  linear_combination (a ^ 3 * e ^ 4 * z + a ^ 2 * b * e ^ 3 * x + a * b ^ 4 * z + a * b ^ 3 * e * x + a * b * e ^ 3 * z + b ^ 2 * c ^ 2 * x + b ^ 2 * c * e * x + b ^ 2 * e ^ 2 * x) * hP + (a ^ 3 * e * z ^ 4 + a ^ 2 * e * x ^ 2 * z ^ 2 + a * b * y ^ 2 * z ^ 2 + a * b * y * z ^ 3 + a * e * x * y ^ 2 * z + a * e * x * y * z ^ 2 + a * e * x * z ^ 3 + b * x ^ 2 * y ^ 2 + b * x ^ 2 * y * z + b * x ^ 2 * z ^ 2) * hQ + (-a ^ 3 * b ^ 2 * e ^ 2 * x * z ^ 3 - a ^ 3 * c ^ 2 * e ^ 2 * z ^ 4 - a ^ 3 * c * e ^ 3 * y * z ^ 3 - a ^ 3 * c * e ^ 3 * z ^ 4 - a ^ 3 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 3 * e ^ 4 * y * z ^ 3 - a ^ 2 * b ^ 2 * e ^ 2 * x ^ 3 * z + a ^ 2 * b * c ^ 2 * e * x * z ^ 3 + a ^ 2 * b * c * e ^ 2 * x * y * z ^ 2 + a ^ 2 * b * c * e ^ 2 * x * z ^ 3 + a ^ 2 * b * e ^ 3 * x * y ^ 2 * z + a ^ 2 * b * e ^ 3 * x * y * z ^ 2 + a ^ 2 * b * e ^ 3 * x * z ^ 3 - a ^ 2 * c ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * b ^ 3 * c * x * y * z ^ 2 + a * b ^ 3 * c * x * z ^ 3 + a * b ^ 3 * e * x * y ^ 2 * z + a * b ^ 3 * e * x * y * z ^ 2 + a * b ^ 3 * e * x * z ^ 3 + a * b ^ 2 * c ^ 2 * x ^ 2 * z ^ 2 + a * b ^ 2 * c * e * x ^ 2 * y * z + 2 * a * b ^ 2 * c * e * x ^ 2 * z ^ 2 + a * b ^ 2 * e ^ 2 * x ^ 2 * y ^ 2 + a * b ^ 2 * e ^ 2 * x ^ 2 * y * z + a * b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * b * c ^ 3 * y * z ^ 3 + a * b * c ^ 2 * e * x ^ 3 * z + a * b * c ^ 2 * e * y ^ 2 * z ^ 2 + a * b * c ^ 2 * e * z ^ 4 + a * b * c * e ^ 2 * x ^ 3 * y + a * b * c * e ^ 2 * x ^ 3 * z + a * b * c * e ^ 2 * y ^ 3 * z + a * b * c * e ^ 2 * y * z ^ 3 + a * b * c * e ^ 2 * z ^ 4 + a * b * e ^ 3 * y ^ 3 * z + a * c ^ 3 * e * x * y * z ^ 2 + a * c ^ 2 * e ^ 2 * x * y ^ 2 * z + a * c * e ^ 3 * x * y ^ 3 - a * c * e ^ 3 * x * y * z ^ 2 + a * c * e ^ 3 * x * z ^ 3 + b ^ 4 * x ^ 2 * y ^ 2 + b ^ 4 * x ^ 2 * y * z + b ^ 4 * x ^ 2 * z ^ 2 + b ^ 3 * c * x ^ 3 * y + b ^ 3 * c * x ^ 3 * z + b ^ 2 * c ^ 2 * x ^ 4 + b ^ 2 * c * e * x ^ 4 + b ^ 2 * c * e * x * y ^ 3 - b ^ 2 * c * e * x * y ^ 2 * z + b ^ 2 * c * e * x * z ^ 3 + b * c ^ 3 * x ^ 2 * y * z - b * c * e ^ 2 * x ^ 2 * y * z - b * e ^ 3 * x ^ 2 * y * z - c ^ 3 * e * y ^ 2 * z ^ 2 + c ^ 3 * e * y * z ^ 3 - c ^ 2 * e ^ 2 * y ^ 3 * z + c ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - c * e ^ 3 * y * z ^ 3 - e ^ 4 * y ^ 2 * z ^ 2) * h₂


private theorem cubicAdd_equation_iff {R : Type u} [CommRing R] (a : R) (P : Fin 3 → R) :
    (equation a).Equation P ↔ P 1 ^ 2 * P 2 + P 1 * P 2 ^ 2 =
      P 0 ^ 3 + a * P 0 * P 2 ^ 2 := by
  simp only [equation_iff, equation, zero_mul, add_zero, zero_add, one_mul, sub_eq_zero]

private theorem cubicAdd_nonsingular {F : Type u} [Field F] [CharP F 2] (a : F)
    {P : Fin 3 → F} (hP : (equation a).Equation P) (hne : P ≠ 0) :
    (equation a).Nonsingular P := by
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero _ 2
  refine (nonsingular_iff P).mpr ⟨hP, ?_⟩
  by_cases hz : P 2 = 0
  · have hx := X_eq_zero_of_Z_eq_zero hP hz
    have hy : P 1 ≠ 0 := fun he => hne (triple_ext hx he hz)
    right
    right
    simpa only [equation, zero_mul, mul_zero, add_zero, sub_zero, h₂] using
      pow_ne_zero 2 hy
  · right
    left
    simpa only [equation, h₂, zero_mul, zero_add, one_mul] using pow_ne_zero 2 hz

private theorem cubicAdd_nonzero {F : Type u} [Field F] (a : F) {P : Fin 3 → F}
    (h : (equation a).Nonsingular P) : P ≠ 0 := by
  rintro rfl
  simpa [nonsingular_iff, Pi.zero_apply] using h

private theorem cubicAdd_cross {R : Type u} [CommRing R] [CharP R 2] (a : R)
    {P Q : Fin 3 → R} (hP : (equation a).Equation P) (hQ : (equation a).Equation Q)
    (i j : Fin 3) :
    qY a P Q i * qN a P Q j =
      qY            a P Q j * qN             a P Q i := by
  have hP' := (cubicAdd_equation_iff a P).mp hP
  have hQ' := (cubicAdd_equation_iff a Q).mp hQ
  have h01 := cubicAdd_cross_01 a _ _ _ _ _ _ hP' hQ'
  have h02 := cubicAdd_cross_02 a _ _ _ _ _ _ hP' hQ'
  have h12 := cubicAdd_cross_12 a _ _ _ _ _ _ hP' hQ'
  rw [fin3_def, fin3_def] at h01 h02 h12
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact h01
    | exact h02
    | exact h12
    | exact h01.symm
    | exact h02.symm
    | exact h12.symm

private theorem cubicAdd_equiv_from_cross {F : Type u} [Field F] {P Q : Fin 3 → F}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ i j, P i * Q j = P j * Q i) : P ≈ Q := by
  obtain ⟨i, hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra! e
    exact hP (funext e)
  have hqi : Q i ≠ 0 := by
    intro hq
    apply hQ
    funext j
    have hj := h i j
    rw [hq, mul_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left hi
  refine ⟨Units.mk0 (P i / Q i) (div_ne_zero hi hqi), ?_⟩
  funext j
  change P i / Q i * Q j = P j
  rw [div_mul_eq_mul_div, div_eq_iff hqi, h i j]

private def cubicAddFormula {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Bool → Fin 3 → R
  | false => qY a P Q
  | true => qN a P Q

private theorem cubicAddFormula_map {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (a : R) (P Q : Fin 3 → R) (b : Bool) (k : Fin 3) :
    f (cubicAddFormula a P Q b k) = cubicAddFormula (f a) (f ∘ P) (f ∘ Q) b k := by
  cases b <;> fin_cases k <;>
    simp [cubicAddFormula, qY, qN, zf, Function.comp_def]

private theorem cubicAddFormula_complete {F : Type u} [Field F] [CharP F 2] (a : F)
    {P Q : Fin 3 → F} (hP : (equation a).Nonsingular P) (hQ : (equation a).Nonsingular Q) :
    (∃ b, cubicAddFormula a P Q b ≠ 0) ∧
    ∀ b, cubicAddFormula a P Q b ≠ 0 →
      cubicAddFormula a P Q b ≈ (equation a).add P Q := by
  have h := nonsingular_add hP hQ
  by_cases he : P ≈ Q
  · rcases he with ⟨v, rfl⟩
    have hP' : (equation a).Equation (v • Q) := hP.1
    have hA : cubicAddFormula a (v • Q) Q false = 0 := by
      change qY a ((v : F) • Q) Q = 0
      have hs := addXYZ_smul (W' := equation a) Q Q (v : F) 1
      rw [one_smul, addXYZ_self] at hs
      rw [cubicAddFirst_eq, hs]
      ext i
      fin_cases i <;> simp [Pi.smul_apply, zf]
    have hD : (equation a).add (v • Q) Q = (v : F) ^ 4 • (equation a).dblXYZ Q := by
      change (equation a).add ((v : F) • Q) Q = _
      rw [add_of_equiv (smul_equiv Q v.isUnit), dblXYZ_smul]
    have hB : cubicAddFormula a (v • Q) Q true = (v : F) ^ 2 • (equation a).dblXYZ Q := by
      change qN a ((v : F) • Q) Q = _
      rw [cubicAddSecond_smul_left, cubicAddSecond_diagonal a Q hQ.1]
    have e : cubicAddFormula a (v • Q) Q true ≈ (equation a).add (v • Q) Q := by
      rw [hB, hD, smul_equiv_smul _ _ (v.isUnit.pow 2) (v.isUnit.pow 4)]
    refine ⟨⟨true, cubicAdd_nonzero a ((nonsingular_of_equiv e).mpr h)⟩, ?_⟩
    intro b hb
    cases b
    · exact (hb hA).elim
    · exact e
  · have hA : cubicAddFormula a P Q false = (equation a).add P Q := by
      change qY a P Q = _
      rw [cubicAddFirst_eq, add_of_not_equiv he]
    refine ⟨⟨false, hA ▸ cubicAdd_nonzero a h⟩, ?_⟩
    intro b hb
    cases b
    · rw [hA]
    · apply cubicAdd_equiv_from_cross hb (cubicAdd_nonzero a h)
      intro i j
      rw [← hA]
      change qN a P Q i * qY a P Q j =
        qN a P Q j * qY a P Q i
      simpa only [mul_comm] using cubicAdd_cross a hP.1 hQ.1 j i

end Addition

private theorem cubic_reduced {F : Type u} [Field F] (a : F) :
    IsReduced (qK          a) := by
  refine @IsReduced.of_openCover _ (zm a) ?_
  intro i
  change IsReduced (Spec (.of (qF a (qP i))))
  cases i
  · letI := zChart_isDomain a
    change IsReduced (Spec (.of (qF a 2)))
    infer_instance
  · change IsReduced (Spec (.of (qF a 1)))
    let A := qF a 1
    let r : A := qC a 1 2
    let B := Localization.Away r
    let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
    have hpre : cubicChartι a 1 ⁻¹ᵁ (cubicChartι a 2).opensRange =
        PrimeSpectrum.basicOpen r := by
      rw [zE]
      exact Proj.awayι_preimage_basicOpen (qD           a) (qM             a 1) (by decide)
        (qM             a 2) (by decide)
    let g := f ≫ cubicChartι a 1
    have h : Set.range g ⊆ Set.range (cubicChartι a 2) := by
      rintro _ ⟨x, rfl⟩
      change cubicChartι a 1 (f x) ∈ (cubicChartι a 2).opensRange
      change f x ∈ cubicChartι a 1 ⁻¹ᵁ (cubicChartι a 2).opensRange
      rw [hpre]
      change PrimeSpectrum.comap (algebraMap A B) x ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A))
      rw [← PrimeSpectrum.localization_away_comap_range B r]
      exact ⟨x, rfl⟩
    let l := IsOpenImmersion.lift (cubicChartι a 2) g h
    have hl : l ≫ cubicChartι a 2 = g := IsOpenImmersion.lift_fac _ _ h
    haveI : IsOpenImmersion f := by
      dsimp only [f]
      infer_instance
    haveI : IsOpenImmersion l := by
      dsimp only [l, g]
      infer_instance
    letI := zChart_isDomain a
    haveI : IsReduced (Spec (.of (qF a 2))) := inferInstance
    haveI : IsReduced (Spec (.of B)) := isReduced_of_isOpenImmersion l
    haveI : _root_.IsReduced B := (affine_isReduced_iff (.of B)).mp inferInstance
    have hreg : Function.Injective (algebraMap A B) :=
      IsLocalization.injective (M := Submonoid.powers r) B (by
        rintro _ ⟨n, rfl⟩
        exact pow_mem (yChart_z_regular a) n)
    letI : _root_.IsReduced A := isReduced_of_injective (algebraMap A B) hreg
    exact (affine_isReduced_iff (.of A)).mpr inferInstance

private theorem zZ {R : Type u} [CommRing R] (a : R) :
    GeometricallyReduced (qA             a) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI := cubic_reduced (φ.hom a)
  exact isReduced_of_isOpenImmersion (qs φ.hom a).isoPullback.inv

private theorem qg {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsReduced (qK          a) := by
  letI := zZ a
  letI := cubicSmooth a
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (qA a)

private theorem cubicInfinityChart_ker {R : Type u} [CommRing R] (a : R) :
    RingHom.ker (qI a) =
      Ideal.span {qC         a 1 0, qC         a 1 2} := by
  let J : Ideal (qF a 1) := Ideal.span {qC a 1 0, qC a 1 2}
  change RingHom.ker (qI a) = J
  have h₀ : qC         a 1 0 ∈ J := Ideal.subset_span (by simp)
  have h₂ : qC         a 1 2 ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · let q := Ideal.Quotient.mk J
    have he : q = (q.comp (qE              a 1)).comp (qI                 a) := by
      apply qu
      · intro x
        change q (qE a 1 x) =
          q (qE a 1 (qI a (qE a 1 x)))
        rw [zD]
      · intro i
        change q (qC a 1 i) = q (qE a 1 (qI a (qC a 1 i)))
        rw [zV]
        fin_cases i
        · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h₀
        · simp [zL]
        · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h₂
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    nth_rw 1 [he]
    simp only [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [RingHom.mem_ker, zV]

private theorem cubicInfinityChart_surjective {R : Type u} [CommRing R] (a : R) :
    Function.Surjective (qI a) :=
  fun r => ⟨qE a 1 r, zD a r⟩

private theorem cubicInfinityChart_maximal {F : Type u} [Field F] (a : F) :
    (RingHom.ker (qI a)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (cubicInfinityChart_surjective a)

private theorem cubicInfinityChart_local_maximal_principal {F : Type u} [Field F] (a : F) :
    let m := RingHom.ker (qI a)
    letI : m.IsPrime := RingHom.ker_isPrime _
    let A := Localization.AtPrime m
    IsLocalRing.maximalIdeal A =
      Ideal.span {algebraMap (qF             a 1) A (qC         a 1 0)} := by
  let m := RingHom.ker (qI a)
  letI : m.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime m
  let f := algebraMap (qF a 1) A
  let u := f (qC a 1 0)
  let z := f (qC a 1 2)
  let w := 1 + z - f (qE a 1 a) * u * z
  have he := congrArg f (zK a 1)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, zL, map_one,
    one_pow, one_mul] at he
  have hwz : w * z = u ^ 3 := by
    dsimp only [w, u, z]
    linear_combination he
  have hm : IsLocalRing.maximalIdeal A = m.map f := by
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal m A).symm
  have hz : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hm]
    apply Ideal.mem_map_of_mem
    change qC a 1 2 ∈ RingHom.ker (qI a)
    rw [cubicInfinityChart_ker]
    exact Ideal.subset_span (by simp)
  have hw : IsUnit w := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    have hr : z - f (qE a 1 a) * u * z ∈ IsLocalRing.maximalIdeal A :=
      Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hz)
    have H := Ideal.sub_mem _ h hr
    exact Ideal.one_notMem (IsLocalRing.maximalIdeal A) (by simpa [w, add_sub_assoc] using H)
  have hz' : z ∈ Ideal.span {u} := by
    rw [Ideal.mem_span_singleton]
    use (↑hw.unit⁻¹ : A) * u ^ 2
    calc
      z = (↑hw.unit⁻¹ : A) * (w * z) := by rw [← mul_assoc, hw.val_inv_mul, one_mul]
      _ = u * ((↑hw.unit⁻¹ : A) * u ^ 2) := by rw [hwz]; ring
  change IsLocalRing.maximalIdeal A = Ideal.span {u}
  rw [hm]
  change Ideal.map f (RingHom.ker (qI a)) = Ideal.span {u}
  rw [cubicInfinityChart_ker, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  exact le_antisymm (Ideal.span_le.mpr (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact hz'))
    (Ideal.span_mono (by simp [u]))

section

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

private abbrev zC {R : Type u} [CommRing R] (a : R) : Scheme :=
  pullback (qA a) (qA a)

private abbrev qh {R : Type u} [CommRing R] (a : R) :
    (zC a).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight (zm a) (zm a) (qA a) (qA a)

private abbrev qp {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) : Scheme :=
  pullback (cubicChartι a (qP i.1) ≫ qA a)
    (cubicChartι a (qP i.2) ≫ qA a)

private abbrev zA {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :=
  Γ(qp a i, ⊤)

private instance cubicSquareChart_affine {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :
    IsAffine (qp a i) :=
  inferInstanceAs (IsAffine (pullback (cubicChartι a (qP i.1) ≫ qA a)
    (cubicChartι a (qP i.2) ≫ qA a)))

private def zn {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    Spec (.of (zA a i)) ⟶
      Spec (.of (qF a (qP (if b then i.2 else i.1)))) :=
  (qp a i).isoSpec.inv ≫
    (by
      cases b
      · exact pullback.fst (cubicChartι a (qP i.1) ≫ qA a)
          (cubicChartι a (qP i.2) ≫ qA a)
      · exact pullback.snd (cubicChartι a (qP i.1) ≫ qA a)
          (cubicChartι a (qP i.2) ≫ qA a))

private def qT {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    qF a (qP (if b then i.2 else i.1)) →+* zA a i :=
  (Spec.preimage (zn a i b)).hom

private theorem zq {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    Spec.map (CommRingCat.ofHom (qT a i b)) = zn a i b :=
  Spec.map_preimage _

private def qi {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :
    R →+* zA a i :=
  (qT a i false).comp (qE a (qP i.1))

private theorem cubicSquareCoeff_eq {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    (qT                  a i b).comp (qE              a _) = qi               a i := by
  cases b
  · rfl
  · change (CommRingCat.ofHom ((qT a i true).comp
        (qE a (qP i.2)))).hom = (CommRingCat.ofHom (qi a i)).hom
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, zq, qi,
      CommRingCat.ofHom_comp, Spec.map_comp, zq, ← qm,
      ← qm]
    simp only [zn]
    rw [Category.assoc, Category.assoc, pullback.condition]

private def qd {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (b : Bool) (k : Fin 3) : zA a i :=
  qT a i b (qC a _ k)

private theorem cubicSquareCoords_one {R : Type u} [CommRing R] (a : R)
    (i : Bool × Bool) (b : Bool) :
    qd                a i b (qP         (if b then i.2 else i.1)) = 1 := by
  simp [qd, zL]

private theorem cubicSquareCoords_equation {R : Type u} [CommRing R] (a : R)
    (i : Bool × Bool) (b : Bool) :
    (Addition.equation (qi               a i a)).Equation (qd                a i b) := by
  apply (Addition.cubicAdd_equation_iff _ _).mpr
  have h := congrArg (qT a i b) (zK a
    (qP (if b then i.2 else i.1)))
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at h
  have hc := RingHom.congr_fun (cubicSquareCoeff_eq a i b) a
  change qT a i b (qE a _ a) = _ at hc
  change _ - _ - qT a i b (qE a _ a) * _ = 0 at h
  rw [hc] at h
  unfold qd
  linear_combination h

private def qL {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : zA a i :=
  Addition.cubicAddFormula (qi a i a)
    (qd a i false) (qd a i true) j.1 j.2

private theorem cubicSquare_eval {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) {F : Type u} [Field F] (f : zA a i →+* F) :
    letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
        congrArg (f.comp (qi a i)) (CharP.cast_eq_zero R 2))
    ((∃ j, f (qL a i j) ≠ 0) ∧
      ∀ j, f (qL a i j) ≠ 0 →
        (Addition.equation (f (qi a i a))).Nonsingular
          (fun k => f (qL                 a i (j.1,k)))) := by
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (f.comp (qi a i)) (CharP.cast_eq_zero R 2))
  have hs (b : Bool) :
      (Addition.equation (f (qi a i a))).Nonsingular
        (f ∘ qd                a i b) := by
    apply Addition.cubicAdd_nonsingular
    · apply (Addition.cubicAdd_equation_iff _ _).mpr
      have he := congrArg f ((Addition.cubicAdd_equation_iff _ _).mp
        (cubicSquareCoords_equation a i b))
      simpa [Function.comp_def, mul_assoc] using he
    · intro h
      have h' := congrFun h (qP (if b then i.2 else i.1))
      simp [Function.comp_def, cubicSquareCoords_one] at h'
  obtain ⟨⟨b, hb⟩, hgood⟩ := Addition.cubicAddFormula_complete _ (hs false) (hs true)
  have hmap (b : Bool) :
      (fun k => f (qL a i (b,k))) =
        Addition.cubicAddFormula (f (qi a i a))
          (f ∘ qd a i false) (f ∘ qd a i true) b :=
    funext fun k => Addition.cubicAddFormula_map f _ _ _ b k
  constructor
  · obtain ⟨k,hk⟩ : ∃ k, f (qL                 a i (b,k)) ≠ 0 := by
      by_contra! he
      exact hb ((hmap b).symm.trans (funext he))
    exact ⟨(b,k), hk⟩
  · intro j hj
    have hn : (fun k => f (qL a i (j.1,k))) ≠ 0 := fun h =>
      hj (congrFun h j.2)
    rw [hmap] at hn ⊢
    exact (nonsingular_of_equiv (hgood j.1 hn)).mpr (nonsingular_add (hs false) (hs true))

private theorem cubicSquareFormula_span {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) : Ideal.span (Set.range (qL                 a i)) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ h
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  obtain ⟨j,hj⟩ := (cubicSquare_eval a i (Ideal.Quotient.mk m)).1
  exact hj (Ideal.Quotient.eq_zero_iff_mem.mpr (hsm (Ideal.subset_span ⟨j,rfl⟩)))

end

open scoped MonoidalCategory

section

open Limits WeierstrassCurve.Projective CartesianMonoidalCategory
open scoped WeierstrassCurve.Projective

theorem cubicPoint_comp_chart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) (k : Fin 3) (hk : IsUnit (v k)) :
    qa v hv hgen =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.lift (S := Localization.Away (qB a k))
          (g := ze v hv) (qB a k)
          (by rwa [zM])).comp
          (algebraMap (qF             a k) (Localization.Away (qB         a k))))) ≫ cubicChartι a k := by
  let X := Spec (.of B)
  let t := qB a k
  let f := zH v hv
  let r := f t
  let G := Γ(X, ⊤)
  let j : G →+* B := (Scheme.ΓSpecIso (.of B)).hom.hom
  have hj : IsUnit (j r) := by
    change IsUnit ((Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom (ze v hv t)))
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, zM]
    exact hk
  let L : Localization.Away r →+* B := IsLocalization.Away.lift r (g := j) hj
  let m : qF a k →+* Localization.Away r :=
    (IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers r)
      (Localization.Away r) f (by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])).comp (algebraMap (qF a k) (Localization.Away t))
  have hm : L.comp m =
      (IsLocalization.Away.lift (S := Localization.Away t) (g := ze v hv) t
        (by rwa [zM             ])).comp (algebraMap (qF             a k) (Localization.Away (qB         a k))) := by
    dsimp only [m]
    rw [← RingHom.comp_assoc]
    congr 1
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    refine RingHom.ext fun (x : qU a) => ?_
    change L (IsLocalization.map (T := Submonoid.powers r) _ f _ (algebraMap _ _ x)) = _
    rw [IsLocalization.map_eq, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      IsLocalization.Away.lift_eq]
    change (Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom (ze v hv x)) = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  let specL := Spec.map (CommRingCat.ofHom L)
  have hl : specL ≫ Spec.map (CommRingCat.ofHom (algebraMap G (Localization.Away r))) =
      X.toSpecΓ := by
    have hcomp : (CommRingCat.ofHom (algebraMap G (Localization.Away r))) ≫
        CommRingCat.ofHom L = (Scheme.ΓSpecIso (.of B)).hom := by
      apply CommRingCat.hom_ext
      ext x
      exact IsLocalization.Away.lift_eq r hj x
    dsimp only [specL]
    rw [← Spec.map_comp, hcomp]
    exact SpecMap_ΓSpecIso_hom (.of B)
  have hlocal := Proj.fromOfGlobalSections_resLE (qD a) f
    (zh                       v hv hgen) (by decide : 0 < 1) (qM a k)
  let U : (Spec G).Opens := PrimeSpectrum.basicOpen r
  letI : IsIso X.toSpecΓ := by
    change IsIso (Spec (.of B)).toSpecΓ
    rw [← SpecMap_ΓSpecIso_hom]
    infer_instance
  let c : (X.basicOpen r).toScheme ⟶ Spec (.of (Localization.Away r)) :=
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen r)).inv ≫
      X.toSpecΓ ∣_ U ≫ (basicOpenIsoSpecAway r).hom
  letI : IsIso c := by
    dsimp only [c]
    infer_instance
  let b : X ⟶ (X.basicOpen r).toScheme := specL ≫ inv c
  have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap G (Localization.Away r))) =
      (X.basicOpen r).ι ≫ X.toSpecΓ := by
    dsimp only [c]
    rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
      ]
    erw [morphismRestrict_ι X.toSpecΓ U, Scheme.isoOfEq_inv, Scheme.homOfLE_ι_assoc]
  have hb : b ≫ (X.basicOpen r).ι = 𝟙 X := by
    apply (cancel_mono X.toSpecΓ).mp
    rw [Category.assoc, Category.id_comp, ← hc]
    dsimp only [b]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, hl]
  rw [← hm, CommRingCat.ofHom_comp, Spec.map_comp]
  have h := congrArg (fun z => z ≫ (Proj.basicOpen (qD a) t).ι) hlocal
  rw [Scheme.Hom.resLE_comp_ι] at h
  calc
    qa         v hv hgen = b ≫ ((X.basicOpen r).ι ≫ qa         v hv hgen) := by
      rw [← Category.assoc, hb, Category.id_comp]
    _ = b ≫ (c ≫ Spec.map (CommRingCat.ofHom m) ≫ cubicChartι a k) := by
      trans b ≫ (Proj.toBasicOpenOfGlobalSections (qD a) f rfl
          (by decide : 0 < 1) (qM a k) ≫ (Proj.basicOpen (qD a) t).ι)
      · exact congrArg (fun z => b ≫ z) h
      unfold Proj.toBasicOpenOfGlobalSections
      simp only [c, m, cubicChartι, Proj.awayι, Category.assoc]
      rfl
    _ = _ := by
      simp only [b, specL, Category.assoc, IsIso.inv_hom_id_assoc]

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

def qG {R : Type u} [CommRing R] (a : R) :
    WeierstrassCurve.Projective R := equation a

theorem qQ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (v : Fin 3 → B) :
    MvPolynomial.aeval v (cubic a) = 0 ↔
      (qG                 (algebraMap R B a)).Equation v := by
  rw [equation_iff]
  simp only [cubic, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, qG, equation, zero_mul, zero_add, add_zero, one_mul]
  constructor <;> intro h <;> linear_combination h

theorem zS {B : Type u} [CommRing B] (v : Fin 3 → B)
    (k : Fin 3) (hk : IsUnit (v k)) : Ideal.span (Set.range v) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk

noncomputable def cubicUnitChart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) : qF a k →+* B :=
  ((IsLocalization.Away.lift (S := Localization.Away (qB a k))
    (g := ze        v hv) (qB         a k) (by rwa [zM])).comp
    (algebraMap (qF a k) (Localization.Away (qB a k))))

theorem qb {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (x : R) :
    cubicUnitChart v hv k hk (qE              a k x) = algebraMap R B x := by
  unfold cubicUnitChart
  rw [RingHom.comp_apply]
  change (IsLocalization.Away.lift _ _) (Localization.mk
      (qV a x : qU a) 1) = algebraMap R B x
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v x

theorem qZ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (i : Fin 3) :
    cubicUnitChart v hv k hk (qC         a k i) = (↑hk.unit⁻¹ : B) * v i := by
  unfold cubicUnitChart
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  unfold qC HomogeneousLocalization.Away.isLocalizationElem
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [zM, zM, ← mul_assoc, hk.mul_val_inv, one_mul]

theorem cubicPoint_normalized {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : v k = 1) (hgen : Ideal.span (Set.range v) = ⊤) :
    qa v hv hgen =
      Spec.map (CommRingCat.ofHom (qk k v hk hv)) ≫ cubicChartι a k :=
  cubicPoint_comp_chart v hv hgen k (hk.symm ▸ isUnit_one)

theorem qc {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (hgen : Ideal.span (Set.range v) = ⊤) :
    qa v hv hgen =
      Spec.map (CommRingCat.ofHom (cubicUnitChart v hv k hk)) ≫ cubicChartι a k :=
  cubicPoint_comp_chart v hv hgen k hk

theorem cubicPoint_map {R B C : Type u}
    [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (f : B →+* C) (hf : f.comp (algebraMap R B) = algebraMap R C)
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (k : Fin 3) (hk : IsUnit (v k)) :
    ∃ hfv : MvPolynomial.aeval (f ∘ v) (cubic a) = 0,
      Spec.map (CommRingCat.ofHom f) ≫ qa v hv (zS v k hk) =
        qa         (f ∘ v) hfv (zS              _ k (hk.map f)) := by
  have hm : f.comp (MvPolynomial.aeval (R := R) v).toRingHom =
      (MvPolynomial.aeval (R := R) (f ∘ v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C]
      exact RingHom.congr_fun hf x
    · intro i
      simp
  have hfv : MvPolynomial.aeval (f ∘ v) (cubic a) = 0 :=
    (RingHom.congr_fun hm (cubic a)).symm.trans (by simp [hv])
  refine ⟨hfv, ?_⟩
  rw [qc v hv k hk, qc (f ∘ v) hfv k (hk.map f),
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply qu
  · intro x
    change f (cubicUnitChart v hv k hk (qE a k x)) =
      cubicUnitChart (f ∘ v) hfv k (hk.map f) (qE a k x)
    rw [qb, qb]
    exact RingHom.congr_fun hf x
  · intro i
    change f (cubicUnitChart v hv k hk (qC a k i)) =
      cubicUnitChart (f ∘ v) hfv k (hk.map f) (qC a k i)
    rw [qZ, qZ, map_mul]
    congr 1
    have hu : (hk.map f).unit = Units.map f hk.unit := Units.ext (by
      simp only [IsUnit.unit_spec, Units.coe_map, MonoidHom.coe_coe, Function.comp_apply])
    rw [hu]
    rfl

theorem cubicPoint_from_chart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (k : Fin 3) (f : qF a k →+* B)
    (hf : f.comp (qE a k) = algebraMap R B) :
    ∃ hv : MvPolynomial.aeval (fun i => f (qC a k i)) (cubic a) = 0,
      ∃ hk : f (qC a k k) = 1,
      Spec.map (CommRingCat.ofHom f) ≫ cubicChartι a k =
        qa (fun i => f (qC a k i)) hv
          (zS              _ k (hk.symm ▸ isUnit_one)) := by
  letI := (qE a k).toAlgebra
  have heval : f.comp (MvPolynomial.aeval (R := R) (qC a k)).toRingHom =
      (MvPolynomial.aeval (R := R) (fun i => f (qC         a k i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C]
      exact RingHom.congr_fun hf x
    · intro i
      simp
  have hv : MvPolynomial.aeval (fun i => f (qC         a k i)) (cubic a) = 0 := by
    change (MvPolynomial.aeval (R := R) (fun i => f (qC a k i))).toRingHom (cubic a) = 0
    rw [← RingHom.congr_fun heval (cubic a)]
    change f (MvPolynomial.aeval (qC a k) (cubic a)) = 0
    have hr : MvPolynomial.aeval (qC         a k) (cubic a) = 0 := by
      simpa only [cubic, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] using zK a k
    rw [hr, map_zero]
  have hk : f (qC         a k k) = 1 := by rw [zL, map_one]
  refine ⟨hv, hk, ?_⟩
  rw [cubicPoint_normalized _ hv k hk]
  congr 2
  apply CommRingCat.hom_ext
  apply qu
  · intro x
    change f (qE a k x) = qk k _ hk hv (qE a k x)
    exact (RingHom.congr_fun hf x).trans (qr k _ hk hv x).symm
  · intro i
    change f (qC a k i) = qk k _ hk hv (qC a k i)
    rw [zF]

theorem cubicPoint_field_repr {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (a : R) (p : Spec (.of F) ⟶ qK a)
    (hp : p ≫ qA a = Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ (v : Fin 3 → F) (hv : MvPolynomial.aeval v (cubic a) = 0)
      (hgen : Ideal.span (Set.range v) = ⊤), p = qa         v hv hgen := by
  let x : Spec (.of F) := default
  let i := (zm a).idx (p x)
  let k := qP i
  have h : Set.range p ⊆ Set.range (cubicChartι a k) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z x]
    exact (zm a).covers (p x)
  let q := IsOpenImmersion.lift (cubicChartι a k) p h
  have hq : q ≫ cubicChartι a k = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f, hf⟩ := Spec.map_surjective q
  have hh : f.hom.comp (qE              a k) = algebraMap R F := by
    have hs := congrArg (fun t => t ≫ qA a) hq
    rw [Category.assoc, ← hf, qm, ← Spec.map_comp, hp] at hs
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  obtain ⟨hv, hk, hrep⟩ := cubicPoint_from_chart a k f.hom hh
  rw [← hf] at hq
  exact ⟨_, hv, _, hq.symm.trans hrep⟩

theorem cubicPoint_field_equiv {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {a : R} {v w : Fin 3 → F} (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hw : MvPolynomial.aeval w (cubic a) = 0) (vg wg)
    : qa         v hv vg = qa         w hw wg ↔ v ≈ w := by
  have hne : ∃ k, v k ≠ 0 := by
    by_contra! h
    have e : v = 0 := funext h
    subst v
    have hr : Set.range (0 : Fin 3 → F) = {0} := by
      ext x
      simp [Set.mem_range, Pi.zero_apply]
    rw [hr, Ideal.span_singleton_zero] at vg
    exact bot_ne_top vg
  obtain ⟨k, hk⟩ := hne
  have invCoord (p : Fin 3 → F) (hp : IsUnit (p k)) :
      (↑hp.unit⁻¹ : F) = (p k)⁻¹ := by
    simpa only [IsUnit.unit_spec] using Units.val_inv_eq_inv_val hp.unit
  constructor
  · intro e
    have hwk : w k ≠ 0 := by
      have hp := congrArg (fun g => g ⁻¹ᵁ (cubicChartι a k).opensRange) e
      rw [zN, zN] at hp
      intro hz
      have htop : PrimeSpectrum.basicOpen (v k) = ⊤ := by
        ext p
        change v k ∉ p.asIdeal ↔ True
        exact iff_true_intro (fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hk.isUnit))
      rw [hz, PrimeSpectrum.basicOpen_zero, htop] at hp
      exact top_ne_bot hp
    rw [qc v hv k hk.isUnit, qc w hw k hwk.isUnit,
      cancel_mono] at e
    have he := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    apply (smul_equiv_smul v w hk.isUnit.unit⁻¹.isUnit hwk.isUnit.unit⁻¹.isUnit).mp
    refine Quotient.exact (congrArg Quotient.mk' (funext fun i => ?_))
    have hh := RingHom.congr_fun he (qC a k i)
    change cubicUnitChart v hv k hk.isUnit (qC a k i) =
      cubicUnitChart w hw k hwk.isUnit (qC a k i) at hh
    change (↑hk.isUnit.unit⁻¹ : F) * v i = (↑hwk.isUnit.unit⁻¹ : F) * w i
    simpa only [qZ] using hh
  · rintro ⟨u, rfl⟩
    have hwk : w k ≠ 0 := by
      intro h
      apply hk
      change (↑u : F) * w k = 0
      rw [h, mul_zero]
    rw [qc _ hv k hk.isUnit, qc w hw k hwk.isUnit]
    congr 2
    apply CommRingCat.hom_ext
    apply qu
    · intro x
      change cubicUnitChart (u • w) hv k hk.isUnit (qE a k x) =
        cubicUnitChart w hw k hwk.isUnit (qE a k x)
      rw [qb, qb]
    · intro i
      change cubicUnitChart (u • w) hv k hk.isUnit (qC a k i) =
        cubicUnitChart w hw k hwk.isUnit (qC a k i)
      rw [qZ, qZ, invCoord, invCoord]
      change ((↑u : F) * w k)⁻¹ * ((↑u : F) * w i) = (w k)⁻¹ * w i
      rw [mul_inv_rev]
      calc
        (w k)⁻¹ * (↑u : F)⁻¹ * (↑u * w i) =
            (w k)⁻¹ * ((↑u : F)⁻¹ * ↑u) * w i := by ring
        _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero u), mul_one]

theorem schemeGlue_of_fieldPoints {X Y S : Scheme.{u}} [IsReduced X]
    (s : X ⟶ S) (t : Y ⟶ S) [IsSeparated t]
    (cover : X.OpenCover) (localMap : ∀ i, cover.X i ⟶ Y)
    (preservesBase : ∀ i, localMap i ≫ t = cover.f i ≫ s)
    (agree : ∀ {F : Type u} [Field F] {i j}
      (p : Spec (.of F) ⟶ cover.X i) (q : Spec (.of F) ⟶ cover.X j),
      p ≫ cover.f i = q ≫ cover.f j → p ≫ localMap i = q ≫ localMap j) :
    ∃ M : X ⟶ Y, M ≫ t = s ∧ ∀ i, cover.f i ≫ M = localMap i := by
  have compat (i j : cover.I₀) :
      pullback.fst (cover.f i) (cover.f j) ≫ localMap i =
        pullback.snd (cover.f i) (cover.f j) ≫ localMap j := by
    let P := pullback (cover.f i) (cover.f j)
    let a : P ⟶ cover.X i := pullback.fst _ _
    let b : P ⟶ cover.X j := pullback.snd _ _
    have hab : a ≫ cover.f i = b ≫ cover.f j := pullback.condition
    letI : IsReduced (cover.X i) := isReduced_of_isOpenImmersion (cover.f i)
    haveI : IsOpenImmersion a := by dsimp only [a]; infer_instance
    letI : IsReduced P := isReduced_of_isOpenImmersion a
    change a ≫ localMap i = b ≫ localMap j
    apply ext_of_fromSpecResidueField_eq _ _ t Set.univ dense_univ
    · intro x _
      let z : Spec (.of (P.residueField x)) ⟶ P := P.fromSpecResidueField x
      have H : (z ≫ a) ≫ cover.f i = (z ≫ b) ≫ cover.f j := by
        rw [Category.assoc, hab, Category.assoc]
      exact (Category.assoc z a _).symm.trans
        ((agree (F := P.residueField x) (z ≫ a) (z ≫ b) H).trans
          (Category.assoc z b _))
    · simp only [Category.assoc, preservesBase]
      rw [← Category.assoc, hab, Category.assoc]
  let M := cover.glueMorphisms localMap compat
  have hM (i : cover.I₀) : cover.f i ≫ M = localMap i :=
    cover.ι_glueMorphisms localMap compat i
  refine ⟨M, ?_, hM⟩
  apply cover.hom_ext
  intro i
  rw [← Category.assoc, hM, preservesBase]

theorem schemeFieldPoint_lift {X : Scheme.{u}} (cover : X.OpenCover)
    {F : Type u} [Field F] (p : Spec (.of F) ⟶ X) :
    ∃ i : cover.I₀, ∃ q : Spec (.of F) ⟶ cover.X i, q ≫ cover.f i = p := by
  let x : Spec (.of F) := default
  let i := cover.idx (p x)
  have H : Set.range p ⊆ Set.range (cover.f i) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact cover.covers (p x)
  exact ⟨i, IsOpenImmersion.lift _ _ H, IsOpenImmersion.lift_fac _ _ H⟩

theorem zT {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) : IsReduced (zC          a) := by
  letI := zZ a
  letI := cubicSmooth a
  letI := qg a
  letI := LocallyOfFiniteType.isLocallyNoetherian (qA a)
  change IsReduced (pullback (qA a) (qA a))
  infer_instance

abbrev qn {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) := Localization.Away (qL a i j)

abbrev ql {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : zA a i →+* qn a i j := algebraMap _ _

def qX {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    R →+* qn a i j :=
  (ql a i j).comp (qi a i)

def zY {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) (k : Fin 3) : qn a i j :=
  ql a i j (qL a i (j.1, k))

theorem zb {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : IsUnit (zY a i j j.2) :=
  IsLocalization.Away.algebraMap_isUnit (qL a i j)

theorem eq_zero_of_residueFields {A : Type u} [CommRing A] [_root_.IsReduced A] (x : A)
    (h : ∀ p : PrimeSpectrum A, algebraMap A p.asIdeal.ResidueField x = 0) : x = 0 := by
  apply Ideal.mem_bot.mp
  rw [← (nilradical_eq_bot_iff.mpr (inferInstance : _root_.IsReduced A)), PrimeSpectrum.nilradical_eq_iInf,
    Ideal.mem_iInf]
  intro p
  rw [← Ideal.ker_algebraMap_residueField p.asIdeal, RingHom.mem_ker]
  exact h p

theorem zr {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CharP R 2] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    letI := (qX a i j).toAlgebra
    MvPolynomial.aeval (zY               a i j) (cubic a) = 0 := by
  letI := (qX a i j).toAlgebra
  letI := zT a
  let k : (qh a).I₀ := i
  letI : IsOpenImmersion ((qh a).f k) := (qh a).map_prop k
  have hred : IsReduced ((qh a).X k) :=
    isReduced_of_isOpenImmersion ((qh a).f k)
  haveI : IsReduced (qp a i) := hred
  haveI : _root_.IsReduced (zA a i) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (qp a i).isoSpec.inv)
  haveI : _root_.IsReduced (qn a i j) := inferInstance
  simp only [cubic, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]
  apply eq_zero_of_residueFields
  intro p
  let f : qn a i j →+* p.asIdeal.ResidueField := algebraMap _ _
  let g := f.comp (ql a i j)
  have hu : g (qL a i j) ≠ 0 :=
    ((zb a i j).map f).ne_zero
  have hsol := (cubicSquare_eval a i g).2 j hu
  have he := (Addition.cubicAdd_equation_iff _ _).mp hsol.1
  change f _ = _
  simp only [map_add, map_sub, map_mul, map_pow]
  change g (qL a i (j.1, 1)) ^ 2 * g (qL a i (j.1, 2)) +
    g (qL a i (j.1, 1)) * g (qL a i (j.1, 2)) ^ 2 -
      g (qL a i (j.1, 0)) ^ 3 -
        g (qi a i a) *
          (g (qL a i (j.1, 0)) * g (qL a i (j.1, 2)) ^ 2) = 0
  linear_combination he

theorem cubicPatch_span {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    Ideal.span (Set.range (zY a i j)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j.2, rfl⟩) (zb a i j)

def zu {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    Spec (.of (qn a i j)) ⟶ qK a :=
  letI := (qX a i j).toAlgebra
  qa (zY a i j) (zr a i j)
    (cubicPatch_span a i j)

def qO {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    (zC a).OpenCover :=
  (qh               a).bind fun i => by
    let ij : Bool × Bool := i
    letI : IsAffine ((qh a).X i) :=
      (inferInstance : IsAffine (qp a ij))
    let e := (qp a ij).isoSpec
    let E : Spec (.of (zA a ij)) ≅ (qh a).X i := e.symm
    letI : IsIso E.hom := E.isIso_hom
    exact ((Scheme.affineOpenCoverOfSpanRangeEqTop (qL a ij)
      (cubicSquareFormula_span a ij)).openCover).pushforwardIso (f := E.hom)

theorem zI {R F : Type u} [CommRing R] [CommRing F] [CharP R 2]
    (f : R →+* F) [Nontrivial F] : CharP F 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg f (CharP.cast_eq_zero R 2))

abbrev qJ {R : Type u} [CommRing R] (a : R) : Over (Spec (.of R)) :=
  Over.mk (qA a)

abbrev zO {R F : Type u} [CommRing R] [Field F] (f : R →+* F) :
    Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom f))

theorem zt {F : Type u} [Field F] {a : F} {v : Fin 3 → F}
    (h : (qG                 a).Nonsingular v) : v ≠ 0 := by
  rintro rfl
  exact (Y_ne_zero_of_Z_eq_zero h rfl) rfl

theorem qj {F : Type u} [Field F] (a : F) {v : Fin 3 → F}
    (h : (qG                 a).Nonsingular v) : Ideal.span (Set.range v) = ⊤ := by
  have hn : v ≠ 0 := zt h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hn (funext H)
  exact zS _ i hi.isUnit

def qq {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (v : Fin 3 → F) (h : (qG (f a)).Nonsingular v) :
    zO f ⟶ qJ a :=
  letI := f.toAlgebra
  Over.homMk (qa v ((qQ a v).mpr h.1) (qj _ h))
    (cubicPoint_structure _ _ _)

def qH {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (P : (qG (f a)).Point) : zO f ⟶ qJ a :=
  Quotient.hrecOn P.point
    (motive := fun q => (qG (f a)).NonsingularLift q → (zO f ⟶ qJ a))
    (fun v h => qq f a v h)
    (by
      intro v w e
      apply Function.hfunext (propext (nonsingular_of_equiv e))
      intro h h' _
      apply heq_of_eq
      apply Over.OverMorphism.ext
      letI := f.toAlgebra
      exact (cubicPoint_field_equiv (a := a)
        ((qQ a v).mpr h.1) ((qQ a w).mpr h'.1)
        (qj _ h) (qj _ h')).mpr e)
    P.nonsingular

theorem cubicFieldToHom_mk {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (v : Fin 3 → F) (h : (qG (f a)).Nonsingular v) :
    qH f a (Point.mk (point := ⟦v⟧) h) = qq f a v h := rfl

theorem qw {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R) :
    Function.Injective (qH              f a) := by
  rintro @⟨p, hp⟩ @⟨q, hq⟩ e
  revert e hp hq
  refine Quotient.inductionOn₂ p q ?_
  intro v w h k e
  apply Point.ext
  apply Quotient.sound
  letI := f.toAlgebra
  exact (cubicPoint_field_equiv (a := a)
    ((qQ a v).mpr h.1) ((qQ a w).mpr k.1)
    (qj _ h) (qj _ k)).mp (congrArg CommaMorphism.left e)

theorem qS {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) : Function.Surjective (qH              f a) := by
  letI := f.toAlgebra
  letI := zI f
  intro q
  obtain ⟨v, hv, hg, hq⟩ := cubicPoint_field_repr a q.left (Over.w q)
  have hc : (qG (f a)).Equation v := (qQ a v).mp hv
  have hn : v ≠ 0 := by
    intro H
    subst v
    have hr : Set.range (0 : Fin 3 → F) = {0} := by ext x; simp
    rw [hr, Ideal.span_singleton_zero] at hg
    exact bot_ne_top hg
  have hs : (qG (f a)).Nonsingular v :=
    Addition.cubicAdd_nonsingular (f a) hc hn
  refine ⟨Point.mk (point := ⟦v⟧) hs, ?_⟩
  apply Over.OverMorphism.ext
  exact hq.symm

def cubicFieldEquiv {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) :
    (qG (f a)).Point ≃ (zO f ⟶ qJ a) :=
  Equiv.ofBijective (qH f a) ⟨qw f a, qS f a⟩

theorem cubicField_ext {S X Y : Scheme.{u}} [IsReduced X] (Y' : Over S)
    [IsSeparated Y'.hom] (X' : Over S) (e : X'.left = X) (m n : X' ⟶ Y')
    (h : ∀ {F : Type u} [Field F] (f : Spec (.of F) ⟶ S)
      (p : Over.mk f ⟶ X'), p ≫ m = p ≫ n) : m = n := by
  subst X
  apply Over.OverMorphism.ext
  apply ext_of_fromSpecResidueField_eq _ _ Y'.hom Set.univ dense_univ
  · intro p _
    let q := X'.left.fromSpecResidueField p
    exact congrArg CommaMorphism.left (h (q ≫ X'.hom) (Over.homMk q rfl))
  · rw [Over.w, Over.w]

theorem cubicFieldToHom_zero {R F : Type u} [CommRing R] [Field F]
    (f : R →+* F) (a : R) :
    (qH              f a 0).left = Spec.map (CommRingCat.ofHom f) ≫ zg            a := by
  letI := f.toAlgebra
  let v : Fin 3 → F := ![0, 1, 0]
  have hk : v 1 = 1 := rfl
  have hv : MvPolynomial.aeval v (cubic a) = 0 :=
    (qQ a v).mpr ((nonsingularLift_zero (W' := qG (f a))).1)
  change qa v hv (zS v 1 (hk.symm ▸ isUnit_one)) = _
  rw [cubicPoint_normalized v hv 1 hk]
  change _ = Spec.map (CommRingCat.ofHom f) ≫
    Spec.map (CommRingCat.ofHom (qI a)) ≫ cubicChartι a 1
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply qu
  · intro x
    exact (qr 1 v hk hv x).trans (congrArg f (zD a x)).symm
  · intro i
    change qk 1 v hk hv (qC a 1 i) = f (qI a (qC a 1 i))
    rw [zF, zV]
    fin_cases i <;> simp [v]

theorem cubicPoint_change {R T F : Type u} [CommRing R] [CommRing T] [Field F]
    (f : R →+* T) (g : T →+* F) (a : R) (v : Fin 3 → F)
    (h : (qG (g (f a))).Nonsingular v) :
    (qq g (f a) v h).left ≫ zU f a =
      (qq            (g.comp f) a v h).left := by
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! H
    exact (zt h) (funext H)
  change @qa T F _ _ g.toAlgebra (f a) v ((@qQ T F _ _ g.toAlgebra (f a) v).mpr h.1) (qj _ h) ≫ zU f a =
    @qa R F _ _ (g.comp f).toAlgebra a v ((@qQ R F _ _ (g.comp f).toAlgebra a v).mpr h.1) (qj _ h)
  rw [qc _ _ k hk.isUnit, qc _ _ k hk.isUnit,
    Category.assoc, cubicChartMap_comm, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply qu
  · intro x
    change (@cubicUnitChart T F _ _ g.toAlgebra (f a) v _ k hk.isUnit)
      (qf f a k (qE a k x)) =
      (@cubicUnitChart R F _ _ (g.comp f).toAlgebra a v _ k hk.isUnit) (qE a k x)
    rw [zW, qb, qb]
    rfl
  · intro i
    change (@cubicUnitChart T F _ _ g.toAlgebra (f a) v _ k hk.isUnit)
      (qf f a k (qC a k i)) =
      (@cubicUnitChart R F _ _ (g.comp f).toAlgebra a v _ k hk.isUnit) (qC a k i)
    rw [zi, qZ, qZ]

theorem zl {R T F : Type u} [CommRing R] [CommRing T] [Field F]
    (f : R →+* T) (g : T →+* F) (a : R) (P : (qG (g (f a))).Point) :
    (qH g (f a) P).left ≫ zU f a =
      (qH              (g.comp f) a P).left := by
  rcases P with @⟨P, h⟩
  revert h
  refine Quotient.inductionOn P ?_
  intro v h
  exact cubicPoint_change f g a v h

def cubicSquareπ {R : Type u} [CommRing R] (a : R) : Bool → (zC a ⟶ qK a)
  | false => pullback.fst _ _
  | true => pullback.snd _ _

theorem cubicSquareπ_base {R : Type u} [CommRing R] (a : R) (b : Bool) :
    cubicSquareπ a b ≫ qA             a = cubicSquareπ a false ≫ qA             a := by
  cases b
  · rfl
  · exact pullback.condition.symm

theorem cubicPatchCover_f_proj {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) (b : Bool) :
    (qO a).f ⟨i, j⟩ ≫ cubicSquareπ a b =
      Spec.map (CommRingCat.ofHom ((ql a i j).comp (qT a i b))) ≫
        cubicChartι a (qP         (if b then i.2 else i.1)) := by
  change (Spec.map (CommRingCat.ofHom (ql a i j)) ≫
    (qp a i).isoSpec.inv ≫ (qh a).f i) ≫ cubicSquareπ a b = _
  have hproj : (qp a i).isoSpec.inv ≫
      (qh a).f i ≫ cubicSquareπ a b =
      zn              a i b ≫ cubicChartι a (qP         (if b then i.2 else i.1)) := by
    cases b <;>
      simp only [qh, Scheme.Pullback.openCoverOfLeftRight_f,
        cubicSquareπ, zn, Category.assoc] <;>
      erw [Scheme.Pullback.openCoverOfLeftRight_f] <;>
      simp only [pullback.map] <;>
      (first | erw [pullback.lift_fst] | erw [pullback.lift_snd]) <;> rfl
  have hc : Spec.map (CommRingCat.ofHom
      ((ql a i j).comp (qT a i b))) =
      Spec.map (CommRingCat.ofHom (ql a i j)) ≫
        Spec.map (CommRingCat.ofHom (qT a i b)) :=
    Spec.map_comp (CommRingCat.ofHom (qT a i b)) _
  rw [hc, zq a i b]
  calc
    _ = Spec.map (CommRingCat.ofHom (ql a i j)) ≫
      ((qp a i).isoSpec.inv ≫ (qh a).f i ≫ cubicSquareπ a b) :=
        Category.assoc _ _ _
    _ = _ := by rw [hproj, Category.assoc]

theorem cubicPatchCover_base {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    (qO a).f ⟨i,j⟩ ≫ cubicSquareπ a false ≫ qA a =
      Spec.map (CommRingCat.ofHom (qX              a i j)) := by
  let A := Spec (.of (qn a i j))
  let d : A ⟶ qK a := (qO a).f ⟨i,j⟩ ≫ cubicSquareπ a false
  let r : A ⟶ Spec (.of (qF a (qP i.1))) :=
    Spec.map (CommRingCat.ofHom ((ql a i j).comp (qT a i false)))
  let k := qP i.1
  have h : d = r ≫ cubicChartι a k := cubicPatchCover_f_proj a i j false
  have h' : r ≫ Spec.map (CommRingCat.ofHom (qE a k)) =
      Spec.map (CommRingCat.ofHom (qX a i j)) :=
    (Spec.map_comp (CommRingCat.ofHom (qE a k)) _).symm
  change _ = _
  exact (Category.assoc ((qO a).f ⟨i,j⟩) _ _).symm.trans
    ((congrArg (fun (x : A ⟶ qK a) => x ≫ qA a) h).trans
      ((Category.assoc r _ _).trans
        ((congrArg (fun (x : Spec (.of (qF a k)) ⟶ Spec (.of R)) => r ≫ x)
          (qm a k)).trans h')))

theorem cubicPatch_input {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) (b : Bool)
    (g : qn a i j →+* F) :
    let f := g.comp (qX a i j)
    ∃ h : (qG (f a)).Nonsingular
        (g ∘ ql a i j ∘ qd a i b),
      (qq f a _ h).left =
        Spec.map (CommRingCat.ofHom g) ≫ (qO              a).f ⟨i,j⟩ ≫ cubicSquareπ a b := by
  let f := g.comp (qX a i j)
  letI := f.toAlgebra
  letI := zI f
  let k := qP (if b then i.2 else i.1)
  let G := (g.comp (ql a i j)).comp (qT a i b)
  have hG : G.comp (qE              a k) = f := by
    dsimp only [G, f, qX, k]
    rw [RingHom.comp_assoc, cubicSquareCoeff_eq, ← RingHom.comp_assoc]
  obtain ⟨hv, hk, hrep⟩ := cubicPoint_from_chart a k G hG
  have hs : (qG                 (f a)).Nonsingular (fun l => G (qC         a k l)) := by
    apply Addition.cubicAdd_nonsingular
    · exact (qQ a _).mp hv
    · intro h
      have := congrFun h k
      change G (qC a k k) = 0 at this
      rw [hk] at this
      exact one_ne_zero this
  refine ⟨hs, ?_⟩
  change qa _ hv (qj _ hs) = _
  erw [cubicPatchCover_f_proj, ← Category.assoc, ← Spec.map_comp]
  exact hrep.symm

theorem cubicPatch_output {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (i : Bool × Bool) (j : Bool × Fin 3)
    (g : qn a i j →+* F) :
    let f := g.comp (qX a i j)
    letI := zI f
    ∃ (P Q : (qG (f a)).Point),
      (qH f a P).left =
        Spec.map (CommRingCat.ofHom g) ≫ (qO a).f ⟨i,j⟩ ≫ cubicSquareπ a false ∧
      (qH f a Q).left =
        Spec.map (CommRingCat.ofHom g) ≫ (qO a).f ⟨i,j⟩ ≫ cubicSquareπ a true ∧
      (qH f a (P + Q)).left =
        Spec.map (CommRingCat.ofHom g) ≫ zu              a i j := by
  let f := g.comp (qX a i j)
  letI := zI f
  let v := g ∘ ql a i j ∘ qd a i false
  let w := g ∘ ql a i j ∘ qd a i true
  obtain ⟨hv,hP⟩ := cubicPatch_input a i j false g
  obtain ⟨hw,hQ⟩ := cubicPatch_input a i j true g
  let P : (qG (f a)).Point := Point.mk (point := ⟦v⟧) hv
  let Q : (qG (f a)).Point := Point.mk (point := ⟦w⟧) hw
  refine ⟨P,Q,hP,hQ,?_⟩
  let G := g.comp (ql a i j)
  let z := g ∘ zY a i j
  have hFormula : z = Addition.cubicAddFormula (f a) v w j.1 := by
    funext k
    exact Addition.cubicAddFormula_map G _ _ _ j.1 k
  have hu : IsUnit (z j.2) := (zb a i j).map g
  have hn : z ≠ 0 := fun h => hu.ne_zero (congrFun h j.2)
  have he : z ≈ (qG                 (f a)).add v w := by
    rw [hFormula]
    exact (Addition.cubicAddFormula_complete _ hv hw).2 _ (hFormula ▸ hn)
  have hz : (qG (f a)).Nonsingular z :=
    (nonsingular_of_equiv he).mpr (nonsingular_add hv hw)
  have hsum : Point.mk (point := ⟦z⟧) hz = P + Q :=
    Point.ext (Quotient.sound he)
  rw [← hsum]
  letI : Algebra R (qn a i j) := (qX a i j).toAlgebra
  letI : Algebra R F := f.toAlgebra
  obtain ⟨_, hmap⟩ := cubicPoint_map g (show g.comp (qX a i j) = f from rfl)
    (zY a i j) (zr a i j) j.2
    (zb a i j)
  exact hmap.symm

theorem cubicPatch_at {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (i : (qO a).I₀)
    (p : Spec (.of F) ⟶ (qO a).X i) (f : R →+* F)
    (hp : p ≫ (qO a).f i ≫ cubicSquareπ a false ≫ qA a =
      Spec.map (CommRingCat.ofHom f)) :
    letI := zI f
    ∃ (P Q : (qG (f a)).Point),
      (qH f a P).left = p ≫ (qO a).f i ≫ cubicSquareπ a false ∧
      (qH f a Q).left = p ≫ (qO a).f i ≫ cubicSquareπ a true ∧
      (qH              f a (P + Q)).left = p ≫ zu              a i.1 i.2 := by
  rcases i with ⟨i,j⟩
  change Spec (.of F) ⟶ Spec (.of (qn a i j)) at p
  obtain ⟨g, rfl⟩ := Spec.map_surjective p
  have hf : g.hom.comp (qX              a i j) = f := by
    have hbase := cubicPatchCover_base a i j
    have hmaps : Spec.map (CommRingCat.ofHom ((g.hom).comp (qX a i j))) =
        Spec.map (CommRingCat.ofHom f) :=
      (Spec.map_comp (CommRingCat.ofHom (qX a i j)) g).trans
        ((congrArg (fun m => Spec.map g ≫ m) hbase).symm.trans hp)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmaps)
  subst f
  exact cubicPatch_output a i j g.hom

theorem zv {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    ∃ M : zC a ⟶ qK a,
      M ≫ qA a = cubicSquareπ a false ≫ qA a ∧
      ∀ i : (qO              a).I₀, (qO              a).f i ≫ M = zu              a i.1 i.2 := by
  letI := zT a
  letI := cubicProper a
  apply schemeGlue_of_fieldPoints _ _ (qO a) (fun i => zu a i.1 i.2)
  · rintro ⟨i,j⟩
    exact (@cubicPoint_structure R (qn a i j) _ _ (qX a i j).toAlgebra
      a _ _ _).trans (cubicPatchCover_base a i j).symm
  · intro F _ i j p q hpq
    let s := cubicSquareπ a false ≫ qA a
    obtain ⟨f, hf⟩ := Spec.map_surjective ((p ≫ (qO a).f i) ≫ s)
    have hp : p ≫ (qO              a).f i ≫ s = Spec.map f := by
      rw [hf, Category.assoc]
    have hq : q ≫ (qO              a).f j ≫ s = Spec.map f := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ s) hpq.symm).trans hf.symm)
    obtain ⟨P,Q,hP,hQ,hPQ⟩ := cubicPatch_at a i p f.hom hp
    obtain ⟨P',Q',hP',hQ',hPQ'⟩ := cubicPatch_at a j q f.hom hq
    have eq (b : Bool) :
        p ≫ (qO a).f i ≫ cubicSquareπ a b =
          q ≫ (qO              a).f j ≫ cubicSquareπ a b := by
      rw [← Category.assoc, hpq, Category.assoc]
    have eP : P = P' := qw _ _ (Over.OverMorphism.ext
      (hP.trans ((eq false).trans hP'.symm)))
    have eQ : Q = Q' := qw _ _ (Over.OverMorphism.ext
      (hQ.trans ((eq true).trans hQ'.symm)))
    rw [← hPQ, ← hPQ', eP, eQ]

def qo {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    qJ a ⊗ qJ a ⟶ qJ a :=
  Over.homMk (zv a).choose (zv a).choose_spec.1

theorem qy {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (f : R →+* F)
    (P Q : (qG (f a)).Point) :
    letI := zI f
    lift (qH f a P) (qH f a Q) ≫ qo a =
      qH              f a (P + Q) := by
  letI := zI f
  let t := lift (qH f a P) (qH f a Q)
  obtain ⟨i,q,hq⟩ := schemeFieldPoint_lift (qO a) t.left
  have hbase : q ≫ (qO a).f i ≫ cubicSquareπ a false ≫ qA a =
      Spec.map (CommRingCat.ofHom f) := by
    rw [← Category.assoc, hq]
    exact Over.w t
  obtain ⟨P',Q',hP',hQ',hPQ'⟩ := cubicPatch_at a i q f hbase
  have eP : P' = P := qw                  _ _ (Over.OverMorphism.ext (by
    rw [hP', ← Category.assoc, hq]
    exact congrArg CommaMorphism.left (lift_fst (qH f a P) (qH f a Q))))
  have eQ : Q' = Q := qw                  _ _ (Over.OverMorphism.ext (by
    rw [hQ', ← Category.assoc, hq]
    exact congrArg CommaMorphism.left (lift_snd (qH f a P) (qH f a Q))))
  subst P'
  subst Q'
  apply Over.OverMorphism.ext
  change t.left ≫ (zv a).choose = _
  rw [← hq, Category.assoc, (zv a).choose_spec.2, ← hPQ']

def zP {R : Type u} [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i => if i = 1 then MvPolynomial.X 1 + MvPolynomial.X 2 else MvPolynomial.X i

theorem cubicNegPoly_eq {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    zP           (cubic a) = cubic a := by
  have h₂ : (2 : MvPolynomial (Fin 3) R) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (MvPolynomial.C (σ := Fin 3)) (CharP.cast_eq_zero R 2)
  simp only [cubic, zP, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Fin.zero_ne_one, ↓reduceIte]
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h21, ↓reduceIte, if_true]
  rw [show algebraMap R (MvPolynomial (Fin 3) R) a = MvPolynomial.C a from rfl]
  linear_combination (MvPolynomial.X (R := R) 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 2 ^ 3) * h₂

def qe {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    qD a →+*ᵍ qD a where
  __ := Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp zP.toRingHom          ) (by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubicNegPoly_eq])
  map_mem {i} := by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨zP p, ?_, rfl⟩
    have h := (show p.IsHomogeneous i from hp).aeval
      (n := 1) (g := fun j => if j = (1 : Fin 3) then
        MvPolynomial.X (R := R) 1 + MvPolynomial.X 2 else MvPolynomial.X j) (by
          intro j
          split
          · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
          · exact MvPolynomial.isHomogeneous_X _ _)
    change (zP p).IsHomogeneous i
    simpa only [zP, one_mul] using h

theorem zB {R : Type u} [CommRing R] [CharP R 2] (a : R) (i : Fin 3) :
    qe a (qB a i) =
      if i = 1 then qB         a 1 + qB         a 2 else qB         a i := by
  change Ideal.Quotient.mk _ (zP (MvPolynomial.X i)) = _
  rw [zP, MvPolynomial.aeval_X]
  split <;> simp [qB]

theorem cubicNegRing_const {R : Type u} [CommRing R] [CharP R 2] (a x : R) :
    qe           a (qV             a x) = qV             a x := by
  change Ideal.Quotient.mk _ (zP (MvPolynomial.C x)) = _
  rw [zP, MvPolynomial.aeval_C]
  rfl

theorem zj {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    HomogeneousIdeal.irrelevant (qD a) ≤
      (HomogeneousIdeal.irrelevant (qD           a)).map (qe           a) := by
  let I := (HomogeneousIdeal.irrelevant (qD a)).map (qe a)
  have hc (i : Fin 3) : qe a (qB a i) ∈ I.toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (qM a i))
  have hc0 : qB         a 0 ∈ I.toIdeal := by simpa [zB] using hc 0
  have hc2 : qB         a 2 ∈ I.toIdeal := by simpa [zB] using hc 2
  have hc1 : qB         a 1 ∈ I.toIdeal := by
    have h := hc 1
    rw [zB, if_pos rfl] at h
    simpa only [add_sub_cancel_right] using I.toIdeal.sub_mem h hc2
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  rintro n hn x ⟨p,hp,rfl⟩
  let q : MvPolynomial (Fin 3) R →+* qU a := Ideal.Quotient.mk _
  change p ∈ I.toIdeal.comap q
  have hgen : MvPolynomial.idealOfVars (Fin 3) R ≤ I.toIdeal.comap q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change qB a i ∈ I.toIdeal
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  apply hgen
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) R), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have he := (show p.IsHomogeneous n from hp) (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one]
  change 1 ≤ d.weight 1
  rw [he]
  exact hn

def za {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    qK a ⟶ qK a :=
  Proj.map (qe a) (zj a)

theorem cubicNeg_base {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    za             a ≫ qA             a = qA             a := by
  let f := qe a
  let h := zj a
  apply (Proj.mapAffineOpenCover f h).openCover.hom_ext
  intro s
  change (i : ℕ+) × ↥(qD a i) at s
  let t : qU a := s.2.1
  have ht : t ∈ qD a s.1 := s.2.2
  have hn : 0 < (s.1 : ℕ) := s.1.2
  let U := Proj.awayι (qD a) (f t) (f.2 ht) hn
  let V := Proj.awayι (qD a) t ht hn
  let l := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f t))
  let p := Proj.toSpecZero (qD a)
  let q := Spec.map (CommRingCat.ofHom (qV a))
  change U ≫ Proj.map f h ≫ p ≫ q = U ≫ p ≫ q
  have hv : U ≫ Proj.map f h = l ≫ V := Proj.awayι_comp_map f h hn t ht
  have hu : U ≫ p = Spec.map (CommRingCat.ofHom (fromZeroRingHom (qD a) _)) :=
    Proj.awayι_toSpecZero _ _ _ hn
  have hv' : V ≫ p = Spec.map (CommRingCat.ofHom (fromZeroRingHom (qD a) _)) :=
    Proj.awayι_toSpecZero _ _ _ hn
  rw [← Category.assoc U, hv, Category.assoc l, ← Category.assoc V, hv',
    ← Category.assoc U, hu, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (HomogeneousLocalization.Away.map f t)
    (fromZeroRingHom _ _ (qV a x)) =
    fromZeroRingHom _ _ (qV a x)
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.Away.map f t (HomogeneousLocalization.mk _)).val =
    (HomogeneousLocalization.mk _).val
  unfold HomogeneousLocalization.Away.map
  rw [HomogeneousLocalization.map_mk]
  simp only [HomogeneousLocalization.val_mk]
  congr 1
  · exact cubicNegRing_const a x
  · apply Subtype.ext
    exact map_one f

def cubicNeg {R : Type u} [CommRing R] [CharP R 2] (a : R) : qJ a ⟶ qJ a :=
  Over.homMk (za a) (cubicNeg_base a)

theorem cubicNeg_chart {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    ∃ h : Submonoid.powers (qB a 2) ≤
        (Submonoid.powers (qB a 2)).comap (qe a),
      cubicChartι a 2 ≫ za a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (qe           a) h)) ≫ cubicChartι a 2 := by
  let f := qe a
  have hf : f (qB         a 2) = qB         a 2 := by
    simp [f, zB]
  have aux (t : qU a) (ht : f (qB a 2) = t)
      (hdeg : t ∈ qD a 1)
      (hpow : Submonoid.powers (qB a 2) ≤ (Submonoid.powers t).comap f) :
      Proj.awayι (qD           a) t hdeg (by decide) ≫ za a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hpow)) ≫ cubicChartι a 2 := by
    subst t
    exact Proj.awayι_comp_map f (zj a)
      (by decide : 0 < 1) (qB a 2) (qM a 2)
  have hpow : Submonoid.powers (qB         a 2) ≤ (Submonoid.powers (qB         a 2)).comap f := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by rw [map_pow, hf]⟩
  exact ⟨hpow, aux _ hf (qM a 2) hpow⟩

theorem cubicNeg_chart_const {R : Type u} [CommRing R] [CharP R 2] (a x : R)
    (h : Submonoid.powers (qB a 2) ≤
      (Submonoid.powers (qB a 2)).comap (qe a)) :
    HomogeneousLocalization.map (qe a) h (qE a 2 x) =
      qE              a 2 x := by
  unfold qE HomogeneousLocalization.fromZeroRingHom
  change HomogeneousLocalization.map (qe a) h
    (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, cubicNegRing_const]
  congr 1
  apply Subtype.ext
  exact map_one (qe a)

theorem cubicNeg_chart_ratio {R : Type u} [CommRing R] [CharP R 2] (a : R)
    (h : Submonoid.powers (qB a 2) ≤
      (Submonoid.powers (qB a 2)).comap (qe a)) (i : Fin 3) :
    HomogeneousLocalization.map (qe a) h (qC a 2 i) =
      if i = 1 then qC         a 2 1 + qC         a 2 2 else qC         a 2 i := by
  apply HomogeneousLocalization.val_injective
  split <;> rename_i hi
  · subst i
    unfold qC Away.isLocalizationElem Away.mk
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_add]
    simp only [HomogeneousLocalization.val_mk, Localization.add_mk_self, pow_one,
      map_pow, zB                , if_pos rfl, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  · unfold qC Away.isLocalizationElem Away.mk
    rw [HomogeneousLocalization.map_mk]
    simp only [HomogeneousLocalization.val_mk, map_pow, zB, hi,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

theorem cubicNeg_field {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) (P : (qG (f a)).Point) :
    qH              f a P ≫ cubicNeg a = qH              f a (-P) := by
  letI := zI f
  letI := f.toAlgebra
  rcases P with @⟨p,h⟩
  revert h
  refine Quotient.inductionOn p ?_
  intro v hv
  let W := qG (f a)
  let w := W.neg v
  have hw : W.Nonsingular w := nonsingular_neg hv
  have negcoords (i : Fin 3) :
      w i = if i = 1 then v 1 + v 2 else v i := by
    have hn (x : F) : -x = x := by
      have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination -x * h₂
    fin_cases i <;>
      simp [w, W, WeierstrassCurve.Projective.neg, negY, qG, equation,
        hn, sub_eq_add_neg]
  by_cases hz : v 2 = 0
  · let q : zO f ⟶ qJ a := qq f a v hv ≫ cubicNeg a
    obtain ⟨@⟨p',hp'⟩, hq⟩ := qS f a q
    revert hp' hq
    refine Quotient.inductionOn p' ?_
    intro v' hv' hq
    have e : (qq            f a v' hv').left = q.left := by
      exact congrArg CommaMorphism.left hq
    have he := congrArg (fun g => g ⁻¹ᵁ (cubicChartι a 2).opensRange) e
    change (qa v' ((qQ a _).mpr hv'.1) (qj _ hv')) ⁻¹ᵁ
        (cubicChartι a 2).opensRange =
      (qa v ((qQ a _).mpr hv.1) (qj _ hv) ≫
        za a) ⁻¹ᵁ (cubicChartι a 2).opensRange at he
    have hn : za a ⁻¹ᵁ (cubicChartι a 2).opensRange =
        (cubicChartι a 2).opensRange := by
      change Proj.map _ _ ⁻¹ᵁ (Proj.awayι _ _ _ _).opensRange =
        (Proj.awayι _ _ _ _).opensRange
      rw [Proj.opensRange_awayι, Proj.map_preimage_basicOpen, zB]
      rfl
    rw [Scheme.Hom.comp_preimage, hn, zN, zN, hz,
      PrimeSpectrum.basicOpen_zero] at he
    have hz' : v' 2 = 0 := by
      by_contra hne
      have hm : (default : PrimeSpectrum F) ∈ PrimeSpectrum.basicOpen (v' 2) := by
        change v' 2 ∉ (default : PrimeSpectrum F).asIdeal
        intro hmem
        exact (default : PrimeSpectrum F).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hmem (show v' 2 ≠ 0 from hne).isUnit)
      rw [he] at hm
      exact hm
    have hzero : Point.mk (point := ⟦v'⟧) hv' = (0 : W.Point) :=
      Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero hv' hz'))
    have hzero' : Point.mk (point := ⟦v⟧) hv = (0 : W.Point) :=
      Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero hv hz))
    change q = qH f a (-Point.mk (point := ⟦v⟧) hv)
    rw [← hq, hzero, hzero', neg_zero]
  · have hzw : w 2 = v 2 := by rw [negcoords]; rfl
    have hu : IsUnit (v 2) := (show v 2 ≠ 0 from hz).isUnit
    have huw : IsUnit (w 2) := hzw.symm ▸ hu
    apply Over.OverMorphism.ext
    change qa v ((qQ a _).mpr hv.1) (qj _ hv) ≫
        za a =
      qa w ((qQ a _).mpr hw.1) (qj _ hw)
    obtain ⟨h,he⟩ := cubicNeg_chart a
    rw [qc _ _ 2 hu, qc _ _ 2 huw,
      Category.assoc, he, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply qu
    · intro x
      change cubicUnitChart v _ 2 hu
        (HomogeneousLocalization.map (qe a) h (qE a 2 x)) =
        cubicUnitChart w _ 2 huw (qE a 2 x)
      rw [cubicNeg_chart_const, qb, qb]
    · intro i
      change cubicUnitChart v _ 2 hu
        (HomogeneousLocalization.map (qe a) h (qC a 2 i)) =
        cubicUnitChart w _ 2 huw (qC a 2 i)
      have hinv : (↑hu.unit⁻¹ : F) = (↑huw.unit⁻¹ : F) := by
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
          IsUnit.unit_spec, hzw]
      rw [cubicNeg_chart_ratio, qZ, ← hinv, negcoords]
      split
      · rw [map_add, qZ, qZ, mul_add]
      · rw [qZ]

def cubicOne {R : Type u} [CommRing R] (a : R) : 𝟙_ (Over (Spec (.of R))) ⟶ qJ a :=
  Over.homMk (zg a) (cubicInfinity_structure a)

theorem cubicOne_field {R F : Type u} [CommRing R] [Field F] (a : R) (f : R →+* F) :
    toUnit (zO        f) ≫ cubicOne a = qH              f a 0 := by
  apply Over.OverMorphism.ext
  exact (cubicFieldToHom_zero f a).symm

theorem zk {R : Type u} [CommRing R] (a : R)
    {X : Over (Spec (.of R))} [IsReduced X.left] (p q : X ⟶ qJ a)
    (h : ∀ {F : Type u} [Field F] (f : R →+* F) (s : zO f ⟶ X),
      s ≫ p = s ≫ q) : p = q := by
  letI : IsProper (qJ a).hom := cubicProper a
  refine cubicField_ext (Y := qK a) (qJ a) X rfl p q ?_
  intro F _ b s
  obtain ⟨f,rfl⟩ := Spec.map_surjective b
  exact h f.hom s

theorem cubicSquare_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsLocallyNoetherian (zC          a) := by
  letI := cubicSmooth a
  letI := LocallyOfFiniteType.isLocallyNoetherian (qA a)
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (qA a) (qA a))

theorem cubicTriple_reduced {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) : IsReduced (((qJ        a ⊗ qJ        a) ⊗ qJ        a).left) := by
  letI := zZ a
  letI := cubicSmooth a
  letI : IsReduced (zC a) := zT a
  letI : IsLocallyNoetherian (zC a) := cubicSquare_noetherian a
  change IsReduced (pullback (pullback.fst (qA a) (qA a) ≫ qA a) (qA a))
  infer_instance

theorem cubicMul_one_mul {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    cubicOne a ▷ qJ        a ≫ qo       a = (λ_ (qJ        a)).hom := by
  letI := qg a
  let e := (Over.forget _).mapIso (λ_ (qJ a))
  letI : IsIso e.hom := e.isIso_hom
  haveI : IsReduced ((𝟙_ (Over (Spec (.of R))) ⊗ qJ a).left) :=
    @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) (qg a)
  apply zk
  intro F _ f s
  obtain ⟨P,hP⟩ := qS f a (s ≫ snd _ _)
  have E : s = lift (toUnit (zO        f)) (qH              f a P) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact toUnit_unique _ _
    · rw [lift_snd, hP]
  rw [E]
  simp only [lift_whiskerRight_assoc, cubicOne_field, qy, zero_add,
    lift_leftUnitor_hom]

theorem cubicMul_mul_one {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    qJ        a ◁ cubicOne a ≫ qo       a = (ρ_ (qJ        a)).hom := by
  letI := qg a
  let e := (Over.forget _).mapIso (ρ_ (qJ a))
  letI : IsIso e.hom := e.isIso_hom
  haveI : IsReduced ((qJ a ⊗ 𝟙_ (Over (Spec (.of R)))).left) :=
    @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) (qg a)
  apply zk
  intro F _ f s
  obtain ⟨P,hP⟩ := qS f a (s ≫ fst _ _)
  have E : s = lift (qH              f a P) (toUnit (zO        f)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hP]
    · rw [lift_snd]
      exact toUnit_unique _ _
  rw [E]
  simp only [lift_whiskerLeft_assoc, cubicOne_field, qy, add_zero,
    lift_rightUnitor_hom]

theorem cubicMul_assoc {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    qo a ▷ qJ a ≫ qo a =
      (α_ (qJ        a) (qJ        a) (qJ        a)).hom ≫ qJ        a ◁ qo       a ≫ qo       a := by
  letI := cubicTriple_reduced a
  apply zk
  intro F _ f s
  obtain ⟨P,hP⟩ := qS f a (s ≫ fst _ _ ≫ fst _ _)
  obtain ⟨Q,hQ⟩ := qS f a (s ≫ fst _ _ ≫ snd _ _)
  obtain ⟨U,hU⟩ := qS f a (s ≫ snd _ _)
  have E : s = lift (lift (qH              f a P) (qH              f a Q)) (qH              f a U) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, hP, Category.assoc]
      · rw [lift_snd, hQ, Category.assoc]
    · rw [lift_snd, hU]
  rw [E]
  simp only [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc,
    qy, add_assoc]

theorem cubicMul_comm {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    (β_ (qJ        a) (qJ        a)).hom ≫ qo       a = qo       a := by
  letI := zT a
  haveI : IsReduced ((qJ a ⊗ qJ a).left) := ‹IsReduced (zC a)›
  apply zk
  intro F _ f s
  obtain ⟨P,hP⟩ := qS f a (s ≫ fst _ _)
  obtain ⟨Q,hQ⟩ := qS f a (s ≫ snd _ _)
  have E : s = lift (qH              f a P) (qH              f a Q) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hP]
    · rw [lift_snd, hQ]
  rw [E]
  simp only [lift_braiding_hom_assoc, qy, add_comm]

def cubicGroup {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    GrpObj (qJ a) where
  one := cubicOne a
  mul := qo a
  one_mul := cubicMul_one_mul a
  mul_one := cubicMul_mul_one a
  mul_assoc := cubicMul_assoc a
  inv := cubicNeg a
  left_inv := by
    letI := qg a
    haveI : IsReduced (qJ a).left := ‹IsReduced (qK a)›
    apply zk
    intro F _ f s
    obtain ⟨P,hP⟩ := qS f a s
    rw [← hP]
    simp only [comp_lift_assoc, Category.comp_id, cubicNeg_field, qy,
      neg_add_cancel, comp_toUnit_assoc, cubicOne_field]
  right_inv := by
    letI := qg a
    haveI : IsReduced (qJ a).left := ‹IsReduced (qK a)›
    apply zk
    intro F _ f s
    obtain ⟨P,hP⟩ := qS f a s
    rw [← hP]
    simp only [comp_lift_assoc, Category.comp_id, cubicNeg_field, qy,
      add_neg_cancel, comp_toUnit_assoc, cubicOne_field]

def qt {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
    (a : R) : CommGrp (Over (Spec (.of R))) :=
  letI := cubicGroup a
  letI : IsCommMonObj (qJ a) := ⟨cubicMul_comm a⟩
  ⟨qJ a⟩

theorem zs {F : Type u} [Field F] [CharP F 2] (a x y : F)
    (h : (qG a).Nonsingular ![x,y,1]) :
    let P : (qG a).Point := Point.mk (point := ⟦![x,y,1]⟧) h
    P + P = -P ↔ x ^ 4 + x = a ^ 2 := by
  intro P
  let W := qG a
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hn (r : F) : -r = r := by linear_combination -r * h₂
  have eqn : y ^ 2 + y = x ^ 3 + a * x := by
    simpa using (Addition.cubicAdd_equation_iff a ![x,y,1]).mp h.1
  have hd : (P + P).point = ⟦![x ^ 4 + a ^ 2, y ^ 4 + a * x ^ 4 + a ^ 3 + 1, 1]⟧ := by
    rw [Point.add_point]
    change ⟦W.add ![x,y,1] ![x,y,1]⟧ = _
    rw [WeierstrassCurve.Projective.add_self]
    change ⟦(Addition.equation a).dblXYZ ![x,y,1]⟧ = _
    rw [← Addition.cubicAddSecond_diagonal _ _ h.1]
    have eqn' : y ^ 2 * 1 + y * 1 ^ 2 = x ^ 3 + a * x * 1 ^ 2 := by simpa using eqn
    rw [Addition.cubicAddSecond_diagonal_explicit _ _ _ _ eqn']
    simp
  have hh : (-P).point = ⟦![x,y+1,1]⟧ := by
    rw [Point.neg_point]
    change ⟦W.neg ![x,y,1]⟧ = _
    simp [WeierstrassCurve.Projective.neg, negY_eq, W, qG, equation,
      sub_eq_add_neg, hn]
  constructor
  · intro H
    have he := congrArg Point.point H
    rw [hd, hh] at he
    obtain ⟨u, hu⟩ := Quotient.exact he
    have h₁ : (u : F) = 1 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu (2 : Fin 3)
    have hx : x ^ 4 + a ^ 2 = x := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, h₁] using (congrFun hu (0 : Fin 3)).symm
    linear_combination hx - a ^ 2 * h₂ + x * h₂
  · intro hx
    have hx' : x ^ 4 = x + a ^ 2 := by linear_combination hx - x * h₂
    have hy₁ : y ^ 4 + y = (x ^ 3 + a * x) ^ 2 + (x ^ 3 + a * x) := by
      linear_combination (y ^ 2 + y + x ^ 3 + a * x + 1) * eqn - (y ^ 3 + y ^ 2) * h₂
    have hy₂ : (x ^ 3 + a * x) ^ 2 + (x ^ 3 + a * x) = a * x ^ 4 + a ^ 3 := by
      linear_combination (x ^ 2 - a) * hx' + (x ^ 3 + a ^ 2 * x ^ 2 + a * x ^ 4 - a ^ 3) * h₂
    have hy : y ^ 4 + a * x ^ 4 + a ^ 3 + 1 = y + 1 := by
      linear_combination hy₁ + hy₂ + (a*x^4+a^3-y) * h₂
    have hx'' : x ^ 4 + a ^ 2 = x := by linear_combination hx' + a ^ 2 * h₂
    apply Point.ext
    rw [hd, hh, hx'', hy]

end

section

open Limits WeierstrassCurve.Projective CartesianMonoidalCategory
open scoped WeierstrassCurve.Projective MonObj GrpObj

section
variable {R T : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
  [CommRing T] [IsDomain T] [IsNoetherianRing T] [CharP T 2]
  (f : R →+* T) (a : R)

def qx : zC (f a) ⟶ zC a :=
  pullback.lift (pullback.fst _ _ ≫ zU       f a) (pullback.snd _ _ ≫ zU       f a) (by
    simp only [Category.assoc, (qs f a).w, pullback.condition_assoc])

theorem cubicMul_change :
    (qo       (f a)).left ≫ zU       f a = qx             f a ≫ (qo       a).left := by
  letI : IsReduced (qJ (f a) ⊗ qJ (f a)).left := zT (f a)
  letI : IsProper (qA a) := cubicProper a
  apply ext_of_fromSpecResidueField_eq _ _ (qA a) Set.univ dense_univ
  · intro s _
    let p := (zC (f a)).fromSpecResidueField s
    obtain ⟨g,hg⟩ := Spec.map_surjective
      (p ≫ (qJ (f a) ⊗ qJ (f a)).hom)
    let q : zO g.hom ⟶ qJ (f a) ⊗ qJ (f a) := Over.homMk p hg.symm
    obtain ⟨P,hP⟩ := qS g.hom (f a) (q ≫ fst _ _)
    obtain ⟨Q,hQ⟩ := qS g.hom (f a) (q ≫ snd _ _)
    have hq : q = lift (qH              g.hom (f a) P) (qH              g.hom (f a) Q) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, hP]
      · rw [lift_snd, hQ]
    have e :
        q.left ≫ qx f a =
          (lift (qH              (g.hom.comp f) a P) (qH              (g.hom.comp f) a Q)).left := by
      apply pullback.hom_ext
      · change _ = _ ≫ (fst (qJ a) (qJ a)).left
        rw [← Over.comp_left, lift_fst]
        rw [Category.assoc, qx, pullback.lift_fst, ← Category.assoc]
        change (q ≫ fst _ _).left ≫ zU f a = _
        rw [← hP, zl]
      · change _ = _ ≫ (snd (qJ a) (qJ a)).left
        rw [← Over.comp_left, lift_snd]
        rw [Category.assoc, qx, pullback.lift_snd, ← Category.assoc]
        change (q ≫ snd _ _).left ≫ zU f a = _
        rw [← hQ, zl]
    change q.left ≫ (qo (f a)).left ≫ zU f a =
      q.left ≫ qx f a ≫ (qo a).left
    conv_lhs =>
      rw [← Category.assoc, ← Over.comp_left, hq, qy, zl]
    rw [← Category.assoc, e, ← Over.comp_left, qy]
  · have h := Over.w (qo (f a))
    have h' := Over.w (qo a)
    change (qo (f a)).left ≫ qA (f a) = _ at h
    change (qo a).left ≫ qA a = _ at h'
    rw [Category.assoc, Category.assoc, (qs f a).w, ← Category.assoc, h, h']
    change _ = qx f a ≫ pullback.fst _ _ ≫ qA a
    rw [qx, pullback.lift_fst_assoc, Category.assoc, (qs f a).w]
    rfl

end

section
open Functor

section
variable {R T : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
  [CommRing T] [IsDomain T] [IsNoetherianRing T] [CharP T 2]
  (f : R →+* T) (a : R)

set_option maxHeartbeats 1000000 in
theorem cubicCommGrp_change :
    Nonempty (((Over.pullback (Spec.map (CommRingCat.ofHom f))).mapCommGrp).obj
      (qt           a) ≅ qt           (f a)) := by
  let d := Spec.map (CommRingCat.ofHom f)
  let F := Over.pullback d
  let P := F.mapCommGrp.obj (qt a)
  let Q := qt (f a)
  let e : qJ (f a) ≅ F.obj (qJ a) := Over.isoMk (qs f a).isoPullback
    (IsPullback.isoPullback_hom_snd (qs f a))
  let eLeft : qK (f a) ⟶ pullback (qA a) d := e.hom.left
  let eTensor : zC (f a) ⟶
      pullback (pullback.snd (qA a) d) (pullback.snd (qA a) d) :=
    (e.hom ⊗ₘ e.hom).left
  let compare : pullback (pullback.snd (qA a) d) (pullback.snd (qA a) d) ⟶
      pullback (pullback.fst (qA a) (qA a) ≫ qA a) d :=
    (LaxMonoidal.μ F (qJ a) (qJ a)).left
  let mult : pullback (pullback.fst (qA a) (qA a) ≫ qA a) d ⟶
      pullback (qA a) d := (F.map (qo a)).left
  have e_fst : eLeft ≫ pullback.fst (qA a) d = zU f a :=
    IsPullback.isoPullback_hom_fst (qs f a)
  refine ⟨(CommGrp.mkIso (G := Q) (H := P) e ?_ ?_).symm⟩
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · let unitMap : Spec (.of T) ⟶ pullback (𝟙 (Spec (.of R))) d := (LaxMonoidal.ε F).left
      let newUnit : pullback (𝟙 (Spec (.of R))) d ⟶ pullback (qA a) d :=
        (F.map (cubicOne a)).left
      have hu : newUnit ≫ pullback.fst (qA a) d =
          pullback.fst (𝟙 (Spec (.of R))) d ≫ zg a := pullback.lift_fst _ _ _
      have hunit : unitMap ≫ pullback.fst (𝟙 (Spec (.of R))) d = d := by
        have hε : unitMap = inv (pullback.snd (𝟙 (Spec (.of R))) d) := Over.ε_pullback_left
        rw [hε, ← Category.comp_id (pullback.fst (𝟙 (Spec (.of R))) d),
          pullback.condition, IsIso.inv_hom_id_assoc]
      change (zg (f a) ≫ eLeft) ≫ pullback.fst (qA a) d =
        (unitMap ≫ newUnit) ≫ pullback.fst (qA a) d
      rw [Category.assoc, e_fst, Category.assoc, hu, ← Category.assoc, hunit]
      exact cubicInfinity_map f a
    · exact (Over.w (cubicOne (f a) ≫ e.hom)).trans (Over.w (η[P.X])).symm
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · let proj := pullback.fst
          (pullback.fst (qA a) (qA a) ≫ qA a) d
      have hmult : mult ≫ pullback.fst (qA             a) d = proj ≫ (qo       a).left := by
        exact pullback.lift_fst _ _ _
      have ht₁ : eTensor ≫ pullback.fst _ _ =
          pullback.fst (qA (f a)) (qA (f a)) ≫ eLeft :=
        Over.tensorHom_left_fst _ _ e.hom e.hom
      have ht₂ : eTensor ≫ pullback.snd _ _ =
          pullback.snd (qA (f a)) (qA (f a)) ≫ eLeft :=
        Over.tensorHom_left_snd _ _ e.hom e.hom
      have hc₁ : compare ≫ proj ≫ pullback.fst (qA a) (qA a) =
          pullback.fst _ _ ≫ pullback.fst (qA a) d :=
        Over.μ_pullback_left_fst_fst' _ _
      have hc₂ : compare ≫ proj ≫ pullback.snd (qA a) (qA a) =
          pullback.snd _ _ ≫ pullback.fst (qA a) d :=
        Over.μ_pullback_left_fst_snd' _ _
      have hs : eTensor ≫ compare ≫ proj = qx             f a := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, hc₁, ← Category.assoc, ht₁,
            Category.assoc, e_fst, qx, pullback.lift_fst]
        · rw [Category.assoc, Category.assoc, hc₂, ← Category.assoc, ht₂,
            Category.assoc, e_fst, qx, pullback.lift_snd]
      change ((qo (f a)).left ≫ eLeft) ≫ pullback.fst (qA a) d =
        (eTensor ≫ compare ≫ mult) ≫ pullback.fst (qA a) d
      rw [Category.assoc, e_fst, cubicMul_change, Category.assoc, Category.assoc, hmult]
      simpa only [Category.assoc] using congrArg (fun p => p ≫ (qo a).left) hs.symm
    · exact (Over.w (qo (f a) ≫ e.hom)).trans (Over.w ((e.hom ⊗ₘ e.hom) ≫ μ[P.X])).symm

end

end

section
open Polynomial

def CubicTorsion {F : Type u} [Field F] [CharP F 2] (a : F) :=
  {P : (qG a).Point // P + P = -P}

theorem cubicQuarticFinite {F : Type u} [Field F] (c : F) :
    Finite {x : F // x ^ 4 + x = c} := by
  let p : F[X] := X ^ 4 + X - C c
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 4) h
    simp [p, coeff_X_pow, coeff_X, coeff_C] at h'
  have hs : {x : F | x ^ 4 + x = c} = {x : F | IsRoot p x} := by
    ext x
    simp [p, IsRoot, sub_eq_zero]
  rw [show {x : F // x ^ 4 + x = c} = {x : F | x ^ 4 + x = c} from rfl, hs]
  exact finite_setOfPred_isRoot hp

theorem cubicQuadraticFinite {F : Type u} [Field F] (c : F) :
    Finite {y : F // y ^ 2 + y = c} := by
  let p : F[X] := X ^ 2 + X - C c
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 2) h
    simp [p, coeff_X_pow, coeff_X, coeff_C] at h'
  have hs : {y : F | y ^ 2 + y = c} = {y : F | IsRoot p y} := by
    ext x
    simp [p, IsRoot, sub_eq_zero]
  rw [show {y : F // y ^ 2 + y = c} = {y : F | y ^ 2 + y = c} from rfl, hs]
  exact finite_setOfPred_isRoot hp

theorem zR {F : Type u} [Field F] [CharP F 2] (a x y : F)
    (h : y ^ 2 + y = x ^ 3 + a * x) : (qG                 a).Nonsingular ![x,y,1] := by
  apply Addition.cubicAdd_nonsingular
  · apply (Addition.cubicAdd_equation_iff a _).mpr
    simpa using h
  · intro e
    exact one_ne_zero (congrFun e (2 : Fin 3))

theorem cubicAffine_exists {F : Type u} [Field F] [CharP F 2] [IsSepClosed F] (a : F) :
    ∃ (x y : F), x ^ 4 + x = a ^ 2 ∧ y ^ 2 + y = x ^ 3 + a * x := by
  obtain ⟨x,hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    2 4 (1 : F) 1 (-(a ^ 2)) (by decide) (by decide) one_ne_zero
  have hx' : x ^ 4 + x = a ^ 2 := by simpa [one_mul, ← sub_eq_add_neg, sub_eq_zero] using hx
  obtain ⟨y,hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    2 2 (1 : F) 1 (-(x ^ 3 + a * x)) (by decide) (by decide) one_ne_zero
  exact ⟨x, y, hx', by linear_combination hy⟩

theorem cubicTorsionFinite {F : Type u} [Field F] [CharP F 2] (a : F) :
    Finite (CubicTorsion a) := by
  let T := Σ x : {x : F // x ^ 4 + x = a ^ 2}, {y : F // y ^ 2 + y = x.val ^ 3 + a * x.val}
  letI : Finite {x : F // x ^ 4 + x = a ^ 2} := cubicQuarticFinite _
  letI (x : {x : F // x ^ 4 + x = a ^ 2}) :
      Finite {y : F // y ^ 2 + y = x.val ^ 3 + a * x.val} := cubicQuadraticFinite _
  let f : Option T → CubicTorsion a
    | none => ⟨0, by simp⟩
    | some ⟨x,y⟩ =>
      let h := zR a x.val y.val y.property
      ⟨Point.mk (point := ⟦![x.val,y.val,1]⟧) h, (zs a _ _ h).mpr x.property⟩
  apply Finite.of_surjective f
  intro U
  obtain ⟨P, ht⟩ := U
  rcases P with @⟨p,h⟩
  revert h ht
  refine Quotient.inductionOn p ?_
  intro v h ht
  by_cases hz : v 2 = 0
  · refine ⟨none, Subtype.ext ?_⟩
    exact (Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero h hz))).symm
  · let x := v 0 / v 2
    let y := v 1 / v 2
    have e : v ≈ ![x,y,1] := equiv_some_of_Z_ne_zero hz
    have h' := (nonsingular_of_equiv e).mp h
    have he : Point.mk (point := ⟦v⟧) h = Point.mk (point := ⟦![x,y,1]⟧) h' :=
      Point.ext (Quotient.sound e)
    rw [he] at ht
    have hx : x ^ 4 + x = a ^ 2 := (zs a x y h').mp ht
    have hy : y ^ 2 + y = x ^ 3 + a * x :=
      by simpa using (Addition.cubicAdd_equation_iff a ![x,y,1]).mp h'.1
    exact ⟨some ⟨⟨x,hx⟩,⟨y,hy⟩⟩, Subtype.ext he.symm⟩

end

def zG {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) (G : CommGrp C) :=
  {p : Z ⟶ G.X // CartesianMonoidalCategory.lift p p ≫ μ[G.X] = p ≫ ι[G.X]}

def torsionPrecomp {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {Z W : C} (f : Z ⟶ W) (G : CommGrp C) : zG W G → zG Z G :=
  fun p => ⟨f ≫ p.val, by
    rw [← comp_lift_assoc, p.property, Category.assoc]⟩

def torsionPostcomp {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) {G H : CommGrp C} (f : G ⟶ H) : zG            Z G → zG            Z H := by
  intro p
  let m : G.X ⟶ H.X := f.hom.hom.hom
  letI : IsMonHom m := f.hom.hom.isMonHom_hom
  refine ⟨p.val ≫ m, ?_⟩
  have hh : CartesianMonoidalCategory.lift (p.val ≫ m) (p.val ≫ m) = CartesianMonoidalCategory.lift p.val p.val ≫ (m ⊗ₘ m) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hh, Category.assoc, ← IsMonHom.mul_hom, ← Category.assoc, p.property,
    Category.assoc, GrpObj.inv_hom, Category.assoc]

theorem finiteTorsionIso {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) {G H : CommGrp C} (e : G ≅ H) [Finite (zG Z H)] :
    Finite (zG            Z G) := by
  apply Finite.of_injective (torsionPostcomp Z e.hom)
  intro p q h
  apply Subtype.ext
  let e' := (CommGrp.forget C).mapIso e
  apply (cancel_mono e'.hom).mp
  exact congrArg Subtype.val h

def cubicTorsionToScheme {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) :
    CubicTorsion (f a) → zG (zO f) (qt a) :=
  fun p => ⟨qH              f a p.val, by
    change CartesianMonoidalCategory.lift _ _ ≫ qo a = _ ≫ cubicNeg a
    rw [qy, cubicNeg_field, p.property]⟩

theorem cubicTorsionToScheme_surj {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) : Function.Surjective (cubicTorsionToScheme f a) := by
  intro p
  obtain ⟨Q, hQ⟩ := qS f a p.val
  have h := p.property
  change CartesianMonoidalCategory.lift _ _ ≫ qo a = _ ≫ cubicNeg a at h
  rw [← hQ, qy, cubicNeg_field] at h
  exact ⟨⟨Q, qw f a h⟩, Subtype.ext hQ⟩

theorem schemeTorsionFinite {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) :
    Finite (zG            (zO        f) (qt           a)) := by
  letI := cubicTorsionFinite (f a)
  exact Finite.of_surjective _ (cubicTorsionToScheme_surj f a)

def zp {K L : Type u} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : zO (algebraMap K L) ⟶ zO (algebraMap K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact σ.commutes x)

theorem cubicAffine_sigma {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP K 2]
    (a : K) (σ : L ≃ₐ[K] L) (x y : L)
    (h : (qG (algebraMap K L a)).Nonsingular ![x,y,1])
    (h' : (qG (algebraMap K L a)).Nonsingular ![σ x,σ y,1]) :
    zp σ ≫ qq (algebraMap K L) a ![x,y,1] h =
      qq            (algebraMap K L) a ![σ x,σ y,1] h' := by
  let f := algebraMap K L
  let v : Fin 3 → L := ![x,y,1]
  let v' : Fin 3 → L := ![σ x,σ y,1]
  have hv : MvPolynomial.aeval v (cubic a) = 0 := (@qQ _ _ _ _ f.toAlgebra a v).mpr h.1
  have hv' : MvPolynomial.aeval v' (cubic a) = 0 := (@qQ _ _ _ _ f.toAlgebra a v').mpr h'.1
  have hz : IsUnit (v 2) := isUnit_one
  have hz' : IsUnit (v' 2) := isUnit_one
  have hf : σ.toRingHom.comp f = f := by
    ext r
    exact σ.commutes r
  obtain ⟨hsv, he⟩ := @cubicPoint_map _ _ _ _ _ _ f.toAlgebra f.toAlgebra
    σ.toRingHom hf a v hv 2 hz
  have hcoords : σ.toRingHom ∘ v = v' := by
    funext i
    fin_cases i <;> simp [v, v']
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      @qa _ _ _ _ f.toAlgebra a v hv (zS v 2 hz) =
    @qa _ _ _ _ f.toAlgebra a v' hv' (zS v' 2 hz')
  rw [he]
  congr 1

theorem cubicAffine_x_inj {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (a : K) (x y x' y' : L)
    (h : (qG (f a)).Nonsingular ![x,y,1])
    (h' : (qG (f a)).Nonsingular ![x',y',1])
    (e : qq f a ![x,y,1] h = qq f a ![x',y',1] h') :
    x = x' := by
  have H : Point.mk (point := ⟦![x,y,1]⟧) h = Point.mk (point := ⟦![x',y',1]⟧) h' := by
    apply qw f a
    exact e
  have E := congrArg Point.point H
  obtain ⟨u, hu⟩ := Quotient.exact E
  have h₁ : (u : L) = 1 := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu (2 : Fin 3)
  simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, h₁] using (congrFun hu (0 : Fin 3)).symm

theorem noFiniteCubicCover {K : Type u} [Field K] [CharP K 2] (a : ℕ → K)
    (hsep : ∀ i j, i ≠ j → ∀ s : K, s ^ 4 + s ≠ (a i) ^ 2 - (a j) ^ 2)
    (n : ℕ) (reps : Fin n → CommGrp (Over (Spec (.of K))))
    (index : ℕ → Fin n) (iso : ∀ i, Nonempty (qt (a i) ≅ reps (index i))) :
    False := by
  let L := SeparableClosure K
  let f : K →+* L := algebraMap K L
  let Z := zO f
  let G := L ≃ₐ[K] L
  letI : CharP L 2 := zI f
  have hfixed (σ : G) (b : K) : σ (f b) = f b := σ.commutes b
  have hex (i : ℕ) : ∃ (x y : L), x ^ 4 + x = (f (a i)) ^ 2 ∧
      y ^ 2 + y = x ^ 3 + f (a i) * x := cubicAffine_exists (f (a i))
  choose x y hx hy using hex
  let ns (i : ℕ) := zR (f (a i)) (x i) (y i) (hy i)
  let P (i : ℕ) : zG Z (qt (a i)) :=
    cubicTorsionToScheme f (a i) ⟨Point.mk (point := ⟦![x i,y i,1]⟧) (ns i),
      (zs _ _ _ (ns i)).mpr (hx i)⟩
  let J := Set.range index
  let T (k : J) := zG Z (reps k.val)
  let e (i : ℕ) := (iso i).some
  letI (k : J) : Finite (T k) := by
    obtain ⟨i, hi⟩ := k.property
    letI := schemeTorsionFinite f (a i)
    exact finiteTorsionIso Z ((e i).trans (eqToIso (congrArg reps hi))).symm
  let ρ (σ : G) (k : J) : T k → T k := torsionPrecomp (zp σ) (reps k.val)
  let V := Set.range ρ
  have hcoordinate (i : ℕ) (σ τ : G) (hστ : ρ σ = ρ τ) : σ (x i) = τ (x i) := by
    let k : J := ⟨index i, ⟨i, rfl⟩⟩
    let e' := (CommGrp.forget _).mapIso (e i)
    let q : T k := torsionPostcomp Z (e i).hom (P i)
    have hq := congrArg (fun g : (k : J) → T k → T k => (g k q).val) hστ
    have hP : zp         σ ≫ (P i).val = zp         τ ≫ (P i).val := by
      apply (cancel_mono e'.hom).mp
      change zp σ ≫ ((P i).val ≫ e'.hom) =
        zp τ ≫ ((P i).val ≫ e'.hom) at hq
      exact (Category.assoc _ _ _).trans (hq.trans (Category.assoc _ _ _).symm)
    have hσ : (σ (y i)) ^ 2 + σ (y i) = (σ (x i)) ^ 3 + f (a i) * σ (x i) := by
      simpa only [map_add, map_pow, map_mul, hfixed σ (a i)] using congrArg σ (hy i)
    have hτ : (τ (y i)) ^ 2 + τ (y i) = (τ (x i)) ^ 3 + f (a i) * τ (x i) := by
      simpa only [map_add, map_pow, map_mul, hfixed τ (a i)] using congrArg τ (hy i)
    change zp σ ≫ qq f (a i) _ (ns i) =
      zp τ ≫ qq f (a i) _ (ns i) at hP
    rw [cubicAffine_sigma _ _ _ _ _ (zR _ _ _ hσ),
      cubicAffine_sigma _ _ _ _ _ (zR _ _ _ hτ)] at hP
    exact cubicAffine_x_inj _ _ _ _ _ _ _ _ hP
  let D := {d : L // d ^ 4 + d = 0}
  letI : Finite D := cubicQuarticFinite 0
  have hfour (s t : L) : (s - t) ^ 4 + (s - t) = (s ^ 4 + s) - (t ^ 4 + t) := by
    rw [show (s - t) ^ 4 = s ^ 4 - t ^ 4 by
      simpa only [show 2 ^ 2 = (4 : ℕ) by decide] using sub_pow_char_pow s t 2]
    ring
  have hroot (i : ℕ) (σ : G) : (σ (x i) - x i) ^ 4 + (σ (x i) - x i) = 0 := by
    have hσ : (σ (x i)) ^ 4 + σ (x i) = (f (a i)) ^ 2 := by
      simpa only [map_add, map_pow, hfixed σ (a i)] using congrArg σ (hx i)
    rw [hfour, hσ, hx, sub_self]
  let profile (i : ℕ) (w : V) : D :=
    let σ := w.property.choose
    ⟨σ (x i) - x i, hroot i σ⟩
  have hprofile (i : ℕ) (σ : G) : (profile i ⟨ρ σ, ⟨σ, rfl⟩⟩).val = σ (x i) - x i := by
    let w : V := ⟨ρ σ, ⟨σ, rfl⟩⟩
    change w.property.choose (x i) - x i = σ (x i) - x i
    rw [hcoordinate i _ _ w.property.choose_spec]
  have hinj : Function.Injective profile := by
    intro i j hij
    by_contra hne
    have hfix (σ : G) : σ (x i - x j) = x i - x j := by
      have h := congrArg (fun q : V → D => (q ⟨ρ σ, ⟨σ, rfl⟩⟩).val) hij
      rw [hprofile, hprofile] at h
      rw [map_sub]
      linear_combination h
    obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (k := K) (x i - x j)).mpr hfix)
    apply hsep i j hne s
    apply f.injective
    change f s = x i - x j at hs
    calc
      f (s ^ 4 + s) = (x i - x j) ^ 4 + (x i - x j) := by rw [map_add, map_pow, hs]
      _ = (x i ^ 4 + x i) - (x j ^ 4 + x j) := hfour _ _
      _ = f ((a i) ^ 2 - (a j) ^ 2) := by rw [hx, hx, map_sub, map_pow, map_pow]
  letI : Finite ℕ := Finite.of_injective profile hinj
  exact not_finite ℕ

private theorem cubicAbelian (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsAbelianScheme (qt a) :=
  ⟨cubicSmooth a, cubicProper a, cubic_geometricallyConnected a⟩

end

variable {F : Type u} [Field F] [Finite F]

private abbrev qR : Valuation (RatFunc F) ℤᵐ⁰ := RatFunc.inftyValuation F

private theorem infinityValuation_X_pow (n : ℕ) :
    qR                ((RatFunc.X : RatFunc F) ^ n) = exp (n : ℤ) := by
  simpa only [zpow_natCast] using RatFunc.inftyValuation.X_zpow F (n : ℤ)

private theorem odd_square_powers_distinct (i j : ℕ) (hij : i ≠ j) (s : RatFunc F) :
    s ^ 4 + s ≠ ((RatFunc.X : RatFunc F) ^ (2 * i + 1)) ^ 2 -
      (RatFunc.X ^ (2 * j + 1)) ^ 2 := by
  intro hs
  have hp (k : ℕ) : qR (((RatFunc.X : RatFunc F) ^ (2 * k + 1)) ^ 2) =
      exp ((4 * k + 2 : ℕ) : ℤ) := by
    rw [← pow_mul, infinityValuation_X_pow]
    congr 2
    omega
  have hadd : qR                (s ^ 4 + s) = exp ((4 * max i j + 2 : ℕ) : ℤ) := by
    rw [hs, sub_eq_add_neg]
    by_cases hlt : i < j
    · rw [qR.map_add_eq_of_lt_right, Valuation.map_neg, hp, max_eq_right hlt.le]
      rw [Valuation.map_neg, hp, hp, exp_lt_exp]
      omega
    · have hgt : j < i := by omega
      rw [qR.map_add_eq_of_lt_left, hp, max_eq_left hgt.le]
      rw [Valuation.map_neg, hp, hp, exp_lt_exp]
      omega
  have hpos : 1 < qR                (s ^ 4 + s) := by
    rw [hadd, ← exp_zero, exp_lt_exp]
    omega
  have hsv : 1 < qR                s := by
    by_contra! h
    exact (not_le_of_gt hpos) <| (qR.map_add _ _).trans
      (max_le (by rw [map_pow]; exact pow_le_one' h 4) h)
  have hs₀ : s ≠ 0 := by
    intro h
    simp [h] at hsv
  have hquartic : qR                (s ^ 4 + s) = (qR                s) ^ 4 := by
    rw [qR.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ hsv (by decide)
  have hm : qR s = exp s.intDegree := RatFunc.inftyValuation_of_nonzero F hs₀
  rw [hquartic, hm, ← exp_nsmul, exp_inj] at hadd
  change (4 : ℕ) • s.intDegree = ((4 * max i j + 2 : ℕ) : ℤ) at hadd
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hadd
  omega

private def infinity : Place (RatFunc F) := by
  letI : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass (qR (F := F)))) := inferInstance
  letI : (qR (F := F)).IsNontrivial := inferInstanceAs (RatFunc.inftyValuation F).IsNontrivial
  exact ⟨qR.valuationSubring, inferInstance⟩

private theorem contains_X_of_ne_infinity (v : Place (RatFunc F)) (hne : v ≠ infinity (F := F)) :
    (RatFunc.X : (RatFunc F)) ∈ v.val := by
  by_contra hx
  apply hne
  apply Subtype.ext
  let V := v.val
  let w := V.valuation
  have hwt : 1 < w RatFunc.X :=
    lt_of_not_ge (fun h ↦ hx ((V.valuation_le_one_iff _).mp h))
  change V = (qR (F := F)).valuationSubring
  ext r
  by_cases hr : r = 0
  · simp [hr]
  have hp := Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := w) F hwt (RatFunc.num_ne_zero hr)
  have hq := Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := w) F hwt r.denom_ne_zero
  have hrw : w r = w RatFunc.X ^ r.num.natDegree / w RatFunc.X ^ r.denom.natDegree := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀]
    exact congrArg₂ (· / ·) hp hq
  rw [← V.valuation_le_one_iff, qR.mem_valuationSubring_iff, hrw]
  change _ ↔ RatFunc.inftyValuation F r ≤ 1
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero F hr,
    ← exp_zero, exp_le_exp, RatFunc.intDegree, sub_nonpos]
  rw [div_le_one₀ (pow_pos (zero_lt_one.trans hwt) _), pow_le_pow_iff_right₀ hwt]
  exact_mod_cast Iff.rfl

private theorem noCover (F : Type u) [Field F] [Finite F] [CharP F 2] :
    ¬ ∃ (n : ℕ) (reps : Fin n → Varieties 1 ({infinity} : Finset (Place (RatFunc F)))),
      ∀ A : Varieties 1 ({infinity} : Finset (Place (RatFunc F))),
        ∃ i : Fin n, Nonempty ((reps i).val ≅ A.val) := by
  classical
  rintro ⟨n, reps, covers⟩
  let a (i : ℕ) : RatFunc F := RatFunc.X ^ (2 * i + 1)
  let family (i : ℕ) : Varieties 1 ({infinity} : Finset (Place (RatFunc F))) := by
    refine ⟨qt (a i), cubicAbelian _ _, ?_, ?_⟩
    · change topologicalKrullDim (qK (a i)) = 1
      exact cubic_dimension _
    · intro v hv
      letI : IsDiscreteValuationRing (↥v.val) := v.property
      letI : CharP (↥v.val) 2 := v.val.subtype.charP v.val.subtype_injective 2
      let x : v.val := ⟨RatFunc.X, contains_X_of_ne_infinity v (by simpa using hv)⟩
      refine ⟨qt (x ^ (2 * i + 1)), cubicAbelian _ _, ?_⟩
      have hx : v.val.subtype x = RatFunc.X := rfl
      have hpow : v.val.subtype (x ^ (2 * i + 1)) = a i := by
        rw [map_pow, hx]
      let Good (z : RatFunc F) : Prop :=
        Nonempty (((Over.pullback (Spec.map (CommRingCat.ofHom v.val.subtype))).mapCommGrp).obj
          (qt (x ^ (2 * i + 1))) ≅ qt z)
      change Good (a i)
      exact (congrArg Good hpow).mp (cubicCommGrp_change v.val.subtype (x ^ (2 * i + 1)))
  let index (i : ℕ) := (covers (family i)).choose
  have hi (i : ℕ) : Nonempty (qt (a i) ≅ (reps (index i)).val) :=
    (covers (family i)).choose_spec.map Iso.symm
  exact noFiniteCubicCover a odd_square_powers_distinct n (fun k => (reps k).val) index hi

end

end OMA.Mo466015

open OMA.Mo466015 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466015.main) := by
  classical
  intro H
  exact noCover (ULift (ZMod 2)) (H (ULift (ZMod 2)) (RatFunc (ULift (ZMod 2))) 1 {infinity})
