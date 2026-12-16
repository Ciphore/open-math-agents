import OMAStatements.S_mo_327225

/-
For every field k, every line bundle on the gluing of the two opposite
small resolutions along the inverse images of the punctured cone, and every
choice of frames on its four standard affine charts, consider the ratio of
the false-chart frame to the true-chart frame on each resolution's standard
overlap. For every choice of nonzero constants c₀, c₁ and natural numbers
m₀, m₁, n₀, n₁ such that the ratio on overlap t times the slope to the
power nₜ equals cₜ times the slope to the power mₜ, the signed exponent
differences satisfy (m₀ - n₀) + (m₁ - n₁) = 0 in the integers.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_327225
open LaurentPolynomial
open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

private theorem unibranch_of_normal_stalks (Y : Scheme.{u})
    (hD : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hN : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    GeometricallyUnibranch Y := by
  intro y
  let R := Y.presheaf.stalk y
  let K := AlgebraicClosure (Y.residueField y)
  letI : Algebra R K := ((algebraMap (Y.residueField y) K).comp (Y.residue y).hom).toAlgebra
  change ∃! _p : PrimeSpectrum (integralClosure R (FractionRing R) ⊗[R] K), True
  letI : IsDomain R := hD y
  letI : IsIntegrallyClosed R := hN y
  let e : integralClosure R (FractionRing R) ≃ₐ[R] R :=
    (Subalgebra.equivOfEq _ _ (IsIntegrallyClosed.integralClosure_eq_bot R _)).trans
      (Algebra.botEquivOfInjective (IsFractionRing.injective R (FractionRing R)))
  let E : integralClosure R (FractionRing R) ⊗[R] K ≃ₐ[R] K :=
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[R] K)).trans
      (Algebra.TensorProduct.lid R K)
  let eSpec := PrimeSpectrum.comapEquiv E.toRingEquiv
  exact ⟨eSpec.symm (IsLocalRing.closedPoint K), trivial, fun z _ =>
    eSpec.injective (Subsingleton.elim _ _)⟩

private theorem unibranch_of_normal_cover (Y : Scheme.{u}) (𝒰 : Y.OpenCover)
    (hD : ∀ i (z : 𝒰.X i), IsDomain ((𝒰.X i).presheaf.stalk z))
    (hN : ∀ i (z : 𝒰.X i), IsIntegrallyClosed ((𝒰.X i).presheaf.stalk z)) :
    GeometricallyUnibranch Y := by
  apply unibranch_of_normal_stalks
  · intro y
    obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
    letI := hD i z
    let e := (asIso ((𝒰.f i).stalkMap z)).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e.toRingHom
  · intro y
    obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
    letI := hN i z
    exact IsIntegrallyClosed.of_equiv
      (asIso ((𝒰.f i).stalkMap z)).commRingCatIsoToRingEquiv.symm

private theorem isAffine_of_fiber_in_affineOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (hy : IsClosed ({y} : Set Y)) (U : X.Opens) (hU : IsAffineOpen U)
    (h : ∀ x : f.fiber y, f.fiberι y x ∈ U) : IsAffine (f.fiber y) := by
  haveI : IsClosedImmersion (f.fiberι y) := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [f.range_fiberι]
    exact hy.preimage f.continuous
  have hr : Set.range (f.fiberι y) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h x
  let g := IsOpenImmersion.lift U.ι (f.fiberι y) hr
  haveI : IsClosedImmersion (g ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp g U.ι
  letI : IsAffine U.toScheme := hU
  exact isAffine_of_isAffineHom g

private theorem not_relativelyAmple_of_constant_nonvanishing
    {X Y : Scheme.{u}} (f : X ⟶ Y) (L : LineBundle X) (y : Y)
    (hy : IsClosed ({y} : Set Y)) (V : Y.Opens) (hV : IsAffineOpen V)
    (hyV : y ∈ V) (z : f.fiber y) (hNA : ¬ IsAffine (f.fiber y))
    (hconstant : ∀ (n : ℕ) (s : PowerSection L (f ⁻¹ᵁ V) n),
      f.fiberι y z ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X)) →
        ∀ w : f.fiber y,
          f.fiberι y w ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X))) :
    ¬ RelativelyAmple f L := by
  intro hL
  have hz : f.fiberι y z ∈ f ⁻¹ᵁ V := by
    have hz' : f.fiberι y z ∈ f ⁻¹' ({y} : Set Y) :=
      f.range_fiberι y ▸ Set.mem_range_self z
    change f (f.fiberι y z) ∈ V
    rwa [Set.mem_singleton_iff.mp hz']
  obtain ⟨n, _, s, U, hU, hzU, hEq⟩ := hL V hV _ hz
  apply hNA (isAffine_of_fiber_in_affineOpen f y hy U hU ?_)
  intro w
  rw [← SetLike.mem_coe, hEq]
  exact hconstant n s (hEq ▸ hzU) w

private theorem not_affine_of_proper_over_field {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [IrreducibleSpace X] [Nontrivial X] : ¬ IsAffine X := by
  intro h
  letI := h
  haveI : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  let y : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hy : f ⁻¹' {y} = (Set.univ : Set X) := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Subsingleton.elim (f x) y⟩
  have hd := f.isDiscrete_preimage_singleton y
  rw [hy] at hd
  have hs := hd.subsingleton_of_isPreirreducible (IrreducibleSpace.isIrreducible_univ X).2
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (hs (Set.mem_univ a) (Set.mem_univ b))

private theorem coeff_toLaurent_of_neg {k : Type*} [CommRing k]
    (p : Polynomial k) (i : ℤ) (hi : i < 0) : p.toLaurent.coeff i = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg n)) hi

private theorem coeff_toLaurent_of_nat {k : Type*} [CommRing k]
    (p : Polynomial k) (n : ℕ) : p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change (p.toFinsupp.coeff.mapDomain Nat.castEmbedding) (Nat.castEmbedding n) = p.coeff n
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective, Polynomial.toFinsupp_apply]

private theorem polynomial_transition_of_nonpositive {k : Type*} [CommRing k] [IsDomain k]
    (p q : Polynomial k) (c : k) (hc : c ≠ 0) (d : ℤ) (hd : d ≤ 0)
    (h : p.toLaurent = invert q.toLaurent * (C c * T d)) :
    p = Polynomial.C (p.coeff 0) ∧ q = Polynomial.C (q.coeff 0) := by
  have hcoeff (i : ℤ) : p.toLaurent.coeff i = q.toLaurent.coeff (d - i) * c := by
    rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul_single_apply, invert_apply]
    congr 2
    change -(i - d) = d - i
    omega
  refine ⟨Polynomial.ext (fun n => ?_), Polynomial.ext (fun n => ?_)⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Polynomial.coeff_C, if_neg (Nat.ne_of_gt hn), ← coeff_toLaurent_of_nat,
        hcoeff, coeff_toLaurent_of_neg _ _ (by omega), zero_mul]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hzero := hcoeff (d - n)
      have heq : d - (d - n) = (n : ℤ) := by omega
      rw [coeff_toLaurent_of_neg _ _ (by omega), heq, coeff_toLaurent_of_nat] at hzero
      rw [Polynomial.coeff_C, if_neg (Nat.ne_of_gt hn)]
      exact (mul_eq_zero.mp hzero.symm).resolve_right hc

private theorem laurent_unit_monomial {k : Type*} [CommRing k] [IsDomain k]
    (u : (LaurentPolynomial k)ˣ) :
    ∃ (c : k) (d : ℤ), IsUnit c ∧ (u : LaurentPolynomial k) = C c * T d := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (u : LaurentPolynomial k)
  obtain ⟨m, q, hq⟩ := exists_T_pow ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc
      _ = ((u : LaurentPolynomial k) * ↑(u⁻¹)) * (T (n : ℤ) * T (m : ℤ)) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨j, -, hj⟩ :=
    (dvd_prime_pow (Polynomial.prime_X (R := k)) (n+m)).mp ⟨q, hpq.symm⟩
  obtain ⟨a, ha⟩ := hj.symm
  obtain ⟨c, hc, heq⟩ := Polynomial.isUnit_iff.mp a.isUnit
  refine ⟨c, (j : ℤ) - n, hc, ?_⟩
  calc
    (u : LaurentPolynomial k) = p.toLaurent * T (-(n : ℤ)) := by
      rw [hp, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = C c * T ((j : ℤ) - n) := by
      rw [← ha, ← heq, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
        mul_comm (T (j : ℤ)), mul_T_assoc, sub_eq_add_neg]

private theorem opposite_transition_exponents {k : Type*} [CommRing k] [IsDomain k]
    (p q m n t : ℤ) (a b c d e : k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h₁ : (AddMonoidAlgebra.single (p, 0, 0) a : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) *
      AddMonoidAlgebra.single (m, m, 0) b = AddMonoidAlgebra.single (0, n, 0) c)
    (h₂ : (AddMonoidAlgebra.single (0, n, 0) c : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) *
      AddMonoidAlgebra.single (0, -q, q) d = AddMonoidAlgebra.single (0, 0, t) e) :
    p + q = 0 := by
  rw [AddMonoidAlgebra.single_mul_single] at h₁ h₂
  have key {g h : ℤ × ℤ × ℤ} {r s : k} (hr : r ≠ 0) (hs : s ≠ 0)
      (hEq : (AddMonoidAlgebra.single g r : AddMonoidAlgebra k (ℤ × ℤ × ℤ)) =
        AddMonoidAlgebra.single h s) : g = h := by
    have hSupport := congrArg (fun z : AddMonoidAlgebra k (ℤ × ℤ × ℤ) => z.coeff.support) hEq
    simpa [Finsupp.support_single _ hr, Finsupp.support_single _ hs] using hSupport
  have hx := key (mul_ne_zero ha hb) hc h₁
  have hy := key (mul_ne_zero hc hd) he h₂
  have e₀ := congrArg Prod.fst hx
  have e₁ := congrArg (fun g : ℤ × ℤ × ℤ => g.2.1) hx
  have e₂ := congrArg (fun g : ℤ × ℤ × ℤ => g.2.1) hy
  change p + m = 0 at e₀
  change 0 + m = n at e₁
  change n + -q = 0 at e₂
  omega

private def trivialLineBundle (X : Scheme.{u}) : LineBundle X where
  trivializingOpen _ := ⊤
  mem_trivializingOpen _ := by trivial
  transition _ _ := 1
  cocycle _ _ _ := by simp [restrictSection]

private theorem projective_of_proper_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [IsAffineHom f] : ProjectiveMorphism f := by
  refine ⟨inferInstance, trivialLineBundle X, ?_⟩
  intro V hV x hx
  let s : PowerSection (trivialLineBundle X) (f ⁻¹ᵁ V) 1 :=
    ⟨fun _ => 1, by
      intro i j
      change (X.presheaf.map _).hom 1 =
        ((X.presheaf.map _).hom 1) ^ 1 * (X.presheaf.map _).hom 1
      simp⟩
  have hBasic (i : X) : X.basicOpen (s.coeff i) = f ⁻¹ᵁ V := by
    change X.basicOpen (1 : Γ(X, f ⁻¹ᵁ V ⊓ ⊤)) = f ⁻¹ᵁ V
    rw [X.basicOpen_one, inf_top_eq]
  refine ⟨1, Nat.zero_lt_one, s, f ⁻¹ᵁ V, hV.preimage f, hx, ?_⟩
  ext z
  simp only [Set.mem_iUnion, hBasic]
  exact ⟨fun hz => ⟨z, hz⟩, fun ⟨_, hz⟩ => hz⟩

private theorem isIntegrallyClosed_eqLocus {A B : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    (f g : A →+* B) (hf : Function.Injective f) :
    IsIntegrallyClosed (f.eqLocus g) := by
  let R := f.eqLocus g
  let F := FractionRing R
  let K := FractionRing A
  let incl : R →+* K := (algebraMap A K).comp R.subtype
  have hincl : Function.Injective incl :=
    (IsFractionRing.injective A K).comp Subtype.val_injective
  let j : F →+* K := IsFractionRing.lift hincl
  have hj (x : R) : j (algebraMap R F x) = algebraMap A K x.val :=
    IsFractionRing.lift_algebraMap hincl x
  apply (isIntegrallyClosed_iff F).mpr
  intro x hx
  have hInt : IsIntegral A (j x) :=
    hx.map_of_comp_eq R.subtype j (RingHom.ext fun a => (hj a).symm)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hInt
  obtain ⟨r, s, hs, hxs⟩ := IsFractionRing.div_surjective R x
  have hs₀ : s.val ≠ 0 := by
    intro hs₀
    exact nonZeroDivisors.ne_zero hs (Subtype.ext hs₀)
  have hzr : z * s.val = r.val := by
    have eq := congrArg j hxs
    rw [map_div₀, hj, hj, ← hz] at eq
    apply IsFractionRing.injective A K
    rw [map_mul]
    have hsK : algebraMap A K s.val ≠ 0 := fun he =>
      hs₀ ((IsFractionRing.injective A K) (he.trans (map_zero (algebraMap A K)).symm))
    exact ((div_eq_iff hsK).mp eq).symm
  have hzR : z ∈ R := by
    change f z = g z
    apply mul_right_cancel₀ (show f s.val ≠ 0 from fun hz => hs₀ (hf (hz.trans (map_zero f).symm)))
    have hr' : f r.val = g r.val := r.property
    have hs' : f s.val = g s.val := s.property
    calc
      f z * f s.val = f r.val := by rw [← map_mul, hzr]
      _ = g r.val := hr'
      _ = g z * f s.val := by rw [hs', ← map_mul, hzr]
  exact ⟨⟨z, hzR⟩, j.injective ((hj ⟨z, hzR⟩).trans hz)⟩

private theorem spec_stalk_integrallyClosed (R : CommRingCat.{u}) [IsDomain R]
    [IsIntegrallyClosed R] (x : Spec R) : IsIntegrallyClosed ((Spec R).presheaf.stalk x) := by
  change PrimeSpectrum R at x
  letI : x.asIdeal.IsPrime := x.isPrime
  letI : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime x.asIdeal) x.asIdeal.primeCompl
      (fun a ha => by
        change a ∉ x.asIdeal at ha
        exact mem_nonZeroDivisors_of_ne_zero (fun he => ha (he ▸ x.asIdeal.zero_mem)))
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm

private abbrev ConeVars := Bool ⊕ Bool

private abbrev ze := ConeVars →₀ ℕ

private def rowWeight (m : ze) : ℕ := m (.inl false) + m (.inl true)

private def colWeight (m : ze) : ℕ := m (.inr false) + m (.inr true)

private def rowEmbedding : ze →+ (ze × ℕ) where
  toFun m := (m, rowWeight m)
  map_zero' := by simp [rowWeight]
  map_add' a b := by simp [rowWeight]; omega

private def colEmbedding : ze →+ (ze × ℕ) where
  toFun m := (m, colWeight m)
  map_zero' := by simp [colWeight]
  map_add' a b := by simp [colWeight]; omega

private abbrev rowMap (k : Type u) [Field k] :=
  AddMonoidAlgebra.mapDomainRingHom k rowEmbedding

private abbrev colMap (k : Type u) [Field k] :=
  AddMonoidAlgebra.mapDomainRingHom k colEmbedding

private abbrev qo (k : Type u) [Field k] := (rowMap k).eqLocus (colMap k)

private theorem coneRing_integrallyClosed (k : Type u) [Field k] :
    IsIntegrallyClosed (qo k) :=
  isIntegrallyClosed_eqLocus (A := MvPolynomial ConeVars k) (rowMap k) (colMap k)
    (AddMonoidAlgebra.mapDomain_injective (fun _ _ h => congrArg Prod.fst h))

private theorem balanced_of_mem_support {k : Type u} [Field k] (f : qo k)
    {m : ze} (hm : m ∈ (MvPolynomial.support f.val)) :
    rowWeight m = colWeight m := by
  classical
  by_contra hne
  have h := congrArg (fun p => AddMonoidAlgebra.coeff p (rowEmbedding m)) f.property
  change (Finsupp.mapDomain rowEmbedding f.val.coeff) (rowEmbedding m) =
    (Finsupp.mapDomain colEmbedding f.val.coeff) (rowEmbedding m) at h
  rw [Finsupp.mapDomain_apply (fun _ _ h => congrArg Prod.fst h),
    Finsupp.mapDomain_of_notMem_range] at h
  · exact MvPolynomial.mem_support_iff.mp hm h
  · rintro ⟨j, hj⟩
    have hjm : j = m := congrArg Prod.fst hj
    subst j
    exact hne (congrArg Prod.snd hj).symm

private def coneMonomial {k : Type u} [Field k] (m : ze)
    (hm : rowWeight m = colWeight m) (c : k) : qo k :=
  ⟨MvPolynomial.monomial m c, by
    change AddMonoidAlgebra.mapDomain rowEmbedding (.single m c) =
      AddMonoidAlgebra.mapDomain colEmbedding (.single m c)
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
    exact congrArg (fun j => AddMonoidAlgebra.single j c) (Prod.ext rfl hm)⟩

private def zs (i j : Bool) : ze :=
  Finsupp.single (.inl i) 1 + Finsupp.single (.inr j) 1

private def zM (k : Type u) [Field k] (i j : Bool) : qo k :=
  coneMonomial (zs            i j) (by cases i <;> cases j <;>
    simp [rowWeight, colWeight, zs, Finsupp.single_apply]) 1

private def ql (k : Type u) [Field k] : k →+* qo k where
  toFun c := coneMonomial 0 (by simp [rowWeight, colWeight]) c
  map_one' := rfl
  map_mul' a b := Subtype.ext (by simp [coneMonomial, MvPolynomial.monomial_mul])
  map_zero' := Subtype.ext (by simp [coneMonomial])
  map_add' a b := Subtype.ext (by simp [coneMonomial])

private theorem coneConstants_val (k : Type u) [Field k] (c : k) :
    (ql k c).val = MvPolynomial.monomial 0 c := rfl

private theorem coneEntry_val (k : Type u) [Field k] (i j : Bool) :
    (zM k i j).val = MvPolynomial.monomial (zs i j) 1 := rfl

private theorem coneEntry_val_mul (k : Type u) [Field k] (i j : Bool) :
    (zM        k i j).val = MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j) := by
  rw [coneEntry_val]
  simp [zs, MvPolynomial.X, MvPolynomial.monomial_mul]

private def qU (k : Type u) [Field k] :
    MvPolynomial (Bool × Bool) k →+* qo k :=
  MvPolynomial.eval₂Hom (ql k) (fun ij => zM k ij.1 ij.2)

private theorem balanced_exponents_generated (m : ze)
    (hm : rowWeight m = colWeight m) :
    ∃ a b c d : ℕ, m =
      a • zs false false + b • zs false true +
      c • zs            true false + d • zs            true true := by
  let a := min (m (.inl false)) (m (.inr false))
  let b := m (.inl false) - a
  let c := m (.inr false) - a
  let d := m (.inl true) - c
  refine ⟨a, b, c, d, ?_⟩
  simp only [rowWeight, colWeight] at hm
  ext i
  rcases i with i | i <;> cases i <;>
    simp [zs, Finsupp.single_apply, Finsupp.smul_apply, nsmul_eq_mul,
      a, b, c, d] <;> omega

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem zV (k : Type u) [Field k] :
    Function.Surjective (qU               k) := by
  classical
  intro f
  let mpoly (r : k) (a b c d : ℕ) :
      MvPolynomial (Bool × Bool) k :=
    MvPolynomial.C r * MvPolynomial.X (false, false) ^ a *
      MvPolynomial.X (false, true) ^ b * MvPolynomial.X (true, false) ^ c *
      MvPolynomial.X (true, true) ^ d
  have termPreimage (m : ze) (hm : m ∈ (MvPolynomial.support f.val)) :
      ∃ g, (qU               k g).val = MvPolynomial.monomial m (MvPolynomial.coeff m f.val) := by
    obtain ⟨a, b, c, d, h⟩ := balanced_exponents_generated m (balanced_of_mem_support f hm)
    refine ⟨mpoly (MvPolynomial.coeff m f.val) a b c d, ?_⟩
    simp only [mpoly, map_mul, map_pow, qU, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Subring.coe_mul, Subring.coe_pow, coneConstants_val,
      coneEntry_val]
    simp only [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, zero_add, mul_one]
    exact congrArg (fun m' => MvPolynomial.monomial m' (MvPolynomial.coeff m f.val)) h.symm
  choose g hg using termPreimage
  refine ⟨∑ m ∈ (MvPolynomial.support f.val).attach, g m.val m.property, ?_⟩
  apply Subtype.ext
  change (((qo k).subtype.comp (qU k)) _) = f.val
  rw [map_sum]
  calc
    _ = ∑ m ∈ (MvPolynomial.support f.val).attach, MvPolynomial.monomial m.val
        (MvPolynomial.coeff m.val f.val) :=
      Finset.sum_congr rfl (fun m _ => hg m.val m.property)
    _ = f.val := (Finset.sum_attach (MvPolynomial.support f.val)
      (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m f.val))).trans
      (MvPolynomial.as_sum f.val).symm

private theorem coneRing_noetherian (k : Type u) [Field k] :
    IsNoetherianRing (qo k) :=
  isNoetherianRing_of_surjective _ _ _ (zV k)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def gluingCover {W X Y : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] : (pushout a b).OpenCover where
  I₀ := Bool
  X i := if i then Y else X
  f i := by
    cases i
    · exact pushout.inl a b
    · exact pushout.inr a b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      obtain ⟨i, z, hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) x
      cases i with
      | none =>
        change W at z
        have hw : a ≫ pushout.inl a b = (pushout.cocone a b).ι.app WalkingSpan.zero :=
          (pushout.cocone a b).condition_zero.symm
        change (pushout.cocone a b).ι.app WalkingSpan.zero z = x at hz
        exact ⟨false, a z, by
          change (pushout.inl a b) (a z) = x
          rw [← Scheme.Hom.comp_apply, hw]
          exact hz⟩
      | some i =>
        cases i
        · exact ⟨false, z, hz⟩
        · exact ⟨true, z, hz⟩
    · intro i
      cases i
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem irreducible_gluing {W X Y : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [Nonempty W]
    [IrreducibleSpace X] [IrreducibleSpace Y] : IrreducibleSpace (↥(pushout a b) : Type u) := by
  have hb : DenseRange b := b.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace b
  have hr : (pushout.inr a b) '' Set.range b ⊆ Set.range (pushout.inl a b) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨a w, congrFun (congrArg (fun g : W ⟶ pushout a b => (g : W → ↥(pushout a b)))
      (pushout.condition (f := a) (g := b))) w⟩
  have h : closure (Set.range (pushout.inl a b)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨i, x, rfl⟩ := (gluingCover a b).exists_eq z
    cases i
    · exact subset_closure ⟨x, rfl⟩
    · have hs := image_closure_subset_closure_image (pushout.inr a b).continuous
        (s := Set.range b)
      rw [hb.closure_range, Set.image_univ] at hs
      exact closure_mono hr (hs ⟨x, rfl⟩)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set ↥(pushout a b))
  rw [← h]
  have hh := (IrreducibleSpace.isIrreducible_univ X).image (pushout.inl a b)
      (pushout.inl a b).continuous.continuousOn
  rw [Set.image_univ] at hh
  exact hh.closure

private abbrev cone (k : Type u) [Field k] := Spec (CommRingCat.of (qo k))

private def qt (k : Type u) [Field k] : qo k →+* k :=
  (MvPolynomial.eval fun _ : ConeVars => 0).comp (qo k).subtype

private theorem coneResidue_surjective (k : Type u) [Field k] :
    Function.Surjective (qt          k) := by
  intro a
  use ql k a
  change MvPolynomial.eval (fun _ : ConeVars => 0) (MvPolynomial.C a) = a
  simp

private def zg (k : Type u) [Field k] : cone k :=
  PrimeSpectrum.comap (qt k) (IsLocalRing.closedPoint k)

private theorem coneVertex_closed (k : Type u) [Field k] :
    IsClosed ({zg k} : Set (cone k)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (Ideal.comap_isMaximal_of_surjective (qt k) (coneResidue_surjective k))

private def qF (k : Type u) [Field k] : (cone k).Opens :=
  ⟨{zg k}ᶜ, (coneVertex_closed k).isOpen_compl⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev qT (k : Type u) [Field k] :=
  pushout (qF k).ι (qF k).ι

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def zj (k : Type u) [Field k] : (qT k).OpenCover :=
  gluingCover (qF k).ι (qF k).ι

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_unibranch (k : Type u) [Field k] :
    GeometricallyUnibranch (qT          k) := by
  letI := coneRing_integrallyClosed k
  apply unibranch_of_normal_cover _ (zj k)
  · intro i z
    suffices ∀ z : cone k, IsDomain ((cone k).presheaf.stalk z) by
      cases i <;> exact this z
    intro z
    change PrimeSpectrum (qo k) at z
    haveI : z.asIdeal.IsPrime := z.isPrime
    let e := (Spec.stalkIso (CommRingCat.of (qo k)) z).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e.toRingHom
  · intro i z
    cases i <;> exact spec_stalk_integrallyClosed (CommRingCat.of (qo k)) z

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_reduced (k : Type u) [Field k] :
    IsReduced (qT          k) := by
  letI (i : (zj               k).I₀) : IsReduced ((zj               k).X i) := by
    cases i <;> exact inferInstanceAs (IsReduced (cone k))
  exact IsReduced.of_openCover _ (zj k)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_noetherian (k : Type u) [Field k] :
    IsNoetherian (qT          k) := by
  letI : Finite (zj k).I₀ := inferInstanceAs (Finite Bool)
  letI (i : (zj               k).I₀) : IsAffine ((zj               k).X i) := by
    cases i <;> exact inferInstanceAs (IsAffine (cone k))
  letI := coneRing_noetherian k
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := zj k)).mpr
  intro i
  cases i <;> exact isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (qo k))).commRingCatIsoToRingEquiv.symm

private theorem puncturedCone_nonempty (k : Type u) [Field k] :
    Nonempty (qF            k).toScheme := by
  have hmem : zM        k false false ∈ (zg         k).asIdeal := by
    change qt k (zM k false false) ∈ (IsLocalRing.closedPoint k).asIdeal
    suffices qt          k (zM        k false false) = 0 by rw [this]; exact Ideal.zero_mem _
    change MvPolynomial.eval (fun _ : ConeVars => 0) (zM k false false).val = 0
    rw [coneEntry_val_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, zero_mul]
  have hne : zM        k false false ≠ 0 := by
    intro h
    have h' := congrArg (fun x : qo k => x.val) h
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp h')
  let p : PrimeSpectrum (qo k) := ⟨⊥, Ideal.bot_prime⟩
  refine ⟨⟨p, ?_⟩⟩
  intro h
  change p = zg k at h
  exact hne (Ideal.mem_bot.mp (h ▸ hmem : zM k false false ∈ p.asIdeal))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem doubledCone_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(qT          k) : Type u) := by
  letI := puncturedCone_nonempty k
  exact irreducible_gluing (qF k).ι (qF k).ι

private abbrev qA (k : Type u) [Field k] := MvPolynomial (Option Bool) k

private abbrev qE (k : Type u) [Field k] : qA k := MvPolynomial.X none

private abbrev qP (k : Type u) [Field k] := Localization.Away (qE k)

private abbrev qK (k : Type u) [Field k] :
    qA k →+* qP k := algebraMap _ _

private abbrev zU (k : Type u) [Field k] : qP k :=
  IsLocalization.Away.invSelf (qE k)

private theorem zS (k : Type u) [Field k] :
    qK k (qE k) * zU k = 1 :=
  IsLocalization.Away.mul_invSelf (qE k)

private def qJ (k : Type u) [Field k] :
    qA k →+* qP k :=
  MvPolynomial.eval₂Hom ((qK k).comp MvPolynomial.C)
    (fun i => match i with
      | none => zU k
      | some j => qK k (qE k) * qK k (MvPolynomial.X (some j)))

private theorem overlapSwapChart_unit (k : Type u) [Field k] :
    IsUnit (qJ               k (qE         k)) := by
  rw [qJ, MvPolynomial.eval₂Hom_X']
  exact isUnit_iff_exists_inv.mpr ⟨qK          k (qE         k), by
    rw [mul_comm]
    exact zS k⟩

private def qb (k : Type u) [Field k] : qP k →+* qP k :=
  IsLocalization.Away.lift (qE k) (overlapSwapChart_unit k)

private theorem zb (k : Type u) [Field k] (x : qA k) :
    qb k (qK k x) = qJ k x :=
  IsLocalization.Away.lift_eq (qE k) (overlapSwapChart_unit k) x

private theorem overlapSwap_inverse (k : Type u) [Field k] :
    qb          k (zU           k) = qK          k (qE         k) := by
  have h := congrArg (qb k) (zS k)
  rw [map_mul, map_one, zb, qJ, MvPolynomial.eval₂Hom_X'] at h
  have hu := zS k
  calc
    qb k (zU k) = 1 * qb k (zU k) := (one_mul _).symm
    _ = (qK          k (qE         k) * zU           k) * qb          k (zU           k) := by rw [hu]
    _ = qK          k (qE         k) := by rw [mul_assoc, h, mul_one]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapSwap_involutive (k : Type u) [Field k] :
    Function.Involutive (qb          k) := by
  have h : (qb          k).comp (qb          k) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (qE k))
    apply MvPolynomial.ringHom_ext
    · intro a
      change qb k (qb k (qK k (MvPolynomial.C a))) = _
      simp [zb, qJ]
    · intro i
      change qb k (qb k (qK k (MvPolynomial.X i))) =
        qK k (MvPolynomial.X i)
      cases i with
      | none =>
        rw [zb, qJ, MvPolynomial.eval₂Hom_X']
        exact overlapSwap_inverse k
      | some j =>
        rw [zb, qJ, MvPolynomial.eval₂Hom_X']
        change qb k (qK k (qE k) *
          qK k (MvPolynomial.X (some j))) = _
        rw [map_mul, zb, zb]
        simp only [qJ, MvPolynomial.eval₂Hom_X']
        rw [← mul_assoc, mul_comm (zU k), zS, one_mul]
  intro x
  exact DFunLike.congr_fun h x

private def overlapEquiv (k : Type u) [Field k] : qP k ≃+* qP k :=
  RingEquiv.ofBijective (qb k) (overlapSwap_involutive k).bijective

private abbrev zK (k : Type u) [Field k] :
    Spec (CommRingCat.of (qP k)) ⟶ Spec (CommRingCat.of (qA k)) :=
  Spec.map (CommRingCat.ofHom (qK k))

private abbrev chartInr (k : Type u) [Field k] :
    Spec (CommRingCat.of (qP k)) ⟶ Spec (CommRingCat.of (qA k)) :=
  (Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op).hom ≫ zK k

private abbrev zf (k : Type u) [Field k] :=
  pushout (zK k) (chartInr k)

private def qR (k : Type u) [Field k] (transpose i : Bool) :
    qo k →+* qA k :=
  (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if transpose then v.swap else v) with
    | .inl j => if i = j then 1 else qE k
    | .inr j => MvPolynomial.X (some j))).comp (qo k).subtype

private theorem chartMap_entry (k : Type u) [Field k] (t i j l : Bool) :
    qR k t i (zM k j l) =
      (if i = (if t then l else j) then 1 else qE k) *
        MvPolynomial.X (some (if t then j else l)) := by
  unfold qR
  rw [RingHom.comp_apply]
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if t then v.swap else v) with
    | .inl b => if i = b then 1 else qE k
    | .inr b => MvPolynomial.X (some b))) (zM k j l).val = _
  rw [coneEntry_val_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  cases t <;> simp [mul_comm]

private theorem qw (k : Type u) [Field k] (t i : Bool) (r : k) :
    qR       k t i (ql            k r) = MvPolynomial.C r := by
  change (MvPolynomial.eval₂Hom MvPolynomial.C (fun v : ConeVars =>
    match (if t then v.swap else v) with
    | .inl b => if i = b then 1 else qE k
    | .inr b => MvPolynomial.X (some b))) (MvPolynomial.C r) = _
  rw [MvPolynomial.eval₂Hom_C]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlap_chartMap (k : Type u) [Field k] (t : Bool) :
    (qK k).comp (qR k t false) =
      (qJ               k).comp (qR       k t true) := by
  apply RingHom.ext
  intro r
  obtain ⟨p, rfl⟩ := zV k r
  suffices ((qK k).comp (qR k t false)).comp (qU k) =
      ((qJ k).comp (qR k t true)).comp (qU k) from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [qU, qw, qJ]
  · rintro ⟨i, j⟩
    have cancel (x : qP          k) : qK          k (qE         k) * x * zU           k = x := by
      rw [mul_right_comm, zS, one_mul]
    simp only [qU, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', chartMap_entry]
    cases t <;> cases i <;> cases j <;>
      simp [qJ, cancel, ← mul_assoc, mul_comm (zU k), zS]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 120000 in
private def qG (k : Type u) [Field k] (t : Bool) :
    zf k ⟶ cone k :=
  pushout.desc (Spec.map (CommRingCat.ofHom (qR k t false)))
    (Spec.map (CommRingCat.ofHom (qR       k t true))) (by
      change Spec.map _ ≫ Spec.map _ =
        (Spec.map (CommRingCat.ofHom (qb k)) ≫ Spec.map _) ≫ Spec.map _
      rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      change (qK k).comp (qR k t false) =
        ((qb k).comp (qK k)).comp (qR k t true)
      rw [qb, IsLocalization.Away.lift_comp]
      exact overlap_chartMap k t)

private def qC (k : Type u) [Field k] (t i j : Bool) : qo k :=
  if t then zM k j i else zM k i j

private theorem orientedEntry_minor (k : Type u) [Field k] (t i j i' j' : Bool) :
    qC k t i j * qC k t i' j' =
      qC            k t i j' * qC            k t i' j := by
  apply Subtype.ext
  simp only [Subring.coe_mul]
  cases t <;> simp only [qC, Bool.false_eq_true, if_false, if_true, coneEntry_val_mul] <;>
    ring

private theorem qs (k : Type u) [Field k] (t i j l : Bool) :
    qR k t i (qC k t j l) =
      (if i = j then 1 else qE         k) * MvPolynomial.X (some l) := by
  cases t <;> simp [qC, chartMap_entry]

private def qD (k : Type u) [Field k] : qA k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => match i with
    | none => Polynomial.X
    | some _ => 0)

private theorem chartZeroSection_surjective (k : Type u) [Field k] :
    Function.Surjective (qD               k) := by
  let e := Polynomial.eval₂RingHom MvPolynomial.C (qE k)
  have h : (qD               k).comp e = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [qD, e]
    · simp [qD, e]
  intro z
  exact ⟨e z, DFunLike.congr_fun h z⟩

private theorem coneResidue_entry (k : Type u) [Field k] (i j : Bool) :
    qt          k (zM        k i j) = 0 := by
  change MvPolynomial.eval (fun _ : ConeVars => 0) (zM k i j).val = 0
  rw [coneEntry_val_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, zero_mul]

private theorem coneResidue_constants (k : Type u) [Field k] (r : k) :
    qt          k (ql            k r) = r := by
  change MvPolynomial.eval (fun _ : ConeVars => 0) (MvPolynomial.C r) = r
  simp

private theorem zeroSection_chartMap (k : Type u) [Field k] (t i : Bool) :
    (qD               k).comp (qR       k t i) = Polynomial.C.comp (qt          k) := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := zV k z
  suffices ((qD k).comp (qR k t i)).comp (qU k) =
      (Polynomial.C.comp (qt k)).comp (qU k) from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [qU, qw, coneResidue_constants, qD]
  · rintro ⟨j, l⟩
    by_cases h : i = (if t then l else j) <;>
      simp [qU, chartMap_entry, coneResidue_entry, h, qD]

private theorem chartZeroSection_isPushout (k : Type u) [Field k] (t i : Bool) :
    IsPushout (CommRingCat.ofHom (qR k t i)) (CommRingCat.ofHom (qt k))
      (CommRingCat.ofHom (qD               k)) (CommRingCat.ofHom (Polynomial.C (R := k))) := by
  have h : CommRingCat.ofHom (qR k t i) ≫ CommRingCat.ofHom (qD k) =
      CommRingCat.ofHom (qt k) ≫ CommRingCat.ofHom (Polynomial.C (R := k)) :=
    CommRingCat.hom_ext (zeroSection_chartMap k t i)
  refine ⟨⟨h⟩, ⟨?_⟩⟩
  let c := PushoutCocone.mk _ _ h
  change IsColimit c
  let desc (s : PushoutCocone (CommRingCat.ofHom (qR k t i))
      (CommRingCat.ofHom (qt k))) : c.pt ⟶ s.pt :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom s.inr.hom (s.inl (qE k)))
  have facLeft (s : PushoutCocone (CommRingCat.ofHom (qR k t i))
      (CommRingCat.ofHom (qt          k))) : c.inl ≫ desc s = s.inl := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.eval₂RingHom s.inr.hom (s.inl (qE k))
        (qD k (MvPolynomial.C r)) = s.inl (MvPolynomial.C r)
      have hr := congrArg (fun f => (CommRingCat.Hom.hom f) (ql k r)) s.condition
      change s.inl (qR k t i (ql k r)) = s.inr (qt k (ql k r)) at hr
      rw [qw, coneResidue_constants] at hr
      simpa [c, desc, qD] using hr.symm
    · intro j
      change Polynomial.eval₂RingHom s.inr.hom (s.inl (qE k))
        (qD k (MvPolynomial.X j)) = s.inl (MvPolynomial.X j)
      cases j with
      | none => simp [c, desc, qD]
      | some j =>
        have hj := congrArg (fun f => (CommRingCat.Hom.hom f) (qC k t i j)) s.condition
        change s.inl (qR k t i (qC k t i j)) =
          s.inr (qt k (qC k t i j)) at hj
        have hz : qt          k (qC            k t i j) = 0 := by
          cases t <;> simp [qC, coneResidue_entry]
        rw [qs, if_pos rfl, one_mul, hz, map_zero] at hj
        simpa [c, desc, qD] using hj.symm
  refine PushoutCocone.isColimitAux c desc facLeft ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Polynomial.eval₂RingHom s.inr.hom (s.inl (qE k)) (Polynomial.C x) = s.inr x
    simp
  · intro s m hm
    letI : Epi c.inl := ConcreteCategory.epi_of_surjective _ (chartZeroSection_surjective k)
    apply (cancel_epi c.inl).mp
    exact (hm WalkingSpan.left).trans (facLeft s).symm

private theorem chartZeroSection_isPullback (k : Type u) [Field k] (t i : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (qD k)))
      (Spec.map (CommRingCat.ofHom (Polynomial.C (R := k))))
      (Spec.map (CommRingCat.ofHom (qR k t i)))
      (Spec.map (CommRingCat.ofHom (qt k))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (chartZeroSection_isPushout k t i)

private theorem coneResidue_presentation (k : Type u) [Field k] :
    (qt          k).comp (qU               k) = MvPolynomial.constantCoeff := by
  rw [← MvPolynomial.eval_zero']
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [qU, coneResidue_constants]
  · rintro ⟨i, j⟩
    simp [qU, coneResidue_entry]

private theorem coneResidue_ker (k : Type u) [Field k] :
    RingHom.ker (qt k) = Ideal.span (Set.range
      (fun ij : Bool × Bool => zM        k ij.1 ij.2)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p, rfl⟩ := zV k z
    have hp : MvPolynomial.constantCoeff p = 0 := by
      rw [← coneResidue_presentation k]
      exact hz
    have hm : p ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Bool × Bool)) :
        Set (MvPolynomial (Bool × Bool) k)) := by
      apply MvPolynomial.mem_ideal_span_X_image.mpr
      intro m hs
      by_contra! hall
      have he : m = 0 := by ext i; exact hall i (Set.mem_univ i)
      subst m
      exact (MvPolynomial.mem_support_iff.mp hs) hp
    have him := Ideal.mem_map_of_mem (qU k) hm
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at him
    simpa only [qU, MvPolynomial.eval₂Hom_X'] using him
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact coneResidue_entry k i j


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem vertex_asIdeal (k : Type u) [Field k] :
    (zg         k).asIdeal = RingHom.ker (qt          k) := by
  ext a
  change qt k a ∈ IsLocalRing.maximalIdeal k ↔ qt k a = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctured_exists_pivot (k : Type u) [Field k] (t : Bool)
    (p : cone k) (hp : p ∈ qF k) :
    ∃ i j, p ∈ PrimeSpectrum.basicOpen (qC            k t i j) := by
  by_contra! h
  have hincl : (zg         k).asIdeal ≤ p.asIdeal := by
    rw [vertex_asIdeal, coneResidue_ker]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    cases t
    · exact not_not.mp (h i j)
    · exact not_not.mp (h j i)
  exact hp (PrimeSpectrum.ext ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp
    (coneVertex_closed k) |>.eq_of_le p.isPrime.ne_top hincl).symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem coneRing_hom_ext (k : Type u) [Field k] (t : Bool)
    {R : Type*} [CommRing R] {f g : qo k →+* R}
    (hc : ∀ a, f (ql k a) = g (ql k a))
    (he : ∀ i j, f (qC            k t i j) = g (qC            k t i j)) : f = g := by
  have h : f.comp (qU               k) = g.comp (qU               k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [qU, RingHom.comp_apply, MvPolynomial.eval₂Hom_C] using hc a
    · rintro ⟨i,j⟩
      cases t
      · simpa only [qU, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          qC, Bool.false_eq_true, if_false] using he i j
      · simpa only [qU, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          qC, if_true] using he j i
  apply RingHom.ext
  intro z
  obtain ⟨q, rfl⟩ := zV k z
  exact DFunLike.congr_fun h q

private abbrev chartPivot (k : Type u) [Field k] (t i l : Bool) :=
  Localization.Away (qR k t i (qC k t i l))

private abbrev zI (k : Type u) [Field k] (t i l : Bool) :=
  Localization.Away (qC k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qS (k : Type u) [Field k] (t i l : Bool) :
    qA k →+* zI k t i l :=
  MvPolynomial.eval₂Hom ((algebraMap _ _).comp (ql k))
    (fun j => match j with
    | none => algebraMap _ _ (qC k t (!i) l) *
        IsLocalization.Away.invSelf (S := zI k t i l) (qC k t i l)
    | some j => algebraMap _ _ (qC k t i j))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zc (k : Type u) [Field k] (t i l : Bool) :
    (qS               k t i l).comp (qR       k t i) = algebraMap _ _ := by
  let a := algebraMap (qo k) (zI k t i l)
  let v := IsLocalization.Away.invSelf (S := zI k t i l) (qC k t i l)
  have ha : a (qC            k t i l) * v = 1 := by
    exact IsLocalization.Away.mul_invSelf _
  apply coneRing_hom_ext k t
  · intro c
    simp [qw, qS]
  · intro j h
    change qS k t i l (qR k t i (qC k t j h)) =
      a (qC k t j h)
    rw [qs]
    by_cases hij : i = j
    · subst j
      simp [qS, a]
    · have hj : (!i) = j := by cases i <;> cases j <;> simp_all
      rw [if_neg hij, map_mul]
      simp only [qS, qE, MvPolynomial.eval₂Hom_X']
      change (a (qC k t (!i) l) * v) * a (qC k t i h) =
        a (qC k t j h)
      rw [hj, mul_right_comm, ← map_mul, orientedEntry_minor k t j l i h,
        map_mul, mul_assoc, ha, mul_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotInverseBase_unit (k : Type u) [Field k] (t i l : Bool) :
    IsUnit (qS               k t i l (qR       k t i (qC            k t i l))) := by
  change IsUnit (((qS k t i l).comp (qR k t i)) _)
  rw [zc]
  exact IsLocalization.map_units (M := Submonoid.powers (qC k t i l))
    (zI k t i l) ⟨_, ⟨1, pow_one _⟩⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def zl (k : Type u) [Field k] (t i l : Bool) :
    chartPivot k t i l →+* zI k t i l :=
  IsLocalization.Away.lift _ (pivotInverseBase_unit k t i l)

private abbrev qi (k : Type u) [Field k] (t i l : Bool) :
    zI k t i l →+* chartPivot k t i l :=
  Localization.awayMap (qR k t i) (qC k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotForward_apply (k : Type u) [Field k] (t i l : Bool) (z : qo k) :
    qi           k t i l (algebraMap _ _ z) = algebraMap _ _ (qR       k t i z) := by
  simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zm (k : Type u) [Field k] (t i l : Bool) :
    Function.Bijective (qi           k t i l) := by
  let a := algebraMap (qo k) (zI k t i l)
  let b := algebraMap (qA k) (chartPivot k t i l)
  have hi (x : qA k) : zl k t i l (b x) = qS k t i l x :=
    IsLocalization.Away.lift_eq _ _ x
  have hf (x : qo k) : qi k t i l (a x) = b (qR k t i x) :=
    pivotForward_apply k t i l x
  have hrow (j : Bool) : qR       k t i (qC            k t i j) = MvPolynomial.X (some j) := by
    rw [qs, if_pos rfl, one_mul]
  have hinv : (zl           k t i l).comp (qi           k t i l) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (qC k t i l))
    ext x
    change zl k t i l (qi k t i l (a x)) = a x
    rw [hf, hi]
    exact DFunLike.congr_fun (zc k t i l) x
  have hcomp : (qi           k t i l).comp (zl           k t i l) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (qR k t i (qC k t i l)))
    apply MvPolynomial.ringHom_ext
    · intro c
      change qi k t i l (zl k t i l (b (MvPolynomial.C c))) = _
      rw [hi]
      simpa only [qS, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        RingHom.id_apply] using (hf (ql k c)).trans
          (congrArg b (qw k t i c))
    · intro j
      change qi k t i l (zl k t i l (b (MvPolynomial.X j))) =
        b (MvPolynomial.X j)
      rw [hi]
      cases j with
      | some j =>
        simp only [qS, MvPolynomial.eval₂Hom_X']
        change qi k t i l (a (qC k t i j)) = _
        exact (hf _).trans (congrArg b (hrow j))
      | none =>
        simp only [qS, MvPolynomial.eval₂Hom_X']
        let e := qC k t i l
        let v := IsLocalization.Away.invSelf (S := zI k t i l) e
        change qi k t i l (a (qC k t (!i) l) * v) =
          b (qE k)
        have hev : a e * v = 1 := IsLocalization.Away.mul_invSelf _
        have hb : b (MvPolynomial.X (some l)) * qi           k t i l v = 1 := by
          have h := congrArg (qi k t i l) hev
          change qi k t i l (a (qC k t i l) * v) = _ at h
          simpa only [map_mul, map_one, hf, hrow] using h
        have hne : i ≠ (!i) := by cases i <;> decide
        have hother : qR k t i (qC k t (!i) l) =
            qE         k * MvPolynomial.X (some l) := by
          rw [qs, if_neg hne]
        simp only [map_mul, hf, hother, mul_assoc, hb, mul_one]
  exact ⟨(show Function.LeftInverse (zl k t i l) (qi k t i l)
    from fun x => DFunLike.congr_fun hinv x).injective,
    (show Function.RightInverse (zl k t i l) (qi k t i l)
      from fun x => DFunLike.congr_fun hcomp x).surjective⟩

private abbrev zp {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] : (pushout a b).OpenCover where
  I₀ := Bool
  X _ := X
  f i := by
    cases i
    · exact pushout.inl a b
    · exact pushout.inr a b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, x, hx⟩ := (gluingCover a b).exists_eq z
      cases i
      · exact ⟨false, x, hx⟩
      · exact ⟨true, x, hx⟩
    · intro i
      cases i
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
      · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem qk {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (i : Bool) :
    IsOpenImmersion ((zp                  a b).f i) := by
  cases i
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))

private abbrev qB (k : Type u) [Field k] : (zf k).OpenCover :=
  zp (zK k) (chartInr k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zP (k : Type u) [Field k] (t i : Bool) :
    (qB k).f i ≫ qG k t =
      Spec.map (CommRingCat.ofHom (qR       k t i)) := by
  cases i
  · change pushout.inl (zK k) (chartInr k) ≫ qG k t = _
    rw [qG, pushout.inl_desc]
  · change pushout.inr (zK k) (chartInr k) ≫ qG k t = _
    rw [qG, pushout.inr_desc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def resolutionOverlap (k : Type u) [Field k] (i : Bool) :
    Spec (CommRingCat.of (qP          k)) ⟶ (qB              k).X i := by
  cases i
  · exact zK k
  · exact chartInr k

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zk (k : Type u) [Field k] (i j : Bool) :
    resolutionOverlap k i ≫ (qB k).f i =
      resolutionOverlap k j ≫ (qB              k).f j := by
  cases i <;> cases j
  · rfl
  · exact pushout.condition (f := zK k) (g := chartInr k)
  · exact (pushout.condition (f := zK k) (g := chartInr k)).symm
  · rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zh (k : Type u) [Field k] (i : Bool) :
    Set.range (resolutionOverlap k i) =
      ((PrimeSpectrum.basicOpen (qE         k)).1 : Set ((qB              k).X i)) := by
  have h : Set.range (zK k) =
      ((PrimeSpectrum.basicOpen (qE k)).1 : Set (Spec (CommRingCat.of (qA k)))) :=
    PrimeSpectrum.localization_away_comap_range _ _
  cases i
  · exact h
  · change Set.range (chartInr k) = _
    let e := Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op
    have he : Set.range e.hom = Set.univ := by
      rw [Set.range_eq_univ]
      intro z
      exact ⟨e.inv z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _))
        e.inv_hom_id) z⟩
    change Set.range (zK k ∘ e.hom) = _
    rw [Set.range_comp, he, Set.image_univ]
    exact h

private abbrev chartPivotLoc (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (chartPivot k t i l)) ⟶ (qB k).X i :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

private abbrev zt (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (zI k t i l)) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def zr (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (chartPivot k t i l)) ≅ Spec (CommRingCat.of (zI k t i l)) :=
  Scheme.Spec.mapIso (RingEquiv.ofBijective (qi k t i l)
    (zm k t i l)).toCommRingCatIso.op

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qg (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (zI k t i l)) ⟶ zf k :=
  (zr k t i l).inv ≫ chartPivotLoc k t i l ≫ (qB k).f i

private instance pivotToResolution_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (qg                k t i l) := by
  letI : IsOpenImmersion (chartPivotLoc k t i l) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (qA k))
      (qR k t i (qC k t i l))
  letI : IsOpenImmersion ((qB k).f i) :=
    qk (zK k) (chartInr k) i
  letI : IsOpenImmersion ((zr k t i l).inv) := inferInstance
  change IsOpenImmersion
    ((zr k t i l).inv ≫ chartPivotLoc k t i l ≫ (qB k).f i)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chartPivot_square (k : Type u) [Field k] (t i l : Bool) :
    chartPivotLoc k t i l ≫ Spec.map (CommRingCat.ofHom (qR k t i)) =
      (zr           k t i l).hom ≫ zt           k t i l := by
  change Spec.map (CommRingCat.ofHom (algebraMap (qA k) (chartPivot k t i l))) ≫
    Spec.map (CommRingCat.ofHom (qR k t i)) =
      Spec.map (CommRingCat.ofHom (qi k t i l)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (qo k) (zI k t i l)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (pivotForward_apply k t i l x).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotToResolution_fac (k : Type u) [Field k] (t i l : Bool) :
    qg                k t i l ≫ qG            k t = zt           k t i l := by
  rw [qg, Category.assoc, Category.assoc, zP, chartPivot_square,
    Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_belongs_to_chart (k : Type u) [Field k] (t i l : Bool)
    (z : zf k)
    (hz : qG k t z ∈ PrimeSpectrum.basicOpen (qC k t i l)) :
    z ∈ Set.range ((qB              k).f i) := by
  obtain ⟨j, x, rfl⟩ := (qB k).exists_eq z
  by_cases h : i = j
  · subst j
    exact Set.mem_range_self x
  · change qC k t i l ∉
      (show PrimeSpectrum (qo k) from
        qG k t ((qB k).f j x)).asIdeal at hz
    erw [← Scheme.Hom.comp_apply, zP k t j] at hz
    change qR k t j (qC k t i l) ∉
      (show PrimeSpectrum (qA k) from x).asIdeal at hz
    have h' : j ≠ i := Ne.symm h
    erw [qs k t j i l, if_neg h'] at hz
    have hx : x ∈ ((PrimeSpectrum.basicOpen (qE k)).1 :
        Set ((qB              k).X j)) := by
      intro hs
      exact hz (Ideal.mul_mem_right _ _ hs)
    obtain ⟨w, rfl⟩ := (Set.ext_iff.mp (zh k j) x).mpr hx
    refine ⟨resolutionOverlap k i w, ?_⟩
    rw [← Scheme.Hom.comp_apply, zk k i j, Scheme.Hom.comp_apply]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivotToResolution_range (k : Type u) [Field k] (t i l : Bool) :
    Set.range (qg k t i l) =
      (qG            k t) ⁻¹' ((PrimeSpectrum.basicOpen (qC            k t i l)).1 : Set (cone k)) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    change qC k t i l ∉
      (show PrimeSpectrum (qo k) from qG k t (qg k t i l w)).asIdeal
    erw [← Scheme.Hom.comp_apply, pivotToResolution_fac k t i l]
    have hloc : Set.range (zt k t i l) =
        ((PrimeSpectrum.basicOpen (qC k t i l)).1 : Set (cone k)) :=
      PrimeSpectrum.localization_away_comap_range _ _
    exact (Set.ext_iff.mp hloc _).mp (Set.mem_range_self w)
  · intro hz
    obtain ⟨x, rfl⟩ := pivot_belongs_to_chart k t i l z hz
    change qC k t i l ∉
      (show PrimeSpectrum (qo k) from
        qG k t ((qB k).f i x)).asIdeal at hz
    erw [← Scheme.Hom.comp_apply, zP k t i] at hz
    have hbig : Set.range (chartPivotLoc k t i l) =
        ((PrimeSpectrum.basicOpen (qR k t i (qC k t i l))).1 :
          Set ((qB k).X i)) :=
      PrimeSpectrum.localization_away_comap_range _ _
    obtain ⟨w, rfl⟩ := (Set.ext_iff.mp hbig x).mpr hz
    refine ⟨(zr k t i l).hom w, ?_⟩
    change ((zr k t i l).hom ≫ qg k t i l) w = _
    rw [qg, Iso.hom_inv_id_assoc]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem conePivotRange (k : Type u) [Field k] (t i l : Bool) :
    Set.range (zt k t i l) =
      ((PrimeSpectrum.basicOpen (qC k t i l)).1 : Set (cone k)) :=
  PrimeSpectrum.localization_away_comap_range _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem conePivot_in_puncture (k : Type u) [Field k] (t i l : Bool) :
    Set.range (zt           k t i l) ⊆ Set.range (qF            k).ι := by
  rw [conePivotRange, Scheme.Opens.range_ι]
  intro y hy hv
  change y = zg k at hv
  subst y
  apply hy
  change qC k t i l ∈ (zg k).asIdeal
  rw [vertex_asIdeal]
  cases t <;> exact coneResidue_entry k _ _

private instance conePivotLoc_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (zt k t i l) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (qo k))
    (qC k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qv (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (zI k t i l)) ⟶ (qF k).toScheme :=
  IsOpenImmersion.lift (qF k).ι (zt k t i l)
    (conePivot_in_puncture k t i l)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zZ (k : Type u) [Field k] (t i l : Bool) :
    qv k t i l ≫ (qF k).ι = zt k t i l :=
  IsOpenImmersion.lift_fac _ _ _

private instance pivotToPuncture_open (k : Type u) [Field k] (t i l : Bool) :
    IsOpenImmersion (qv              k t i l) := by
  letI : IsOpenImmersion (qv              k t i l ≫ (qF            k).ι) := by
    rw [zZ]
    infer_instance
  exact IsOpenImmersion.of_comp _ (qF k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def punctureCover (k : Type u) [Field k] (t : Bool) :
    (qF k).toScheme.OpenCover where
  I₀ := Bool × Bool
  X p := Spec (CommRingCat.of (zI k t p.1 p.2))
  f p := qv k t p.1 p.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, l, hs⟩ := punctured_exists_pivot k t ((qF k).ι z) z.2
      obtain ⟨w, hw⟩ := (Set.ext_iff.mp (conePivotRange k t i l) _).mpr hs
      refine ⟨(i,l), w, (qF k).ι.isOpenEmbedding.injective ?_⟩
      change (qF k).ι (qv k t i l w) = _
      rwa [← Scheme.Hom.comp_apply, zZ]
    · intro p
      exact pivotToPuncture_open k t p.1 p.2

private abbrev resolutionOnPuncture (k : Type u) [Field k] (t : Bool) :=
  pullback (qG k t) (qF k).ι

private abbrev zG (k : Type u) [Field k] (t : Bool) :
    resolutionOnPuncture k t ⟶ (qF k).toScheme :=
  pullback.snd (qG k t) (qF k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def pivotToResolutionOnPuncture (k : Type u) [Field k] (t i l : Bool) :
    Spec (CommRingCat.of (zI k t i l)) ⟶ resolutionOnPuncture k t :=
  pullback.lift (qg k t i l) (qv k t i l)
    ((pivotToResolution_fac k t i l).trans (zZ k t i l).symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_isPullback (k : Type u) [Field k] (t i l : Bool) :
    IsPullback (𝟙 _) (qg                k t i l) (zt           k t i l) (qG            k t) := by
  apply IsOpenImmersion.isPullback
  · rw [Category.id_comp, pivotToResolution_fac]
  · ext z
    change qG k t z ∈ Set.range (zt k t i l) ↔
      z ∈ Set.range (qg k t i l)
    rw [conePivotRange, pivotToResolution_range]
    rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem pivot_puncture_isPullback (k : Type u) [Field k] (t i l : Bool) :
    IsPullback (𝟙 _) (pivotToResolutionOnPuncture k t i l) (qv k t i l)
      (zG                    k t) := by
  let p := IsPullback.of_hasPullback (qG k t) (qF k).ι
  apply IsPullback.of_bot (v₂₁ := pullback.fst (qG k t) (qF k).ι)
    (v₂₂ := (qF k).ι) (h₃₁ := qG k t) _ _ p.flip
  · unfold pivotToResolutionOnPuncture
    rw [pullback.lift_fst, zZ]
    exact pivot_isPullback k t i l
  · rw [Category.id_comp, pivotToResolutionOnPuncture, pullback.lift_snd]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zT (k : Type u) [Field k] (t : Bool) :
    IsIso (zG                    k t) := by
  change MorphismProperty.isomorphisms Scheme (zG k t)
  apply (IsZariskiLocalAtTarget.iff_of_openCover (punctureCover k t)).mpr
  intro p
  let h := (pivot_puncture_isPullback k t p.1 p.2).flip
  change IsIso (pullback.snd (zG k t) (qv k t p.1 p.2))
  have he : h.isoPullback.hom ≫ pullback.snd _ _ = 𝟙 _ := h.isoPullback_hom_snd
  letI : IsIso (h.isoPullback.hom ≫ pullback.snd _ _) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_left h.isoPullback.hom _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qN (k : Type u) [Field k] (t : Bool) :
    (qF k).toScheme ⟶ zf k :=
  letI := zT k t
  inv (zG k t) ≫ pullback.fst _ _

private instance punctureToResolution_open (k : Type u) [Field k] (t : Bool) :
    IsOpenImmersion (qN                   k t) := by
  letI := zT k t
  change IsOpenImmersion (inv (zG k t) ≫
    pullback.fst (qG k t) (qF k).ι)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctureToResolution_fac (k : Type u) [Field k] (t : Bool) :
    qN                   k t ≫ qG            k t = (qF            k).ι := by
  letI := zT k t
  unfold qN
  rw [Category.assoc, pullback.condition]
  exact IsIso.inv_hom_id_assoc _ _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem punctureToResolution_range (k : Type u) [Field k] (t : Bool) :
    Set.range (qN                   k t) = (qG            k t) ⁻¹' (qF            k).1 := by
  letI := zT k t
  let a := zG k t
  have hr : Set.range (inv a) = Set.univ := by
    rw [Set.range_eq_univ]
    intro z
    exact ⟨a z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) (IsIso.hom_inv_id a)) z⟩
  change Set.range ((pullback.fst (qG k t) (qF k).ι) ∘
    (inv a : _ → _)) = _
  rw [Set.range_comp, hr, Set.image_univ, IsOpenImmersion.range_pullbackFst,
    Scheme.Opens.opensRange_ι]
  rfl

private abbrev qM (k : Type u) [Field k] :=
  pushout (qN k false) (qN k true)

private abbrev qX (k : Type u) [Field k] : (qM k).OpenCover :=
  zp (qN k false) (qN k true)

private abbrev qO (k : Type u) [Field k] : (qT k).OpenCover :=
  zp (qF k).ι (qF k).ι

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qH (k : Type u) [Field k] : qM k ⟶ qT k :=
  pushout.desc (qG k false ≫ (qO k).f false)
    (qG            k true ≫ (qO                   k).f true) (by
      rw [← Category.assoc, ← Category.assoc, punctureToResolution_fac, punctureToResolution_fac]
      exact pushout.condition (f := (qF k).ι) (g := (qF k).ι))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexampleCover_map (k : Type u) [Field k] (t : Bool) :
    (qX k).f t ≫ qH k =
      qG            k t ≫ (qO                   k).f t := by
  cases t
  · change pushout.inl (qN k false) (qN k true) ≫
      qH k = _
    rw [qH, pushout.inl_desc]
  · change pushout.inr (qN k false) (qN k true) ≫
      qH k = _
    rw [qH, pushout.inr_desc]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem gluing_eq_iff {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (x y : X) :
    pushout.inl a b x = pushout.inr a b y ↔ ∃ z : W, a z = x ∧ b z = y := by
  constructor
  · intro h
    change (colimit.ι (span a b) WalkingSpan.left) x =
      (colimit.ι (span a b) WalkingSpan.right) y at h
    obtain ⟨o, f, g, z, hf, hg⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span a b)).mp h
    cases o with
    | none =>
      have h₁ : f = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have h₂ : g = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst f
      subst g
      exact ⟨z, hf, hg⟩
    | some i =>
      cases i
      · change WalkingSpan.left ⟶ WalkingSpan.right at g
        exact nomatch g
      · change WalkingSpan.right ⟶ WalkingSpan.left at f
        exact nomatch f
  · rintro ⟨z, rfl, rfl⟩
    exact congrFun (congrArg (fun h : W ⟶ pushout a b => (h : W → _))
      (pushout.condition (f := a) (g := b))) z

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem gluing_cross_range {W X : Scheme.{u}} (a b : W ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (i j : Bool) (h : i ≠ j) (x : X) :
    (zp a b).f j x ∈ Set.range ((zp a b).f i) ↔
      x ∈ Set.range (if j then b else a) := by
  cases i <;> cases j
  · exact (h rfl).elim
  · change (∃ y : X, pushout.inl a b y = pushout.inr a b x) ↔ ∃ z : W, b z = x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, _, hz⟩ := (gluing_eq_iff a b y x).mp hy
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨a z, (gluing_eq_iff a b (a z) x).mpr ⟨z, rfl, hz⟩⟩
  · change (∃ y : X, pushout.inr a b y = pushout.inl a b x) ↔ ∃ z : W, a z = x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, _⟩ := (gluing_eq_iff a b x y).mp hy.symm
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨b z, ((gluing_eq_iff a b x (b z)).mpr ⟨z, hz, rfl⟩).symm⟩
  · exact (h rfl).elim

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_pullback (k : Type u) [Field k] (t : Bool) :
    IsPullback ((qX k).f t) (qG k t)
      (qH                k) ((qO                   k).f t) := by
  letI : IsOpenImmersion ((qO k).f t) :=
    qk (qF k).ι (qF k).ι t
  letI : IsOpenImmersion ((qX k).f t) :=
    qk (qN k false) (qN k true) t
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · exact counterexampleCover_map k t
  · ext z
    obtain ⟨i, x, rfl⟩ := (qX k).exists_eq z
    change qH k ((qX k).f i x) ∈
      Set.range ((qO k).f t) ↔
      (qX k).f i x ∈ Set.range ((qX k).f t)
    rw [← Scheme.Hom.comp_apply, counterexampleCover_map k i, Scheme.Hom.comp_apply]
    by_cases h : t = i
    · subst i
      exact ⟨fun _ => Set.mem_range_self _, fun _ => Set.mem_range_self _⟩
    · rw [gluing_cross_range _ _ _ _ h, gluing_cross_range _ _ _ _ h]
      cases i <;> simp only [Bool.false_eq_true, if_false, if_true, punctureToResolution_range,
        Scheme.Opens.range_ι, Set.mem_preimage]
      all_goals rfl

private theorem resolutionOverlap_nonempty (k : Type u) [Field k] :
    Nonempty (Spec (CommRingCat.of (qP          k))) := by
  let p : PrimeSpectrum (qA k) := ⟨⊥, Ideal.bot_prime⟩
  have hp : p ∈ Set.range (zK       k) := by
    change p ∈ Set.range (PrimeSpectrum.comap (qK k))
    rw [PrimeSpectrum.localization_away_comap_range (qP k) (qE k)]
    change qE k ∉ (⊥ : Ideal (qA k))
    rw [Ideal.mem_bot]
    exact MvPolynomial.X_ne_zero _
  obtain ⟨z, _⟩ := hp
  exact ⟨z⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(zf              k) : Type u) := by
  letI := resolutionOverlap_nonempty k
  exact irreducible_gluing (zK k) (chartInr k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_irreducible (k : Type u) [Field k] :
    IrreducibleSpace (↥(qM                  k) : Type u) := by
  letI := resolution_irreducible k
  letI := puncturedCone_nonempty k
  exact irreducible_gluing (qN k false) (qN k true)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem noetherian_of_resolutionCharts {X : Scheme.{u}} (k : Type u) [Field k]
    (𝒰 : X.OpenCover) [Finite 𝒰.I₀]
    (h : ∀ i, 𝒰.X i = Spec (CommRingCat.of (qA              k))) : IsNoetherian X := by
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := by rw [h]; infer_instance
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := 𝒰)).mpr
  intro i
  rw [h]
  exact isNoetherianRing_of_ringEquiv _
    (Scheme.ΓSpecIso (CommRingCat.of (qA k))).commRingCatIsoToRingEquiv.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_noetherian (k : Type u) [Field k] : IsNoetherian (zf k) :=
  noetherian_of_resolutionCharts k (qB k) (fun _ => rfl)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_noetherian (k : Type u) [Field k] :
    IsNoetherian (qM                  k) := by
  let 𝒰 := (qX k).bind fun _ => qB k
  letI : Finite 𝒰.I₀ := inferInstanceAs (Finite (Σ _ : Bool, Bool))
  exact noetherian_of_resolutionCharts k 𝒰 (fun _ => rfl)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_locallyOfFiniteType (k : Type u) [Field k] (t : Bool) :
    LocallyOfFiniteType (qG            k t) := by
  letI (i : (qB k).I₀) : IsAffine ((qB k).X i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (qA k))))
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) (qB k)
  intro i
  apply HasRingHomProperty.appTop (P := @LocallyOfFiniteType)
  rw [zP, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  apply RingHom.FiniteType.of_comp_finiteType (f := ql k)
  have h : (qR k t i).comp (ql k) = MvPolynomial.C :=
    RingHom.ext (qw k t i)
  change ((qR k t i).comp (ql k)).FiniteType
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_extension (k : Type u) [Field k] (t i : Bool)
    {R K : Type u} [CommRing R] [Field K] (a : R →+* K) (ha : Function.Injective a)
    (β : qo k →+* R) (φ : qA k →+* K)
    (hφ : φ.comp (qR k t i) = a.comp β) (s : R) (hs : a s = φ (qE k)) :
    ∃ ψ : qA              k →+* R, a.comp ψ = φ ∧ ψ.comp (qR       k t i) = β := by
  let ψ : qA k →+* R := MvPolynomial.eval₂Hom (β.comp (ql k))
    (fun l => match l with
      | none => s
      | some j => β (qC k t i j))
  have hψ : a.comp ψ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h := DFunLike.congr_fun hφ (ql k c)
      simp only [RingHom.comp_apply, qw] at h
      simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C] using h.symm
    · intro l
      cases l with
      | none => simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] using hs
      | some j =>
        have h := DFunLike.congr_fun hφ (qC k t i j)
        have hentry : qR       k t i (qC            k t i j) = MvPolynomial.X (some j) := by
          rw [qs, if_pos rfl, one_mul]
        simp only [RingHom.comp_apply, hentry] at h
        simpa only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] using h.symm
  refine ⟨ψ, hψ, RingHom.ext fun r => ha ?_⟩
  exact ((DFunLike.congr_fun hψ (qR k t i r)).trans (DFunLike.congr_fun hφ r))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem spec_field_factors {K : Type u} [Field K] {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (f : Spec (CommRingCat.of K) ⟶ X) : ∃ i, ∃ g : Spec (CommRingCat.of K) ⟶ 𝒰.X i,
      g ≫ 𝒰.f i = f := by
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (f x)
  have h : Set.range f ⊆ Set.range (𝒰.f i) := by
    rintro z ⟨w, rfl⟩
    rw [Subsingleton.elim w x]
    exact ⟨y, hy⟩
  exact ⟨i, IsOpenImmersion.lift (𝒰.f i) f h, IsOpenImmersion.lift_fac _ _ _⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem specMap_ring_injective {R S : Type u} [CommRing R] [CommRing S]
    {a b : R →+* S} (h : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b)) :
    a = b := by
  have e : (CommRingCat.ofHom a).op = (CommRingCat.ofHom b).op :=
    Scheme.Spec.map_injective h
  exact congrArg (fun f => f.unop.hom) e

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chartSwap_spec (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (qJ               k)) = chartInr k := by
  change Spec.map (CommRingCat.ofHom (qJ k)) =
    Spec.map (CommRingCat.ofHom (qb k)) ≫ zK k
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change qJ k = (qb k).comp (qK k)
  rw [qb, IsLocalization.Away.lift_comp]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_swap_gluing (k : Type u) [Field k] (i : Bool) :
    zK k ≫ (qB k).f i =
      Spec.map (CommRingCat.ofHom (qJ               k)) ≫ (qB              k).f (!i) := by
  rw [chartSwap_spec]
  cases i
  · exact zk k false true
  · let e := Scheme.Spec.mapIso (overlapEquiv k).toCommRingCatIso.op
    have hs : e.hom ≫ e.hom = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (qb k)) ≫
        Spec.map (CommRingCat.ofHom (qb k)) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext (overlapSwap_involutive k))
    change zK k ≫ (qB k).f true =
      (e.hom ≫ zK k) ≫ (qB k).f false
    have hc := congrArg (fun g => e.hom ≫ g) (zk k true false)
    change e.hom ≫ (e.hom ≫ zK k) ≫ (qB k).f true =
      e.hom ≫ zK k ≫ (qB k).f false at hc
    simpa only [Category.assoc, ← Category.assoc e.hom e.hom, hs, Category.id_comp] using hc

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_unit_switch (k : Type u) [Field k] (i : Bool)
    {R : Type u} [CommRing R] (φ : qA k →+* R) (h : IsUnit (φ (qE k))) :
    ∃ φ' : qA k →+* R,
      φ (qE k) * φ' (qE k) = 1 ∧
      Spec.map (CommRingCat.ofHom φ') ≫ (qB k).f (!i) =
        Spec.map (CommRingCat.ofHom φ) ≫ (qB              k).f i := by
  let F : qP k →+* R := IsLocalization.Away.lift (qE k) h
  have hf : F.comp (qK k) = φ := IsLocalization.Away.lift_comp _ _
  refine ⟨F.comp (qJ k), ?_, ?_⟩
  · change φ (qE k) * F (qJ k (qE k)) = _
    rw [qJ, MvPolynomial.eval₂Hom_X']
    have he : φ (qE         k) * F (zU           k) = 1 := by
      have he := congrArg F (zS k)
      simpa only [map_mul, map_one, ← RingHom.comp_apply, hf] using he
    exact he
  · change Spec.map (CommRingCat.ofHom (F.comp (qJ k))) ≫ _ = _
    have hc := congrArg (fun g => Spec.map (CommRingCat.ofHom F) ≫ g) (chart_swap_gluing k i)
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at hc
    change Spec.map (CommRingCat.ofHom (F.comp (qK k))) ≫ _ = _ at hc
    rw [hf] at hc
    exact hc.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_extension_switch (k : Type u) [Field k] (i : Bool)
    {K : Type u} [Field K] (φ : qA k →+* K) (h : φ (qE k) ≠ 0) :
    ∃ φ' : qA k →+* K,
      φ' (qE k) = (φ (qE k))⁻¹ ∧
      Spec.map (CommRingCat.ofHom φ') ≫ (qB k).f (!i) =
        Spec.map (CommRingCat.ofHom φ) ≫ (qB              k).f i := by
  obtain ⟨φ', hφ', hg⟩ := chart_unit_switch k i φ (isUnit_iff_ne_zero.mpr h)
  refine ⟨φ', ?_, hg⟩
  apply mul_left_cancel₀ h
  rw [hφ', mul_inv_cancel₀ h]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_valuative_exists (k : Type u) [Field k] (t : Bool) :
    ValuativeCriterion.Existence (qG            k t) := by
  intro S
  obtain ⟨i, f, hf⟩ := spec_field_factors (qB k) S.i₁
  let β := (Scheme.Spec.preimage S.i₂).unop.hom
  let φ := (Scheme.Spec.preimage f).unop.hom
  have hβ : Spec.map (CommRingCat.ofHom β) = S.i₂ := Scheme.Spec.map_preimage _
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ (qB              k).f i = S.i₁ := by
    change Scheme.Spec.map (Scheme.Spec.preimage f) ≫ _ = _
    rw [Scheme.Spec.map_preimage, hf]
  have liftOfInteger (j : Bool) (θ : qA k →+* S.K)
      (hθ : Spec.map (CommRingCat.ofHom θ) ≫ (qB k).f j = S.i₁)
      (hInt : IsLocalization.IsInteger S.R (θ (qE         k))) : S.commSq.HasLift := by
    obtain ⟨s, hs⟩ := hInt
    have he := S.commSq.w
    rw [← hθ, Category.assoc, zP, ← hβ, ← Spec.map_comp, ← Spec.map_comp] at he
    have hm : θ.comp (qR k t j) = (algebraMap S.R S.K).comp β :=
      specMap_ring_injective he
    obtain ⟨ψ, hψ, hc⟩ := chart_extension k t j _ (IsFractionRing.injective S.R S.K) β θ hm s hs
    refine ⟨⟨Spec.map (CommRingCat.ofHom ψ) ≫ (qB k).f j, ?_, ?_⟩⟩
    · rw [← Category.assoc, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((algebraMap S.R S.K).comp ψ)) ≫ _ = _
      rw [hψ, hθ]
    · rw [Category.assoc, zP, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (ψ.comp (qR k t j))) = _
      rw [hc, hβ]
  by_cases h : φ (qE k) = 0
  · exact liftOfInteger i φ hφ ⟨0, (map_zero _).trans h.symm⟩
  obtain hi | hi := ValuationRing.isInteger_or_isInteger S.R (φ (qE k))
  · exact liftOfInteger i φ hφ hi
  · obtain ⟨φ', hs, hφ'⟩ := chart_extension_switch k i φ h
    exact liftOfInteger (!i) φ' (hφ'.trans hφ) (hs.symm ▸ hi)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem spec_local_factors {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (𝒰 : X.OpenCover) (f : Spec (CommRingCat.of R) ⟶ X) :
    ∃ i, ∃ g : Spec (CommRingCat.of R) ⟶ 𝒰.X i, g ≫ 𝒰.f i = f := by
  let x : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (f x)
  have h : Set.range f ⊆ Set.range (𝒰.f i) := by
    rintro z ⟨w, rfl⟩
    have hs : f w ⤳ f x := (IsLocalRing.specializes_closedPoint w).map f.continuous
    exact hs.mem_open (𝒰.f i).isOpenEmbedding.isOpen_range ⟨y, hy⟩
  exact ⟨i, IsOpenImmersion.lift (𝒰.f i) f h, IsOpenImmersion.lift_fac _ _ _⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem chart_generic_slope_ne_zero (k : Type u) [Field k] (i j : Bool)
    (hij : i ≠ j) {K : Type u} [Field K] (a b : qA k →+* K)
    (h : Spec.map (CommRingCat.ofHom a) ≫ (qB k).f i =
      Spec.map (CommRingCat.ofHom b) ≫ (qB              k).f j) : a (qE         k) ≠ 0 := by
  let x : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hp : (qB k).f i (Spec.map (CommRingCat.ofHom a) x) ∈
      Set.range ((qB              k).f j) := by
    refine ⟨Spec.map (CommRingCat.ofHom b) x, ?_⟩
    exact (congrFun (congrArg (fun g : Spec (CommRingCat.of K) ⟶ zf k =>
      (g : _ → _)) h) x).symm
  have hn := (gluing_cross_range (zK k) (chartInr k) j i (Ne.symm hij) _).mp hp
  have hRange : Set.range (if i then chartInr k else zK k) =
      (PrimeSpectrum.basicOpen (qE         k)).1 := by
    cases i
    · rw [if_neg Bool.false_ne_true]
      exact zh k false
    · rw [if_pos rfl]
      exact zh k true
  rw [hRange] at hn
  change a (qE k) ∉ x.asIdeal at hn
  exact fun he => hn (he ▸ x.asIdeal.zero_mem)

private theorem resolution_local_hom_ext (k : Type u) [Field k]
    {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
    (a : R →+* K) (ha : Function.Injective a)
    (f g : Spec (CommRingCat.of R) ⟶ zf k)
    (h : Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom a) ≫ g) : f = g := by
  letI (i : Bool) : IsOpenImmersion ((qB k).f i) :=
    qk (zK k) (chartInr k) i
  obtain ⟨i, f', hf⟩ := spec_local_factors (qB k) f
  obtain ⟨j, g', hg⟩ := spec_local_factors (qB k) g
  let ψ := (Scheme.Spec.preimage f').unop.hom
  let θ := (Scheme.Spec.preimage g').unop.hom
  have hf' : Spec.map (CommRingCat.ofHom ψ) ≫ (qB              k).f i = f := by
    change Scheme.Spec.map (Scheme.Spec.preimage f') ≫ _ = _
    rw [Scheme.Spec.map_preimage, hf]
  have hg' : Spec.map (CommRingCat.ofHom θ) ≫ (qB              k).f j = g := by
    change Scheme.Spec.map (Scheme.Spec.preimage g') ≫ _ = _
    rw [Scheme.Spec.map_preimage, hg]
  have hK : Spec.map (CommRingCat.ofHom (a.comp ψ)) ≫ (qB k).f i =
      Spec.map (CommRingCat.ofHom (a.comp θ)) ≫ (qB              k).f j := by
    rw [← hf', ← hg', ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
    exact h
  have sameChart (l : Bool) (p q : qA k →+* R)
      (he : Spec.map (CommRingCat.ofHom (a.comp p)) ≫ (qB k).f l =
        Spec.map (CommRingCat.ofHom (a.comp q)) ≫ (qB              k).f l) : p = q := by
    have hpq := specMap_ring_injective ((cancel_mono ((qB k).f l)).1 he)
    exact RingHom.ext fun z => ha (DFunLike.congr_fun hpq z)
  by_cases hij : i = j
  · subst j
    have hpq := sameChart i ψ θ hK
    exact hf'.symm.trans (hpq ▸ hg')
  have hne := chart_generic_slope_ne_zero k i j hij (a.comp ψ) (a.comp θ) hK
  have he : (!i) = j := by cases i <;> cases j <;> simp_all
  obtain ⟨φ, hφ, hs⟩ := chart_unit_switch k i (a.comp ψ) (isUnit_iff_ne_zero.mpr hne)
  rw [he] at hs
  have hφθ := specMap_ring_injective ((cancel_mono ((qB k).f j)).1 (hs.trans hK))
  rw [hφθ] at hφ
  have hunit : IsUnit (ψ (qE         k)) := by
    have hm : ψ (qE         k) * θ (qE         k) = 1 := by
      apply ha
      rw [map_mul, map_one]
      exact hφ
    exact ⟨⟨ψ (qE         k), θ (qE         k), hm, by rwa [mul_comm]⟩, rfl⟩
  obtain ⟨ψ', _, hψ'⟩ := chart_unit_switch k i ψ hunit
  rw [he] at hψ'
  have hψ'K := congrArg (fun b => Spec.map (CommRingCat.ofHom a) ≫ b) hψ'
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at hψ'K
  have hψ'θ := sameChart j ψ' θ (hψ'K.trans hK)
  rw [hψ'θ] at hψ'
  exact hf'.symm.trans (hψ'.symm.trans hg')

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_valuative_unique (k : Type u) [Field k] (t : Bool) :
    ValuativeCriterion.Uniqueness (qG            k t) := by
  intro S
  constructor
  intro f g
  ext
  exact resolution_local_hom_ext k (algebraMap S.R S.K) (IsFractionRing.injective S.R S.K)
    f.l g.l (f.fac_left.trans g.fac_left.symm)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem resolution_proper (k : Type u) [Field k] (t : Bool) :
    IsProper (qG            k t) := by
  letI := resolution_noetherian k
  letI := resolution_locallyOfFiniteType k t
  have h : ValuativeCriterion.Existence (qG k t) := resolution_valuative_exists k t
  have h' : ValuativeCriterion.Uniqueness (qG k t) := resolution_valuative_unique k t
  letI := UniversallyClosed.of_valuativeCriterion _ h
  letI := IsSeparated.of_valuativeCriterion _ h'
  exact ⟨⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_proper (k : Type u) [Field k] :
    IsProper (qH                k) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (qO k)]
  intro t
  have h := counterexample_pullback k t
  change IsProper (pullback.snd (qH k) ((qO k).f t))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) h.isoPullback.hom _).1
  rw [h.isoPullback_hom_snd]
  exact resolution_proper k t

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_puncture_isPullback (k : Type u) [Field k] (t : Bool) :
    IsPullback (qN k t ≫ (qX k).f t) (𝟙 _)
      (qH                k) ((qF            k).ι ≫ (qO                   k).f t) := by
  have h : IsPullback (qN k t) (𝟙 _) (qG k t)
      (qF            k).ι := by
    apply IsPullback.flip
    apply IsOpenImmersion.isPullback
    · rw [punctureToResolution_fac, Category.id_comp]
    · ext x
      change qG k t x ∈ Set.range (qF k).ι ↔
        x ∈ Set.range (qN k t)
      rw [punctureToResolution_range, Scheme.Opens.range_ι]
      rfl
  exact h.paste_horiz (counterexample_pullback k t)

private theorem spec_surjective_residue_isIso {R k : Type u} [CommRing R] [Field k]
    (β : R →+* k) (hβ : Function.Surjective β) :
    IsIso (Spec.map (Scheme.descResidueField
      (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom β))))) := by
  let f := Spec.map (CommRingCat.ofHom β)
  let x := f (IsLocalRing.closedPoint k)
  let q := Scheme.descResidueField (Scheme.stalkClosedPointTo f)
  have hg := Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom β)
  have hs : Function.Surjective (Scheme.stalkClosedPointTo f) := by
    intro a
    obtain ⟨b, rfl⟩ := hβ a
    let c := (Scheme.ΓSpecIso (CommRingCat.of R)).inv b
    refine ⟨(Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial c, ?_⟩
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) c
    change Scheme.stalkClosedPointTo f ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial c) =
      β ((Scheme.ΓSpecIso (CommRingCat.of R)).hom c) at h
    rw [h]
    congr 1
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id) b
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨b, rfl⟩ := hs a
    refine ⟨(Spec (CommRingCat.of R)).residue x b, ?_⟩
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_descResidueField
      (Scheme.stalkClosedPointTo f))) b
  let e := RingEquiv.ofBijective q.hom ⟨q.hom.injective, hq⟩
  change IsIso (Scheme.Spec.map e.toCommRingCatIso.op.hom)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem overlap_unit_monomial (k : Type u) [Field k] (u : (qP k)ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑u * qK k (qE k) ^ n =
        qK          k (MvPolynomial.C c) * qK          k (qE         k) ^ m := by
  let a := qK k
  let s := qE k
  obtain ⟨⟨p, r⟩, hp⟩ := IsLocalization.surj (Submonoid.powers s) (u : qP k)
  obtain ⟨⟨q, r'⟩, hq⟩ := IsLocalization.surj (Submonoid.powers s)
    ((u⁻¹ : (qP k)ˣ) : qP k)
  obtain ⟨n, hn⟩ := r.property
  obtain ⟨n', hn'⟩ := r'.property
  change (u : qP k) * a r.val = a p at hp
  change ((u⁻¹ : (qP k)ˣ) : qP k) * a r'.val = a q at hq
  rw [← hn, map_pow] at hp
  rw [← hn', map_pow] at hq
  have hinj : Function.Injective a := IsLocalization.injective (qP k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero none))
  have hpq : p * q = s ^ (n + n') := by
    apply hinj
    rw [map_mul, ← hp, ← hq, map_pow, pow_add]
    calc
      _ = (↑u * ↑(u⁻¹) : qP          k) * (a s ^ n * a s ^ n') := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow (MvPolynomial.X_prime (R := k) (i := (none : Option Bool)))
    (n + n')).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hm.symm
  obtain ⟨c, hc, hc'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  refine ⟨c, m, n, hc, ?_⟩
  change (u : qP k) * a s ^ n = a (MvPolynomial.C c) * a s ^ m
  rw [hp, ← hv, hc', map_mul, map_pow, mul_comm]

private abbrev qy (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ cone k :=
  Spec.map (CommRingCat.ofHom (qt k))

private abbrev vertexFiber (k : Type u) [Field k] (t : Bool) :=
  pullback (qG k t) (qy k)

private abbrev polyChart (k : Type u) [Field k] := Spec (CommRingCat.of (Polynomial k))

private abbrev polyStructuralMap (k : Type u) [Field k] : polyChart k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C (R := k)))

private abbrev zE (k : Type u) [Field k] :
    polyChart k ⟶ Spec (CommRingCat.of (qA k)) :=
  Spec.map (CommRingCat.ofHom (qD k))

private def qI (k : Type u) [Field k] (t i : Bool) :
    polyChart k ⟶ vertexFiber k t :=
  pullback.lift (zE                 k ≫ (qB              k).f i) (polyStructuralMap k) (by
    rw [Category.assoc, zP]
    exact (chartZeroSection_isPullback k t i).w)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem zQ (k : Type u) [Field k] (t i : Bool) :
    IsPullback (qI k t i) (zE k)
      (pullback.fst (qG            k t) (qy        k)) ((qB              k).f i) := by
  apply IsPullback.of_right (h₁₂ := pullback.snd (qG k t) (qy k))
    (h₂₂ := qG k t) (v₁₃ := qy k)
  · have hc : qI k t i ≫ pullback.snd (qG k t) (qy k) =
        polyStructuralMap k := pullback.lift_snd _ _ _
    rw [hc, zP]
    exact (chartZeroSection_isPullback k t i).flip
  · exact pullback.lift_fst _ _ _
  · exact (IsPullback.of_hasPullback (qG k t) (qy k)).flip

private def vertexFiberCover (k : Type u) [Field k] (t : Bool) : (vertexFiber k t).OpenCover where
  I₀ := Bool
  X _ := polyChart k
  f := qI k t
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro z
      obtain ⟨i, x, hx⟩ := (qB k).exists_eq
        (pullback.fst (qG k t) (qy k) z)
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
        (zQ k t i) z x hx.symm
      exact ⟨i, w, hw⟩
    · intro i
      letI : IsOpenImmersion ((qB k).f i) :=
        qk (zK k) (chartInr k) i
      exact IsOpenImmersion.of_isPullback (zQ k t i).flip inferInstance

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem vertexFiber_smooth (k : Type u) [Field k] (t : Bool) :
    Smooth (pullback.snd (qG            k t) (qy        k)) := by
  let 𝒰 := vertexFiberCover k t
  letI (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (polyChart k))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) 𝒰
  intro i
  apply HasRingHomProperty.appTop (P := @Smooth)
  change Smooth (qI k t i ≫ pullback.snd (qG k t) (qy k))
  have hc : qI k t i ≫ pullback.snd (qG k t) (qy k) =
      polyStructuralMap k := pullback.lift_snd _ _ _
  rw [hc, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (Polynomial k)).Smooth
  apply RingHom.smooth_algebraMap.mpr
  exact Algebra.Smooth.mk

private theorem open_residue_isIso {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsOpenImmersion f) (x : X) : IsIso (f.residueFieldMap x) := by
  letI := hf
  infer_instance

private theorem smooth_of_source_iso {A B C : Scheme.{u}} (e : A ≅ B) (f : B ⟶ C)
    (h : Smooth (e.hom ≫ f)) : Smooth f := by
  letI := h
  have h' : Smooth (e.inv ≫ (e.hom ≫ f)) := inferInstance
  simpa using h'

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_regular_fiber_isIso (k : Type u) [Field k] (t : Bool)
    (y : cone k) (hy : y ≠ zg k) :
    IsIso ((qH                k).fiberToSpecResidueField ((qO                   k).f t y)) := by
  letI : IsOpenImmersion ((qO k).f t) :=
    qk (qF k).ι (qF k).ι t
  let i := (qF k).ι ≫ (qO k).f t
  letI : IsOpenImmersion i := by dsimp [i]; infer_instance
  let z := (qO k).f t y
  let g := (qT k).fromSpecResidueField z
  let w : (qF k).toScheme := ⟨y, hy⟩
  letI : IsIso (i.residueFieldMap w) := open_residue_isIso (f := i) (by infer_instance) w
  let e : Spec ((qF k).toScheme.residueField w) ⟶
      Spec ((qT k).residueField z) := Spec.map (i.residueFieldMap w)
  letI : IsIso e := by
    dsimp only [e]
    change IsIso (Scheme.Spec.map (i.residueFieldMap w).op)
    infer_instance
  let l : Spec ((qT k).residueField z) ⟶ (qF k).toScheme :=
    inv e ≫ (qF k).toScheme.fromSpecResidueField w
  have h := (IsPullback.id_vert l).paste_horiz (counterexample_puncture_isPullback k t)
  change IsPullback _ (𝟙 _) (qH k) (l ≫ i) at h
  have hl : l ≫ i = g := by
    change (inv e ≫ (qF k).toScheme.fromSpecResidueField w) ≫ i = g
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsIso.inv_hom_id_assoc e g
  rw [hl] at h
  change IsIso (pullback.snd (qH k) g)
  letI : IsIso (h.isoPullback.hom ≫ pullback.snd (qH                k) g) := by
    rw [h.isoPullback_hom_snd]
    infer_instance
  exact IsIso.of_isIso_comp_left h.isoPullback.hom _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_regular_fiber_properties (k : Type u) [Field k] (t : Bool)
    (y : cone k) (hy : y ≠ zg k) :
    let f := (qH k).fiberToSpecResidueField ((qO k).f t y)
    Smooth f ∧ ProjectiveMorphism f := by
  intro f
  letI : IsIso f := counterexample_regular_fiber_isIso k t y hy
  exact ⟨inferInstance, projective_of_proper_affine f⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_vertex_fiber_smooth (k : Type u) [Field k] (t : Bool) :
    Smooth ((qH k).fiberToSpecResidueField
      ((qO                   k).f t (zg         k))) := by
  let b : cone k ⟶ qT k := (qO k).f t
  letI : IsOpenImmersion b := qk (qF k).ι (qF k).ι t
  let x : cone k := (qy k) (IsLocalRing.closedPoint k)
  let z := b x
  let q : Spec (CommRingCat.of k) ⟶ Spec ((cone k).residueField x) :=
    Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (qy k)))
  letI : IsIso q := spec_surjective_residue_isIso _ (coneResidue_surjective k)
  let r : Spec ((cone k).residueField x) ⟶ Spec ((qT k).residueField z) :=
    Spec.map (b.residueFieldMap x)
  letI : IsIso (b.residueFieldMap x) := open_residue_isIso (f := b) (by infer_instance) x
  letI : IsIso r := by
    dsimp only [r]
    change IsIso (Scheme.Spec.map (b.residueFieldMap x).op)
    infer_instance
  let e : Spec (CommRingCat.of k) ≅ Spec ((qT k).residueField z) :=
    (asIso q) ≪≫ (asIso r)
  have he : e.hom ≫ (qT          k).fromSpecResidueField z = qy        k ≫ b := by
    change (q ≫ Spec.map (b.residueFieldMap x)) ≫ _ = _
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
    rw [Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  let h := (IsPullback.of_hasPullback (qG k t) (qy k)).paste_horiz
    (counterexample_pullback k t)
  let p := pullback.snd (qG k t) (qy k)
  have hp : IsPullback (pullback.fst (qG k t) (qy k) ≫ (qX k).f t)
      (p ≫ e.hom) (qH                k) ((qT          k).fromSpecResidueField z) := by
    exact h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp [p])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  change Smooth (pullback.snd (qH k) ((qT k).fromSpecResidueField z))
  apply smooth_of_source_iso hp.isoPullback
  rw [hp.isoPullback_hom_snd]
  letI : Smooth p := vertexFiber_smooth k t
  infer_instance

section SpecEvaluation

private def qn {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(X, U) →+* R :=
  (f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

private theorem evalSpec_restrict {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U V : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U)
    (hUV : U ≤ V) (s : Γ(X, V)) :
    qn f h (restrictSection hUV s) =
      qn       f (h.trans (f.preimage_mono hUV)) s := by
  change (((X.presheaf.map (homOfLE hUV).op) ≫ f.appLE U ⊤ h) ≫
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom) s = _
  rw [Scheme.Hom.map_appLE]
  rfl

private theorem evalSpec_comp {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (g : R →+* S) {U : X.Opens}
    (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom g) ≫ f) ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    qn       (Spec.map (CommRingCat.ofHom g) ≫ f) h' s = g (qn       f h s) := by
  let a := CommRingCat.ofHom g
  change (((Spec.map a ≫ f).appLE U ⊤ h') ≫ (Scheme.ΓSpecIso _).hom) s =
    ((f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom) ≫ a) s
  have hc : f.appLE U ⊤ h ≫ (Spec.map a).appTop = (Spec.map a ≫ f).appLE U ⊤ h' := by
    have hh : (⊤ : (Spec (CommRingCat.of S)).Opens) ≤ (Spec.map a) ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    change f.appLE U ⊤ h ≫ (Spec.map a).appLE ⊤ ⊤ hh = _
    exact Scheme.Hom.appLE_comp_appLE (Spec.map a) f U ⊤ ⊤ h hh
  rw [← hc, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

private theorem top_le_preimage_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens)
    (h : f (IsLocalRing.closedPoint R) ∈ U) : ⊤ ≤ f ⁻¹ᵁ U :=
  ((IsLocalRing.closedPoint_mem_iff (f ⁻¹ᵁ U)).mp h).ge

private theorem evalSpec_basicOpen {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    f (IsLocalRing.closedPoint R) ∈ X.basicOpen s ↔ IsUnit (qn       f h s) := by
  have hx : f (IsLocalRing.closedPoint R) ∈ U := h trivial
  rw [X.mem_basicOpen s _ hx]
  have he := Scheme.germ_stalkClosedPointTo f U hx
  have es : Scheme.stalkClosedPointTo f (X.presheaf.germ U _ hx s) = qn       f h s := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) s
  rw [← es]
  exact (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom _).symm

private abbrev zu {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    Spec (CommRingCat.of (Localization.AtPrime x.asIdeal)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)))

private theorem atPrimeToSpec_point {R : Type u} [CommRing R] (x : PrimeSpectrum R) :
    zu            x (IsLocalRing.closedPoint _) = x := by
  apply PrimeSpectrum.ext
  ext r
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ x.asIdeal r

private abbrev qu (R : Type u) [CommRing R] [IsDomain R] :
    Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))

private theorem genericToSpec_point (R : Type u) [CommRing R] [IsDomain R] :
    qu            R (IsLocalRing.closedPoint _) = (⊥ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.asIdeal_bot]
  ext r
  change algebraMap R (FractionRing R) r ∈ IsLocalRing.maximalIdeal (FractionRing R) ↔ r = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  exact map_eq_zero_iff _ (IsFractionRing.injective R _)

private theorem qf {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} (f : Spec (CommRingCat.of R) ⟶ X)
    {U : X.Opens} (x : PrimeSpectrum R) (h : f x ∈ U) : f (⊥ : PrimeSpectrum R) ∈ U :=
  (((PrimeSpectrum.le_iff_specializes _ x).mp bot_le).map f.continuous).mem_open U.2 h

private theorem qq {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens) (h : f (⊥ : PrimeSpectrum R) ∈ U) :
    ⊤ ≤ (qu            R ≫ f) ⁻¹ᵁ U := by
  apply top_le_preimage_of_closedPoint
  change f (qu R (IsLocalRing.closedPoint _)) ∈ U
  rwa [genericToSpec_point]

private theorem local_eval_mem {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (U : X.Opens) (x : PrimeSpectrum R) (h : f x ∈ U) :
    ⊤ ≤ (zu            x ≫ f) ⁻¹ᵁ U := by
  apply top_le_preimage_of_closedPoint
  change f (zu x (IsLocalRing.closedPoint _)) ∈ U
  rwa [atPrimeToSpec_point]

private theorem zi {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U V : X.Opens}
    (hU : ⊤ ≤ f ⁻¹ᵁ U) (hV : ⊤ ≤ f ⁻¹ᵁ V) : ⊤ ≤ f ⁻¹ᵁ (U ⊓ V) :=
  fun _ hx => ⟨hU hx, hV hx⟩

private def evalTransition {R : Type u} [CommRing R] {X : Scheme.{u}}
    (L : OMA.S_mo_327225.LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j : X) (hi : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen i) (hj : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen j) :
    Rˣ :=
  Units.map (qn f (zi f hi hj)).toMonoidHom (L.transition i j)

private theorem evalTransition_cocycle {R : Type u} [CommRing R] {X : Scheme.{u}}
    (L : OMA.S_mo_327225.LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j k : X) (hi : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen i) (hj : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen j)
    (hk : ⊤ ≤ f ⁻¹ᵁ L.trivializingOpen k) :
    evalTransition L f i j hi hj * evalTransition L f j k hj hk =
      evalTransition L f i k hi hk := by
  let W := (L.trivializingOpen i ⊓ L.trivializingOpen j) ⊓ L.trivializingOpen k
  let hW : ⊤ ≤ f ⁻¹ᵁ W := zi f (zi f hi hj) hk
  apply Units.ext
  change qn f (zi f hi hj) (L.transition i j).val *
    qn f (zi f hj hk) (L.transition j k).val =
    qn f (zi f hi hk) (L.transition i k).val
  have h := congrArg (qn f hW) (L.cocycle i j k)
  simpa only [map_mul, evalSpec_restrict] using h

end SpecEvaluation
section FactorOrders

open UniqueFactorizationMonoid
open scoped BigOperators nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
  [UniqueFactorizationMonoid R]

local instance : DecidableEq R := Classical.decEq R

private abbrev qY (R : Type*) [CommRing R] := (FractionRing R)ˣ

private def qW (a : R) (ha : a ≠ 0) : qY R :=
  Units.mk0 (algebraMap R (FractionRing R) a)
    (fun h => ha ((IsFractionRing.injective R _) (h.trans (map_zero _).symm)))

private theorem fractionUnit_mul (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    qW           (a * b) (mul_ne_zero ha hb) = qW           a ha * qW           b hb := by
  ext
  exact map_mul _ _ _

private theorem qx (z : qY R) :
    ∃ (a b : R) (ha : a ≠ 0) (hb : b ≠ 0), z = qW           a ha / qW           b hb := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective R (z : FractionRing R)
  have ha : a ≠ 0 := by
    intro ha
    simp [ha] at h
    exact z.ne_zero h.symm
  exact ⟨a, b, ha, nonZeroDivisors.ne_zero hb, Units.ext h.symm⟩

private def qd          (p : R) (z : qY       R) : ℤ := by
  let a := (qx z).choose
  let b := (qx z).choose_spec.choose
  exact (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b)

private theorem factorOrder_div (p a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    qd p (qW a ha / qW b hb) =
      (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b) := by
  let z := qW a ha / qW b hb
  let x := (qx z).choose
  let y := (qx z).choose_spec.choose
  obtain ⟨hx, hy, h⟩ := (qx z).choose_spec.choose_spec
  change (Multiset.count p (normalizedFactors x) : ℤ) - Multiset.count p (normalizedFactors y) = _
  change z = qW x hx / qW y hy at h
  have he : a * y = x * b := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul]
    have e := congrArg (fun u : qY R => (u : FractionRing R)) h
    change algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
      algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) y at e
    exact (div_eq_div_iff (qW b hb).ne_zero (qW y hy).ne_zero).mp e
  have e := congrArg (fun r : R => Multiset.count p (normalizedFactors r)) he
  rw [normalizedFactors_mul ha hy, normalizedFactors_mul hx hb,
    Multiset.count_add, Multiset.count_add] at e
  change (Multiset.count p (normalizedFactors x) : ℤ) - Multiset.count p (normalizedFactors y) =
    (Multiset.count p (normalizedFactors a) : ℤ) - Multiset.count p (normalizedFactors b)
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact_mod_cast e.symm

private theorem factorOrder_apply (p a : R) (ha : a ≠ 0) :
    qd          p (qW           a ha) = Multiset.count p (normalizedFactors a) := by
  have h := factorOrder_div p a 1 ha one_ne_zero
  simpa [qW, Units.ext_iff] using h

private theorem factorOrder_mul (p : R) (x y : qY R) :
    qd          p (x * y) = qd          p x + qd          p y := by
  obtain ⟨a, b, ha, hb, rfl⟩ := qx x
  obtain ⟨c, d, hc, hd, rfl⟩ := qx y
  rw [div_mul_div_comm, ← fractionUnit_mul, ← fractionUnit_mul,
    factorOrder_div, factorOrder_div, factorOrder_div,
    normalizedFactors_mul ha hc, normalizedFactors_mul hb hd]
  simp only [Multiset.count_add, Nat.cast_add]
  omega

private def factorOrderHom (p : R) : qY R →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (qd p z)
  map_one' := by
    have h := factorOrder_mul p 1 1
    rw [one_mul] at h
    exact Multiplicative.toAdd.injective (by change qd p 1 = 0; omega)
  map_mul' x y := Multiplicative.toAdd.injective (factorOrder_mul p x y)

private theorem zv (p : R) (a b : qY R) :
    qd p (a / b) = qd p a - qd p b :=
  congrArg Multiplicative.toAdd (map_div (factorOrderHom p) a b)

private def qL (P : Ideal R) [P.IsPrime] :
    Localization.AtPrime P →+* FractionRing R :=
  IsLocalization.lift (M := P.primeCompl) (g := algebraMap R (FractionRing R)) (by
    intro x
    exact (qW x.val (fun h => x.property (h ▸ P.zero_mem))).isUnit)

omit [NormalizationMonoid R] [UniqueFactorizationMonoid R] in
private theorem qh (P : Ideal R) [P.IsPrime] (r : R) :
    qL P (algebraMap R (Localization.AtPrime P) r) =
      algebraMap R (FractionRing R) r := IsLocalization.lift_eq _ _

omit [NormalizationMonoid R] [UniqueFactorizationMonoid R] in
private theorem mapped_fraction_mk (P : Ideal R) [P.IsPrime]
    (a : R) (b : P.primeCompl) :
    qL P (IsLocalization.mk' (Localization.AtPrime P) a b) =
      algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b := by
  apply (eq_div_iff (qW b.val (fun h => b.property (h ▸ P.zero_mem))).ne_zero).mpr
  have h := congrArg (qL P) (IsLocalization.mk'_spec (Localization.AtPrime P) a b)
  change _ * algebraMap R (FractionRing R) b.val = _
  simpa only [map_mul, qh] using h

private theorem factorCount_eq_zero_of_outside (P : Ideal R) (p a : R) (hp : p ∈ P)
    (ha : a ∉ P) : Multiset.count p (normalizedFactors a) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro hm
  obtain ⟨r, hr⟩ := dvd_of_mem_normalizedFactors hm
  exact ha (hr ▸ P.mul_mem_right r hp)

private theorem factorOrder_of_local_unit (P : Ideal R) [P.IsPrime]
    (z : qY R) (p : R) (hp : p ∈ P)
    (hz : ∃ w : (Localization.AtPrime P)ˣ, Units.map (qL P).toMonoidHom w = z) :
    qd          p z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime P) P.primeCompl
    (w : Localization.AtPrime P)
  change IsLocalization.mk' (Localization.AtPrime P) a b = ↑w at hab
  have hau : IsUnit (algebraMap R (Localization.AtPrime P) a) := by
    rw [← IsLocalization.mk'_spec (Localization.AtPrime P) a b, hab]
    exact w.isUnit.mul ((IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr b.property)
  have ha : a ∉ P := (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp hau
  have he : Units.map (qL P).toMonoidHom w =
      qW a (fun h => ha (h ▸ P.zero_mem)) /
        qW           b.val (fun h => b.property (h ▸ P.zero_mem)) := by
    ext
    change qL P (w : Localization.AtPrime P) = _
    rw [← hab, mapped_fraction_mk]
    rfl
  rw [he, factorOrder_div, factorCount_eq_zero_of_outside P p a hp ha,
    factorCount_eq_zero_of_outside P p b.val hp b.property]
  simp

private theorem local_unit_of_factorOrder (P : Ideal R) [P.IsPrime]
    (z : qY R) (hz : ∀ p ∈ P, qd p z = 0) :
    ∃ w : (Localization.AtPrime P)ˣ, Units.map (qL               P).toMonoidHom w = z := by
  classical
  obtain ⟨a, b, ha, hb, rfl⟩ := qx z
  let fa := normalizedFactors a
  let fb := normalizedFactors b
  let ia := fa.filter (· ∈ P)
  let ib := fb.filter (· ∈ P)
  let oa := fa.filter (· ∉ P)
  let ob := fb.filter (· ∉ P)
  have hi : ia = ib := by
    apply Multiset.ext.mpr
    intro p
    by_cases hp : p ∈ P
    · have e := hz p hp
      rw [factorOrder_div] at e
      simp only [ia, ib, Multiset.count_filter, hp, if_true]
      change Multiset.count p (normalizedFactors a) = Multiset.count p (normalizedFactors b)
      exact_mod_cast sub_eq_zero.mp e
    · simp [ia, ib, Multiset.count_filter, hp]
  have hoa : oa.prod ∉ P := by
    intro h
    obtain ⟨r, hr, hr'⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹P.IsPrime› oa).mp h
    exact (Multiset.mem_filter.mp hr).2 hr'
  have hob : ob.prod ∉ P := by
    intro h
    obtain ⟨r, hr, hr'⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem ‹P.IsPrime› ob).mp h
    exact (Multiset.mem_filter.mp hr).2 hr'
  obtain ⟨u, hu⟩ := prod_normalizedFactors ha
  obtain ⟨v, hv⟩ := prod_normalizedFactors hb
  change fa.prod * ↑u = a at hu
  change fb.prod * ↑v = b at hv
  have hpa : ia.prod * oa.prod = fa.prod := by
    rw [← Multiset.prod_add]
    exact congrArg Multiset.prod (Multiset.filter_add_not (· ∈ P) _)
  have hpb : ib.prod * ob.prod = fb.prod := by
    rw [← Multiset.prod_add]
    exact congrArg Multiset.prod (Multiset.filter_add_not (· ∈ P) _)
  let A : R := oa.prod * ↑u
  let B : R := ob.prod * ↑v
  have huP : (u : R) ∉ P := fun h =>
    (Ideal.IsPrime.ne_top ‹P.IsPrime›) (P.eq_top_of_isUnit_mem h u.isUnit)
  have hvP : (v : R) ∉ P := fun h =>
    (Ideal.IsPrime.ne_top ‹P.IsPrime›) (P.eq_top_of_isUnit_mem h v.isUnit)
  have hA : A ∉ P := ‹P.IsPrime›.mul_notMem hoa huP
  have hB : B ∉ P := ‹P.IsPrime›.mul_notMem hob hvP
  let uA := ((IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime P) P A).mpr hA).unit
  let uB := ((IsLocalization.AtPrime.isUnit_to_map_iff
    (Localization.AtPrime P) P B).mpr hB).unit
  refine ⟨uA / uB, ?_⟩
  apply Units.ext
  rw [map_div, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  change qL P (↑uA) / qL P (↑uB) =
    algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b
  rw [IsUnit.unit_spec, IsUnit.unit_spec, qh,
    qh]
  have hna : ia.prod * A = a := by rw [← mul_assoc, hpa, hu]
  have hnb : ia.prod * B = b := by rw [hi, ← mul_assoc, hpb, hv]
  have hneq := (qW B (fun h => hB (h ▸ P.zero_mem))).ne_zero
  apply (div_eq_div_iff hneq (qW b hb).ne_zero).mpr
  change algebraMap R (FractionRing R) A * algebraMap R (FractionRing R) b =
    algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) B
  rw [← map_mul, ← map_mul, ← hna, ← hnb]
  ac_rfl

private theorem factorOrder_prod (p : R) {ι : Type*} (s : Finset ι) (f : ι → qY R) :
    qd          p (∏ i ∈ s, f i) = ∑ i ∈ s, qd          p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (factorOrderHom p).map_one' |> congrArg Multiplicative.toAdd
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, factorOrder_mul, ih]

private theorem factorOrder_zpow (p : R) (z : qY R) (n : ℤ) :
    qd          p (z ^ n) = n * qd          p z := by
  have h := congrArg Multiplicative.toAdd (map_zpow (factorOrderHom p) z n)
  change qd p (z ^ n) = n • qd p z at h
  simpa [zsmul_eq_mul] using h

private theorem exists_fraction_with_orders (S : Finset R)
    (hS : ∀ p ∈ S, Irreducible p ∧ normalize p = p) (d : R → ℤ) :
    ∃ z : qY       R, ∀ p : R, qd          p z = if p ∈ S then d p else 0 := by
  let z : qY R := ∏ q ∈ S.attach, qW q.val (hS q.val q.property).1.ne_zero ^ d q
  refine ⟨z, fun p => ?_⟩
  dsimp only [z]
  rw [factorOrder_prod]
  have hterm (q : S) : qd p (qW q.val (hS q.val q.property).1.ne_zero ^ d q) =
      d q * if p = q.val then 1 else 0 := by
    rw [factorOrder_zpow, factorOrder_apply, normalizedFactors_irreducible (hS _ q.property).1,
      (hS _ q.property).2]
    simp [Multiset.count_singleton, eq_comm]
  simp only [hterm]
  by_cases hp : p ∈ S
  · rw [if_pos hp, Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro q _ hq
      have hne : p ≠ q.val := fun e => hq (Subtype.ext e.symm)
      simp [hne, Ne.symm hne]
    · simp
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q _
    have hne : p ≠ q.val := fun e => hp (e ▸ q.property)
    simp [hne, Ne.symm hne]


private theorem zq (p : R)
    (hp : ¬ (Irreducible p ∧ normalize p = p)) (z : qY R) :
    qd          p z = 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := qx z
  have aux (r : R) : Multiset.count p (normalizedFactors r) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hr
    exact hp ⟨irreducible_of_normalized_factor p hr, normalize_normalized_factor p hr⟩
  rw [factorOrder_div, aux, aux]
  rfl

private def principalPrime (p : R) (hp : Irreducible p) : PrimeSpectrum R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime⟩

private theorem adjust_affine_frames (r : PrimeSpectrum R → qY R) (a : R) (ha : a ≠ 0)
    (haUnit : ∀ p : PrimeSpectrum R, a ∉ p.asIdeal →
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL p.asIdeal).toMonoidHom w = r p)
    (hUnit : ∀ p q : PrimeSpectrum R, p ≤ q →
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL p.asIdeal).toMonoidHom w = r q / r p) :
    ∃ b : qY R, ∀ q : PrimeSpectrum R,
      ∃ w : (Localization.AtPrime q.asIdeal)ˣ,
        Units.map (qL               q.asIdeal).toMonoidHom w = r q / b := by
  classical
  let S := (normalizedFactors a).toFinset
  have hS (p : R) (hp : p ∈ S) : Irreducible p ∧ normalize p = p := by
    have h := Multiset.mem_toFinset.mp hp
    exact ⟨irreducible_of_normalized_factor p h, normalize_normalized_factor p h⟩
  let d (p : R) : ℤ := if hp : Irreducible p then
    qd p (r (principalPrime p hp)) else 0
  obtain ⟨b, hb⟩ := exists_fraction_with_orders S hS d
  refine ⟨b, fun q => local_unit_of_factorOrder q.asIdeal _ fun p hpq => ?_⟩
  rw [zv, sub_eq_zero]
  by_cases hp : Irreducible p ∧ normalize p = p
  · let P := principalPrime p hp.1
    have hpP : p ∈ P.asIdeal := Ideal.subset_span (Set.mem_singleton p)
    have hPq : P ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpq)
    have he := factorOrder_of_local_unit P.asIdeal (r q / r P) p hpP (hUnit P q hPq)
    have heq : qd          p (r q) = qd          p (r P) := by
      rwa [zv, sub_eq_zero] at he
    rw [heq, hb]
    by_cases hPS : p ∈ S
    · rw [if_pos hPS]
      change _ = d p
      rw [show d p = qd p (r P) from dif_pos hp.1]
    · rw [if_neg hPS]
      have haP : a ∉ P.asIdeal := by
        intro h
        apply hPS
        apply Multiset.mem_toFinset.mpr
        exact (mem_normalizedFactors_iff' ha).mpr ⟨hp.1, hp.2, Ideal.mem_span_singleton.mp h⟩
      exact factorOrder_of_local_unit P.asIdeal (r P) p hpP (haUnit P haP)
  · rw [zq p hp, zq p hp]

end FactorOrders

section AffineFrames

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private theorem atPrime_generic_comp (x : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (qL x.asIdeal)) ≫ zu x =
      qu            R := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact qh _ r

private def genericTransition (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i j : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) : qY R :=
  evalTransition L (qu R ≫ f) i j (qq f _ hi) (qq f _ hj)

private def qa (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i) : qY R :=
  genericTransition L f i (f (⊥ : PrimeSpectrum R)) hi (L.mem_trivializingOpen _)

private theorem evalSpec_congr {F : Type u} [CommRing F]
    {f g : Spec (CommRingCat.of F) ⟶ X} (e : f = g) (U : X.Opens)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(X,U)) :
    qn       f hf s = qn       g hg s := by
  subst g
  rfl

private theorem genericTransition_is_local (L : LineBundle X)
    (f : Spec (CommRingCat.of R) ⟶ X) (p : PrimeSpectrum R) (i j : X)
    (hi : f p ∈ L.trivializingOpen i) (hj : f p ∈ L.trivializingOpen j) :
    ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (qL p.asIdeal).toMonoidHom w =
        genericTransition L f i j (qf                 f p hi) (qf                 f p hj) := by
  let a := qL p.asIdeal
  let g := zu p ≫ f
  let hi' := local_eval_mem f _ p hi
  let hj' := local_eval_mem f _ p hj
  refine ⟨evalTransition L g i j hi' hj', Units.ext ?_⟩
  change a (qn g (zi g hi' hj') (L.transition i j).val) = _
  let g' := Spec.map (CommRingCat.ofHom a) ≫ g
  have hgg : g' = qu            R ≫ f := by
    dsimp only [g', g, a]
    rw [← Category.assoc, atPrime_generic_comp]
  have hcover : ⊤ ≤ g' ⁻¹ᵁ (L.trivializingOpen i ⊓ L.trivializingOpen j) := by
    rw [hgg]
    exact qq f _ ⟨qf f p hi, qf f p hj⟩
  rw [← evalSpec_comp g a (zi g hi' hj') hcover]
  exact evalSpec_congr hgg _ _ _ _

private theorem genericFrameValue_relation (L : LineBundle X)
    (f : Spec (CommRingCat.of R) ⟶ X) (i j : X)
    (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) :
    qa L f i hi / qa L f j hj =
      genericTransition L f i j hi hj := by
  apply (div_eq_iff_eq_mul).mpr
  exact (evalTransition_cocycle L (qu R ≫ f) i j _
    (qq f _ hi) (qq f _ hj)
    (qq f _ (L.mem_trivializingOpen _))).symm

private theorem affine_frame_exists [NormalizationMonoid R] [UniqueFactorizationMonoid R]
    (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X) :
    ∃ b : qY R, ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL p.asIdeal).toMonoidHom w =
          qa                L f i (qf                 f p hi) / b := by
  let g := f (⊥ : PrimeSpectrum R)
  let r (q : PrimeSpectrum R) : qY R :=
    qa L f (f q) (qf f q (L.mem_trivializingOpen _))
  obtain ⟨_, ⟨a, rfl⟩, hga, ha⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (PrimeSpectrum.isBasis_basic_opens (R := R))
    (U := f ⁻¹ᵁ L.trivializingOpen g) (x := (⊥ : PrimeSpectrum R)) (L.mem_trivializingOpen g)
  have ha₀ : a ≠ 0 := by
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot] using hga
  have h₁ (p : PrimeSpectrum R) (hp : a ∉ p.asIdeal) :
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL p.asIdeal).toMonoidHom w = r p :=
    genericTransition_is_local L f p (f p) g (L.mem_trivializingOpen _)
      (ha ((PrimeSpectrum.mem_basicOpen _ _).mpr hp))
  have h₂ (p q : PrimeSpectrum R) (hpq : p ≤ q) :
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL               p.asIdeal).toMonoidHom w = r q / r p := by
    have hqp : f p ∈ L.trivializingOpen (f q) :=
      (((PrimeSpectrum.le_iff_specializes _ _).mp hpq).map f.continuous).mem_open
        (L.trivializingOpen (f q)).2 (L.mem_trivializingOpen _)
    rw [show r q / r p = genericTransition L f (f q) (f p)
        (qf f p hqp)
        (qf f p (L.mem_trivializingOpen _)) from
      genericFrameValue_relation ..]
    exact genericTransition_is_local L f p (f q) (f p) hqp (L.mem_trivializingOpen _)
  obtain ⟨b, hb⟩ := adjust_affine_frames r a ha₀ h₁ h₂
  refine ⟨b, fun p i hi => ?_⟩
  obtain ⟨w, hw⟩ := genericTransition_is_local L f p i (f p) hi (L.mem_trivializingOpen _)
  obtain ⟨v, hv⟩ := hb p
  refine ⟨w * v, ?_⟩
  rw [map_mul, hw, hv, ← genericFrameValue_relation, div_mul_div_cancel]

end AffineFrames

private theorem za {X : Scheme.{u}} {U V W : X.Opens}
    (hUV : U ≤ V) (hVW : V ≤ W) (s : Γ(X, W)) :
    restrictSection hUV (restrictSection hVW s) = restrictSection (hUV.trans hVW) s := by
  change ((X.presheaf.map (homOfLE hVW).op ≫ X.presheaf.map (homOfLE hUV).op) : _ ⟶ _) s = _
  rw [← Functor.map_comp]
  rfl

private theorem restrict_mul {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (r s : Γ(X,V)) :
    restrictSection h (r * s) = restrictSection h r * restrictSection h s :=
  map_mul (X.presheaf.map (homOfLE h).op).hom _ _

private theorem restrict_one {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) : restrictSection h (1 : Γ(X,V)) = 1 :=
  map_one (X.presheaf.map (homOfLE h).op).hom

private theorem flipInf {X : Scheme.{u}} (U : Bool → X.Opens) :
    U true ⊓ U false ≤ U false ⊓ U true :=
  le_inf inf_le_right inf_le_left

private def zR {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (i j : Bool) : Γ(X, U i ⊓ U j)ˣ :=
  match i, j with
  | false, false => 1
  | false, true => e
  | true, false => Units.map (X.presheaf.map (homOfLE (flipInf U)).op).hom.toMonoidHom e⁻¹
  | true, true => 1

private theorem twoOpenTransition_cocycle {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (i j k : Bool) :
    restrictSection (U := (U i ⊓ U j) ⊓ U k) inf_le_left (zR U e i j).val *
    restrictSection (inf_le_inf inf_le_right le_rfl) (zR U e j k).val =
    restrictSection (inf_le_inf inf_le_left le_rfl) (zR                U e i k).val := by
  cases i <;> cases j <;> cases k <;>
    simp only [zR, Units.val_one, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, restrict_one, one_mul, mul_one]
  · change restrictSection _ e.val * restrictSection _ (restrictSection _ (↑e⁻¹ : Γ(X, U false ⊓ U true))) = 1
    rw [za, ← restrict_mul, Units.mul_inv, restrict_one]
  · change restrictSection _ (restrictSection _ (↑e⁻¹ : Γ(X, U false ⊓ U true))) * restrictSection _ e.val = 1
    rw [za, ← restrict_mul, Units.inv_mul, restrict_one]

private theorem twoOpenSection_compatible {X : Scheme.{u}} (U : Bool → X.Opens)
    (e : Γ(X, U false ⊓ U true)ˣ) (a : ∀ i, Γ(X,U i))
    (ha : restrictSection inf_le_left (a false) =
      e.val * restrictSection inf_le_right (a true)) (i j : Bool) :
    restrictSection (U := U i ⊓ U j) inf_le_left (a i) =
      (zR                U e i j).val * restrictSection inf_le_right (a j) := by
  cases i <;> cases j
  · simp only [zR, Units.val_one, one_mul]
  · exact ha
  · let W := U true ⊓ U false
    have h := congrArg (restrictSection (U := W) (flipInf U)) ha
    rw [restrict_mul, za, za] at h
    change restrictSection (U := W) inf_le_right (a false) =
      restrictSection (flipInf U) e.val * restrictSection inf_le_left (a true) at h
    change restrictSection (U := W) inf_le_left (a true) =
      restrictSection (flipInf U) (↑e⁻¹ : Γ(X, U false ⊓ U true)) * restrictSection inf_le_right (a false)
    rw [h, ← mul_assoc, ← restrict_mul, Units.inv_mul, restrict_one, one_mul]
  · simp only [zR, Units.val_one, one_mul]

private theorem projective_of_two_affine_opens {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [Subsingleton Y]
    (U : Bool → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : ∀ x : X, x ∈ U false ∨ x ∈ U true)
    (e : Γ(X, U false ⊓ U true)ˣ)
    (a : ∀ (i j : Bool), Γ(X,U j))
    (ha : ∀ i, restrictSection inf_le_left (a i false) =
      e.val * restrictSection inf_le_right (a i true))
    (hbasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j) :
    ProjectiveMorphism f := by
  classical
  let c (x : X) := if x ∈ U false then false else true
  have hc (x : X) : x ∈ U (c x) := by
    dsimp only [c]
    split
    · assumption
    · exact (hcover x).resolve_left (by assumption)
  let L : LineBundle X := {
    trivializingOpen := fun x => U (c x)
    mem_trivializingOpen := hc
    transition := fun x y => zR U e (c x) (c y)
    cocycle := fun x y z => twoOpenTransition_cocycle U e (c x) (c y) (c z) }
  refine ⟨inferInstance, L, ?_⟩
  intro V _ x hx
  have htop : V = ⊤ := by
    apply top_unique
    intro y _
    exact (Subsingleton.elim (f x) y) ▸ hx
  let W := f ⁻¹ᵁ V
  have hW : W = ⊤ := by simp [W, htop]
  let s : PowerSection L W 1 := {
    coeff := fun y => restrictSection inf_le_right (a (c x) (c y))
    compatible := by
      intro i j
      change restrictSection _ (restrictSection _ (a (c x) (c i))) =
        (restrictSection _ (zR U e (c i) (c j)).val) ^ 1 *
          restrictSection _ (restrictSection _ (a (c x) (c j)))
      rw [pow_one, za, za]
      have hh := congrArg (restrictSection (U := W ⊓ (U (c i) ⊓ U (c j))) inf_le_right)
        (twoOpenSection_compatible U e (a (c x)) (ha (c x)) (c i) (c j))
      rw [restrict_mul, za, za] at hh
      exact hh }
  refine ⟨1, Nat.zero_lt_one, s, U (c x), hU _, hc x, ?_⟩
  have hcoeff (y : X) : X.basicOpen (s.coeff y) = U (c x) ⊓ U (c y) := by
    change X.basicOpen ((X.presheaf.map (homOfLE inf_le_right).op) (a (c x) (c y))) = _
    rw [Scheme.basicOpen_res, hbasic, hW, top_inf_eq]
    exact inf_eq_right.mpr (inf_le_right : U (c x) ⊓ U (c y) ≤ U (c y))
  ext y
  simp only [Set.mem_iUnion, hcoeff]
  exact ⟨fun h => ⟨y, h, hc y⟩, fun ⟨_, h, _⟩ => h⟩

section RegularFractions

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private theorem primeFractionMap_injective (P : Ideal R) [P.IsPrime] :
    Function.Injective (qL               P) := by
  apply (IsLocalization.lift_injective_iff (M := P.primeCompl) _).mpr
  intro a b
  have hQ : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective (M := P.primeCompl) _ (by
      intro x hx
      exact mem_nonZeroDivisors_of_ne_zero (fun h => (show x ∉ P from hx) (h.symm ▸ P.zero_mem)))
  exact ⟨fun e => congrArg _ (hQ e), fun e => congrArg _ ((IsFractionRing.injective R _) e)⟩

private theorem regular_fraction (z : FractionRing R)
    (h : ∀ p : PrimeSpectrum R, z ∈ Set.range (qL p.asIdeal)) :
    ∃ r : R, algebraMap R (FractionRing R) r = z := by
  obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective R z
  have hbf : algebraMap R (FractionRing R) b ≠ 0 :=
    (qW b (nonZeroDivisors.ne_zero hb)).ne_zero
  have hab : a ∈ Ideal.span ({b} : Set R) := by
    apply Ideal.mem_of_localization_maximal
    intro P hP
    letI : P.IsMaximal := hP
    obtain ⟨w, hw⟩ := h ⟨P, inferInstance⟩
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    refine ⟨w, (primeFractionMap_injective P) ?_⟩
    rw [map_mul, qh, qh]
    change algebraMap R (FractionRing R) a =
      algebraMap R (FractionRing R) b * qL P w
    rw [hw, ← hz, mul_comm]
    exact (div_mul_cancel₀ _ hbf).symm
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hab
  refine ⟨r, ?_⟩
  rw [← hz, hr, map_mul, mul_comm, mul_div_cancel_right₀ _ hbf]

private theorem regular_unit (z : qY R)
    (h : ∀ p : PrimeSpectrum R, ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (qL p.asIdeal).toMonoidHom w = z) :
    ∃ r : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom r = z := by
  obtain ⟨a, ha⟩ := regular_fraction (z : FractionRing R) (fun p => by
    obtain ⟨w, hw⟩ := h p
    exact ⟨w, congrArg Units.val hw⟩)
  obtain ⟨b, hb⟩ := regular_fraction ((z⁻¹ : qY       R) : FractionRing R) (fun p => by
    obtain ⟨w, hw⟩ := h p
    have hv : Units.map (qL               p.asIdeal).toMonoidHom w⁻¹ = z⁻¹ := by
      rw [map_inv, hw]
    exact ⟨↑w⁻¹, congrArg Units.val hv⟩)
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_one, ha, hb, Units.mul_inv]
  exact ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, Units.ext ha⟩

end RegularFractions

section FrameComparison

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] {X : Scheme.{u}}

private def qc (g : R →+* S) (h : Function.Injective g) :
    FractionRing R →+* FractionRing S :=
  IsFractionRing.lift (g := (algebraMap S (FractionRing S)).comp g)
    ((IsFractionRing.injective S _).comp h)

private theorem mapFraction_apply (g : R →+* S) (h : Function.Injective g) (r : R) :
    qc g h (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (g r) := IsFractionRing.lift_algebraMap _ _

private def mapAtPrime (g : R →+* S) (q : PrimeSpectrum S) :
    Localization.AtPrime (PrimeSpectrum.comap g q).asIdeal →+* Localization.AtPrime q.asIdeal :=
  IsLocalization.lift (M := (PrimeSpectrum.comap g q).asIdeal.primeCompl)
    (g := (algebraMap S (Localization.AtPrime q.asIdeal)).comp g)
    (fun r => (IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization.AtPrime q.asIdeal) q.asIdeal (g r)).mpr r.property)

private theorem mapAtPrime_fraction (g : R →+* S) (h : Function.Injective g) (q : PrimeSpectrum S) :
    (qL q.asIdeal).comp (mapAtPrime g q) =
      (qc          g h).comp (qL               (PrimeSpectrum.comap g q).asIdeal) := by
  apply IsLocalization.ringHom_ext ((PrimeSpectrum.comap g q).asIdeal.primeCompl)
  ext r
  change qL q.asIdeal (mapAtPrime g q (algebraMap R _ r)) =
    qc g h (qL (PrimeSpectrum.comap g q).asIdeal (algebraMap R _ r))
  have he : mapAtPrime g q (algebraMap R _ r) = algebraMap S _ (g r) :=
    IsLocalization.lift_eq _ _
  rw [he, qh, qh, mapFraction_apply]

private theorem mapFraction_generic (g : R →+* S) (h : Function.Injective g) :
    Spec.map (CommRingCat.ofHom (qc g h)) ≫ qu R =
      qu            S ≫ Spec.map (CommRingCat.ofHom g) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (mapFraction_apply g h))

private theorem specMap_genericPoint (g : R →+* S) (h : Function.Injective g) :
    Spec.map (CommRingCat.ofHom g) (⊥ : PrimeSpectrum S) = (⊥ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  change Ideal.comap g (⊥ : PrimeSpectrum S).asIdeal = (⊥ : PrimeSpectrum R).asIdeal
  rw [PrimeSpectrum.asIdeal_bot, PrimeSpectrum.asIdeal_bot, Ideal.comap_bot_of_injective g h]

private theorem genericFrameValue_map (L : LineBundle X) (g : R →+* S)
    (hg : Function.Injective g) (f : Spec (CommRingCat.of R) ⟶ X)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S) ∈ L.trivializingOpen i) :
    Units.map (qc g hg).toMonoidHom (qa L f i hi) =
      qa                L (Spec.map (CommRingCat.ofHom g) ≫ f) i hj := by
  let j := f (⊥ : PrimeSpectrum R)
  have e : (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S) = j :=
    congrArg f (specMap_genericPoint g hg)
  let U := L.trivializingOpen i ⊓ L.trivializingOpen j
  let a := qc g hg
  let f₀ := qu R ≫ f
  let f₁ := qu S ≫ (Spec.map (CommRingCat.ofHom g) ≫ f)
  have hf : Spec.map (CommRingCat.ofHom a) ≫ f₀ = f₁ := by
    dsimp only [a, f₀, f₁]
    rw [← Category.assoc, mapFraction_generic, Category.assoc]
  have h₀ : ⊤ ≤ f₀ ⁻¹ᵁ U := qq f _ ⟨hi, L.mem_trivializingOpen j⟩
  have h₁ : ⊤ ≤ f₁ ⁻¹ᵁ U := qq (Spec.map (CommRingCat.ofHom g) ≫ f) _
    ⟨hj, e ▸ L.mem_trivializingOpen _⟩
  apply Units.ext
  have he (j' : X) (h : j' = j) (hh : ⊤ ≤ f₁ ⁻¹ᵁ (L.trivializingOpen i ⊓ L.trivializingOpen j')) :
      qn       f₁ hh (L.transition i j').val = qn       f₁ h₁ (L.transition i j).val := by
    subst j'
    rfl
  let j' := (Spec.map (CommRingCat.ofHom g) ≫ f) (⊥ : PrimeSpectrum S)
  change a (qn f₀ h₀ (L.transition i j).val) =
    qn f₁ (zi f₁ (qq _ _ hj)
      (qq _ _ (L.mem_trivializingOpen j'))) (L.transition i j').val
  rw [he j' e _]
  let h₂ : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ f₀) ⁻¹ᵁ U := hf.symm ▸ h₁
  rw [← evalSpec_comp f₀ a h₀ h₂]
  exact evalSpec_congr hf U h₂ h₁ _

private def zJ (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (b : qY R) : Prop :=
  ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
    ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
      Units.map (qL p.asIdeal).toMonoidHom w =
        qa L f i (qf f p hi) / b

private theorem localized_frame (L : LineBundle X) (g : R →+* S)
    (hg : Function.Injective g) (f : Spec (CommRingCat.of R) ⟶ X)
    (b : qY R) (hb : zJ L f b) :
    zJ L (Spec.map (CommRingCat.ofHom g) ≫ f)
      (Units.map (qc          g hg).toMonoidHom b) := by
  intro q i hi
  let p := PrimeSpectrum.comap g q
  obtain ⟨w, hw⟩ := hb p i hi
  refine ⟨Units.map (mapAtPrime g q).toMonoidHom w, ?_⟩
  have he := congrArg (fun k : _ →+* _ => Units.map k.toMonoidHom w)
    (mapAtPrime_fraction g hg q)
  change Units.map (qL q.asIdeal).toMonoidHom
    (Units.map (mapAtPrime g q).toMonoidHom w) =
      Units.map (qc g hg).toMonoidHom
      (Units.map (qL p.asIdeal).toMonoidHom w) at he
  rw [he, hw, map_div, genericFrameValue_map]

private theorem affine_frame_ratio (L : LineBundle X) (f : Spec (CommRingCat.of R) ⟶ X)
    (b c : qY R) (hb : zJ L f b) (hc : zJ L f c) :
    ∃ v : Rˣ, Units.map (algebraMap R (FractionRing R)).toMonoidHom v = b / c := by
  apply regular_unit
  intro q
  obtain ⟨w, hw⟩ := hb q (f q) (L.mem_trivializingOpen _)
  obtain ⟨z, hz⟩ := hc q (f q) (L.mem_trivializingOpen _)
  refine ⟨z / w, ?_⟩
  rw [map_div, hw, hz]
  exact div_div_div_cancel_left _ _ _

end FrameComparison

private abbrev qj (k : Type u) [Field k] (t : Bool) : qT k :=
  (qO k).f t (zg k)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private def qe (k : Type u) [Field k] (t : Bool) :
    vertexFiber k t ≅ (qH                k).fiber (qj            k t) := by
  let b : cone k ⟶ qT k := (qO k).f t
  letI : IsOpenImmersion b := qk (qF k).ι (qF k).ι t
  let x : cone k := (qy k) (IsLocalRing.closedPoint k)
  let z := b x
  let q : Spec (CommRingCat.of k) ⟶ Spec ((cone k).residueField x) :=
    Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo (qy k)))
  letI : IsIso q := spec_surjective_residue_isIso _ (coneResidue_surjective k)
  let r : Spec ((cone k).residueField x) ⟶ Spec ((qT k).residueField z) :=
    Spec.map (b.residueFieldMap x)
  letI : IsIso (b.residueFieldMap x) := open_residue_isIso (f := b) (by infer_instance) x
  letI : IsIso r := by
    dsimp only [r]
    change IsIso (Scheme.Spec.map (b.residueFieldMap x).op)
    infer_instance
  let e : Spec (CommRingCat.of k) ≅ Spec ((qT k).residueField z) :=
    (asIso q) ≪≫ (asIso r)
  have he : e.hom ≫ (qT          k).fromSpecResidueField z = qy        k ≫ b := by
    change (q ≫ Spec.map (b.residueFieldMap x)) ≫ _ = _
    rw [Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
    rw [Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  let h := (IsPullback.of_hasPullback (qG k t) (qy k)).paste_horiz
    (counterexample_pullback k t)
  let p := pullback.snd (qG k t) (qy k)
  have hp : IsPullback (pullback.fst (qG k t) (qy k) ≫ (qX k).f t)
      (p ≫ e.hom) (qH                k) ((qT          k).fromSpecResidueField z) := by
    exact h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp [p])
      (by simp) (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  exact hp.isoPullback


private abbrev zH (k : Type u) [Field k] :=
  Localization.Away (Polynomial.X : Polynomial k)

private abbrev qr (k : Type u) [Field k] :
    Polynomial k →+* zH k := algebraMap _ _

private abbrev zn (k : Type u) [Field k] : zH k :=
  IsLocalization.Away.invSelf (Polynomial.X : Polynomial k)

private theorem zo (k : Type u) [Field k] :
    qr k Polynomial.X * zn k = 1 :=
  IsLocalization.Away.mul_invSelf _

private def qQ (k : Type u) [Field k] : Bool → Polynomial k →+* zH k
  | false => qr k
  | true => Polynomial.eval₂RingHom ((qr k).comp Polynomial.C) (zn k)

private def qm (k : Type u) [Field k] :
    qP k →+* zH k :=
  IsLocalization.Away.lift (qE k)
    (g := (qr k).comp (qD k))
    (by change IsUnit (qr k (qD k (qE k)))
        rw [show qD               k (qE         k) = Polynomial.X by simp [qD]]
        exact isUnit_iff_exists_inv.mpr ⟨_, zo k⟩)

private theorem zF (k : Type u) [Field k] (r : qA k) :
    qm k (qK k r) = qr k (qD k r) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem lineOverlapFromResolution_inv (k : Type u) [Field k] :
    qm                        k (zU           k) = zn             k := by
  have h := congrArg (qm k) (zS k)
  rw [map_mul, map_one, zF] at h
  rw [show qD               k (qE         k) = Polynomial.X by simp [qD]] at h
  calc
    _ = (zn k * qr k Polynomial.X) *
        qm                        k (zU           k) := by rw [mul_comm (zn k), zo, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private theorem lineOverlap_chart_comm (k : Type u) [Field k] (i : Bool) :
    Spec.map (CommRingCat.ofHom (qQ k i)) ≫ zE k =
      Spec.map (CommRingCat.ofHom (qm                        k)) ≫ resolutionOverlap k i := by
  cases i
  · rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (qm k)) ≫ zK k
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r => (zF k r).symm)
  · rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (qm k)) ≫
      (Spec.map (CommRingCat.ofHom (qb k)) ≫ zK k)
    rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change (qQ k true) (qD k (MvPolynomial.C r)) =
        qm k (qb k (qK k (MvPolynomial.C r)))
      rw [zb, qJ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        zF]
      simp [qD, qQ]
    · intro j
      change (qQ k true) (qD k (MvPolynomial.X j)) =
        qm k (qb k (qK k (MvPolynomial.X j)))
      rw [zb, qJ, MvPolynomial.eval₂Hom_X']
      cases j with
      | none =>
        rw [lineOverlapFromResolution_inv]
        simp [qD, qQ]
      | some j =>
        rw [map_mul, zF, zF]
        simp [qD, qQ]

private theorem lineOverlap_fiber_comm (k : Type u) [Field k] (t : Bool) :
    Spec.map (CommRingCat.ofHom (qQ k false)) ≫ qI k t false =
      Spec.map (CommRingCat.ofHom (qQ              k true)) ≫ qI               k t true := by
  apply pullback.hom_ext
  · simp only [Category.assoc, qI, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom (qQ k true))),
      lineOverlap_chart_comm, lineOverlap_chart_comm, Category.assoc, Category.assoc,
      zk k false true]
  · simp only [Category.assoc, qI, pullback.lift_snd]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    change qQ k false (Polynomial.C r) = qQ k true (Polynomial.C r)
    simp [qQ]

private instance vertexFiberChart_open (k : Type u) [Field k] (t i : Bool) :
    IsOpenImmersion (qI k t i) :=
  (vertexFiberCover k t).map_prop i

private theorem vertexFiberChart_cross_preimage (k : Type u) [Field k] (t i j : Bool)
    (hij : i ≠ j) :
    (qI k t i) ⁻¹ᵁ (qI k t j).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  ext x
  change qI k t i x ∈ Set.range (qI k t j) ↔ _
  have h := (zQ k t i).w
  have hf : pullback.fst (qG k t) (qy k) (qI k t i x) =
      (qB k).f i (zE k x) :=
    congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) h) x
  have hr : qI k t i x ∈ Set.range (qI k t j) ↔
      (qB              k).f i (zE                 k x) ∈ Set.range ((qB              k).f j) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨zE k z, ?_⟩
      have hh := congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _))
        (zQ k t j).w) z
      exact hh.symm.trans ((congrArg (pullback.fst (qG k t) (qy k)) hz).trans hf)
    · rintro ⟨z, hz⟩
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
        (zQ k t j) (qI k t i x) z (hf.trans hz.symm)
      exact ⟨w, hw⟩
  rw [hr, gluing_cross_range _ _ _ _ hij.symm]
  have hh : Set.range (if i then chartInr k else zK k) =
      ((PrimeSpectrum.basicOpen (qE         k)).1 : Set (Spec (CommRingCat.of (qA              k)))) := by
    cases i
    · exact zh k false
    · exact zh k true
  rw [hh]
  change qD k (qE k) ∉ x.asIdeal ↔ Polynomial.X ∉ x.asIdeal
  simp [qD]

private theorem lineOverlapMap_X (k : Type u) [Field k] :
    qQ              k true Polynomial.X = zn             k := by simp [qQ]

private def zB (k : Type u) [Field k] : zH k →+* zH k :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial k) (g := qQ              k true) (by
    rw [lineOverlapMap_X]
    exact isUnit_iff_exists_inv.mpr ⟨qr k Polynomial.X,
      (mul_comm _ _).trans (zo k)⟩)

private theorem lineOverlapSwap_apply (k : Type u) [Field k] (p : Polynomial k) :
    zB k (qr k p) = qQ k true p :=
  IsLocalization.Away.lift_eq _ _ _

private theorem lineOverlapSwap_inverse (k : Type u) [Field k] :
    zB              k (zn             k) = qr              k Polynomial.X := by
  have h := congrArg (zB k) (zo k)
  rw [map_mul, map_one, lineOverlapSwap_apply, lineOverlapMap_X] at h
  calc
    _ = (qr              k Polynomial.X * zn             k) * zB              k (zn             k) := by
      rw [zo, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private def lineOverlapSwapEquiv (k : Type u) [Field k] : zH k ≃+* zH k :=
  RingEquiv.ofBijective (zB              k) (show Function.Involutive (zB              k) from by
    have h : (zB              k).comp (zB              k) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
      apply Polynomial.ringHom_ext
      · intro r
        change zB k (zB k (qr k (Polynomial.C r))) =
          qr k (Polynomial.C r)
        simp [lineOverlapSwap_apply, qQ]
      · change zB k (zB k (qr k Polynomial.X)) =
          qr k Polynomial.X
        rw [lineOverlapSwap_apply, lineOverlapMap_X, lineOverlapSwap_inverse]
    intro z
    exact DFunLike.congr_fun h z).bijective

private theorem lineOverlapMap_true_comp (k : Type u) [Field k] :
    Spec.map (CommRingCat.ofHom (qQ k true)) =
      (Scheme.Spec.mapIso (lineOverlapSwapEquiv k).toCommRingCatIso.op).hom ≫
        Spec.map (CommRingCat.ofHom (qQ              k false)) := by
  change _ = Spec.map (CommRingCat.ofHom (zB k)) ≫
    Spec.map (CommRingCat.ofHom (qQ k false))
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (fun r => (lineOverlapSwap_apply k r).symm))

private instance lineOverlapMaps_open (k : Type u) [Field k] (i : Bool) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (qQ              k i))) := by
  cases i
  · exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Polynomial k))
      Polynomial.X
  · rw [lineOverlapMap_true_comp]
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (qQ k false))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Polynomial k)) Polynomial.X
    infer_instance

private theorem lineOverlapMaps_range (k : Type u) [Field k] (i : Bool) :
    (Spec.map (CommRingCat.ofHom (qQ k i))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) := by
  have h : (Spec.map (CommRingCat.ofHom (qQ k false))).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  cases i
  · exact h
  · have e := lineOverlapMap_true_comp k
    let I := Scheme.Spec.mapIso (lineOverlapSwapEquiv k).toCommRingCatIso.op
    change (Spec.map (CommRingCat.ofHom (qQ k true))).opensRange = _
    exact TopologicalSpace.Opens.ext (by
      change Set.range (Spec.map (CommRingCat.ofHom (qQ k true))) = _
      rw [e]
      change Set.range ((Spec.map (CommRingCat.ofHom (qQ k false))) ∘ I.hom) = _
      have hI : Set.range I.hom = Set.univ := by
        rw [Set.range_eq_univ]
        intro z
        exact ⟨I.inv z, congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) I.inv_hom_id) z⟩
      rw [Set.range_comp, hI, Set.image_univ]
      exact congrArg SetLike.coe h)

private theorem vertexFiber_irreducible (k : Type u) [Field k] (t : Bool) :
    IrreducibleSpace (vertexFiber k t) := by
  let d := Spec.map (CommRingCat.ofHom (qQ k true))
  let a := qr k
  have hinj : Function.Injective a := IsLocalization.injective (zH k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  letI : Nontrivial (zH k) := hinj.nontrivial
  letI : Nonempty (Spec (CommRingCat.of (zH              k))) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (zH k)
    letI := hP
    exact ⟨⟨P, inferInstance⟩⟩
  have hd : DenseRange d := d.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace d
  have hr : qI               k t true '' Set.range d ⊆ Set.range (qI               k t false) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom (qQ k false)) w,
      congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) (lineOverlap_fiber_comm k t)) w⟩
  have h : closure (Set.range (qI               k t false)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨i, x, rfl⟩ := (vertexFiberCover k t).exists_eq z
    cases i
    · exact subset_closure ⟨x, rfl⟩
    · have hs := image_closure_subset_closure_image (qI k t true).continuous
        (s := Set.range d)
      rw [hd.closure_range, Set.image_univ] at hs
      exact closure_mono hr (hs ⟨x, rfl⟩)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (vertexFiber k t))
  rw [← h]
  have hh := (IrreducibleSpace.isIrreducible_univ (polyChart k)).image
    (qI k t false) (qI k t false).continuous.continuousOn
  rw [Set.image_univ] at hh
  exact hh.closure

private theorem vertexFiber_nontrivial (k : Type u) [Field k] (t : Bool) :
    Nontrivial (vertexFiber k t) := by
  let p : PrimeSpectrum (Polynomial k) :=
    ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  refine ⟨⟨qI k t false p, qI k t false (⊥ : PrimeSpectrum (Polynomial k)), fun h => ?_⟩⟩
  have e := (qI k t false).isOpenEmbedding.injective h
  have hx : Polynomial.X ∈ p.asIdeal := Ideal.subset_span (Set.mem_singleton _)
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (e ▸ hx))

private theorem vertexFiber_not_affine (k : Type u) [Field k] (t : Bool) :
    ¬ IsAffine (vertexFiber k t) := by
  letI := resolution_proper k t
  letI := vertexFiber_irreducible k t
  letI := vertexFiber_nontrivial k t
  exact not_affine_of_proper_over_field (pullback.snd (qG k t) (qy k))

private theorem evalSpec_range_bijective {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion f]
    (U : X.Opens) (hU : U = f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ U) :
    Function.Bijective (qn       f h) := by
  rw [← f.image_top_eq_opensRange] at hU
  subst U
  have hh : (f.appIso ⊤).hom = f.appLE (f ''ᵁ ⊤) ⊤ h := f.appIso_hom' _
  unfold qn
  rw [← hh]
  exact (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.bijective.comp
    ((f.appIso ⊤).commRingCatIsoToRingEquiv.bijective)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem basicOpen_evalSpec {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens} (h : ⊤ ≤ f ⁻¹ᵁ U) (r : Γ(X,U)) :
    f ⁻¹ᵁ X.basicOpen r = PrimeSpectrum.basicOpen (qn       f h r) := by
  ext p
  change PrimeSpectrum R at p
  letI : p.asIdeal.IsPrime := p.isPrime
  change f p ∈ X.basicOpen r ↔ qn f h r ∉ p.asIdeal
  let g := zu p ≫ f
  have hp : g (IsLocalRing.closedPoint _) = f p := congrArg f (atPrimeToSpec_point p)
  have hg : ⊤ ≤ g ⁻¹ᵁ U := fun _ _ => h trivial
  rw [← hp, evalSpec_basicOpen g hg]
  have he := evalSpec_comp f (algebraMap R (Localization.AtPrime p.asIdeal)) h hg r
  rw [show qn g hg r = _ from he]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal _

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem projective_of_spec_charts {R S : Type u} [CommRing R] [CommRing S]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Subsingleton Y]
    (c : Bool → (Spec (CommRingCat.of R) ⟶ X)) [∀ i, IsOpenImmersion (c i)]
    (hc : ∀ x : X, x ∈ (c false).opensRange ∨ x ∈ (c true).opensRange)
    (x : R) (a : Bool → R →+* S)
    (hd : ∀ i, IsOpenImmersion (Spec.map (CommRingCat.ofHom (a i))))
    (hr : ∀ i, (Spec.map (CommRingCat.ofHom (a i))).opensRange = PrimeSpectrum.basicOpen x)
    (hcross : ∀ i j, i ≠ j → (c i) ⁻¹ᵁ (c j).opensRange = PrimeSpectrum.basicOpen x)
    (hcomm : Spec.map (CommRingCat.ofHom (a false)) ≫ c false =
      Spec.map (CommRingCat.ofHom (a true)) ≫ c true)
    (hu : a false x * a true x = 1) :
    ProjectiveMorphism f := by
  let U (i : Bool) := (c i).opensRange
  have hU (i : Bool) : IsAffineOpen (U i) := by
    change IsAffineOpen (c i).opensRange
    rw [← (c i).image_top_eq_opensRange, (c i).isAffineOpen_iff_of_isOpenImmersion]
    exact isAffineOpen_top _
  have hci (i : Bool) : ⊤ ≤ (c i) ⁻¹ᵁ U i := fun q _ => ⟨q, rfl⟩
  let E (i : Bool) := qn (c i) (hci i)
  have hE (i : Bool) : Function.Bijective (E i) := evalSpec_range_bijective _ _ rfl _
  choose z hz using fun i => (hE i).2 x
  have hzOpen (i j : Bool) (hij : i ≠ j) : X.basicOpen (z i) = U i ⊓ U j := by
    have he : (c i) ⁻¹ᵁ X.basicOpen (z i) = PrimeSpectrum.basicOpen x := by
      rw [basicOpen_evalSpec (c i) (hci i), show qn (c i) (hci i) (z i) = x from hz i]
    have himg := (c i).image_preimage_eq_opensRange_inf (X.basicOpen (z i))
    have hle : X.basicOpen (z i) ≤ U i := X.basicOpen_le _
    rw [inf_eq_right.mpr hle, he] at himg
    rw [← himg, ← hcross i j hij, (c i).image_preimage_eq_opensRange_inf]
  let W := U false ⊓ U true
  let d (i : Bool) := Spec.map (CommRingCat.ofHom (a i))
  let g := d false ≫ c false
  letI (i : Bool) : IsOpenImmersion (d i) := hd i
  have hg : g.opensRange = W := by
    change (d false ≫ c false).opensRange = W
    rw [Scheme.Hom.opensRange_comp, show (d false).opensRange = _ from hr false,
      ← hcross false true (by decide), (c false).image_preimage_eq_opensRange_inf]
  have hgw : ⊤ ≤ g ⁻¹ᵁ W := fun q _ => hg ▸ ⟨q, rfl⟩
  have he (i : Bool) (h : W ≤ U i) : qn       g hgw (restrictSection h (z i)) = a i x := by
    rw [evalSpec_restrict]
    have e : g = d i ≫ c i := by cases i <;> first | rfl | exact hcomm
    let hh : ⊤ ≤ (d i ≫ c i) ⁻¹ᵁ U i := fun p _ => ⟨d i p, rfl⟩
    rw [evalSpec_congr e _ _ hh, evalSpec_comp (c i) (a i) (hci i) hh]
    exact congrArg (a i) (hz i)
  let z₀ := restrictSection (U := W) inf_le_left (z false)
  let z₁ := restrictSection (U := W) inf_le_right (z true)
  have hzprod : z₀ * z₁ = 1 := by
    apply (evalSpec_range_bijective g W hg.symm hgw).1
    rw [map_mul, map_one, he false inf_le_left, he true inf_le_right]
    exact hu
  let e : Γ(X,W)ˣ := ⟨z₀, z₁, hzprod, (mul_comm z₁ z₀).trans hzprod⟩
  let b (i j : Bool) : Γ(X,U j) := if i = j then 1 else z j
  apply projective_of_two_affine_opens f U hU hc e b
  · intro i
    cases i
    · change restrictSection inf_le_left (1 : Γ(X,U false)) = z₀ * z₁
      rw [restrict_one, hzprod]
    · change z₀ = z₀ * restrictSection inf_le_right (1 : Γ(X,U true))
      rw [restrict_one, mul_one]
  · intro i j
    by_cases h : i = j
    · subst j
      simp [b, Scheme.basicOpen_one]
    · change X.basicOpen (if i = j then 1 else z j) = _
      rw [if_neg h, hzOpen j i (Ne.symm h), inf_comm]


set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_vertex_fiber_projective (k : Type u) [Field k] (t : Bool) :
    ProjectiveMorphism ((qH                k).fiberToSpecResidueField (qj            k t)) := by
  letI := counterexample_proper k
  letI : IsProper ((qH                k).fiberToSpecResidueField (qj            k t)) := by
    change IsProper (pullback.snd (qH k)
      ((qT k).fromSpecResidueField (qj k t)))
    infer_instance
  let e := qe k t
  let c (i : Bool) := qI k t i ≫ e.hom
  letI (i : Bool) : IsOpenImmersion (c i) := by
    dsimp only [c]
    infer_instance
  refine projective_of_spec_charts _ c ?_ (Polynomial.X : Polynomial k) (qQ k)
    (lineOverlapMaps_open k) (lineOverlapMaps_range k) ?_ ?_ ?_
  · intro z
    obtain ⟨i, p, hp⟩ := (vertexFiberCover k t).exists_eq (e.inv z)
    have hz : c i p = z := by
      change e.hom (qI k t i p) = z
      change qI k t i p = e.inv z at hp
      rw [hp]
      exact congrFun (congrArg (fun g : _ ⟶ _ => (g : _ → _)) e.inv_hom_id) z
    cases i
    · exact Or.inl ⟨p, hz⟩
    · exact Or.inr ⟨p, hz⟩
  · intro i j hij
    rw [← vertexFiberChart_cross_preimage k t i j hij]
    ext p
    change e.hom (qI k t i p) ∈ Set.range (c j) ↔
      qI k t i p ∈ Set.range (qI k t j)
    exact ⟨fun ⟨q, hq⟩ => ⟨q, e.hom.isOpenEmbedding.injective hq⟩,
      fun ⟨q, hq⟩ => ⟨q, congrArg e.hom hq⟩⟩
  · change _ ≫ qI k t false ≫ e.hom = _ ≫ qI k t true ≫ e.hom
    rw [← Category.assoc, ← Category.assoc, lineOverlap_fiber_comm]
  · rw [lineOverlapMap_X]
    exact zo k

private theorem counterexample_vertex_fiber_not_affine (k : Type u) [Field k] (t : Bool) :
    ¬ IsAffine ((qH                k).fiber (qj            k t)) := by
  intro h
  letI := h
  exact vertexFiber_not_affine k t (isAffine_of_isAffineHom
    (qe k t).hom)

private theorem doubledVertex_outside_other (k : Type u) [Field k] (t i : Bool) (h : i ≠ t) :
    qj            k t ∉ Set.range ((qO                   k).f i) := by
  intro hn
  have hp := (gluing_cross_range (qF k).ι (qF k).ι i t h (zg k)).mp hn
  simp only [ite_self, Scheme.Opens.range_ι] at hp
  exact hp rfl

private theorem doubledVertex_closed (k : Type u) [Field k] (t : Bool) :
    IsClosed ({qj            k t} : Set (qT          k)) := by
  let b (i : Bool) := (qO k).f i
  letI (i : Bool) : IsOpenImmersion (b i) :=
    qk (qF k).ι (qF k).ι i
  let W := (b t) ''ᵁ (qF k) ⊔ (b (!t)).opensRange
  have hnt : (!t) ≠ t := by cases t <;> decide
  have hW : (W : Set (qT          k)) = {qj            k t}ᶜ := by
    ext z
    change z ∈ ((b t) '' (qF k) : Set (qT k)) ∨
        z ∈ Set.range (b (!t)) ↔ z ≠ qj k t
    constructor
    · intro hz e
      subst z
      rcases hz with ⟨p, hp, h⟩ | h
      · have hh := (b t).isOpenEmbedding.injective h
        exact hp hh
      · exact doubledVertex_outside_other k t (!t) hnt h
    · intro hz
      obtain ⟨i, p, rfl⟩ := (qO k).exists_eq z
      by_cases hit : i = t
      · subst i
        exact Or.inl ⟨p, fun h => hz (congrArg (b t) h), rfl⟩
      · have hi : i = !t := by cases i <;> cases t <;> first | rfl | contradiction
        subst i
        exact Or.inr ⟨p, rfl⟩
  exact isOpen_compl_iff.mp (hW ▸ W.2)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_fiber_properties (k : Type u) [Field k] (y : qT k) :
    Smooth ((qH k).fiberToSpecResidueField y) ∧
      ProjectiveMorphism ((qH                k).fiberToSpecResidueField y) := by
  obtain ⟨t, p, rfl⟩ := (qO k).exists_eq y
  by_cases h : p = zg k
  · subst p
    exact ⟨counterexample_vertex_fiber_smooth k t, counterexample_vertex_fiber_projective k t⟩
  · exact counterexample_regular_fiber_properties k t p h

section NormalizedCoefficients

variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}}

private def qz {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R)
    (i : X) (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i) : FractionRing R :=
  qn (qu R ≫ f) (zi _ (fun _ _ => hf trivial)
    (qq f _ hi)) (s.coeff i) *
    ↑((b / qa L f i hi) ^ n)

private theorem normalizedCoefficientAt_eq {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R) (i j : X)
    (hi : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen i)
    (hj : f (⊥ : PrimeSpectrum R) ∈ L.trivializingOpen j) :
    qz                      s f hf b i hi = qz                      s f hf b j hj := by
  let g := qu R ≫ f
  let V := W ⊓ (L.trivializingOpen i ⊓ L.trivializingOpen j)
  have hV : ⊤ ≤ g ⁻¹ᵁ V := zi g (fun _ _ => hf trivial)
    (qq f _ ⟨hi, hj⟩)
  have e := congrArg (qn g hV) (s.compatible i j)
  simp only [map_mul, map_pow, evalSpec_restrict] at e
  have hu : genericTransition L f i j hi hj * (b / qa L f i hi) =
      b / qa                L f j hj := by
    rw [← genericFrameValue_relation, mul_comm _ (b / _), div_mul_div_cancel]
  have hu' := congrArg (fun v : qY R => (v : FractionRing R)) hu
  change qn g _ (L.transition i j).val * ↑(b / qa L f i hi) =
    ↑(b / qa L f j hj) at hu'
  unfold qz
  rw [e]
  simp only [Units.val_pow_eq_pow_val]
  rw [mul_right_comm, ← mul_pow, hu', mul_comm]

private def qZ {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R) : FractionRing R :=
  qz s f hf b (f (⊥ : PrimeSpectrum R)) (L.mem_trivializingOpen _)

private theorem normalizedCoefficient_local {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R) (p : PrimeSpectrum R) (i : X)
    (hi : f p ∈ L.trivializingOpen i) (v : (Localization.AtPrime p.asIdeal)ˣ)
    (hv : Units.map (qL p.asIdeal).toMonoidHom v =
      qa L f i (qf f p hi) / b) :
    qL p.asIdeal
        (qn (zu p ≫ f)
          (zi _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)) (s.coeff i) *
            ↑(v⁻¹ ^ n)) =
      qZ                    s f hf b := by
  rw [qZ, normalizedCoefficientAt_eq s f hf b _ i _
    (qf f p hi), qz]
  let φ := qL p.asIdeal
  let g := zu p ≫ f
  let U := W ⊓ L.trivializingOpen i
  let hg : ⊤ ≤ g ⁻¹ᵁ U := zi _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)
  have e : Spec.map (CommRingCat.ofHom φ) ≫ g = qu            R ≫ f := by
    dsimp only [φ, g]
    rw [← Category.assoc, atPrime_generic_comp]
  let hg' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ g) ⁻¹ᵁ U := e.symm ▸
    zi _ (fun _ _ => hf trivial) (qq f _ (qf f p hi))
  have hcoef : φ (qn g hg (s.coeff i)) =
      qn (qu R ≫ f) (e ▸ hg') (s.coeff i) :=
    (evalSpec_comp g φ hg hg' _).symm.trans (evalSpec_congr e U hg' _ _)
  have hpow : φ (↑(v⁻¹ ^ n)) = ↑((b / qa                L f i (qf                 f p hi)) ^ n) := by
    have hunit : Units.map φ.toMonoidHom (v⁻¹ ^ n) =
        (b / qa                L f i (qf                 f p hi)) ^ n := by
      rw [map_pow, map_inv, hv, inv_div]
    exact congrArg Units.val hunit
  rw [map_mul, hcoef, hpow]

private theorem normalizedCoefficient_regular {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R)
    (hb : ∀ (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i),
      ∃ w : (Localization.AtPrime p.asIdeal)ˣ,
        Units.map (qL p.asIdeal).toMonoidHom w =
          qa L f i (qf f p hi) / b) :
    ∃ r : R, algebraMap R (FractionRing R) r = qZ s f hf b ∧
      ∀ p : PrimeSpectrum R, f p ∈ (⋃ i : X, (X.basicOpen (s.coeff i) : Set X)) ↔
        r ∉ p.asIdeal := by
  have hloc (p : PrimeSpectrum R) (i : X) (hi : f p ∈ L.trivializingOpen i) :=
    normalizedCoefficient_local s f hf b p i hi
  obtain ⟨r, hr⟩ := regular_fraction (qZ                    s f hf b) (fun p => by
    let hi := L.mem_trivializingOpen (f p)
    obtain ⟨v, hv⟩ := hb p (f p) hi
    exact ⟨_, hloc p (f p) hi v hv⟩)
  refine ⟨r, hr, fun p => ?_⟩
  have eqv (i : X) (hi : f p ∈ L.trivializingOpen i) :
      f p ∈ X.basicOpen (s.coeff i) ↔ r ∉ p.asIdeal := by
    obtain ⟨v, hv⟩ := hb p i hi
    let g := zu p ≫ f
    let h : ⊤ ≤ g ⁻¹ᵁ (W ⊓ L.trivializingOpen i) :=
      zi _ (fun _ _ => hf trivial) (local_eval_mem f _ p hi)
    have he := hloc p i hi v hv
    have hh : qn g h (s.coeff i) * ↑(v⁻¹ ^ n) =
        algebraMap R (Localization.AtPrime p.asIdeal) r := by
      apply primeFractionMap_injective p.asIdeal
      exact he.trans (hr.symm.trans (qh p.asIdeal r).symm)
    rw [← (show g (IsLocalRing.closedPoint _) = f p from congrArg f (atPrimeToSpec_point p)),
      evalSpec_basicOpen g h]
    change IsUnit (qn g h (s.coeff i)) ↔ r ∈ p.asIdeal.primeCompl
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal,
      ← hh, IsUnit.mul_iff]
    exact ⟨fun hz => ⟨hz, Units.isUnit _⟩, And.left⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact (eqv i ((X.basicOpen_le _ hi).2)).mp hi
  · intro h
    exact ⟨f p, (eqv _ (L.mem_trivializingOpen _)).mpr h⟩

end NormalizedCoefficients

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem variable_overlap_unit_monomial (k : Type u) [Field k] (i : Option Bool)
    (u : (Localization.Away (MvPolynomial.X i : qA k))ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑u * algebraMap (qA k) (Localization.Away (MvPolynomial.X i : qA k)) (MvPolynomial.X i) ^ n =
        algebraMap (qA              k) (Localization.Away (MvPolynomial.X i : qA              k)) (MvPolynomial.C c) * algebraMap (qA              k) (Localization.Away (MvPolynomial.X i : qA              k)) (MvPolynomial.X i) ^ m := by
  let s : qA k := MvPolynomial.X i
  let a : qA k →+* Localization.Away s := algebraMap _ _
  obtain ⟨⟨p, r⟩, hp⟩ := IsLocalization.surj (Submonoid.powers s) (u : Localization.Away s)
  obtain ⟨⟨q, r'⟩, hq⟩ := IsLocalization.surj (Submonoid.powers s)
    ((u⁻¹ : (Localization.Away s)ˣ) : Localization.Away s)
  obtain ⟨n, hn⟩ := r.property
  obtain ⟨n', hn'⟩ := r'.property
  change (u : Localization.Away s) * a r.val = a p at hp
  change ((u⁻¹ : (Localization.Away s)ˣ) : Localization.Away s) * a r'.val = a q at hq
  rw [← hn, map_pow] at hp
  rw [← hn', map_pow] at hq
  have hinj : Function.Injective a := IsLocalization.injective (Localization.Away s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero i))
  have hpq : p * q = s ^ (n + n') := by
    apply hinj
    rw [map_mul, ← hp, ← hq, map_pow, pow_add]
    calc
      _ = (↑u * ↑(u⁻¹) : Localization.Away s) * (a s ^ n * a s ^ n') := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  obtain ⟨m, _, hm⟩ := (dvd_prime_pow (MvPolynomial.X_prime (R := k) (i := i))
    (n + n')).mp ⟨q, hpq.symm⟩
  obtain ⟨v, hv⟩ := hm.symm
  obtain ⟨c, hc, hc'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  refine ⟨c, m, n, hc, ?_⟩
  change (u : Localization.Away s) * a s ^ n = a (MvPolynomial.C c) * a s ^ m
  rw [hp, ← hv, hc', map_mul, map_pow, mul_comm]



private theorem pivotToPuncture_resolution (k : Type u) [Field k] (t i j : Bool) :
    qv              k t i j ≫ qN                   k t = qg                k t i j := by
  let m := pullback.lift (qg                k t i j) (qv              k t i j) (by
    rw [pivotToResolution_fac, zZ])
  have hm : m ≫ zG k t = qv k t i j := pullback.lift_snd _ _ _
  letI := zT k t
  rw [qN, ← hm, Category.assoc, IsIso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

private abbrev qp (k : Type u) [Field k] (t i : Bool) :
    Spec (CommRingCat.of (qA k)) ⟶ qM k :=
  (qB k).f i ≫ (qX k).f t

set_option maxHeartbeats 1000000 in
private theorem pivotToResolution_cross (k : Type u) [Field k] (i j : Bool) :
    qg k false i j ≫ (qX k).f false =
      qg                k true j i ≫ (qX                  k).f true := by
  have h : qv              k false i j = qv              k true j i := by
    apply (cancel_mono (qF k).ι).mp
    exact (zZ k false i j).trans (zZ k true j i).symm
  rw [← pivotToPuncture_resolution, ← pivotToPuncture_resolution,
    Category.assoc, Category.assoc, h]
  exact congrArg (qv k true j i ≫ ·)
    (pushout.condition (f := qN k false) (g := qN k true))

private theorem pivotInverse_left (k : Type u) [Field k] (t i j : Bool) :
    (zl           k t i j).comp (qi           k t i j) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (qC k t i j))
  ext x
  change zl k t i j (qi k t i j (algebraMap _ _ x)) = algebraMap _ _ x
  rw [pivotForward_apply]
  exact (IsLocalization.Away.lift_eq _ _ _).trans
    (DFunLike.congr_fun (zc k t i j) x)

set_option maxHeartbeats 1000000 in
private theorem pivotToResolution_spec (k : Type u) [Field k] (t i j : Bool) :
    qg k t i j ≫ (qX k).f t =
      Spec.map (CommRingCat.ofHom (qS               k t i j)) ≫ qp         k t i := by
  apply (cancel_epi (zr k t i j).hom).mp
  rw [qg, ← Category.assoc (zr k t i j).hom, Iso.hom_inv_id_assoc,
    Category.assoc, ← Category.assoc (zr k t i j).hom]
  have hh : (zr k t i j).hom ≫
      Spec.map (CommRingCat.ofHom (qS               k t i j)) = chartPivotLoc k t i j := by
    change Spec.map (CommRingCat.ofHom (qi k t i j)) ≫
      Spec.map (CommRingCat.ofHom (qS k t i j)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change qi k t i j (qS k t i j r) = algebraMap _ _ r
    rw [← IsLocalization.Away.lift_eq (S := chartPivot k t i j)
      _ (pivotInverseBase_unit k t i j)]
    obtain ⟨z, hz⟩ := (zm k t i j).2 (algebraMap _ _ r)
    rw [← hz]
    exact congrArg (qi k t i j) (DFunLike.congr_fun (pivotInverse_left k t i j) z)
  rw [hh]

private theorem chart_var_pivot (k : Type u) [Field k] (t i j : Bool) :
    qR       k t i (qC            k t i j) = (MvPolynomial.X (some j) : qA              k) := by
  rw [qs, if_pos rfl, one_mul]

private theorem coneEntry_ne_zero (k : Type u) [Field k] (t i j : Bool) :
    qC            k t i j ≠ 0 := by
  intro h
  have e := chart_var_pivot k t i j
  rw [h, map_zero] at e
  exact MvPolynomial.X_ne_zero _ e.symm

private theorem away_map_injective {R : Type u} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) : Function.Injective (algebraMap R (Localization.Away a)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

private theorem chartMap_injective (k : Type u) [Field k] (t i : Bool) :
    Function.Injective (qR       k t i) := by
  intro a b hab
  apply away_map_injective (coneEntry_ne_zero k t i false)
  exact (DFunLike.congr_fun (zc k t i false) a).symm.trans
    ((congrArg (qS k t i false) hab).trans
      (DFunLike.congr_fun (zc k t i false) b))

private theorem zX (k : Type u) [Field k] (t i j : Bool) :
    Function.Injective (qS               k t i j) := by
  have h := pivotInverse_left k t i j
  have hi : Function.Injective (zl           k t i j) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (zm k t i j).2 a
    obtain ⟨b, rfl⟩ := (zm k t i j).2 b
    exact congrArg (qi k t i j) ((DFunLike.congr_fun h a).symm.trans
      (hab.trans (DFunLike.congr_fun h b)))
  intro a b hab
  apply away_map_injective (show qR       k t i (qC            k t i j) ≠ 0 by
    rw [chart_var_pivot]; exact MvPolynomial.X_ne_zero _)
  apply hi
  exact (IsLocalization.Away.lift_eq _ _ _).trans (hab.trans
    (IsLocalization.Away.lift_eq _ _ _).symm)

private abbrev zA (k : Type u) [Field k] := FractionRing (qA k)

private abbrev coneInField (k : Type u) [Field k] : qo k →+* zA k :=
  (algebraMap _ _).comp (qR k false false)

private theorem coneInField_injective (k : Type u) [Field k] :
    Function.Injective (coneInField k) :=
  (IsFractionRing.injective _ _).comp (chartMap_injective k false false)

private def zC (k : Type u) [Field k] (t i j : Bool) :
    zI k t i j →+* zA k :=
  IsLocalization.Away.lift (qC k t i j) (g := coneInField k)
    (isUnit_iff_ne_zero.mpr (fun h => coneEntry_ne_zero k t i j
      (coneInField_injective k (h.trans (map_zero _).symm))))

private theorem conePivotInField_apply (k : Type u) [Field k] (t i j : Bool) (r : qo k) :
    zC k t i j (algebraMap _ _ r) = coneInField k r :=
  IsLocalization.Away.lift_eq _ _ _

private theorem chartField_hom_ext (k : Type u) [Field k] (t i : Bool)
    (g h : qA k →+* zA k)
    (e : g.comp (qR k t i) = h.comp (qR k t i))
    (hn : g (MvPolynomial.X (some false)) ≠ 0) : g = h := by
  have ec (r : qo k) : g (qR k t i r) = h (qR k t i r) :=
    DFunLike.congr_fun e r
  have ev (j : Bool) : g (MvPolynomial.X (some j)) = h (MvPolynomial.X (some j)) := by
    simpa only [chart_var_pivot] using ec (qC k t i j)
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [qw] using ec (ql k c)
  · rintro (_ | j)
    · have hne : i ≠ !i := by cases i <;> decide
      have he := ec (qC k t (!i) false)
      rw [qs, if_neg hne, map_mul, map_mul, ← ev] at he
      exact mul_right_cancel₀ hn he
    · exact ev j

private def zW (k : Type u) [Field k] (t i : Bool) :
    qA k →+* zA k :=
  (zC k t i false).comp (qS k t i false)

private theorem pivotInField_chartMap (k : Type u) [Field k] (t i j : Bool) :
    ((zC k t i j).comp (qS k t i j)).comp (qR k t i) =
      coneInField k := by
  rw [RingHom.comp_assoc, zc]
  exact RingHom.ext (conePivotInField_apply k t i j)

private theorem chartInField_comp (k : Type u) [Field k] (t i : Bool) :
    (zW k t i).comp (qR k t i) = coneInField k :=
  pivotInField_chartMap k t i false

private theorem chartInField_pivot (k : Type u) [Field k] (t i j : Bool) :
    (zC               k t i j).comp (qS               k t i j) = zW           k t i := by
  apply chartField_hom_ext k t i
  · rw [pivotInField_chartMap, chartInField_comp]
  · rw [← chart_var_pivot k t i false]
    change (((zC k t i j).comp (qS k t i j)).comp
      (qR k t i)) _ ≠ 0
    rw [pivotInField_chartMap]
    exact fun h => coneEntry_ne_zero k t i false
      (coneInField_injective k (h.trans (map_zero _).symm))

section CommonField

variable {R S K : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field K]

private def fieldLift (g : R →+* K) (hg : Function.Injective g) : FractionRing R →+* K :=
  IsFractionRing.lift hg

private abbrev fieldFrame (g : R →+* K) (hg : Function.Injective g) (b : qY R) : Kˣ :=
  Units.map (fieldLift g hg).toMonoidHom b

private theorem fieldLift_apply (g : R →+* K) (hg : Function.Injective g) (r : R) :
    fieldLift g hg (algebraMap R (FractionRing R) r) = g r :=
  IsFractionRing.lift_algebraMap _ _

private theorem fieldFrame_comp (a : R →+* S) (ha : Function.Injective a)
    (g : S →+* K) (hg : Function.Injective g) (b : qY R) :
    fieldFrame g hg (Units.map (qc a ha).toMonoidHom b) =
      fieldFrame (g.comp a) (hg.comp ha) b := by
  have e : (fieldLift g hg).comp (qc          a ha) = fieldLift (g.comp a) (hg.comp ha) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    change fieldLift g hg (qc a ha (algebraMap R (FractionRing R) r)) =
      fieldLift (g.comp a) (hg.comp ha) (algebraMap R (FractionRing R) r)
    rw [mapFraction_apply, fieldLift_apply, fieldLift_apply, RingHom.comp_apply]
  exact Units.ext (DFunLike.congr_fun e b.val)

private theorem fieldFrame_congr (g h : R →+* K) (e : g = h)
    (hg : Function.Injective g) (hh : Function.Injective h) (b : qY R) :
    fieldFrame g hg b = fieldFrame h hh b := by subst h; rfl

private theorem compare_frames {X : Scheme.{u}} (L : LineBundle X)
    (f f' : Spec (CommRingCat.of R) ⟶ X) (a a' : R →+* S)
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (e : Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom a') ≫ f')
    (b b' : qY R) (hb : zJ L f b) (hb' : zJ L f' b') :
    ∃ v : Sˣ, Units.map (algebraMap S (FractionRing S)).toMonoidHom v =
      Units.map (qc a ha).toMonoidHom b / Units.map (qc a' ha').toMonoidHom b' :=
  affine_frame_ratio L _ _ _ (localized_frame L a ha f b hb)
    (e.symm ▸ localized_frame L a' ha' f' b' hb')

private theorem compare_frames_in_field {a a' : R →+* S}
    (ha : Function.Injective a) (ha' : Function.Injective a')
    (b b' : qY R) (v : Sˣ)
    (hv : Units.map (algebraMap S (FractionRing S)).toMonoidHom v =
      Units.map (qc a ha).toMonoidHom b / Units.map (qc a' ha').toMonoidHom b')
    (g : S →+* K) (hg : Function.Injective g) :
    fieldFrame (g.comp a) (hg.comp ha) b / fieldFrame (g.comp a') (hg.comp ha') b' =
      Units.map g.toMonoidHom v := by
  have h := congrArg (fieldFrame g hg) hv
  change _ = Units.map (fieldLift g hg).toMonoidHom (_ / _) at h
  rw [map_div] at h
  change _ = fieldFrame g hg (Units.map (qc a ha).toMonoidHom b) /
    fieldFrame g hg (Units.map (qc a' ha').toMonoidHom b') at h
  rw [fieldFrame_comp, fieldFrame_comp] at h
  exact h.symm.trans (Units.ext (fieldLift_apply _ _ _))

private theorem awayLift_injective {a : R} (g : R →+* K) (hg : Function.Injective g)
    (h : IsUnit (g a)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away a) a h) := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  have ha : a ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact h.ne_zero rfl
  exact ⟨fun e => congrArg g (away_map_injective ha e), fun e => congrArg _ (hg e)⟩

end CommonField

private instance conePivot_domain (k : Type u) [Field k] (t i j : Bool) :
    IsDomain (zI k t i j) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (qC k t i j))
    _ (powers_le_nonZeroDivisors_of_noZeroDivisors (coneEntry_ne_zero k t i j))

private instance overlapRing_domain (k : Type u) [Field k] : IsDomain (qP k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (qE k)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero _))

private theorem conePivotInField_injective (k : Type u) [Field k] (t i j : Bool) :
    Function.Injective (zC k t i j) :=
  awayLift_injective _ (coneInField_injective k) _

private theorem zD (k : Type u) [Field k] (t i : Bool) :
    Function.Injective (zW k t i) :=
  (conePivotInField_injective k t i false).comp (zX k t i false)

private abbrev totalFrame (k : Type u) [Field k] (t i : Bool)
    (b : qY (qA k)) : (zA k)ˣ :=
  fieldFrame (zW k t i) (zD k t i) b

private theorem zO (k : Type u) [Field k] :
    Function.Injective (qK k) :=
  away_map_injective (MvPolynomial.X_ne_zero _)

private theorem zN (k : Type u) [Field k] :
    Function.Injective (qJ               k) := by
  have e : qJ k = (qb k).comp (qK k) :=
    (IsLocalization.Away.lift_comp _ _).symm
  rw [e]
  exact (overlapEquiv k).injective.comp (zO k)

private def zd (k : Type u) [Field k] (t : Bool) :
    qP k →+* zA k :=
  IsLocalization.Away.lift (qE k) (g := zW k t false)
    (isUnit_iff_ne_zero.mpr (fun h => MvPolynomial.X_ne_zero _
      (zD k t false (h.trans (map_zero _).symm))))

private theorem overlapInField_injective (k : Type u) [Field k] (t : Bool) :
    Function.Injective (zd k t) :=
  awayLift_injective _ (zD k t false) _

private theorem overlapInField_left (k : Type u) [Field k] (t : Bool) :
    (zd k t).comp (qK k) = zW k t false :=
  IsLocalization.Away.lift_comp _ _

private theorem overlapInField_right (k : Type u) [Field k] (t : Bool) :
    (zd             k t).comp (qJ               k) = zW           k t true := by
  apply chartField_hom_ext k t true
  · rw [RingHom.comp_assoc, ← overlap_chartMap, ← RingHom.comp_assoc,
      overlapInField_left, chartInField_comp, chartInField_comp]
  · exact fun h => MvPolynomial.X_ne_zero _ (((overlapInField_injective k t).comp
      (zN k)) (h.trans (map_zero _).symm))

private theorem totalChart_slope_overlap (k : Type u) [Field k] (t : Bool) :
    Spec.map (CommRingCat.ofHom (qK k)) ≫ qp k t false =
      Spec.map (CommRingCat.ofHom (qJ               k)) ≫ qp         k t true := by
  have e : Spec.map (CommRingCat.ofHom (qJ               k)) = chartInr k := by
    change _ = Spec.map (CommRingCat.ofHom (qb k)) ≫
      Spec.map (CommRingCat.ofHom (qK k))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext
      (IsLocalization.Away.lift_comp (qE k) (overlapSwapChart_unit k)).symm
  rw [e, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (qX k).f t) (zk k false true)

private theorem totalChart_pivot_overlap (k : Type u) [Field k] (i j : Bool) :
    Spec.map (CommRingCat.ofHom (qS k false i j)) ≫ qp k false i =
      Spec.map (CommRingCat.ofHom (qS               k true j i)) ≫ qp         k true j := by
  rw [← pivotToResolution_spec, ← pivotToResolution_spec]
  exact pivotToResolution_cross k i j

private theorem slope_frame (k : Type u) [Field k] (L : LineBundle (qM k))
    (t : Bool) (b b' : qY (qA k))
    (hb : zJ L (qp k t false) b)
    (hb' : zJ L (qp k t true) b') :
    ∃ v : (qP k)ˣ,
      Units.map (algebraMap (qP k) (FractionRing (qP k))).toMonoidHom v =
        Units.map (qc (qK k) (zO k)).toMonoidHom b /
        Units.map (qc (qJ k) (zN k)).toMonoidHom b' ∧
      totalFrame k t false b / totalFrame k t true b' =
        Units.map (zd             k t).toMonoidHom v := by
  obtain ⟨v, hv⟩ := compare_frames L _ _ _ _ (zO k) (zN k)
    (totalChart_slope_overlap k t) b b' hb hb'
  refine ⟨v, hv, ?_⟩
  have h := compare_frames_in_field (zO k) (zN k)
    b b' v hv (zd k t) (overlapInField_injective k t)
  rw [fieldFrame_congr _ _ (overlapInField_left k t) _ (zD k t false) b,
    fieldFrame_congr _ _ (overlapInField_right k t) _ (zD k t true) b'] at h
  exact h

private theorem pivot_frame (k : Type u) [Field k] (L : LineBundle (qM k))
    (i j : Bool) (b b' : qY (qA k))
    (hb : zJ L (qp k false i) b)
    (hb' : zJ L (qp k true j) b') :
    ∃ v : (zI k false i j)ˣ,
      totalFrame k false i b / totalFrame k true j b' =
        Units.map (zC               k false i j).toMonoidHom v := by
  obtain ⟨v, hv⟩ := compare_frames L _ _ _ _ (zX k false i j)
    (zX k true j i) (totalChart_pivot_overlap k i j) b b' hb hb'
  refine ⟨v, ?_⟩
  have h := compare_frames_in_field (zX k false i j)
    (zX k true j i) b b' v hv (zC k false i j)
    (conePivotInField_injective k false i j)
  have e : zC               k false i j = zC               k true j i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (qC k false i j))
    apply RingHom.ext
    intro r
    exact (conePivotInField_apply k false i j r).trans (conePivotInField_apply k true j i r).symm
  have ef : (zC k false i j).comp (qS k true j i) =
      zW k true j := (congrArg (·.comp (qS k true j i)) e).trans
        (chartInField_pivot k true j i)
  rw [fieldFrame_congr _ _ (chartInField_pivot k false i j) _
      (zD k false i) b,
    fieldFrame_congr _ _ ef _
      (zD k true j) b'] at h
  exact h


private theorem pivot_unit_monomial (k : Type u) [Field k] (i j : Bool)
    (v : (zI k false i j)ˣ) :
    ∃ (c : k) (m n : ℕ), IsUnit c ∧
      ↑v * algebraMap (qo k) (zI k false i j) (zM k i j) ^ n =
        algebraMap (qo k) (zI k false i j) (ql k c) *
          algebraMap (qo       k) (zI        k false i j) (zM        k i j) ^ m := by
  let F := qi k false i j
  let s := qR k false i (qC k false i j)
  have e : s = MvPolynomial.X (some j) := chart_var_pivot k false i j
  have H (s : qA k) (h : s = MvPolynomial.X (some j))
      (u : (Localization.Away s)ˣ) :
      ∃ (c : k) (m n : ℕ), IsUnit c ∧
        ↑u * algebraMap (qA k) (Localization.Away s) s ^ n =
          algebraMap (qA k) (Localization.Away s) (MvPolynomial.C c) *
            algebraMap (qA              k) (Localization.Away s) s ^ m := by
    subst s
    exact variable_overlap_unit_monomial k (some j) u
  obtain ⟨c, m, n, hc, h⟩ := H s e (Units.map F.toMonoidHom v)
  refine ⟨c, m, n, hc, (zm k false i j).1 ?_⟩
  change F _ = F _
  simp only [F, map_mul, map_pow, pivotForward_apply, qw]
  exact h

open UniqueFactorizationMonoid

local instance chartNormalization (k : Type u) [Field k] :
    NormalizationMonoid (qA k) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid (α := qA k)).toNormalizationMonoid

private abbrev qV (k : Type u) [Field k] (a : Option Bool) (z : (zA k)ˣ) : ℤ :=
  qd (normalize (MvPolynomial.X a : qA k)) z

private theorem chartOrder_C (k : Type u) [Field k] (a : Option Bool) (c : k) (hc : IsUnit c) :
    qV         k a (qW           (MvPolynomial.C c) (by simpa using hc.ne_zero)) = 0 := by
  rw [qV, factorOrder_apply, normalizedFactors_of_isUnit (hc.map MvPolynomial.C)]
  rfl

private theorem normalized_variables_eq (k : Type u) [Field k] (a b : Option Bool) :
    normalize (MvPolynomial.X a : qA              k) = normalize (MvPolynomial.X b) ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have hd : (MvPolynomial.X a : qA k) ∣ MvPolynomial.X b :=
      (normalize_eq_normalize_iff_associated.mp h).dvd
    obtain ⟨z, hz⟩ := hd
    let f : qA k →+* qA k :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = a then 0 else MvPolynomial.X j)
    have he := congrArg f hz
    simp only [map_mul, f, MvPolynomial.eval₂Hom_X', if_pos rfl,
      if_neg (Ne.symm hab), zero_mul] at he
    exact MvPolynomial.X_ne_zero b he
  · rintro rfl
    rfl

private theorem chartOrder_X (k : Type u) [Field k] (a b : Option Bool) :
    qV k a (qW (MvPolynomial.X b) (MvPolynomial.X_ne_zero b)) =
      if a = b then 1 else 0 := by
  classical
  rw [qV, factorOrder_apply,
    normalizedFactors_irreducible (MvPolynomial.X_prime (R := k) (i := b)).irreducible]
  simp [Multiset.count_singleton, normalized_variables_eq]

private theorem factorOrder_pow_nat (R : Type u) [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R]
    (p : R) (v : qY R) (n : ℕ) :
    qd          p (v ^ n) = (n : ℤ) * qd          p v := by
  simpa using factorOrder_zpow p v (n : ℤ)

private theorem chartOrder_monomial (k : Type u) [Field k]
    (a : Option Bool) (v b : (zA k)ˣ) (c : k) (hc : IsUnit c) (m n : ℕ)
    (h : (v : zA k) * (b : zA k) ^ n =
      algebraMap (qA k) (zA k) (MvPolynomial.C c) * (b : zA k) ^ m) :
    qV         k a v = ((m : ℤ) - n) * qV         k a b := by
  let q : (zA         k)ˣ := qW           (MvPolynomial.C c) (by simpa using hc.ne_zero)
  have e : v * b ^ n = q * b ^ m := Units.ext h
  have he := congrArg (qV k a) e
  simp only [qV, factorOrder_mul, factorOrder_pow_nat] at he
  have hq : qV k a q = 0 := chartOrder_C k a c hc
  change qV k a v + (n : ℤ) * qV k a b =
    qV k a q + (m : ℤ) * qV k a b at he
  rw [hq, zero_add] at he
  rw [sub_mul]
  omega

private def coneEntryUnit (k : Type u) [Field k] (i j : Bool) : (zA k)ˣ :=
  Units.mk0 (coneInField k (zM k i j)) (fun h => coneEntry_ne_zero k false i j
    (coneInField_injective k (h.trans (map_zero _).symm)))

private theorem chartOrder_entry (k : Type u) [Field k] (a : Option Bool) (i j : Bool) :
    qV k a (coneEntryUnit k i j) =
      (if i = true ∧ a = none then 1 else 0) + (if a = some j then 1 else 0) := by
  cases i
  · have h : coneEntryUnit k false j =
        qW           (MvPolynomial.X (some j)) (MvPolynomial.X_ne_zero _) := by
      apply Units.ext
      change algebraMap (qA k) (zA k) (qR k false false
        (qC k false false j)) = _
      rw [chart_var_pivot k false false j]
      rfl
    rw [h, chartOrder_X]
    simp
  · have h : coneEntryUnit k true j =
        qW (MvPolynomial.X none) (MvPolynomial.X_ne_zero _) *
        qW           (MvPolynomial.X (some j)) (MvPolynomial.X_ne_zero _) := by
      apply Units.ext
      change algebraMap (qA k) (zA k) (qR k false false
        (zM k true j)) = _
      have he : qR k false false (zM k true j) =
          qE         k * MvPolynomial.X (some j) := by
        change qR k false false (qC k false true j) = _
        rw [qs, if_neg Bool.false_ne_true]
      rw [he, map_mul]
      rfl
    rw [h, qV, factorOrder_mul]
    change qV k a _ + qV k a _ = _
    rw [chartOrder_X, chartOrder_X]
    simp

private def slopeFieldUnit (k : Type u) [Field k] (t : Bool) : (zA k)ˣ :=
  Units.mk0 (zW k t false (qE k)) (fun h => MvPolynomial.X_ne_zero _
    (zD k t false (h.trans (map_zero _).symm)))

private theorem chartOrder_slope (k : Type u) [Field k] (a : Option Bool) (t : Bool) :
    qV k a (slopeFieldUnit k t) =
      if t then (if a = some true then 1 else 0) - (if a = some false then 1 else 0)
      else if a = none then 1 else 0 := by
  let g := zW k t false
  have hh (i j : Bool) : g (qR k t false (qC k t i j)) =
      coneInField k (qC k t i j) := DFunLike.congr_fun (chartInField_comp k t false) _
  have h0 := hh false false
  have h1 := hh true false
  rw [chart_var_pivot] at h0
  rw [qs, if_neg Bool.false_ne_true, map_mul, h0] at h1
  have h : slopeFieldUnit k t =
      (if t then coneEntryUnit k false true else coneEntryUnit k true false) /
        coneEntryUnit k false false := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, eq_div_iff (coneEntryUnit k false false).ne_zero]
    cases t
    · exact h1
    · exact h1
  rw [h, qV, zv]
  change qV k a _ - qV k a _ = _
  cases t <;> simp only [Bool.false_eq_true, Bool.true_eq, if_true, if_false, chartOrder_entry,
    false_and, true_and, zero_add, add_sub_cancel_right]

private theorem pivot_frame_orders (k : Type u) [Field k] (L : LineBundle (qM k))
    (i j : Bool) (b b' : qY (qA k))
    (hb : zJ L (qp k false i) b)
    (hb' : zJ L (qp k true j) b') :
    ∃ d : ℤ, ∀ a : Option Bool,
      qV k a (totalFrame k false i b / totalFrame k true j b') =
        d * qV         k a (coneEntryUnit k i j) := by
  obtain ⟨v, hv⟩ := pivot_frame k L i j b b' hb hb'
  obtain ⟨c, m, n, hc, h⟩ := pivot_unit_monomial k i j v
  refine ⟨(m : ℤ) - n, fun a => chartOrder_monomial k a _ _ c hc m n ?_⟩
  rw [hv]
  have he := congrArg (zC k false i j) h
  simp only [map_mul, map_pow, conePivotInField_apply] at he
  have hec : coneInField k (ql k c) =
      algebraMap (qA k) (zA k) (MvPolynomial.C c) :=
    congrArg (algebraMap (qA k) (zA k)) (qw k false false c)
  rw [hec] at he
  exact he

private theorem slope_frame_order (k : Type u) [Field k] (t : Bool) (v : (qP k)ˣ)
    (c : k) (m n : ℕ) (hc : IsUnit c)
    (h : ↑v * qK k (qE k) ^ n =
      qK k (MvPolynomial.C c) * qK k (qE k) ^ m)
    (a : Option Bool) :
    qV k a (Units.map (zd k t).toMonoidHom v) =
      ((m : ℤ) - n) * qV         k a (slopeFieldUnit k t) := by
  apply chartOrder_monomial k a _ _ c hc m n
  have he := congrArg (zd k t) h
  have hx (r : qA k) : zd k t (qK k r) =
      zW k t false r := DFunLike.congr_fun (overlapInField_left k t) r
  have hC : zW k t false (MvPolynomial.C c) =
      algebraMap (qA              k) (zA         k) (MvPolynomial.C c) := by
    have h' := DFunLike.congr_fun (chartInField_comp k t false) (ql k c)
    simpa only [RingHom.comp_apply, qw] using h'
  change zd k t (v : qP k) * zW k t false (qE k) ^ n =
    algebraMap (qA k) (zA k) (MvPolynomial.C c) *
      zW k t false (qE k) ^ m
  simpa only [map_mul, map_pow, hx, hC] using he

private theorem opposite_slope_orders (k : Type u) [Field k] (L : LineBundle (qM k))
    (b : Bool → Bool → qY (qA k))
    (hb : ∀ t i, zJ L (qp k t i) (b t i))
    (v : Bool → (qP k)ˣ) (c : Bool → k) (m n : Bool → ℕ)
    (hc : ∀ t, IsUnit (c t))
    (hv : ∀ t, totalFrame k t false (b t false) / totalFrame k t true (b t true) =
      Units.map (zd k t).toMonoidHom (v t))
    (hm : ∀ t, ↑(v t) * qK k (qE k) ^ n t =
      qK k (MvPolynomial.C (c t)) * qK k (qE k) ^ m t) :
    ((m false : ℤ) - n false) + ((m true : ℤ) - n true) = 0 := by
  obtain ⟨p, hp⟩ := pivot_frame_orders k L false false _ _ (hb false false) (hb true false)
  obtain ⟨q, hq⟩ := pivot_frame_orders k L true false _ _ (hb false true) (hb true false)
  obtain ⟨r, hr⟩ := pivot_frame_orders k L false true _ _ (hb false false) (hb true true)
  let F (t i : Bool) := totalFrame k t i (b t i)
  have hs (t : Bool) (a : Option Bool) :
      qV k a (F t false / F t true) =
        ((m t : ℤ) - n t) * qV         k a (slopeFieldUnit k t) := by
    change qV k a (totalFrame k t false (b t false) / totalFrame k t true (b t true)) = _
    rw [hv]
    exact slope_frame_order k t _ _ _ _ (hc t) (hm t) a
  have e1 (a : Option Bool) : qV k a (F false false / F false true) +
      qV         k a (F false true / F true false) = qV         k a (F false false / F true false) := by
    simp only [qV, zv]
    omega
  have e2 (a : Option Bool) : qV k a (F false false / F true false) +
      qV         k a (F true false / F true true) = qV         k a (F false false / F true true) := by
    simp only [qV, zv]
    omega
  change ∀ a, qV k a (F false false / F true false) = _ at hp
  change ∀ a, qV k a (F false true / F true false) = _ at hq
  change ∀ a, qV k a (F false false / F true true) = _ at hr
  have eS := e1 none
  have eX := e1 (some false)
  have eY := e2 (some false)
  rw [hs, hq, hp] at eS eX
  rw [hp, hs, hr] at eY
  simp [chartOrder_entry, chartOrder_slope] at eS eX eY
  omega

private theorem normalizedCoefficient_map {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {X : Scheme.{u}} {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b : qY R)
    (a : R →+* S) (ha : Function.Injective a)
    (hf' : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ f) ⁻¹ᵁ W) :
    qc a ha (qZ s f hf b) =
      qZ s (Spec.map (CommRingCat.ofHom a) ≫ f) hf'
        (Units.map (qc          a ha).toMonoidHom b) := by
  let f' := Spec.map (CommRingCat.ofHom a) ≫ f
  let φ := qc a ha
  let i := f (⊥ : PrimeSpectrum R)
  have hi : f' (⊥ : PrimeSpectrum S) ∈ L.trivializingOpen i :=
    (congrArg f (specMap_genericPoint a ha)).symm ▸ L.mem_trivializingOpen i
  rw [show qZ s f' hf' (Units.map φ.toMonoidHom b) =
      qz s f' hf' (Units.map φ.toMonoidHom b) i hi from
    normalizedCoefficientAt_eq s f' hf' _ _ i _ hi]
  let g := qu R ≫ f
  let g' := qu S ≫ f'
  let U := W ⊓ L.trivializingOpen i
  let hg : ⊤ ≤ g ⁻¹ᵁ U := zi g (fun _ _ => hf trivial)
    (qq f _ (L.mem_trivializingOpen i))
  let hg' : ⊤ ≤ g' ⁻¹ᵁ U := zi g' (fun _ _ => hf' trivial)
    (qq f' _ hi)
  have e : Spec.map (CommRingCat.ofHom φ) ≫ g = g' := by
    dsimp only [φ, g, g', f']
    rw [← Category.assoc, mapFraction_generic, Category.assoc]
  let h := e.symm ▸ hg'
  have he : φ (qn g hg (s.coeff i)) = qn g' hg' (s.coeff i) :=
    (evalSpec_comp g φ hg h _).symm.trans (evalSpec_congr e U h hg' _)
  have hu : Units.map φ.toMonoidHom ((b / qa L f i (L.mem_trivializingOpen i)) ^ n) =
      (Units.map φ.toMonoidHom b / qa                L f' i hi) ^ n := by
    rw [map_pow, map_div, genericFrameValue_map L a]
  unfold qZ qz
  rw [map_mul, he]
  exact congrArg (fun v : qY S => qn g' hg' (s.coeff i) * v.val) hu

private theorem normalizedCoefficient_scale {R : Type u} [CommRing R] [IsDomain R]
    {X : Scheme.{u}} {L : LineBundle X} {W : X.Opens} {n : ℕ}
    (s : PowerSection L W n) (f : Spec (CommRingCat.of R) ⟶ X)
    (hf : ⊤ ≤ f ⁻¹ᵁ W) (b c v : qY R) (h : b / c = v) :
    qZ                    s f hf b = qZ                    s f hf c * (v : FractionRing R) ^ n := by
  have hbc : b = v * c := div_eq_iff_eq_mul.mp h
  unfold qZ qz
  rw [hbc, mul_div_assoc, mul_pow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ac_rfl


private theorem coefficient_overlap {k : Type u} [Field k]
    {L : LineBundle (qM k)} {W : (qM k).Opens} {n : ℕ}
    (s : PowerSection L W n) (t : Bool) (b : Bool → qY (qA k))
    (hW : ∀ i, ⊤ ≤ (qp k t i) ⁻¹ᵁ W)
    (v : (qP k)ˣ)
    (hv : Units.map (algebraMap (qP k) (FractionRing (qP k))).toMonoidHom v =
      Units.map (qc (qK k) (zO k)).toMonoidHom (b false) /
      Units.map (qc (qJ k) (zN k)).toMonoidHom (b true))
    (r : Bool → qA k)
    (hr : ∀ i, algebraMap (qA k) (zA k) (r i) =
      qZ s (qp k t i) (hW i) (b i)) :
    qK          k (r false) = qJ               k (r true) * ↑v ^ n := by
  let f := Spec.map (CommRingCat.ofHom (qK k)) ≫ qp k t false
  let g := Spec.map (CommRingCat.ofHom (qJ k)) ≫ qp k t true
  have e : f = g := totalChart_slope_overlap k t
  have hf : ⊤ ≤ f ⁻¹ᵁ W := fun _ _ => hW false trivial
  have hg : ⊤ ≤ g ⁻¹ᵁ W := fun _ _ => hW true trivial
  have h0 := normalizedCoefficient_map s _ (hW false) (b false) _ (zO k) hf
  have h1 := normalizedCoefficient_map s _ (hW true) (b true) _ (zN k) hg
  rw [← hr, mapFraction_apply] at h0 h1
  let B := Units.map (qc (qK k) (zO k)).toMonoidHom (b false)
  let C' := Units.map (qc (qJ k) (zN k)).toMonoidHom (b true)
  have he (f g : Spec (CommRingCat.of (qP k)) ⟶ qM k)
      (e : f = g) (hf : ⊤ ≤ f ⁻¹ᵁ W) (hg : ⊤ ≤ g ⁻¹ᵁ W) :
      qZ                    s f hf C' = qZ                    s g hg C' := by subst g; rfl
  have h := normalizedCoefficient_scale s f hf B C' _ hv.symm
  apply IsFractionRing.injective (qP k) (FractionRing (qP k))
  rw [map_mul, map_pow]
  exact h0.trans (h.trans (congrArg (· * _) ((he f g e hf hg).trans h1.symm)))

private abbrev chartToLaurent (k : Type u) [Field k] : qA k →+* LaurentPolynomial k :=
  Polynomial.toLaurent.comp (qD k)

private def zL (k : Type u) [Field k] : qP k →+* LaurentPolynomial k :=
  IsLocalization.Away.lift (qE k) (g := chartToLaurent k)
    (by change IsUnit ((qD k (qE k)).toLaurent)
        rw [show qD               k (qE         k) = Polynomial.X by simp [qD],
          Polynomial.toLaurent_X]
        exact isUnit_T 1)

private theorem zY (k : Type u) [Field k] (r : qA k) :
    zL k (qK k r) = (qD k r).toLaurent :=
  IsLocalization.Away.lift_eq _ _ _

private theorem overlapToLaurent_inv (k : Type u) [Field k] :
    zL               k (zU           k) = T (-1) := by
  have h := congrArg (zL k) (zS k)
  rw [map_mul, map_one, zY,
    show qD               k (qE         k) = Polynomial.X by simp [qD],
    Polynomial.toLaurent_X] at h
  apply (IsUnit.mul_right_inj (isUnit_T (R := k) 1)).mp
  simpa only [← T_add, show (1 : ℤ) + -1 = 0 by omega, T_zero] using h

private theorem overlapToLaurent_swap (k : Type u) [Field k] (r : qA k) :
    zL               k (qJ               k r) = invert (qD               k r).toLaurent := by
  suffices h : (zL k).comp (qJ k) =
      invert.toRingEquiv.toRingHom.comp (chartToLaurent k) from DFunLike.congr_fun h r
  apply MvPolynomial.ringHom_ext
  · intro c
    change zL k (qJ k (MvPolynomial.C c)) =
      invert (qD k (MvPolynomial.C c)).toLaurent
    rw [qJ, MvPolynomial.eval₂Hom_C]
    simp [zY, qD]
  · intro i
    change zL k (qJ k (MvPolynomial.X i)) =
      invert (qD k (MvPolynomial.X i)).toLaurent
    rw [qJ, MvPolynomial.eval₂Hom_X']
    cases i with
    | none => simp [overlapToLaurent_inv, qD, Polynomial.toLaurent_X]
    | some i => simp [map_mul, zY, qD]

private theorem overlapToLaurent_unit (k : Type u) [Field k] (v : (qP k)ˣ)
    (c : k) (m n : ℕ) (h : ↑v * qK k (qE k) ^ n =
      qK k (MvPolynomial.C c) * qK k (qE k) ^ m) :
    zL               k ↑v = C c * T ((m : ℤ) - n) := by
  have e := congrArg (zL k) h
  rw [map_mul, map_mul, map_pow, map_pow, zY, zY,
    show qD               k (qE         k) = Polynomial.X by simp [qD],
    Polynomial.toLaurent_X, T_pow, T_pow, mul_one, mul_one] at e
  rw [show qD               k (MvPolynomial.C c) = Polynomial.C c by simp [qD],
    Polynomial.toLaurent_C] at e
  apply (IsUnit.mul_left_inj (isUnit_T (R := k) (n : ℤ))).mp
  rw [mul_T_assoc, sub_add_cancel]
  exact e

private theorem laurent_monomial_pow {k : Type u} [Field k] (c : k) (d : ℤ) (n : ℕ) :
    (C c * T d : LaurentPolynomial k) ^ n = C (c ^ n) * T ((n : ℤ) * d) := by
  rw [mul_pow, map_pow, T_pow]

private theorem counterexample_vertex_fiber_iso_fst (k : Type u) [Field k] (t : Bool) :
    (qe k t).hom ≫ (qH k).fiberι (qj k t) =
      pullback.fst (qG            k t) (qy        k) ≫ (qX                  k).f t := by
  unfold qe
  exact IsPullback.isoPullback_hom_fst _

private theorem totalChart_fiber_point (k : Type u) [Field k] (t i : Bool) (p : polyChart k) :
    (qH k).fiberι (qj k t)
      ((qe k t).hom (qI k t i p)) =
      qp         k t i (zE                 k p) := by
  have h : qI k t i ≫ (qe k t).hom ≫
      (qH k).fiberι (qj k t) =
        zE                 k ≫ qp         k t i := by
    rw [counterexample_vertex_fiber_iso_fst, ← Category.assoc, qI, pullback.lift_fst,
      Category.assoc]
  exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) h) p

set_option maxHeartbeats 1000000 in
private theorem vertex_nonvanishing_constant {k : Type u} [Field k]
    {L : LineBundle (qM k)} {W : (qM k).Opens} {n : ℕ}
    (s : PowerSection L W n) (t : Bool) (b : Bool → qY (qA k))
    (hb : ∀ i, zJ L (qp k t i) (b i))
    (hW : ∀ i, ⊤ ≤ (qp k t i) ⁻¹ᵁ W)
    (v : (qP k)ˣ)
    (hv : Units.map (algebraMap (qP k) (FractionRing (qP k))).toMonoidHom v =
      Units.map (qc (qK k) (zO k)).toMonoidHom (b false) /
      Units.map (qc (qJ k) (zN k)).toMonoidHom (b true))
    (c : k) (m l : ℕ) (hc : IsUnit c) (hle : m ≤ l)
    (hm : ↑v * qK k (qE k) ^ l =
      qK k (MvPolynomial.C c) * qK k (qE k) ^ m) :
    ∀ (z w : (qH k).fiber (qj k t)),
      (qH k).fiberι (qj k t) z ∈
        (⋃ i : qM k, ((qM k).basicOpen (s.coeff i) :
          Set (qM k))) →
      (qH k).fiberι (qj k t) w ∈
        (⋃ i : qM k, ((qM k).basicOpen (s.coeff i) :
          Set (qM                  k))) := by
  choose r hr hs using fun i => normalizedCoefficient_regular s (qp k t i)
    (hW i) (b i) (hb i)
  let p (i : Bool) := qD k (r i)
  let d : ℤ := (n : ℤ) * ((m : ℤ) - l)
  have hc' : IsUnit (c ^ n) := hc.pow _
  have hd : d ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (by omega)
  have h := congrArg (zL k) (coefficient_overlap s t b hW v hv r hr)
  rw [map_mul, map_pow, zY, overlapToLaurent_swap,
    overlapToLaurent_unit k v c m l hm, laurent_monomial_pow] at h
  change (p false).toLaurent = invert (p true).toLaurent * (C (c ^ n) * T d) at h
  obtain ⟨hp0, hp1⟩ := polynomial_transition_of_nonpositive _ _ _ hc'.ne_zero d hd h
  have hzero : p false = 0 ↔ p true = 0 := by
    constructor
    · intro h0
      have hu : IsUnit (C (c ^ n) * T d : LaurentPolynomial k) :=
        (hc'.map C).mul (isUnit_T d)
      have h1 : invert (p true).toLaurent = 0 := by
        apply (IsUnit.mul_left_inj hu).mp
        rw [zero_mul, ← h, h0, map_zero]
      apply Polynomial.toLaurent_injective
      apply (invert : LaurentPolynomial k ≃ₐ[k] LaurentPolynomial k).injective
      simpa only [map_zero] using h1
    · intro h1
      apply Polynomial.toLaurent_injective
      simp [h, h1]
  have hconst (i : Bool) : p i = Polynomial.C ((p i).coeff 0) := by
    cases i
    · exact hp0
    · exact hp1
  have hnonvanishing (z : (qH k).fiber (qj k t)) :
      (qH k).fiberι (qj k t) z ∈
          (⋃ i : qM k, ((qM k).basicOpen (s.coeff i) :
            Set (qM                  k))) ↔ p false ≠ 0 := by
    let e := qe k t
    obtain ⟨i, x, hx⟩ := (vertexFiberCover k t).exists_eq (e.inv z)
    have hz : e.hom (qI               k t i x) = z := by
      change qI k t i x = e.inv z at hx
      rw [hx]
      exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _)) e.inv_hom_id) z
    have hz' : (qH k).fiberι (qj k t) z =
        qp k t i (zE k x) :=
      (congrArg ((qH k).fiberι (qj k t)) hz).symm.trans
        (totalChart_fiber_point k t i x)
    rw [hz', hs i (zE k x)]
    let q : PrimeSpectrum (Polynomial k) := x
    change p i ∉ q.asIdeal ↔ p false ≠ 0
    have hn : p i ∉ q.asIdeal ↔ p i ≠ 0 := by
      rw [hconst i]
      by_cases h0 : (p i).coeff 0 = 0
      · simp [h0]
      · have hu := (isUnit_iff_ne_zero.mpr h0).map (Polynomial.C (R := k))
        exact ⟨fun _ => hu.ne_zero, fun _ hmem =>
          q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)⟩
    rw [hn]
    cases i
    · rfl
    · exact not_congr hzero.symm
  exact fun z w hz => (hnonvanishing w).mpr ((hnonvanishing z).mp hz)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem counterexample_not_relativelyAmple (k : Type u) [Field k]
    (L : LineBundle (qM                  k)) : ¬ RelativelyAmple (qH                k) L := by
  choose b hb using fun (t i : Bool) => affine_frame_exists L (qp k t i)
  choose v hv hF using fun t => slope_frame k L t (b t false) (b t true) (hb t false) (hb t true)
  choose c m l hc hm using fun t => overlap_unit_monomial k (v t)
  have h := opposite_slope_orders k L b hb v c m l hc hF hm
  have ht : ∃ t, m t ≤ l t := by
    by_cases hf : m false ≤ l false
    · exact ⟨false, hf⟩
    · exact ⟨true, by omega⟩
  obtain ⟨t, ht⟩ := ht
  let f := qH k
  let j : cone k ⟶ qT k := (qO k).f t
  let hj : IsOpenImmersion j := qk (qF k).ι (qF k).ι t
  let V : (qT k).Opens := @Scheme.Hom.opensRange (cone k) (qT k) j hj
  have hV : IsAffineOpen V :=
    @isAffineOpen_opensRange (cone k) (qT k) inferInstance j hj
  have hyV : qj k t ∈ V := ⟨zg k, rfl⟩
  let z := (qe k t).hom (qI k t false
    (⊥ : PrimeSpectrum (Polynomial k)))
  refine not_relativelyAmple_of_constant_nonvanishing f L (qj k t)
    (doubledVertex_closed k t) V hV hyV z (counterexample_vertex_fiber_not_affine k t) ?_
  intro n s hz w
  have hW (i : Bool) : ⊤ ≤ (qp         k t i) ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    intro x _
    change f (qp k t i x) ∈ Set.range j
    have hcomp : qp k t i ≫ f =
        (qB              k).f i ≫ qG            k t ≫ j := by
      rw [qp, Category.assoc, counterexampleCover_map]
    exact ⟨qG k t ((qB k).f i x),
      (congrFun (congrArg (fun a : _ ⟶ _ => (a : _ → _)) hcomp) x).symm⟩
  exact vertex_nonvanishing_constant s t (b t) (hb t) hW (v t) (hv t) (c t) (m t) (l t)
    (hc t) ht (hm t) z w hz

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327225.main) := by
  intro h
  let k := ULift ℚ
  letI : IrreducibleSpace (qM k) := counterexample_irreducible k
  letI : IrreducibleSpace (qT k) := doubledCone_irreducible k
  letI : IsNoetherian (qM k) := counterexample_noetherian k
  letI : IsNoetherian (qT k) := doubledCone_noetherian k
  letI : IsReduced (qT k) := doubledCone_reduced k
  letI : IsProper (qH k) := counterexample_proper k
  obtain ⟨_, L, hL⟩ := h (qM k) (qT k)
    (doubledCone_unibranch k) (qH k) (counterexample_fiber_properties k)
  exact counterexample_not_relativelyAmple k L hL
