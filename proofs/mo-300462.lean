import OMAStatements.S_mo_300462

/- Algebra -/
namespace MO300462

abbrev Vertex := Fin 7

def lengths : Vertex → ℕ := ![3, 3, 2, 3, 3, 2, 1]

def Allowed (i j : Vertex) : Prop := i ≤ j ∧ j.val < i.val + lengths i

theorem endpoints_mono : Monotone (fun i : Vertex => i.val + lengths i) := by
  decide

theorem allowed_subpaths {i j k : Vertex} (h : Allowed i j) (hik : i ≤ k) (hkj : k ≤ j) :
    Allowed i k ∧ Allowed k j :=
  ⟨⟨hik, (show k.val ≤ j.val from hkj).trans_lt h.2⟩, ⟨hkj, h.2.trans_le (endpoints_mono hik)⟩⟩

instance allowedDecidable (i j : Vertex) : Decidable (Allowed i j) := by
  unfold Allowed
  infer_instance

variable (K : Type*) [Field K]

abbrev Mat := Matrix Vertex Vertex K

def triangular : Subalgebra K (Mat K) where
  carrier := {A | ∀ i j, j < i → A i j = 0}
  zero_mem' := by simp
  one_mem' := by
    intro i j h
    exact Matrix.one_apply_ne h.ne'
  add_mem' := by
    intro A B hA hB i j h
    simp [hA i j h, hB i j h]
  mul_mem' := by
    intro A B hA hB i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hki | hik
    · rw [hA i k hki, zero_mul]
    · rw [hB k j (h.trans_le hik), mul_zero]
  algebraMap_mem' := by
    intro c i j h
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h.ne']

abbrev Tri := triangular K

def qo : TwoSidedIdeal (Tri K) :=
  TwoSidedIdeal.mk'
    {A | ∀ i j, Allowed i j → A.val i j = 0}
    (by intro i j h; rfl)
    (by intro A B hA hB i j h; change A.val i j + B.val i j = 0; rw [hA i j h, hB i j h, add_zero])
    (by intro A hA i j h; change -A.val i j = 0; rw [hA i j h, neg_zero])
    (by
      intro A B hB i j h
      change (A.val * B.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i ≤ k
      · by_cases hkj : k ≤ j
        · rw [hB k j (allowed_subpaths h hik hkj).2, mul_zero]
        · rw [B.property k j (lt_of_not_ge hkj), mul_zero]
      · rw [A.property i k (lt_of_not_ge hik), zero_mul])
    (by
      intro A B hA i j h
      change (A.val * B.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i ≤ k
      · by_cases hkj : k ≤ j
        · rw [hA i k (allowed_subpaths h hik hkj).1, zero_mul]
        · rw [B.property k j (lt_of_not_ge hkj), mul_zero]
      · rw [A.property i k (lt_of_not_ge hik), zero_mul])

theorem mem_vanishing_iff (A : Tri K) :
    A ∈ qo        K ↔ ∀ i j, Allowed i j → A.val i j = 0 := by
  change A ∈ TwoSidedIdeal.mk' {B : Tri K | ∀ i j, Allowed i j → B.val i j = 0}
    _ _ _ _ _ ↔ _
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

abbrev qA := Tri K ⧸ (qo K).asIdeal

instance : Module.Finite K (Tri K) :=
  Module.Finite.of_injective (triangular K).val.toLinearMap Subtype.val_injective

instance : Module.Finite K (qA K) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (qo K).asIdeal).toLinearMap
    (Ideal.Quotient.mkₐ_surjective K (qo K).asIdeal)

def qu (i j : Vertex) (h : i ≤ j) : Tri K :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    by_cases hai : a = i
    · subst a
      exact Matrix.single_apply_of_col_ne i i (hab.trans_le h).ne.symm 1
    · exact Matrix.single_apply_of_row_ne (fun he => hai he.symm) j b 1⟩

abbrev qK (i j : Vertex) (h : i ≤ j) : qA K :=
  Ideal.Quotient.mk _ (qu K i j h)

theorem zV (i j : Vertex) (h : i ≤ j) :
    qK        K i j h = 0 ↔ ¬ Allowed i j := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_vanishing_iff]
  constructor
  · intro hz ha
    have := hz i j ha
    simp [qu] at this
  · intro hn a b hab
    by_cases hai : a = i
    · subst a
      have hbj : j ≠ b := fun he => hn (he.symm ▸ hab)
      exact Matrix.single_apply_of_col_ne i i hbj 1
    · exact Matrix.single_apply_of_row_ne (fun he => hai he.symm) j b 1

theorem qe (i j k : Vertex) (hij : i ≤ j) (hjk : j ≤ k) :
    qK        K i j hij * qK        K j k hjk = qK        K i k (hij.trans hjk) := by
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * Matrix.single j k 1 = Matrix.single i k 1
  rw [Matrix.single_mul_single_same, one_mul]

theorem zf (i j k l : Vertex) (hij : i ≤ j) (hkl : k ≤ l) (hjk : j ≠ k) :
    qK        K i j hij * qK        K k l hkl = 0 := by
  rw [← map_mul, ← map_zero (Ideal.Quotient.mk (qo K).asIdeal)]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * Matrix.single k l 1 = 0
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hjc : j = c
  · subst c
    rw [Matrix.single_apply_of_row_ne (fun he => hjk he.symm) l b 1, mul_zero]
  · rw [Matrix.single_apply_of_col_ne i a hjc 1, zero_mul]

abbrev qD (i : Vertex) : qA K := qK K i i le_rfl

theorem zQ (i : Vertex) : qD K i * qD K i = qD K i :=
  qe K i i i le_rfl le_rfl

theorem vertexUnit_mul_of_ne {i j : Vertex} (h : i ≠ j) :
    qD K i * qD K j = 0 :=
  zf K i i j j le_rfl le_rfl h

theorem sum_vertexUnit : ∑ i : Vertex, qD         K i = 1 := by
  change (∑ i : Vertex, Ideal.Quotient.mk (qo K).asIdeal (qu K i i le_rfl)) = 1
  rw [← map_sum, ← map_one (Ideal.Quotient.mk (qo K).asIdeal)]
  congr 1
  apply Subtype.ext
  change (∑ i : Vertex, Matrix.single i i (1 : K)) = 1
  exact Matrix.sum_single_one

def zm (i j : Vertex) : Tri K :=
  if h : i ≤ j then qu K i j h else 0

def qi (i j : Vertex) : qA K :=
  if h : Allowed i j then qK K i j h.1 else 0

theorem quotient_unitOrZero (i j : Vertex) :
    Ideal.Quotient.mkₐ K (qo        K).asIdeal (zm         K i j) = qi         K i j := by
  by_cases h : i ≤ j
  · by_cases ha : Allowed i j
    · simp [zm, qi, h, ha, Ideal.Quotient.mkₐ_eq_mk]
    · simp only [zm, qi, h, ha, dif_pos, Ideal.Quotient.mkₐ_eq_mk]
      exact (zV K i j h).2 ha
  · have ha : ¬ Allowed i j := fun ha => h ha.1
    simp [zm, qi, h, ha]

theorem triangular_expansion (A : Tri K) :
    A = ∑ i : Vertex, ∑ j : Vertex, A.val i j • zm         K i j := by
  apply Subtype.ext
  change (triangular K).val A =
    (triangular K).val (∑ i : Vertex, ∑ j : Vertex, A.val i j • zm K i j)
  simp only [map_sum, map_smul]
  conv_lhs =>
    change A.val
    rw [Matrix.matrix_eq_sum_single A.val]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j
  · change Matrix.single i j (A.val i j) = A.val i j • (zm K i j).val
    rw [zm, dif_pos h]
    change Matrix.single i j (A.val i j) = A.val i j • Matrix.single i j 1
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  · have hz := A.property i j (lt_of_not_ge h)
    simp [hz]

theorem path_expansion (a : qA K) :
    ∃ c : Vertex → Vertex → K,
      a = ∑ i : Vertex, ∑ j : Vertex, c i j • qi         K i j := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qo K).asIdeal a
  refine ⟨A.val, ?_⟩
  conv_lhs => rw [triangular_expansion K A]
  simp only [map_sum, map_smul, quotient_unitOrZero]

section RightModule

variable {M : Type*} [AddCommGroup M] [Module (qA K)ᵐᵒᵖ M]

theorem zq (x : M) :
    (∑ i : Vertex, MulOpposite.op (qD         K i) • x) = x := by
  rw [← Finset.sum_smul, ← Finset.op_sum, sum_vertexUnit, MulOpposite.op_one, one_smul]

theorem vertex_smul_project (x : M) (i : Vertex) :
    MulOpposite.op (qD K i) • (MulOpposite.op (qD K i) • x) =
      MulOpposite.op (qD         K i) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, zQ]

theorem vertex_smul_orthogonal (x : M) {i j : Vertex} (h : i ≠ j) :
    MulOpposite.op (qD         K j) • (MulOpposite.op (qD         K i) • x) = 0 := by
  rw [← mul_smul, ← MulOpposite.op_mul, vertexUnit_mul_of_ne K h, MulOpposite.op_zero, zero_smul]

theorem path_smul_target (x : M) {i j : Vertex} (h : i ≤ j) :
    MulOpposite.op (qD K j) • (MulOpposite.op (qK K i j h) • x) =
      MulOpposite.op (qK        K i j h) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, qe]

theorem path_smul_source (x : M) {i j : Vertex} (h : i ≤ j) :
    MulOpposite.op (qK K i j h) • (MulOpposite.op (qD K i) • x) =
      MulOpposite.op (qK        K i j h) • x := by
  rw [← mul_smul, ← MulOpposite.op_mul, qe]

end RightModule

end MO300462

/- Arrow -/
namespace MO300462

variable (K : Type*) [Field K]

def band (n : ℕ) : Tri K :=
  ⟨Matrix.of fun i j => if j.val = i.val + n then 1 else 0, by
    intro i j h
    have hij : ¬ j.val = i.val + n := by
      have : j.val < i.val := h
      omega
    simp [hij]⟩

theorem zO (n : ℕ) (i j : Vertex) :
    (band K n).val i j = if j.val = i.val + n then 1 else 0 := rfl

theorem band_zero : band K 0 = 1 := by
  apply Subtype.ext
  change (band K 0).val = (1 : Mat K)
  ext i j
  rw [zO, Nat.add_zero, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp
  · have h' : j.val ≠ i.val := fun hj => h (Fin.ext hj.symm)
    simp [h, h']

theorem band_mul (a b : ℕ) : band K a * band K b = band K (a + b) := by
  apply Subtype.ext
  change (band K a).val * (band K b).val = (band K (a + b)).val
  ext i j
  rw [Matrix.mul_apply, zO]
  by_cases hij : j.val = i.val + (a + b)
  · let k : Vertex := ⟨i.val + a, by have := j.isLt; omega⟩
    rw [if_pos hij, Finset.sum_eq_single k]
    · have hkj : j.val = k.val + b := by dsimp [k]; omega
      simp [zO, k, hkj]
    · intro l _ hl
      have hil : l.val ≠ i.val + a := fun e => hl (Fin.ext e)
      rw [zO, if_neg hil, zero_mul]
    · simp
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    rw [zO, zO]
    by_cases hik : k.val = i.val + a
    · have hkj : j.val ≠ k.val + b := by omega
      simp [hkj]
    · simp [hik]

abbrev qp : Tri K →ₐ[K] qA K :=
  Ideal.Quotient.mkₐ K (qo K).asIdeal

abbrev qZ : qA K := qp K (band K 1)

theorem arrowSum_pow (n : ℕ) : qZ       K ^ n = qp         K (band K n) := by
  induction n with
  | zero => simp [band_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← map_mul, band_mul]

theorem arrowSum_cube : qZ       K ^ 3 = 0 := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal]
  have hw : (band K 3) ∈ qo K ↔
      ∀ i j, Allowed i j → (band K 3).val i j = 0 := by
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  apply hw.mpr
  intro i j h
  have bound : ∀ i : Vertex, lengths i ≤ 3 := by decide
  have hij : j.val ≠ i.val + 3 := by
    have hl := bound i
    have ha := h.2
    omega
  simp [zO, hij]

theorem vertex_arrow_path (i j : Vertex) (n : ℕ) (h : j.val = i.val + n) :
    qD K i * qZ K ^ n * qD K j =
      qK        K i j (show i ≤ j from by change i.val ≤ j.val; omega) := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk]
  change Ideal.Quotient.mk _ (qu K i i le_rfl) *
    Ideal.Quotient.mk _ (band K n) * Ideal.Quotient.mk _ (qu K j j le_rfl) = _
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i i (1 : K) * (band K n).val * Matrix.single j j 1 =
    Matrix.single i j 1
  rw [Matrix.single_mul_mul_single, zO, if_pos h, one_mul, one_mul]

theorem vertex_arrow_zero (i j : Vertex) (n : ℕ) (h : j.val ≠ i.val + n) :
    qD         K i * qZ       K ^ n * qD         K j = 0 := by
  rw [arrowSum_pow, Ideal.Quotient.mkₐ_eq_mk]
  change Ideal.Quotient.mk _ (qu K i i le_rfl) *
    Ideal.Quotient.mk _ (band K n) * Ideal.Quotient.mk _ (qu K j j le_rfl) = _
  rw [← map_mul, ← map_mul, ← map_zero (Ideal.Quotient.mk (qo K).asIdeal)]
  congr 1
  apply Subtype.ext
  change Matrix.single i i (1 : K) * (band K n).val * Matrix.single j j 1 = 0
  rw [Matrix.single_mul_mul_single, zO, if_neg h, mul_zero, zero_mul, Matrix.single_zero]

section RightModule

variable {M : Type*} [AddCommGroup M] [Module (qA K)ᵐᵒᵖ M]

theorem arrow_smul_cube (x : M) :
    MulOpposite.op (qZ K) •
      (MulOpposite.op (qZ       K) • (MulOpposite.op (qZ       K) • x)) = 0 := by
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
  change MulOpposite.op (qZ K * (qZ K * qZ K)) • x = 0
  have h : qZ       K * (qZ       K * qZ       K) = qZ       K ^ 3 := by
    rw [pow_succ', pow_two]
  rw [h, arrowSum_cube, MulOpposite.op_zero, zero_smul]

theorem vertex_after_arrow (x : M) (i j : Vertex) (n : ℕ)
    (hx : MulOpposite.op (qD K i) • x = x) :
    MulOpposite.op (qD K j) • (MulOpposite.op (qZ K ^ n) • x) =
      MulOpposite.op (qD         K i * qZ       K ^ n * qD         K j) • x := by
  rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, hx]

theorem vertex_after_arrow_of_ne (x : M) (i j : Vertex) (n : ℕ)
    (hx : MulOpposite.op (qD K i) • x = x) (h : j.val ≠ i.val + n) :
    MulOpposite.op (qD         K j) • (MulOpposite.op (qZ       K ^ n) • x) = 0 := by
  rw [vertex_after_arrow K x i j n hx, vertex_arrow_zero K i j n h,
    MulOpposite.op_zero, zero_smul]

variable {N : Type*} [AddCommGroup N] [Module (qA K)ᵐᵒᵖ N]
variable [Module K M] [Module K N]
variable [IsScalarTower K (qA K)ᵐᵒᵖ M]
variable [IsScalarTower K (qA K)ᵐᵒᵖ N]

theorem map_right_action (f : M →ₗ[K] N)
    (hv : ∀ i : Vertex, ∀ x : M,
      f (MulOpposite.op (qD K i) • x) = MulOpposite.op (qD K i) • f x)
    (ha : ∀ x : M, f (MulOpposite.op (qZ K) • x) = MulOpposite.op (qZ K) • f x)
    (a : qA K) (x : M) :
    f (MulOpposite.op a • x) = MulOpposite.op a • f x := by
  have hp (n : ℕ) (y : M) :
      f (MulOpposite.op (qZ       K ^ n) • y) = MulOpposite.op (qZ       K ^ n) • f y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MulOpposite.op_mul, mul_smul, mul_smul, ha, ih]
  have hpath (i j : Vertex) (y : M) :
      f (MulOpposite.op (qi         K i j) • y) = MulOpposite.op (qi         K i j) • f y := by
    by_cases h : Allowed i j
    · have hlen : j.val = i.val + (j.val - i.val) := by
        have hle : i.val ≤ j.val := h.1
        omega
      rw [qi, dif_pos h, ← vertex_arrow_path K i j _ hlen]
      simp only [MulOpposite.op_mul, mul_smul, hv, hp]
    · simp [qi, h]
  obtain ⟨c, rfl⟩ := path_expansion K a
  simp only [Finset.op_sum, Finset.sum_smul, MulOpposite.op_smul, smul_assoc, map_sum,
    map_smul, hpath]

end RightModule

end MO300462

/- ChainProjection -/
namespace MO300462

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def chainProjection (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) : Module.End K V :=
  ∑ j ∈ Finset.range (last + 1),
    (topCoordinate.comp (T ^ (last - j))).smulRight ((T ^ j) v)

theorem zW (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (x : V) :
    chainProjection T v last topCoordinate x =
      ∑ j ∈ Finset.range (last + 1), topCoordinate ((T ^ (last - j)) x) • (T ^ j) v := by
  simp [chainProjection, LinearMap.sum_apply]

theorem chainProjection_commutes (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0) (x : V) :
    chainProjection T v last topCoordinate (T x) = T (chainProjection T v last topCoordinate x) := by
  simp only [zW, map_sum, map_smul]
  rw [Finset.sum_range_succ' (n := last), Finset.sum_range_succ (n := last)]
  have first : topCoordinate ((T ^ (last - 0)) (T x)) • (T ^ 0) v = 0 := by
    rw [Nat.sub_zero, ← Module.End.mul_apply, ← pow_succ, hnil]
    simp
  have final : topCoordinate ((T ^ (last - last)) x) • T ((T ^ last) v) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ', hnil]
    simp
  rw [first, final]
  simp only [add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hidx : last - (j + 1) + 1 = last - j := by
    have := Finset.mem_range.mp hj
    omega
  rw [← Module.End.mul_apply, ← pow_succ, hidx,
    ← Module.End.mul_apply, ← pow_succ']

theorem chainProjection_fixes (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0)
    {i : ℕ} (hi : i ≤ last) :
    chainProjection T v last topCoordinate ((T ^ i) v) = (T ^ i) v := by
  rw [zW, Finset.sum_eq_single i]
  · have hidx : last - i + i = last := by omega
    rw [← Module.End.mul_apply, ← pow_add, hidx, htop, one_smul]
  · intro j hj hji
    have hj' := Finset.mem_range.mp hj
    rw [← Module.End.mul_apply, ← pow_add]
    rcases lt_or_gt_of_ne hji with hji | hij
    · have hidx : last + 1 ≤ last - j + i := by omega
      rw [pow_eq_zero_of_le hidx hnil]
      simp
    · rw [hlower _ (by omega), zero_smul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

theorem chainProjection_idempotent (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0) :
    chainProjection T v last topCoordinate * chainProjection T v last topCoordinate =
      chainProjection T v last topCoordinate := by
  ext x
  rw [Module.End.mul_apply, zW T v last topCoordinate x, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, chainProjection_fixes T v last topCoordinate hnil htop hlower]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem chainProjection_range (T : Module.End K V) (v : V)
    (last : ℕ) (topCoordinate : V →ₗ[K] K) (hnil : T ^ (last + 1) = 0)
    (htop : topCoordinate ((T ^ last) v) = 1)
    (hlower : ∀ l < last, topCoordinate ((T ^ l) v) = 0) :
    LinearMap.range (chainProjection T v last topCoordinate) =
      Submodule.span K {x | ∃ i ≤ last, (T ^ i) v = x} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [zW]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, chainProjection_fixes T v last topCoordinate hnil htop hlower hi⟩

end

end MO300462

/- GradedProjection -/
namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qA K)ᵐᵒᵖ M]
variable [IsScalarTower K (qA K)ᵐᵒᵖ M]

abbrev qP (i : Vertex) : Module.End K M :=
  DistribSMul.toLinearMap K M (MulOpposite.op (qD K i))

abbrev qJ : Module.End K M :=
  DistribSMul.toLinearMap K M (MulOpposite.op (qZ K))

theorem zP (n : ℕ) (x : M) :
    (qJ       K ^ n : Module.End K M) x = MulOpposite.op (qZ       K ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change MulOpposite.op (qZ K) • (MulOpposite.op (qZ K ^ n) • x) = _
    rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ]

theorem qg (x : M) (i j : Vertex) (n : ℕ)
    (hx : qP K i x = x) (h : j.val ≠ i.val + n) :
    qP        K j ((qJ       K ^ n : Module.End K M) x) = 0 := by
  rw [zP]
  exact vertex_after_arrow_of_ne K x i j n hx h

theorem zX (x : M) (i j : Vertex) (n : ℕ)
    (hx : qP K i x = x) (h : j.val = i.val + n) :
    qP K j ((qJ K ^ n : Module.End K M) x) =
      (qJ       K ^ n : Module.End K M) x := by
  let y := (qJ K ^ n : Module.End K M) x
  change qP K j y = y
  have hs : (∑ k : Vertex, qP K k y) = y := zq K y
  conv_rhs => rw [← hs]
  apply Eq.symm
  apply Finset.sum_eq_single j
  · intro k _ hkj
    exact qg K x i k n hx (fun he => hkj (Fin.ext (he.trans h.symm)))
  · simp

theorem terminal_component (x : M) (i j : Vertex) (n : ℕ)
    (h : j.val = i.val + n) :
    qP K j ((qJ K ^ n : Module.End K M) (qP K i x)) =
      qP        K j ((qJ       K ^ n : Module.End K M) x) := by
  let F : Module.End K M := (qP K j).comp (qJ K ^ n)
  change F (qP K i x) = F x
  have hs : (∑ k : Vertex, qP K k x) = x := zq K x
  conv_rhs => rw [← hs, map_sum]
  symm
  apply Finset.sum_eq_single i
  · intro k _ hki
    change qP K j ((qJ K ^ n : Module.End K M) (qP K k x)) = 0
    exact qg K (qP K k x) k j n
      (vertex_smul_project K x k) (fun he => hki (Fin.ext (by omega)))
  · simp

theorem chainProjection_commutes_vertex (v : M) (start finish : Vertex) (last : ℕ)
    (hv : qP K start v = v) (hf : finish.val = start.val + last)
    (topCoordinate : M →ₗ[K] K) (i : Vertex) (x : M) :
    let P := chainProjection (qJ K) v last (topCoordinate.comp (qP K finish))
    P (qP        K i x) = qP        K i (P x) := by
  dsimp only
  simp only [zW, map_sum, map_smul, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases h : i.val = start.val + j
  · rw [zX K v start i j hv h,
      terminal_component K x i finish (last-j) (by omega)]
  · rw [qg K v start i j hv h,
      qg K (qP K i x) i finish (last-j)
        (vertex_smul_project K x i) (by omega), map_zero, zero_smul, smul_zero]

theorem exists_module_chain_projection (v : M) (start : Vertex) (last : ℕ)
    (hv : qP K start v = v)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0) :
    ∃ P : Module.End (qA K)ᵐᵒᵖ M,
      P * P = P ∧ ∀ x : M,
        x ∈ LinearMap.range P ↔
          x ∈ Submodule.span K {y | ∃ i ≤ last, (qJ       K ^ i : Module.End K M) v = y} := by
  obtain ⟨finish, hf⟩ : ∃ j : Vertex, j.val = start.val + last := by
    by_contra! h
    apply htop
    rw [← zq K ((qJ K ^ last : Module.End K M) v)]
    apply Finset.sum_eq_zero
    intro j _
    exact qg K v start j last hv (h j)
  obtain ⟨coordinate, htopValue⟩ := Module.Projective.exists_dual_eq_one K htop
  let c : M →ₗ[K] K := coordinate.comp (qP K finish)
  have hc : c ((qJ       K ^ last : Module.End K M) v) = 1 := by
    change coordinate (qP K finish ((qJ K ^ last : Module.End K M) v)) = 1
    rw [zX K v start finish last hv hf, htopValue]
  have hl (j : ℕ) (hj : j < last) : c ((qJ       K ^ j : Module.End K M) v) = 0 := by
    change coordinate (qP K finish ((qJ K ^ j : Module.End K M) v)) = 0
    rw [qg                     K v start finish j hv (by omega), map_zero]
  let P := chainProjection (qJ K) v last c
  have hint (a : qA K) (x : M) :
      P (MulOpposite.op a • x) = MulOpposite.op a • P x :=
    map_right_action K P (fun i x =>
      chainProjection_commutes_vertex K v start finish last hv hf coordinate i x)
      (chainProjection_commutes _ _ _ _ hnil) a x
  let Q : Module.End (qA K)ᵐᵒᵖ M :=
    { toFun := P
      map_add' := P.map_add
      map_smul' := fun a x => hint a.unop x }
  refine ⟨Q, ?_, ?_⟩
  · have eq := chainProjection_idempotent (qJ K) v last c hnil hc hl
    ext x
    change (P * P) x = P x
    exact LinearMap.congr_fun eq x
  · intro x
    change x ∈ LinearMap.range P ↔ _
    rw [chainProjection_range _ _ _ _ hnil hc hl]

theorem exists_longest_homogeneous_chain [Nontrivial M] :
    ∃ (last : ℕ) (start : Vertex) (v : M),
      qP K start v = v ∧ (qJ K ^ last : Module.End K M) v ≠ 0 ∧
        (qJ       K : Module.End K M) ^ (last + 1) = 0 := by
  let T : Module.End K M := qJ K
  have cube : T ^ 3 = 0 := by
    ext x
    change (qJ K ^ 3 : Module.End K M) x = 0
    rw [zP, arrowSum_cube, MulOpposite.op_zero, zero_smul]
  obtain ⟨last, hn, hnil⟩ : ∃ n : ℕ, T ^ n ≠ 0 ∧ T ^ (n + 1) = 0 := by
    by_cases h2 : T ^ 2 = 0
    · by_cases h1 : T = 0
      · exact ⟨0, by simpa using (one_ne_zero : (1 : Module.End K M) ≠ 0), by simpa⟩
      · exact ⟨1, by simpa using h1, h2⟩
    · exact ⟨2, h2, cube⟩
  obtain ⟨x, hx⟩ : ∃ x : M, (T ^ last) x ≠ 0 := by
    by_contra! h
    apply hn
    ext x
    exact h x
  obtain ⟨i, hi⟩ : ∃ i : Vertex, (T ^ last) (qP        K i x) ≠ 0 := by
    by_contra! h
    apply hx
    rw [← zq K x, map_sum]
    exact Finset.sum_eq_zero (fun i _ => h i)
  exact ⟨last, i, qP K i x, vertex_smul_project K x i, hi, hnil⟩

end

end MO300462

/- VertexProjective -/
namespace MO300462

open CategoryTheory

variable (K : Type*) [Field K]

abbrev qB := (qA K)ᵐᵒᵖ

abbrev ql (i : Vertex) : Module.End (qB K) (qB K) :=
  LinearMap.mulRight (qB K) (MulOpposite.op (qD K i))

abbrev qM (i : Vertex) :=
  LinearMap.range (ql K i)

theorem regularVertexProjection_sq (i : Vertex) :
    ql                      K i * ql                      K i = ql                      K i := by
  apply LinearMap.ext
  intro a
  change (a * MulOpposite.op (qD K i)) * MulOpposite.op (qD K i) =
    a * MulOpposite.op (qD K i)
  rw [mul_assoc, ← MulOpposite.op_mul, zQ]

theorem qv (i : Vertex) (a : qB K) :
    a ∈ qM K i ↔ a * MulOpposite.op (qD K i) = a :=
  LinearMap.IsIdempotentElem.mem_range_iff (regularVertexProjection_sq K i)

instance vertexProjective_isProjective (i : Vertex) :
    Module.Projective (qB              K) (qM               K i) := by
  let includeMap : qM K i →ₗ[qB K] qB K :=
    (qM K i).subtype
  let retractMap : qB K →ₗ[qB K] qM K i :=
    (ql K i).rangeRestrict
  refine Module.Projective.of_split (R := qB K)
    (M := qB K) (P := ↥(qM K i)) includeMap retractMap ?_
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (qv K i a.val).mp a.property

theorem zi (i : Vertex) :
    Projective (ModuleCat.of (qB              K) (qM               K i)) := by
  infer_instance

section Evaluation

variable {M : Type*} [AddCommGroup M] [Module (qB K) M]

def qO (i : Vertex) (v : M) : qM K i →ₗ[qB K] M where
  toFun a := a.val • v
  map_add' a b := add_smul a.val b.val v
  map_smul' a b := mul_smul a b.val v

theorem zT (i : Vertex) (v : M)
    (hv : MulOpposite.op (qD K i) • v = v) (n : ℕ) :
    MulOpposite.op (qZ       K ^ n) • v ∈ LinearMap.range (qO               K i v) := by
  refine ⟨⟨ql K i (MulOpposite.op (qZ K ^ n)), ⟨_, rfl⟩⟩, ?_⟩
  change (MulOpposite.op (qZ K ^ n) * MulOpposite.op (qD K i)) • v =
    MulOpposite.op (qZ K ^ n) • v
  rw [mul_smul, hv]

variable [Module K M] [IsScalarTower K (qB K) M]

theorem vertexEvaluation_surjective (i : Vertex) (v : M) (last : ℕ)
    (hv : qP K i v = v)
    (hspan : Submodule.span K {x | ∃ j ≤ last, (qJ K ^ j : Module.End K M) v = x} = ⊤) :
    Function.Surjective (qO               K i v) := by
  have hsub :
      Submodule.span K {x | ∃ j ≤ last, (qJ K ^ j : Module.End K M) v = x} ≤
        (LinearMap.range (qO               K i v)).restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, _, rfl⟩
    rw [zP]
    exact zT K i v hv j
  intro x
  exact hsub (hspan ▸ Submodule.mem_top)

end Evaluation

end MO300462

/- PathCoordinates -/
namespace MO300462

variable (K : Type*) [Field K]

def triangularCoordinate (i j : Vertex) : Tri K →ₗ[K] K where
  toFun a := a.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vanishing_coordinate (i j : Vertex) (h : Allowed i j) :
    ((qo        K).asIdeal.restrictScalars K) ≤ LinearMap.ker (triangularCoordinate K i j) := by
  intro a ha
  have hm : a ∈ qo K := TwoSidedIdeal.mem_asIdeal.mp ha
  have hz : ∀ i j, Allowed i j → a.val i j = 0 := by
    exact (mem_vanishing_iff K a).mp hm
  exact LinearMap.mem_ker.mpr (hz i j h)

def zc (i j : Vertex) (h : Allowed i j) : qA K →ₗ[K] K :=
  ((qo K).asIdeal.restrictScalars K).liftQ
    (triangularCoordinate K i j) (vanishing_coordinate K i j h)

theorem zb (i j a b : Vertex) (h : Allowed i j) (hab : a ≤ b) :
    zc K i j h (qK K a b hab) =
      if a = i ∧ b = j then 1 else 0 := rfl

abbrev qs (i : Vertex) := {j : Vertex // Allowed i j}

def qT (i : Vertex) (j : qs i) : qM K i :=
  ⟨MulOpposite.op (qK        K i j.val j.property.1), by
    apply (qv K i _).mpr
    rw [← MulOpposite.op_mul, qe]⟩

theorem projectivePath_independent (i : Vertex) :
    LinearIndependent K (qT             K i) := by
  classical
  let _ : Fintype (qs i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let coordinate : qM K i →ₗ[K] K :=
    (zc K i j.val j.property).comp
      (MulOpposite.opLinearEquiv K).symm.toLinearMap |>.comp
        ((qM K i).subtype.restrictScalars K)
  have he := congrArg coordinate hc
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single j] at he
  · have hself : coordinate (qT             K i j) = 1 := by
      change zc K i j.val j.property (qK K i j.val j.property.1) = 1
      rw [zb]
      simp
    simpa [hself] using he
  · intro l _ hlj
    have hne : l.val ≠ j.val := fun h => hlj (Subtype.ext h)
    have hzero : coordinate (qT             K i l) = 0 := by
      change zc K i j.val j.property (qK K i l.val l.property.1) = 0
      rw [zb]
      simp [hne]
    rw [hzero, smul_zero]
  · simp

theorem projectivePath_spans (i : Vertex) :
    Submodule.span K (Set.range (qT             K i)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  let F : qB K →ₗ[K] qM K i :=
    (ql K i).rangeRestrict.restrictScalars K
  have ha : F (MulOpposite.op a.val.unop) = a := by
    apply Subtype.ext
    exact (qv K i a.val).mp a.property
  obtain ⟨c, hc⟩ := path_expansion K a.val.unop
  rw [← ha, hc]
  simp only [Finset.op_sum, MulOpposite.op_smul, map_sum, map_smul]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  by_cases hk : k = i
  · subst k
    by_cases h : Allowed i j
    · have hF : F (MulOpposite.op (qi         K i j)) = qT             K i ⟨j, h⟩ := by
        apply Subtype.ext
        change MulOpposite.op (qi K i j) * MulOpposite.op (qD K i) =
          MulOpposite.op (qK K i j h.1)
        rw [← MulOpposite.op_mul, qi, dif_pos h, qe]
      rw [hF]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp [qi, h]
  · have hF : F (MulOpposite.op (qi         K k j)) = 0 := by
      apply Subtype.ext
      change MulOpposite.op (qi K k j) * MulOpposite.op (qD K i) = 0
      by_cases h : Allowed k j
      · rw [← MulOpposite.op_mul, qi, dif_pos h,
          zf K i i k j le_rfl h.1 (fun e => hk e.symm), MulOpposite.op_zero]
      · simp [qi, h]
    rw [hF]
    exact Submodule.zero_mem _

noncomputable def projectivePathBasis (i : Vertex) :
    Module.Basis (qs i) K (qM K i) :=
  Module.Basis.mk (projectivePath_independent K i) (ge_of_eq (projectivePath_spans K i))

section Evaluation

variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

theorem vertexEvaluation_path (i : Vertex) (j : qs i) (v : M)
    (hv : qP K i v = v) :
    qO K i v (qT K i j) =
      (qJ       K ^ (j.val.val - i.val) : Module.End K M) v := by
  let n := j.val.val - i.val
  have hn : j.val.val = i.val + n := by
    have hle : i.val ≤ j.val.val := j.property.1
    dsimp [n]
    omega
  change MulOpposite.op (qK K i j.val j.property.1) • v =
    (qJ K ^ n : Module.End K M) v
  rw [← vertex_arrow_path K i j.val n hn, ← vertex_after_arrow K v i j.val n hv,
    ← zP]
  exact zX K v i j.val n hv hn

theorem zL (i : Vertex) (j : qs i) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0) :
    qO K i v (qT K i j) = 0 ↔
      last < j.val.val - i.val := by
  rw [vertexEvaluation_path K i j v hv]
  let n := j.val.val - i.val
  let T : Module.End K M := qJ K
  change (T ^ n) v = 0 ↔ last < n
  constructor
  · intro h
    by_contra! hle
    apply htop
    change (T ^ last) v = 0
    rw [show last = (last-n)+n by omega, pow_add, Module.End.mul_apply, h, map_zero]
  · intro h
    rw [pow_eq_zero_of_le (Nat.succ_le_of_lt h) hnil, LinearMap.zero_apply]

end Evaluation

end MO300462

/- AlgebraPathBasis -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

abbrev qj := {p : Vertex × Vertex // Allowed p.1 p.2}

def zF (p : qj) : qA K :=
  qK K p.val.1 p.val.2 p.property.1

theorem pathBasisVector_coordinate (p q : qj) :
    zc K p.val.1 p.val.2 p.property (zF K q) =
      if q = p then 1 else 0 := by
  rw [zF, zb]
  congr 1
  apply propext
  exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),
    fun h => ⟨congrArg (fun x : qj => x.val.1) h,
      congrArg (fun x : qj => x.val.2) h⟩⟩

set_option maxHeartbeats 800000 in
private theorem pathBasisVector_independent : LinearIndependent K (zF              K) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  let l := zc K p.val.1 p.val.2 p.property
  have he := congrArg l hc
  simp only [map_sum, map_smul, map_zero] at he
  rw [Finset.sum_eq_single p] at he
  · simpa only [l, pathBasisVector_coordinate, if_pos rfl, if_true, smul_eq_mul, mul_one] using he
  · intro j _ hj
    simp only [l, pathBasisVector_coordinate, if_neg hj, smul_zero]
  · simp

private theorem pathBasisVector_spans :
    Submodule.span K (Set.range (zF              K)) = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨c, hc⟩ := path_expansion K a
  rw [hc]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  by_cases h : Allowed i j
  · rw [qi, dif_pos h]
    exact Submodule.subset_span ⟨⟨(i, j), h⟩, rfl⟩
  · rw [qi, dif_neg h]
    exact Submodule.zero_mem _

noncomputable def algebraPathBasis : Module.Basis qj K (qA K) :=
  Module.Basis.mk (pathBasisVector_independent K) (ge_of_eq (pathBasisVector_spans K))

theorem algebraPathBasis_apply (p : qj) :
    algebraPathBasis K p = zF K p :=
  Module.Basis.mk_apply _ _ _

end MO300462

/- BimoduleProjective -/
namespace MO300462

open CategoryTheory TensorProduct
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
abbrev qE := qA K ⊗[K] qB K

set_option synthInstance.maxHeartbeats 150000 in
abbrev qV (i j : Vertex) : qE K :=
  qD K i ⊗ₜ[K] MulOpposite.op (qD K j)

set_option synthInstance.maxHeartbeats 150000 in
theorem diagonalVertex_mul_self (i j : Vertex) :
    qV             K i j * qV             K i j = qV             K i j := by
  rw [qV, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    zQ, zQ]

set_option synthInstance.maxHeartbeats 150000 in
abbrev za (i j : Vertex) : Module.End (qE K) (qE K) :=
  LinearMap.mulRight (qE K) (qV K i j)

set_option synthInstance.maxHeartbeats 150000 in
abbrev qQ (i j : Vertex) := LinearMap.range (za K i j)

set_option synthInstance.maxHeartbeats 150000 in
theorem bimoduleProjection_sq (i j : Vertex) :
    za                 K i j * za                 K i j = za                 K i j := by
  apply LinearMap.ext
  intro a
  change (a * qV K i j) * qV K i j = a * qV K i j
  rw [mul_assoc, diagonalVertex_mul_self]

set_option synthInstance.maxHeartbeats 150000 in
theorem qx (i j : Vertex) (a : qE K) :
    a ∈ qQ K i j ↔ a * qV K i j = a :=
  LinearMap.IsIdempotentElem.mem_range_iff (bimoduleProjection_sq K i j)

set_option synthInstance.maxHeartbeats 150000 in
instance bimoduleProjective_isProjective (i j : Vertex) :
    Module.Projective (qE         K) (qQ                 K i j) := by
  let includeMap := (qQ K i j).subtype
  let retractMap := (za K i j).rangeRestrict
  refine Module.Projective.of_split includeMap retractMap ?_
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (qx K i j a.val).mp a.property

set_option synthInstance.maxHeartbeats 150000 in
def qN (i j : Vertex) : qQ K i j :=
  ⟨qV K i j, (qx K i j _).mpr
    (diagonalVertex_mul_self K i j)⟩

section Evaluation

variable {M : Type u} [AddCommGroup M] [Module (qE K) M]

set_option synthInstance.maxHeartbeats 150000 in
def qd (i j : Vertex) (v : M) :
    qQ K i j →ₗ[qE K] M where
  toFun a := a.val • v
  map_add' a b := add_smul a.val b.val v
  map_smul' a b := mul_smul a b.val v

set_option synthInstance.maxHeartbeats 150000 in
theorem zG (i j : Vertex) (v : M)
    (hv : qV K i j • v = v) :
    qd K i j v (qN K i j) = v := hv

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem bimoduleHom_generator (i j : Vertex)
    (f : qQ K i j →ₗ[qE K] M) :
    qV             K i j • f (qN                K i j) = f (qN                K i j) := by
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact diagonalVertex_mul_self K i j

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem bimoduleEvaluation_recovers (i j : Vertex)
    (f : qQ K i j →ₗ[qE K] M) :
    qd                 K i j (f (qN                K i j)) = f := by
  apply LinearMap.ext
  intro a
  change a.val • f (qN K i j) = f a
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  exact (qx K i j a.val).mp a.property

end Evaluation

set_option synthInstance.maxHeartbeats 150000 in
theorem regular_diagonal_action (i j : Vertex)
    (x : regularBimodule K (qA K)) :
    qV             K i j • x = qD         K i * (show qA                    K from x) * qD         K j := by
  let a : qA K := x
  change qD K i * (a * qD K j) = qD K i * a * qD K j
  rw [mul_assoc]

end MO300462

/- BimoduleCorners -/
namespace MO300462

open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

private theorem triangular_corner (i j : Vertex) (A : Tri K) :
    qu K i i le_rfl * A * qu K j j le_rfl =
      A.val i j • zm         K i j := by
  apply Subtype.ext
  change Matrix.single i i (1 : K) * A.val * Matrix.single j j 1 =
    A.val i j • (zm K i j).val
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  by_cases h : i ≤ j
  · rw [zm, dif_pos h]
    change Matrix.single i j (A.val i j) = A.val i j • Matrix.single i j 1
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  · have hz := A.property i j (lt_of_not_ge h)
    simp [hz]

theorem corner_normal_form (i j : Vertex) (a : qA K) :
    ∃ c : K, qD         K i * a * qD         K j = c • qi         K i j := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qo K).asIdeal a
  refine ⟨A.val i j, ?_⟩
  change qp K _ * qp K A * qp K _ = _
  rw [← map_mul, ← map_mul, triangular_corner, map_smul, quotient_unitOrZero]

theorem regular_corner_path (i j : Vertex) (h : i ≤ j) :
    qD         K i * qK        K i j h * qD         K j = qK        K i j h := by
  rw [qe K i i j le_rfl h, qe K i j j h le_rfl]

theorem bimoduleHom_path_form (i j : Vertex)
    (f : qQ K i j →ₗ[qE K] regularBimodule K (qA K)) :
    ∃ c : K, f (qN                K i j) = (c • qi         K i j : qA                    K) := by
  have hf := bimoduleHom_generator K i j f
  rw [regular_diagonal_action] at hf
  obtain ⟨c, hc⟩ := corner_normal_form K i j (f (qN K i j))
  exact ⟨c, hf.symm.trans hc⟩

set_option maxHeartbeats 800000 in
theorem bimoduleHom_zero_of_forbidden (i j : Vertex) (h : ¬ Allowed i j)
    (f : qQ K i j →ₗ[qE K] regularBimodule K (qA K)) :
    f = 0 := by
  obtain ⟨c, hc⟩ := bimoduleHom_path_form K i j f
  have hz : f (qN                K i j) = 0 := by
    rw [hc, qi, dif_neg h, smul_zero]
    rfl
  calc
    f = qd K i j (f (qN K i j)) :=
      (bimoduleEvaluation_recovers K i j f).symm
    _ = qd K i j 0 := congrArg (qd K i j) hz
    _ = 0 := LinearMap.ext fun a => smul_zero a.val

theorem path_bimoduleEvaluation_nonzero (i j : Vertex) (h : Allowed i j) :
    qd K i j (M := regularBimodule K (qA K))
      (qK        K i j h.1) ≠ 0 := by
  intro hz
  let x : regularBimodule K (qA K) := qK K i j h.1
  have hx : qV K i j • x = x :=
    (regular_diagonal_action K i j x).trans (regular_corner_path K i j h.1)
  have he := zG K i j x hx
  have hzero : (0 : regularBimodule K (qA K)) = x :=
    (congrArg (fun f : qQ K i j →ₗ[qE K]
      regularBimodule K (qA K) => f (qN K i j)) hz).symm.trans he
  exact (zV K i j h.1).mp hzero.symm h

end MO300462

/- BimodulePaths -/
namespace MO300462

open TensorProduct OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
/-- A pair of paths in the projective indexed by the left endpoint i and right start j. -/
def qh (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t) :
    qQ K i j :=
  ⟨qK        K s i hs ⊗ₜ[K] MulOpposite.op (qK        K j t ht), by
    apply (qx K i j _).mpr
    change (_ ⊗ₜ[K] _) * (_ ⊗ₜ[K] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      qe K s i i hs le_rfl, qe K j j t le_rfl ht]⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem bimodulePath_source (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t) :
    (qV K s t • qh K i j s t hs ht : qQ K i j) =
      qh           K i j s t hs ht := by
  apply Subtype.ext
  change (qV K s t) *
    (qK K s i hs ⊗ₜ[K] MulOpposite.op (qK K j t ht)) = _
  rw [qV, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    qe K s s i le_rfl hs, qe K j t t ht le_rfl]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
/-- Precomposition by the map given by a path pair concatenates these paths with the image. -/
theorem bimoduleEvaluation_path (i j s t : Vertex) (hs : s ≤ i) (ht : j ≤ t)
    (x : regularBimodule K (qA K)) :
    (qd K i j x (qh K i j s t hs ht) : qA K) =
      qK        K s i hs * (show qA                    K from x) * qK        K j t ht := by
  let a : qA K := x
  change qK K s i hs * (a * qK K j t ht) = _
  rw [mul_assoc]

set_option synthInstance.maxHeartbeats 150000 in
theorem bimodulePath_evaluation_imageUnit (i j s t : Vertex)
    (hs : s ≤ i) (hij : i ≤ j) (ht : j ≤ t) :
    (qd K i j (M := regularBimodule K (qA K))
      (qK K i j hij) (qh K i j s t hs ht) : qA K) =
      qK        K s t (hs.trans (hij.trans ht)) := by
  change qK K s i hs * (qK K i j hij * qK K j t ht) = _
  rw [← mul_assoc, qe K s i j hs hij,
    qe K s j t (hs.trans hij) ht]

end MO300462

/- BimodulePathBasis -/
namespace MO300462

open TensorProduct

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
noncomputable def envelopingPathBasis :
    Module.Basis (qj × qj) K (qE K) :=
  (algebraPathBasis K).tensorProduct ((algebraPathBasis K).map (MulOpposite.opLinearEquiv K))

set_option synthInstance.maxHeartbeats 150000 in
theorem envelopingPathBasis_apply (p q : qj) :
    envelopingPathBasis K (p, q) = zF              K p ⊗ₜ[K] MulOpposite.op (zF              K q) := by
  rw [envelopingPathBasis, Module.Basis.tensorProduct_apply, Module.Basis.map_apply,
    algebraPathBasis_apply, algebraPathBasis_apply]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
abbrev qz (i j : Vertex) :=
  {p : Vertex × Vertex // Allowed p.1 i ∧ Allowed j p.2}

set_option synthInstance.maxHeartbeats 150000 in
def qc (i j : Vertex) (p : qz i j) :
    qQ K i j :=
  qh K i j p.val.1 p.val.2 p.property.1.1 p.property.2.1

set_option synthInstance.maxHeartbeats 150000 in
def pathPairIndex (i j : Vertex) (p : qz i j) :
    qj × qj :=
  (⟨(p.val.1, i), p.property.1⟩, ⟨(j, p.val.2), p.property.2⟩)

set_option synthInstance.maxHeartbeats 150000 in
theorem pathPairIndex_injective (i j : Vertex) : Function.Injective (pathPairIndex i j) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext
    (congrArg (fun z : qj × qj => z.1.val.1) h)
    (congrArg (fun z : qj × qj => z.2.val.2) h)

set_option synthInstance.maxHeartbeats 150000 in
private theorem bimodulePathVector_independent (i j : Vertex) :
    LinearIndependent K (qc                 K i j) := by
  apply LinearIndependent.of_comp (f := (qQ K i j).subtype.restrictScalars K)
  have he := (envelopingPathBasis K).linearIndependent.comp (pathPairIndex i j)
    (pathPairIndex_injective i j)
  convert he using 1
  funext p
  exact (envelopingPathBasis_apply K (pathPairIndex i j p).1 (pathPairIndex i j p).2).symm

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
private theorem bimodulePathVector_spans (i j : Vertex) :
    Submodule.span K (Set.range (qc                 K i j)) = ⊤ := by
  classical
  let F : qE K →ₗ[K] qQ K i j :=
    (za K i j).rangeRestrict.restrictScalars K
  let b := envelopingPathBasis K
  apply eq_top_iff.mpr
  intro x _
  have hx : F x.val = x := by
    apply Subtype.ext
    exact (qx K i j x.val).mp x.property
  have hsum : F x.val = ∑ z : qj            × qj           , b.repr x.val z • F (b z) := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  rw [← hx, hsum]
  apply Submodule.sum_mem
  rintro ⟨p, q⟩ _
  apply Submodule.smul_mem
  have he : (F (b (p, q))).val =
      (zF              K p ⊗ₜ[K] MulOpposite.op (zF              K q)) * qV             K i j := by
    change b (p, q) * qV K i j = _
    rw [envelopingPathBasis_apply]
  by_cases hp : p.val.2 = i
  · by_cases hq : q.val.1 = j
    · let z : qz i j := ⟨(p.val.1, q.val.2), hp ▸ p.property, hq ▸ q.property⟩
      have hz : F (b (p, q)) = qc                 K i j z := by
        apply Subtype.ext
        rw [he]
        rcases p with ⟨⟨a, k⟩, hk⟩
        rcases q with ⟨⟨l, d⟩, hl⟩
        change k = i at hp
        change l = j at hq
        subst k
        subst l
        change (qK K a i hk.1 ⊗ₜ[K] MulOpposite.op (qK K j d hl.1)) *
          qV K i j = qK K a i hk.1 ⊗ₜ[K] MulOpposite.op (qK K j d hl.1)
        rw [qV, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          qe K a i i hk.1 le_rfl, qe K j j d le_rfl hl.1]
      rw [hz]
      exact Submodule.subset_span ⟨z, rfl⟩
    · suffices hz : F (b (p, q)) = 0 by rw [hz]; exact Submodule.zero_mem _
      apply Subtype.ext
      rw [he]
      change (qK K p.val.1 p.val.2 p.property.1 ⊗ₜ[K]
        MulOpposite.op (qK K q.val.1 q.val.2 q.property.1)) *
        qV K i j = 0
      rw [qV, Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        zf K j j q.val.1 q.val.2 le_rfl q.property.1 (Ne.symm hq),
        MulOpposite.op_zero, tmul_zero]
  · suffices hz : F (b (p, q)) = 0 by rw [hz]; exact Submodule.zero_mem _
    apply Subtype.ext
    rw [he]
    change (qK K p.val.1 p.val.2 p.property.1 ⊗ₜ[K]
      MulOpposite.op (qK K q.val.1 q.val.2 q.property.1)) *
      qV K i j = 0
    rw [qV, Algebra.TensorProduct.tmul_mul_tmul,
      zf K p.val.1 p.val.2 i i p.property.1 le_rfl hp, zero_tmul]

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def bimodulePathBasis (i j : Vertex) :
    Module.Basis (qz i j) K (qQ K i j) :=
  Module.Basis.mk (bimodulePathVector_independent K i j) (ge_of_eq (bimodulePathVector_spans K i j))

set_option synthInstance.maxHeartbeats 150000 in
theorem bimodulePathBasis_apply (i j : Vertex) (p : qz i j) :
    bimodulePathBasis K i j p = qc K i j p :=
  Module.Basis.mk_apply _ _ _

end MO300462

/- BimodulePathDifferential -/
namespace MO300462

open TensorProduct

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem bimoduleEvaluation_pathPair (i j s t a b : Vertex)
    (hs : s ≤ i) (ht : j ≤ t) (ha : a ≤ s) (hb : t ≤ b) :
    qd K s t (qh K i j s t hs ht)
      (qh K s t a b ha hb) =
      qh           K i j a b (ha.trans hs) (ht.trans hb) := by
  apply Subtype.ext
  change (qK K a s ha ⊗ₜ[K] MulOpposite.op (qK K t b hb)) *
      (qK K s i hs ⊗ₜ[K] MulOpposite.op (qK K j t ht)) =
    qK K a i (ha.trans hs) ⊗ₜ[K] MulOpposite.op (qK K j b (ht.trans hb))
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    qe K a s i ha hs, qe K j t b ht hb]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem bimodulePath_eq_zero_of_forbidden (i j a b : Vertex) (ha : a ≤ i) (hb : j ≤ b)
    (h : ¬ Allowed a i ∨ ¬ Allowed j b) :
    qh           K i j a b ha hb = 0 := by
  apply Subtype.ext
  change qK K a i ha ⊗ₜ[K] MulOpposite.op (qK K j b hb) = 0
  rcases h with h | h
  · rw [(zV K a i ha).mpr h, zero_tmul]
  · rw [(zV K j b hb).mpr h, MulOpposite.op_zero, tmul_zero]

end MO300462

/- BimoduleExtDegrees -/
namespace MO300462

abbrev qW := Fin 5

def qG : qW → Vertex := ![0, 1, 3, 4, 6]
def qH : qW → Vertex := ![6, 5, 3, 2, 0]

/-- Positions in the Hom complex whose diagonal bimodule corner is nonzero. -/
def nonzeroCorners (degree : ℕ) : Finset (qW × qW) :=
  Finset.univ.filter fun p =>
    p.1.val + p.2.val = degree ∧ Allowed (qH p.2) (qG p.1)

theorem nonzeroCorners_four : nonzeroCorners 4 = {(0, 4), (2, 2), (4, 0)} := by decide
theorem nonzeroCorners_five : nonzeroCorners 5 = {(1, 4), (2, 3), (3, 2), (4, 1)} := by decide
theorem nonzeroCorners_six : nonzeroCorners 6 = ∅ := by decide

variable (K : Type*) [Field K]

/-- The signed degree-four coboundary in the chosen bases. -/
def degreeFourCoboundary : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun x := ![x 0, x 1, x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

theorem degreeFive_class_outside_range :
    ![(0 : K), 1, 0, 0] ∉ (degreeFourCoboundary K).range := by
  rintro ⟨x, hx⟩
  have h₁ := congrFun hx (1 : Fin 4)
  have h₂ := congrFun hx (2 : Fin 4)
  change x 1 = 1 at h₁
  change x 1 = 0 at h₂
  exact one_ne_zero (h₁.symm.trans h₂)

end MO300462

/- ResolutionEndpointSupport -/
namespace MO300462

/-- At each endpoint other than zero, the only nonzero terms are an adjacent pair. -/
def zR (j : Vertex) : ℕ := ![0, 0, 0, 1, 2, 2, 3] j

theorem right_resolution_endpoint_support (p : qW) (j : Vertex) :
    Allowed (qG p) j ↔
      if j.val = 0 then p.val = 0 else
        p.val = zR j ∨ p.val = zR j + 1 :=
  (show ∀ p : qW, ∀ j : Vertex,
    Allowed (qG p) j ↔
      if j.val = 0 then p.val = 0 else
        p.val = zR                  j ∨ p.val = zR                  j + 1 by decide) p j

def zn (i : Vertex) : ℕ := zR i.rev

theorem left_resolution_endpoint_support (q : qW) (i : Vertex) :
    Allowed i (qH q) ↔
      if i.val = 6 then q.val = 0 else
        q.val = zn i ∨ q.val = zn i + 1 :=
  (show ∀ q : qW, ∀ i : Vertex,
    Allowed i (qH q) ↔
      if i.val = 6 then q.val = 0 else
        q.val = zn                 i ∨ q.val = zn                 i + 1 by decide) q i

theorem right_resolution_adjacent (p q : qW) (hp : p.val + 1 = q.val) :
    Allowed (qG p) (qG q) :=
  (show ∀ p q : qW, p.val + 1 = q.val →
    Allowed (qG                    p) (qG                    q) by decide) p q hp

theorem left_resolution_adjacent (p q : qW) (hp : p.val + 1 = q.val) :
    Allowed (qH q) (qH p) :=
  (show ∀ p q : qW, p.val + 1 = q.val →
    Allowed (qH                   q) (qH                   p) by decide) p q hp

theorem right_resolution_two_steps (p q : qW) (hp : p.val + 2 = q.val) :
    ¬ Allowed (qG p) (qG q) :=
  (show ∀ p q : qW, p.val + 2 = q.val →
    ¬ Allowed (qG                    p) (qG                    q) by decide) p q hp

theorem left_resolution_two_steps (p q : qW) (hp : p.val + 2 = q.val) :
    ¬ Allowed (qH q) (qH p) :=
  (show ∀ p q : qW, p.val + 2 = q.val →
    ¬ Allowed (qH                   q) (qH                   p) by decide) p q hp

end MO300462

/- BimoduleTotalDifferential -/
namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
abbrev qb (n : ℕ) := {p : qW × qW // p.1.val + p.2.val = n}

set_option synthInstance.maxHeartbeats 150000 in
abbrev qF (n : ℕ) (p : qb n) : Type u :=
  ↥(qQ K (qH p.val.2) (qG p.val.1))

set_option synthInstance.maxHeartbeats 150000 in
abbrev qI (n : ℕ) := Π₀ p : qb n, qF K n p

set_option synthInstance.maxHeartbeats 150000 in
instance resolutionTerm_projective (n : ℕ) : Module.Projective (qE K) (qI K n) :=
  Module.Projective.directSum

set_option synthInstance.maxHeartbeats 150000 in
def previousIndex (p : qW) (hp : 0 < p.val) : qW :=
  ⟨p.val - 1, by omega⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem zM                         : Monotone qG                    := by decide
set_option synthInstance.maxHeartbeats 150000 in
theorem zU                        : Antitone qH                   := by decide

set_option synthInstance.maxHeartbeats 150000 in
def zS (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.1.val) : qb n :=
  ⟨(previousIndex p.val.1 h, p.val.2), by
    have := p.property
    change p.val.1.val - 1 + p.val.2.val = n
    omega⟩

set_option synthInstance.maxHeartbeats 150000 in
def zZ (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.2.val) : qb n :=
  ⟨(p.val.1, previousIndex p.val.2 h), by
    have := p.property
    change p.val.1.val + (p.val.2.val - 1) = n
    omega⟩


set_option synthInstance.maxHeartbeats 150000 in
def rightCornerMap (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.1.val) :
    qF K (n + 1) p →ₗ[qE K] qF K n (zS n p h) :=
  qd K _ _ (qh K _ _ _ _ le_rfl
    (zM (Nat.sub_le _ _)))

set_option synthInstance.maxHeartbeats 150000 in
def leftCornerMap (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.2.val) :
    qF K (n + 1) p →ₗ[qE K] qF K n (zZ n p h) :=
  qd K _ _ (qh K _ _ _ _
    (zU (Nat.sub_le _ _)) le_rfl)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def rightBranch (n : ℕ) (p : qb (n + 1)) :
    qF K (n + 1) p →ₗ[qE K] qI K n :=
  if h : 0 < p.val.1.val then
    (DirectSum.lof (qE K) (qb n) (qF K n) (zS n p h)).comp
      (rightCornerMap K n p h)
  else 0

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def leftBranch (n : ℕ) (p : qb (n + 1)) :
    qF K (n + 1) p →ₗ[qE K] qI K n :=
  if h : 0 < p.val.2.val then
    (DirectSum.lof (qE K) (qb n) (qF K n) (zZ n p h)).comp
      (leftCornerMap K n p h)
  else 0

section

variable {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]

set_option synthInstance.maxHeartbeats 150000 in
def zB : M →ₗ[R] M where
  toFun x := (-1 : R) • x
  map_add' x y := smul_add _ x y
  map_smul' r x := by
    change (-1 : R) • (r • x) = r • ((-1 : R) • x)
    rw [← mul_smul, ← mul_smul, neg_one_mul, mul_neg_one]

end

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def cornerDifferential (n : ℕ) (p : qb (n + 1)) :
    qF K (n + 1) p →ₗ[qE K] qI K n :=
  rightBranch K n p + if Even p.val.1.val then leftBranch K n p else
    (leftBranch K n p).comp zB

set_option synthInstance.maxHeartbeats 150000 in
/-- The total differential decreases the right degree with sign + and the left degree with
the Koszul sign determined by the right degree. -/
noncomputable def totalDifferential (n : ℕ) : qI K (n + 1) →ₗ[qE K] qI K n :=
  DirectSum.toModule (qE K) (qb (n + 1)) _ (cornerDifferential K n)

set_option synthInstance.maxHeartbeats 150000 in
theorem zj (n : ℕ) (p : qb (n + 1))
    (x : qF K (n + 1) p) :
    totalDifferential K n (DirectSum.lof (qE K) _ _ p x) =
      cornerDifferential K n p x :=
  DirectSum.toModule_lof (qE K) p x

end MO300462

/- BimoduleHomDegreeSix -/
namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem degreeSix_hom_zero
    (f : qI K 6 →ₗ[qE K] regularBimodule K (qA K)) :
    f = 0 := by
  apply DFinsupp.lhom_ext
  intro p x
  have hn : ¬ Allowed (qH                   p.val.2) (qG                    p.val.1) := by
    intro h
    have hm : p.val ∈ nonzeroCorners 6 := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property, h⟩
    rw [nonzeroCorners_six] at hm
    exact Finset.notMem_empty _ hm
  let g := f.comp (DirectSum.lof (qE K) _ (qF K 6) p)
  have hg := bimoduleHom_zero_of_forbidden K _ _ hn g
  exact congrArg (fun l : qF K 6 p →ₗ[qE K]
    regularBimodule K (qA K) => l x) hg

end MO300462

/- BimoduleTotalBasis -/
namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
abbrev zg (n : ℕ) :=
  Σ p : qb n, qz (qH p.val.2) (qG p.val.1)

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def totalPathBasis (n : ℕ) :
    Module.Basis (zg n) K (qI K n) :=
  (Pi.basis fun p : qb n =>
    bimodulePathBasis K (qH p.val.2) (qG p.val.1)).map
    (DFinsupp.linearEquivFunOnFintype (R := K)).symm

set_option synthInstance.maxHeartbeats 150000 in
theorem totalPathBasis_apply (n : ℕ) (p : qb n)
    (a : qz (qH p.val.2) (qG p.val.1)) :
    totalPathBasis K n ⟨p, a⟩ =
      DirectSum.lof (qE         K) _ _ p (qc                 K _ _ a) := by
  apply (DFinsupp.linearEquivFunOnFintype (R := K)).injective
  simp only [totalPathBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basis_apply,
    bimodulePathBasis_apply]
  funext q
  change Pi.single p (qc K _ _ a) q =
    DFinsupp.single (β := qF K n) p (qc K _ _ a) q
  by_cases h : q = p
  · subst q
    rw [Pi.single_eq_same, DFinsupp.single_eq_same]
  · rw [Pi.single_eq_of_ne h, DFinsupp.single_eq_of_ne h]

end MO300462

/- BimoduleFiveCocycle -/
namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
def qS : qb 5 := ⟨(2, 3), rfl⟩
set_option synthInstance.maxHeartbeats 150000 in
def qY : qb 5 := ⟨(3, 2), rfl⟩

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def fiveCocycle :
    qI K 5 →ₗ[qE K] regularBimodule K (qA K) :=
  (qd K 2 3 (M := regularBimodule K (qA K))
    (qK        K 2 3 (by decide))).comp
    (DirectSum.component (qE K) _ (qF K 5) qS)

set_option synthInstance.maxHeartbeats 150000 in
theorem fiveCocycle_closed : (fiveCocycle K).comp (totalDifferential K 5) = 0 :=
  degreeSix_hom_zero K _

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem fiveCocycle_selected :
    (show qA K from fiveCocycle K (DirectSum.lof (qE K) _
      (qF K 5) qS (qN K 2 3))) =
    qK        K 2 3 (by decide) := by
  let v : regularBimodule K (qA                    K) := qK        K 2 3 (by decide)
  let f := qd K 2 3 v
  have hp := DirectSum.component.lof_self (qE K) (M := qF K 5)
    qS (qN K 2 3)
  exact (congrArg f hp).trans
    (zG K 2 3 v ((regular_diagonal_action K 2 3 v).trans
      (regular_corner_path K 2 3 (by decide))))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem fiveCocycle_other :
    (show qA K from fiveCocycle K (DirectSum.lof (qE K) _
      (qF               K 5) qY              (qN                K 3 4))) = 0 := by
  let v : regularBimodule K (qA                    K) := qK        K 2 3 (by decide)
  let f := qd K 2 3 v
  have hp : DirectSum.component (qE K) _ (qF K 5) qS
      (DirectSum.lof (qE K) _ (qF K 5) qY
        (qN                K 3 4)) = 0 := by
    let g : qF K 5 qY := qN K 3 4
    exact (DirectSum.component.of (qE K) (M := qF K 5)
      qS                 qY              g).trans (dif_neg (by decide : qY ≠ qS))
  exact (congrArg f hp).trans (map_zero f)

end MO300462

/- BimoduleDifferentialGenerators -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem rightCornerMap_generator (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.1.val) :
    rightCornerMap K n p h (qN K _ _) =
      qh K (qH (zS n p h).val.2)
        (qG (zS n p h).val.1)
        (qH p.val.2) (qG p.val.1)
        le_rfl (zM                         (Nat.sub_le _ _)) := by
  exact zG K _ _ _ (bimodulePath_source K _ _ _ _ _ _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem leftCornerMap_generator (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.2.val) :
    leftCornerMap K n p h (qN K _ _) =
      qh K (qH (zZ n p h).val.2)
        (qG (zZ n p h).val.1)
        (qH p.val.2) (qG p.val.1)
        (zU                        (Nat.sub_le _ _)) le_rfl := by
  exact zG K _ _ _ (bimodulePath_source K _ _ _ _ _ _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem rightBranch_generator (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.1.val) :
    rightBranch K n p (qN K _ _) =
      DirectSum.lof (qE K) _ (qF K n) (zS n p h)
        (qh K _ _ (qH p.val.2) (qG p.val.1)
          le_rfl (zM                         (Nat.sub_le _ _))) := by
  rw [rightBranch, dif_pos h]
  exact congrArg (DirectSum.lof (qE K) _ (qF K n) (zS n p h))
    (rightCornerMap_generator K n p h)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem leftBranch_generator (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.2.val) :
    leftBranch K n p (qN K _ _) =
      DirectSum.lof (qE K) _ (qF K n) (zZ n p h)
        (qh K _ _ (qH p.val.2) (qG p.val.1)
          (zU                        (Nat.sub_le _ _)) le_rfl) := by
  rw [leftBranch, dif_pos h]
  exact congrArg (DirectSum.lof (qE K) _ (qF K n) (zZ n p h))
    (leftCornerMap_generator K n p h)

end MO300462

/- BimoduleHomPathContraction -/
namespace MO300462

open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem bimoduleHom_path_coefficient (i j s t : Vertex)
    (hs : s ≤ i) (hij : i ≤ j) (ht : j ≤ t)
    (g : qQ K i j →ₗ[qE K] regularBimodule K (qA K))
    (c : K) (hc : (show qA K from g (qN K i j)) =
      c • qK K i j hij) :
    (show qA K from g (qh K i j s t hs ht)) =
      c • qK        K s t (hs.trans (hij.trans ht)) := by
  let y := qh K i j s t hs ht
  have he := congrArg (fun f : qQ K i j →ₗ[qE K]
    regularBimodule K (qA K) => (show qA K from f y))
    (bimoduleEvaluation_recovers K i j g)
  calc
    _ = _ := he.symm
    _ = qK K s i hs * (show qA K from g (qN K i j)) *
        qK K j t ht := bimoduleEvaluation_path K i j s t hs ht _
    _ = _ := by
      rw [hc, mul_smul_comm, smul_mul_assoc, qe K s i j hs hij,
        qe K s j t (hs.trans hij) ht]

end MO300462

/- VertexCharacter -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

private def triangularDiagonal (q : Vertex) : Tri K →ₐ[K] K where
  toFun A := A.val q q
  map_zero' := rfl
  map_one' := Matrix.one_apply_eq q
  map_add' _ _ := rfl
  map_mul' A B := by
    change (A.val * B.val) q q = A.val q q * B.val q q
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · intro k _ h
      rcases lt_or_gt_of_ne h with h | h
      · rw [A.property q k h, zero_mul]
      · rw [B.property k q h, mul_zero]
    · simp
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_eq]

theorem allowed_self (q : Vertex) : Allowed q q :=
  (show ∀ q : Vertex, Allowed q q by decide) q

/-- The diagonal character of the algebra at one vertex. -/
def qf (q : Vertex) : qA K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (qo K).asIdeal (triangularDiagonal K q) fun _A h =>
    LinearMap.mem_ker.mp (vanishing_coordinate K q q (allowed_self q) h)

def zK (q : Vertex) : qB K →ₐ[K] K where
  toFun a := qf K q a.unop
  map_zero' := map_zero (qf K q)
  map_one' := map_one (qf K q)
  map_add' a b := map_add (qf K q) a.unop b.unop
  map_mul' a b := by
    change qf K q (b.unop * a.unop) = _
    rw [map_mul, mul_comm]
  commutes' c := (qf K q).commutes c

theorem vertexCharacter_unit (q : Vertex) : qf              K q (qD         K q) = 1 := by
  change Matrix.single q q (1 : K) q q = 1
  simp

theorem vertexCharacter_arrow (q : Vertex) : qf              K q (qZ       K) = 0 := by
  change (band K 1).val q q = 0
  rw [zO        , if_neg (by omega)]

private theorem diagonal_corner (q : Vertex) (A : Tri K) :
    qu K q q le_rfl * A * qu K q q le_rfl =
      (triangularDiagonal K q A) • qu         K q q le_rfl := by
  apply Subtype.ext
  change Matrix.single q q (1 : K) * A.val * Matrix.single q q 1 =
    A.val q q • Matrix.single q q 1
  rw [Matrix.single_mul_mul_single, Matrix.smul_single, one_mul, mul_one, smul_eq_mul, mul_one]

theorem vertex_corner (q : Vertex) (a : qA K) :
    qD         K q * a * qD         K q = qf              K q a • qD         K q := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qo K).asIdeal a
  change qp K _ * qp K A * qp K _ =
    triangularDiagonal K q A • qp K _
  rw [← map_mul, ← map_mul, diagonal_corner, map_smul]

set_option maxHeartbeats 800000 in
theorem supported_smul {M : Type u} [AddCommGroup M] [Module K M]
    [Module (qB K) M] [IsScalarTower K (qB K) M]
    (q : Vertex) (h : ∀ x : M, MulOpposite.op (qD K q) • x = x)
    (a : qB K) (x : M) :
    a • x = zK                      K q a • x := by
  have hc : MulOpposite.op (qD K q) * a * MulOpposite.op (qD K q) =
      algebraMap K (qB K) (zK K q a) *
        MulOpposite.op (qD         K q) := by
    apply MulOpposite.unop_injective
    change qD K q * (a.unop * qD K q) =
      qD K q * algebraMap K (qA K) (qf K q a.unop)
    rw [← mul_assoc, vertex_corner, Algebra.smul_def, Algebra.commutes]
  have hx := congrArg (fun r : qB K => r • x) hc
  change (_ * _ * _) • x = (_ * _) • x at hx
  simpa only [mul_smul, h, algebraMap_smul] using hx

end MO300462

/- BimoduleFiveNonboundary -/
namespace MO300462

open TensorProduct DirectSum OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
private abbrev centerFour : qb 4 := ⟨(2, 2), rfl⟩
set_option synthInstance.maxHeartbeats 150000 in
private abbrev rightOfSelected : qb 4 := ⟨(1, 3), rfl⟩
set_option synthInstance.maxHeartbeats 150000 in
private abbrev leftOfOther : qb 4 := ⟨(3, 1), rfl⟩

set_option synthInstance.maxHeartbeats 150000 in
private abbrev Regular (K : Type u) [Field K] := regularBimodule K (qA K)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem evaluate_forbidden (p : qb 4)
    (h : ¬ Allowed (qH p.val.2) (qG p.val.1))
    (g : qI K 4 →ₗ[qE K] Regular K) (x : qF K 4 p) :
    g (DirectSum.lof (qE         K) _ (qF               K 4) p x) = 0 := by
  let f := g.comp (DirectSum.lof (qE K) _ (qF K 4) p)
  exact congrArg (fun l : qF K 4 p →ₗ[qE K] Regular K => l x)
    (bimoduleHom_zero_of_forbidden K _ _ h f)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem selected_differential_coefficient
    (g : qI K 4 →ₗ[qE K] Regular K)
    (c : K) (hc : (show qA K from
      g (DirectSum.lof (qE K) _ (qF K 4) centerFour
        (qN K 3 3))) = c • qD K 3) :
    (show qA K from g (totalDifferential K 4
      (DirectSum.lof (qE K) _ (qF K 5) qS
        (qN                K 2 3)))) = c • qK        K 2 3 (by decide) := by
  let x : qF K 5 qS := qN K 2 3
  have hd := zj K 4 qS x
  have hr := rightBranch_generator K 4 qS                 (by decide)
  have hl := leftBranch_generator K 4 qS                 (by decide)
  let f := g.comp (DirectSum.lof (qE K) _ (qF K 4) centerFour)
  have hz : g (rightBranch K 4 qS x) = 0 :=
    (congrArg g hr).trans (evaluate_forbidden K rightOfSelected (by decide) g _)
  have hs : (show qA K from g (leftBranch K 4 qS x)) =
      c • qK        K 2 3 (by decide) :=
    (congrArg (fun a : qI K 4 => (show qA K from g a)) hl).trans
      (bimoduleHom_path_coefficient K 3 3 2 3 (by decide) le_rfl le_rfl f c hc)
  have even : Even qS.val.1.val                 := by decide
  have hadd : cornerDifferential K 4 qS x =
      rightBranch K 4 qS                 x + leftBranch K 4 qS                 x := by
    rw [cornerDifferential, if_pos even]
    rfl
  calc
    _ = _ := congrArg (fun a : qI K 4 => (show qA K from g a)) hd
    _ = _ := congrArg (fun a : qI K 4 => (show qA K from g a)) hadd
    _ = _ := by
      have he := (g.map_add (rightBranch K 4 qS x)
        (leftBranch K 4 qS                 x)).trans (by rw [hz, zero_add])
      exact (congrArg (fun a : Regular K => (show qA K from a)) he).trans hs

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem other_differential_coefficient
    (g : qI K 4 →ₗ[qE K] Regular K)
    (c : K) (hc : (show qA K from
      g (DirectSum.lof (qE K) _ (qF K 4) centerFour
        (qN K 3 3))) = c • qD K 3) :
    (show qA K from g (totalDifferential K 4
      (DirectSum.lof (qE K) _ (qF K 5) qY
        (qN                K 3 4)))) = c • qK        K 3 4 (by decide) := by
  let x : qF K 5 qY := qN K 3 4
  let y : qF K 5 qY :=
    (zB (R := qE K) : qF K 5 qY →ₗ[_] _) x
  have hd := zj K 4 qY x
  have hr := rightBranch_generator K 4 qY              (by decide)
  let f := g.comp (DirectSum.lof (qE K) _ (qF K 4) centerFour)
  have hr' : (show qA K from g (rightBranch K 4 qY x)) =
      c • qK        K 3 4 (by decide) :=
    (congrArg (fun a : qI K 4 => (show qA K from g a)) hr).trans
      (bimoduleHom_path_coefficient K 3 3 3 4 le_rfl le_rfl (by decide) f c hc)
  have hz : g (leftBranch K 4 qY              y) = 0 := by
    have h : 0 < qY.val.2.val              := by decide
    rw [leftBranch, dif_pos h]
    exact evaluate_forbidden K leftOfOther (by decide) g (leftCornerMap K 4 qY h y)
  have odd : ¬ Even qY.val.1.val              := by decide
  have hadd : cornerDifferential K 4 qY x =
      rightBranch K 4 qY              x + leftBranch K 4 qY              y := by
    rw [cornerDifferential, if_neg odd]
    rfl
  calc
    _ = _ := congrArg (fun a : qI K 4 => (show qA K from g a)) hd
    _ = _ := congrArg (fun a : qI K 4 => (show qA K from g a)) hadd
    _ = _ := by
      have he := (g.map_add (rightBranch K 4 qY x)
        (leftBranch K 4 qY              y)).trans (by rw [hz, add_zero])
      exact (congrArg (fun a : Regular K => (show qA K from a)) he).trans hr'

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem fiveCocycle_not_boundary
    (g : qI K 4 →ₗ[qE K] Regular K) :
    g.comp (totalDifferential K 4) ≠ fiveCocycle K := by
  intro he
  let f := g.comp (DirectSum.lof (qE K) _ (qF K 4) centerFour)
  obtain ⟨c, hc⟩ := bimoduleHom_path_form K 3 3 f
  have hc' : (show qA K from
      g (DirectSum.lof (qE K) _ (qF K 4) centerFour
        (qN                K 3 3))) = c • qD         K 3 := by
    change (show qA K from f (qN K 3 3)) = _
    exact hc.trans (congrArg (fun a : qA K => c • a)
      (dif_pos (allowed_self 3)))
  let x := DirectSum.lof (qE K) _ (qF K 5) qS
    (qN K 2 3)
  let y := DirectSum.lof (qE K) _ (qF K 5) qY
    (qN K 3 4)
  have hx := congrArg (fun l : qI K 5 →ₗ[qE K] Regular K =>
    (show qA K from l x)) he
  have hy := congrArg (fun l : qI K 5 →ₗ[qE K] Regular K =>
    (show qA K from l y)) he
  have h₁ := (selected_differential_coefficient K g c hc').symm.trans
    (hx.trans (fiveCocycle_selected K))
  have h₂ := (other_differential_coefficient K g c hc').symm.trans
    (hy.trans (fiveCocycle_other K))
  have hc₁ := congrArg (zc             K 2 3 (by decide)) h₁
  have hc₂ := congrArg (zc             K 3 4 (by decide)) h₂
  simp only [map_smul, map_zero, zb, and_self, if_true,
    smul_eq_mul, mul_one] at hc₁ hc₂
  exact one_ne_zero (hc₁.symm.trans hc₂)

end MO300462

/- BimoduleTotalAction -/
namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
abbrev cornerPathIndex (n : ℕ) (p : qb n) :=
  qz (qH p.val.2) (qG p.val.1)

set_option synthInstance.maxHeartbeats 150000 in
/-- The corner vector at a specified pair of endpoints, zero when either path is forbidden. -/
noncomputable def cornerAt (n : ℕ) (p : qb n) (a b : Vertex) : qI K n :=
  if h : Allowed a (qH p.val.2) ∧ Allowed (qG p.val.1) b then
    totalPathBasis K n ⟨p, ⟨(a, b), h⟩⟩
  else 0

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem included_path (n : ℕ) (p : qb n) (a b : Vertex)
    (ha : a ≤ qH p.val.2) (hb : qG p.val.1 ≤ b) :
    DirectSum.lof (qE K) _ (qF K n) p
      (qh           K _ _ a b ha hb) = cornerAt K n p a b := by
  unfold cornerAt
  split
  · exact (totalPathBasis_apply K n p ⟨(a, b), ‹_›⟩).symm
  · have hz := bimodulePath_eq_zero_of_forbidden K _ _ a b ha hb (not_and_or.mp ‹¬ _›)
    exact (congrArg (DirectSum.lof (qE K) _ (qF K n) p) hz).trans (map_zero _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem rightBranch_on_path (n : ℕ) (p : qb (n + 1))
    (z : cornerPathIndex (n + 1) p) (h : 0 < p.val.1.val) :
    rightBranch K n p (qc K _ _ z) =
      cornerAt K n (zS          n p h) z.val.1 z.val.2 := by
  let q := zS n p h
  let ι := DirectSum.lof (qE K) _ (qF K n) q
  have ht : qG q.val.1 ≤ qG p.val.1 :=
    zM (Nat.sub_le _ _)
  rw [rightBranch, dif_pos h]
  change ι (rightCornerMap K n p h (qc K _ _ z)) = _
  have he := bimoduleEvaluation_pathPair K (qH q.val.2)
    (qG q.val.1) (qH p.val.2)
    (qG p.val.1) z.val.1 z.val.2 le_rfl ht z.property.1.1 z.property.2.1
  exact (congrArg ι he).trans (included_path K n q _ _ _ _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem leftBranch_on_path (n : ℕ) (p : qb (n + 1))
    (z : cornerPathIndex (n + 1) p) (h : 0 < p.val.2.val) :
    leftBranch K n p (qc K _ _ z) =
      cornerAt K n (zZ         n p h) z.val.1 z.val.2 := by
  let q := zZ n p h
  let ι := DirectSum.lof (qE K) _ (qF K n) q
  have hs : qH p.val.2 ≤ qH q.val.2 :=
    zU (Nat.sub_le _ _)
  rw [leftBranch, dif_pos h]
  change ι (leftCornerMap K n p h (qc K _ _ z)) = _
  have he := bimoduleEvaluation_pathPair K (qH q.val.2)
    (qG q.val.1) (qH p.val.2)
    (qG p.val.1) z.val.1 z.val.2 hs le_rfl z.property.1.1 z.property.2.1
  exact (congrArg ι he).trans (included_path K n q _ _ _ _)

set_option synthInstance.maxHeartbeats 150000 in
private theorem map_negateByScalar {R M N : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (x : M) : f (zB (R := R) x) = zB (R := R) (f x) :=
  f.map_smul (-1 : R) x

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem totalDifferential_on_path (n : ℕ) (p : qb (n + 1))
    (z : cornerPathIndex (n + 1) p) :
    totalDifferential K n (totalPathBasis K (n + 1) ⟨p, z⟩) =
      (if h : 0 < p.val.1.val then cornerAt K n (zS n p h) z.val.1 z.val.2 else 0) +
      (if Even p.val.1.val then id else (zB (R := qE K) :
        qI K n →ₗ[qE K] qI K n).toFun)
        (if h : 0 < p.val.2.val then cornerAt K n (zZ         n p h) z.val.1 z.val.2 else 0) := by
  rw [totalPathBasis_apply, zj, cornerDifferential, LinearMap.add_apply]
  congr 1
  · split
    · exact rightBranch_on_path K n p z ‹_›
    · rw [rightBranch, dif_neg ‹_›, LinearMap.zero_apply]
  · have hl : leftBranch K n p (qc K _ _ z) =
        if h : 0 < p.val.2.val then cornerAt K n (zZ         n p h) z.val.1 z.val.2 else 0 := by
      split
      · exact leftBranch_on_path K n p z ‹_›
      · rw [leftBranch, dif_neg ‹_›, LinearMap.zero_apply]
    by_cases h : Even p.val.1.val
    · simpa only [if_pos h, id_eq] using hl
    · simp only [if_neg h]
      change leftBranch K n p (zB (qc K _ _ z)) = _
      exact (map_negateByScalar (leftBranch K n p) (qc K _ _ z)).trans
        (congrArg (zB (R := qE K) : qI K n →ₗ[_] _) hl)

end MO300462

/- EndpointContraction -/
namespace MO300462

abbrev qC := qW × qW

def qX (a b : Vertex) (p : qC) : Prop :=
  Allowed a (qH p.2) ∧ Allowed (qG p.1) b

instance hasEndpointPaths_decidable (a b : Vertex) (p : qC) :
    Decidable (qX               a b p) := by
  unfold qX
  infer_instance

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def qt (a b : Vertex) (p : qC) (c : G) : G :=
  if qX a b p then c else 0

def zk (p : qC) : qC := (p.1 + 1, p.2)
def qy (p : qC) : qC := (p.1, p.2 + 1)
def zd (p : qC) : qC := (p.1 - 1, p.2)
def zl (p : qC) : qC := (p.1, p.2 - 1)

/-- The coordinate differential of the endpoint block, in the full grid of bidegrees. -/
def qL (a b : Vertex) (x : qC → G) (p : qC) : G :=
  qt a b p
    ((if p.1.val < 4 then qt a b (zk p) (x (zk p)) else 0) +
      (if p.2.val < 4 then
        let c := qt a b (qy p) (x (qy p))
        if p.1.val % 2 = 0 then c else -c
      else 0))

/-- Contract along the right factor if it is an identity pair, otherwise along the left. -/
def qU (a b : Vertex) (x : qC → G) (p : qC) : G :=
  qt a b p
    (if b.val ≠ 0 then
      if p.1.val = zR b + 1 then
        qt a b (zd p) (x (zd p))
      else 0
    else if a.val ≠ 6 ∧ p.2.val = zn a + 1 then
      qt a b (zl p) (x (zl p))
    else 0)

theorem zr (f : G →+ H) (a b : Vertex) (x : qC → G)
    (p : qC) :
    f (qL               a b x p) = qL               a b (f ∘ x) p := by
  unfold qL qt
  split_ifs <;> simp only [map_zero, map_add, map_neg, Function.comp_apply]

theorem gridContraction_map (f : G →+ H) (a b : Vertex) (x : qC → G)
    (p : qC) :
    f (qU              a b x p) = qU              a b (f ∘ x) p := by
  unfold qU qt
  split_ifs <;> simp only [map_zero, Function.comp_apply]

def gridUnit (q p : qC) : ℤ := if p = q then 1 else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem gridDifferential_sq (a b : Vertex) (p q : qC) :
    qL               a b (qL               a b (gridUnit q)) p = 0 := by
  fin_cases a <;> fin_cases b <;> revert p q <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem gridContraction_identity (a b : Vertex) (p q : qC) :
    qL a b (qU a b (gridUnit q)) p +
      qU a b (qL a b (gridUnit q)) p =
    if a.val = 6 ∧ b.val = 0 then 0 else qt       a b p (gridUnit q p) := by
  fin_cases a <;> fin_cases b <;> revert p q <;> decide

end MO300462

/- BimoduleEndpointCoordinates -/
namespace MO300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
/-- Coordinate indexed by its bidegree and its two path endpoints. It vanishes when
the bidegree is in the wrong total degree or one of the paths is forbidden. -/
noncomputable def endpointCoordinates (n : ℕ) (x : qI K n)
    (a b : Vertex) (p : qC) : K :=
  if hp : p.1.val + p.2.val = n then
    if h : qX a b p then
      (totalPathBasis K n).repr x ⟨⟨p, hp⟩, ⟨(a, b), h⟩⟩
    else 0
  else 0

set_option synthInstance.maxHeartbeats 150000 in
@[simp]
theorem zD (n : ℕ) (a b : Vertex) (p : qC) :
    endpointCoordinates K n 0 a b p = 0 := by
  unfold endpointCoordinates
  split_ifs <;> simp

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem endpointCoordinates_add (n : ℕ) (x y : qI K n)
    (a b : Vertex) (p : qC) :
    endpointCoordinates K n (x + y) a b p =
      endpointCoordinates K n x a b p + endpointCoordinates K n y a b p := by
  unfold endpointCoordinates
  split_ifs <;> simp

set_option synthInstance.maxHeartbeats 150000 in
theorem endpointCoordinates_ext (n : ℕ) (x y : qI K n)
    (h : ∀ a b p, endpointCoordinates K n x a b p = endpointCoordinates K n y a b p) :
    x = y := by
  apply (totalPathBasis K n).repr.injective
  ext z
  rcases z with ⟨⟨p, hp⟩, ⟨⟨a, b⟩, hab⟩⟩
  simpa only [endpointCoordinates, dif_pos hp, dif_pos (show qX a b p from hab)]
    using h a b p

set_option synthInstance.maxHeartbeats 150000 in
theorem endpointCoordinates_corner (n : ℕ) (p : qb n) (a b c d : Vertex)
    (q : qC) :
    endpointCoordinates K n (cornerAt K n p a b) c d q =
      if qX               a b p.val ∧ (q = p.val ∧ c = a ∧ d = b) then 1 else 0 := by
  classical
  by_cases hm : q = p.val ∧ c = a ∧ d = b
  · obtain ⟨rfl, rfl, rfl⟩ := hm
    by_cases h : qX c d p.val
    · have h' : Allowed c (qH p.val.2) ∧
          Allowed (qG p.val.1) d := h
      rw [cornerAt, dif_pos h', endpointCoordinates, dif_pos p.property, dif_pos h,
        Module.Basis.repr_self_apply, if_pos rfl]
      exact (if_pos ⟨h, rfl, rfl, rfl⟩).symm
    · have h' : ¬ (Allowed c (qH p.val.2) ∧
          Allowed (qG p.val.1) d) := h
      rw [cornerAt, dif_neg h', zD]
      exact (if_neg (fun hh => h hh.1)).symm
  · rw [if_neg (fun h => hm h.2)]
    unfold cornerAt
    split
    · unfold endpointCoordinates
      split_ifs
      · rw [Module.Basis.repr_self_apply, if_neg]
        intro he
        exact hm ⟨congrArg (fun z : zg n => z.1.val) he.symm,
          congrArg (fun z : zg n => z.2.val.1) he.symm,
          congrArg (fun z : zg n => z.2.val.2) he.symm⟩
      all_goals rfl
    · exact zD K n c d q

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def assembleCoordinates (n : ℕ) (c : Vertex → Vertex → qC → K) :
    qI K n :=
  (totalPathBasis K n).repr.symm
    (Finsupp.equivFunOnFinite.symm (fun z : zg n => c z.2.val.1 z.2.val.2 z.1.val))

set_option synthInstance.maxHeartbeats 150000 in
theorem endpointCoordinates_assemble (n : ℕ) (c : Vertex → Vertex → qC → K)
    (a b : Vertex) (p : qC) :
    endpointCoordinates K n (assembleCoordinates K n c) a b p =
      if p.1.val + p.2.val = n ∧ qX               a b p then c a b p else 0 := by
  by_cases hp : p.1.val + p.2.val = n
  · by_cases hab : qX a b p
    · rw [endpointCoordinates, dif_pos hp, dif_pos hab, if_pos ⟨hp, hab⟩,
        assembleCoordinates, LinearEquiv.apply_symm_apply]
      rfl
    · rw [endpointCoordinates, dif_pos hp, dif_neg hab, if_neg (fun h => hab h.2)]
  · rw [endpointCoordinates, dif_neg hp, if_neg (fun h => hp h.1)]

end MO300462

/- EndpointLinearContraction -/
namespace MO300462

universe u

variable {G : Type u} [AddCommGroup G]

def zN (q : qC) (c : G) : qC → G :=
  fun p => if p = q then c else 0

def gridMaskHom (a b : Vertex) : (qC → G) →+ (qC → G) where
  toFun x p := qt a b p (x p)
  map_zero' := by ext p; unfold qt; split <;> rfl
  map_add' x y := by
    ext p
    by_cases h : qX a b p <;> simp [qt, h]

def gridDifferentialHom (a b : Vertex) : (qC → G) →+ (qC → G) where
  toFun x := qL a b x
  map_zero' := by
    ext p
    simp only [qL, qt, Pi.zero_apply, ite_self, neg_zero, add_zero]
  map_add' x y := by
    ext p
    simp only [qL, qt, Pi.add_apply]
    split_ifs <;> abel

def gridContractionHom (a b : Vertex) : (qC → G) →+ (qC → G) where
  toFun x := qU a b x
  map_zero' := by
    ext p
    simp only [qU, qt, Pi.zero_apply, ite_self]
  map_add' x y := by
    ext p
    simp only [qU, qt, Pi.add_apply]
    split_ifs <;> simp

private def sendOne (c : G) : ℤ →+ G where
  toFun n := n • c
  map_zero' := zero_zsmul c
  map_add' m n := add_zsmul c m n

private theorem sendOne_gridUnit (q : qC) (c : G) :
    sendOne c ∘ gridUnit q = zN         q c := by
  funext p
  simp only [sendOne, gridUnit, zN, Function.comp_apply, AddMonoidHom.coe_mk]
  split <;> simp

theorem gridDifferential_sq_single (a b : Vertex) (q : qC) (c : G) :
    qL               a b (qL               a b (zN         q c)) = 0 := by
  have hd : qL               a b (zN         q c) = sendOne c ∘ qL               a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (zr (sendOne c) a b (gridUnit q) r).symm
  funext p
  change qL a b (qL a b (zN q c)) p = 0
  rw [hd, ← zr, gridDifferential_sq, map_zero]

theorem zu (a b : Vertex) (q : qC) (c : G) :
    qL a b (qU a b (zN q c)) +
      qU a b (qL a b (zN q c)) =
    if a.val = 6 ∧ b.val = 0 then 0 else gridMaskHom a b (zN         q c) := by
  funext p
  have hd : qL               a b (zN         q c) = sendOne c ∘ qL               a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (zr (sendOne c) a b (gridUnit q) r).symm
  have hh : qU              a b (zN         q c) = sendOne c ∘ qU              a b (gridUnit q) := by
    funext r
    rw [← sendOne_gridUnit]
    exact (gridContraction_map (sendOne c) a b (gridUnit q) r).symm
  change qL a b (qU a b (zN q c)) p +
    qU a b (qL a b (zN q c)) p = _
  rw [hd, hh, ← zr, ← gridContraction_map, ← map_add, gridContraction_identity]
  split
  · exact map_zero _
  · rw [← sendOne_gridUnit]
    simp only [qt, apply_ite, map_zero]
    rfl

private theorem grid_sum_single (x : qC → G) :
    ∑ q : qC            , zN         q (x q) = x := by
  funext p
  simp [zN, Finset.sum_apply]

theorem gridDifferential_sq_all (a b : Vertex) (x : qC → G) :
    qL               a b (qL               a b x) = 0 := by
  let d : (qC → G) →+ (qC → G) := gridDifferentialHom a b
  change d (d x) = 0
  rw [← grid_sum_single x, ← AddMonoidHom.comp_apply, map_sum]
  exact Finset.sum_eq_zero fun q _ => gridDifferential_sq_single a b q (x q)

theorem gridContraction_identity_all (a b : Vertex) (x : qC → G) :
    qL a b (qU a b x) +
      qU a b (qL a b x) =
    if a.val = 6 ∧ b.val = 0 then 0 else gridMaskHom a b x := by
  let d : (qC → G) →+ (qC → G) := gridDifferentialHom a b
  let h : (qC → G) →+ (qC → G) := gridContractionHom a b
  let L := d.comp h + h.comp d
  change L x = _
  rw [← grid_sum_single x, map_sum]
  by_cases hab : a.val = 6 ∧ b.val = 0
  · rw [if_pos hab]
    exact Finset.sum_eq_zero fun q _ => by
      exact (zu a b q (x q)).trans (if_pos hab)
  · rw [if_neg hab, map_sum]
    exact Finset.sum_congr rfl fun q _ => by
      exact (zu a b q (x q)).trans (if_neg hab)

end MO300462

/- BimoduleCoordinateLinearity -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def endpointCoordinateLinear (n : ℕ) (a b : Vertex) (p : qC) :
    qI K n →ₗ[K] K :=
  if hp : p.1.val + p.2.val = n then
    if h : qX a b p then
      (Finsupp.lapply ⟨⟨p, hp⟩, ⟨(a, b), h⟩⟩).comp (totalPathBasis K n).repr.toLinearMap
    else 0
  else 0

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem qk (n : ℕ) (a b : Vertex) (p : qC)
    (x : qI K n) :
    endpointCoordinateLinear K n a b p x = endpointCoordinates K n x a b p := by
  unfold endpointCoordinateLinear endpointCoordinates
  split_ifs <;> rfl

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def gridDifferentialLinear (a b : Vertex) :
    (qC → K) →ₗ[K] (qC → K) :=
  { gridDifferentialHom a b with
    map_smul' c x := by
      funext p
      change qL a b (fun q => c * x q) p = c * qL a b x p
      unfold qL qt
      split_ifs <;> simp only [mul_add, mul_zero, mul_neg] }

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def totalDifferentialLinear (n : ℕ) :
    qI K (n + 1) →ₗ[K] qI K n :=
  (totalDifferential K n).restrictScalars K

set_option synthInstance.maxHeartbeats 150000 in
private theorem negateByScalar_eq_field {k R M : Type*} [Field k] [Ring R]
    [Algebra k R] [AddCommMonoid M] [Module R M] [Module k M] [IsScalarTower k R M]
    (x : M) : (zB             (R := R) : M →ₗ[R] M) x = (-1 : k) • x := by
  change (-1 : R) • x = (-1 : k) • x
  rw [← algebraMap_smul R (-1 : k) x, map_neg, map_one]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem endpointCoordinates_negate (n : ℕ) (x : qI K n)
    (a b : Vertex) (p : qC) :
    endpointCoordinates K n
      ((zB (R := qE K) : qI K n →ₗ[qE K] _) x) a b p =
      -endpointCoordinates K n x a b p := by
  let l := endpointCoordinateLinear K n a b p
  rw [← qk, ← qk]
  have h := l.map_smul (-1 : K) x
  change l _ = -l x
  rw [← neg_one_mul]
  change l _ = (-1 : K) • l x
  exact (congrArg l (negateByScalar_eq_field (k := K) (R := qE K) x)).trans h

end MO300462

/- EndpointGridShift -/
namespace MO300462

theorem right_grid_shift_iff (p q : qC) :
    (0 < q.1.val ∧ p = zd q) ↔
      (p.1.val < 4 ∧ zk p = q) :=
  (show ∀ p q : qC, (0 < q.1.val ∧ p = zd q) ↔
    (p.1.val < 4 ∧ zk            p = q) by decide) p q

theorem left_grid_shift_iff (p q : qC) :
    (0 < q.2.val ∧ p = zl q) ↔
      (p.2.val < 4 ∧ qy p = q) :=
  (show ∀ p q : qC, (0 < q.2.val ∧ p = zl q) ↔
    (p.2.val < 4 ∧ qy           p = q) by decide) p q

theorem previousIndex_eq_sub_one (p : qW) (h : 0 < p.val) :
    previousIndex p h = p - 1 := by
  apply Fin.ext
  exact (Fin.val_sub_one_of_ne_zero (show p ≠ 0 from fun e => by rw [e] at h; omega)).symm

theorem rightTarget_val (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.1.val) :
    (zS          n p h).val = zd                p.val := by
  change (previousIndex p.val.1 h, p.val.2) = (p.val.1 - 1, p.val.2)
  rw [previousIndex_eq_sub_one]

theorem leftTarget_val (n : ℕ) (p : qb (n + 1)) (h : 0 < p.val.2.val) :
    (zZ         n p h).val = zl               p.val := by
  change (p.val.1, previousIndex p.val.2 h) = (p.val.1, p.val.2 - 1)
  rw [previousIndex_eq_sub_one]

theorem rightNext_degree (p : qC) (h : p.1.val < 4) :
    (zk            p).1.val + (zk            p).2.val = p.1.val + p.2.val + 1 := by
  change (p.1 + 1).val + p.2.val = p.1.val + p.2.val + 1
  rw [Fin.val_add_eq_of_add_lt (by change p.1.val + 1 < 5; omega)]
  change p.1.val + 1 + p.2.val = _
  omega

theorem leftNext_degree (p : qC) (h : p.2.val < 4) :
    (qy           p).1.val + (qy           p).2.val = p.1.val + p.2.val + 1 := by
  change p.1.val + (p.2 + 1).val = p.1.val + p.2.val + 1
  rw [Fin.val_add_eq_of_add_lt (by change p.2.val + 1 < 5; omega)]
  change p.1.val + (p.2.val + 1) = _
  omega

end MO300462

/- EndpointBasisCoordinates -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem zp (n : ℕ) (p : qb n) (z : cornerPathIndex n p)
    (a b : Vertex) (q : qC) :
    endpointCoordinates K n (totalPathBasis K n ⟨p, z⟩) a b q =
      if q = p.val ∧ a = z.val.1 ∧ b = z.val.2 then 1 else 0 := by
  have hz : Allowed z.val.1 (qH p.val.2) ∧
      Allowed (qG p.val.1) z.val.2 := z.property
  have hb : cornerAt K n p z.val.1 z.val.2 = totalPathBasis K n ⟨p, z⟩ := by
    rw [cornerAt, dif_pos hz]
  rw [← hb, endpointCoordinates_corner]
  exact if_congr (and_iff_right (show qX z.val.1 z.val.2 p.val from hz)) rfl rfl

set_option synthInstance.maxHeartbeats 150000 in
theorem gridMask_endpointCoordinates (n : ℕ) (x : qI K n)
    (a b : Vertex) (p : qC) :
    qt       a b p (endpointCoordinates K n x a b p) = endpointCoordinates K n x a b p := by
  by_cases h : qX a b p
  · rw [qt, if_pos h]
  · have hs : endpointCoordinates K n x a b p = 0 := by
      unfold endpointCoordinates
      split <;> rfl
    rw [hs, qt, if_neg h]

set_option synthInstance.maxHeartbeats 150000 in
theorem gridDifferential_coordinate_formula (n : ℕ) (x : qI K (n + 1))
    (a b : Vertex) (p : qC) :
    qL a b (endpointCoordinates K (n + 1) x a b) p =
      qt a b p
        ((if p.1.val < 4 then endpointCoordinates K (n + 1) x a b (zk p) else 0) +
          (if p.2.val < 4 then
            if p.1.val % 2 = 0 then endpointCoordinates K (n + 1) x a b (qy p)
            else -endpointCoordinates K (n + 1) x a b (qy p)
          else 0)) := by
  simp only [qL, gridMask_endpointCoordinates]

end MO300462

/- BimoduleCoordinateDifferential -/
namespace MO300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
private theorem coordinate_step (n : ℕ) (u v a b : Vertex) (q t : qC)
    (guard : Prop) [Decidable guard] (target : guard → qb n)
    (ht : ∀ h, (target h).val = t) :
    endpointCoordinates K n (if h : guard then cornerAt K n (target h) u v else 0) a b q =
      if (guard ∧ q = t) ∧ qX               a b q ∧ (a = u ∧ b = v) then 1 else 0 := by
  by_cases hg : guard
  · rw [dif_pos hg, endpointCoordinates_corner, ht]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hs, rfl, rfl, rfl⟩
      exact ⟨⟨hg, rfl⟩, hs, rfl, rfl⟩
    · rintro ⟨⟨_, rfl⟩, hs, rfl, rfl⟩
      exact ⟨hs, rfl, rfl, rfl⟩
  · rw [dif_neg hg, zD, if_neg (fun h => hg h.1.1)]

set_option synthInstance.maxHeartbeats 150000 in
private theorem left_sign_lookup (a b u v : Vertex) (q p : qC) :
    (if Even p.1.val then id else Neg.neg)
      (if (q.2.val < 4 ∧ qy q = p) ∧ qX a b q ∧
        (a = u ∧ b = v) then (1 : K) else 0) =
    (if q.1.val % 2 = 0 then id else Neg.neg)
      (if (q.2.val < 4 ∧ qy q = p) ∧ qX a b q ∧
        (a = u ∧ b = v) then (1 : K) else 0) := by
  by_cases h : (q.2.val < 4 ∧ qy q = p) ∧ qX a b q ∧ (a = u ∧ b = v)
  · have he : q.1 = p.1 :=
      (show (qy q).1 = p.1 from congrArg Prod.fst h.1.2)
    simp only [if_pos h, he, Nat.even_iff]
  · by_cases hp : Even p.1.val <;> by_cases hq : q.1.val % 2 = 0 <;> simp [h, hp, hq]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
private theorem coordinate_differential_basis (n : ℕ) (p : qb (n + 1))
    (z : cornerPathIndex (n + 1) p) (a b : Vertex) (q : qC) :
    endpointCoordinates K n (totalDifferential K n (totalPathBasis K (n + 1) ⟨p, z⟩)) a b q =
      qL a b (endpointCoordinates K (n + 1)
        (totalPathBasis K (n + 1) ⟨p, z⟩) a b) q := by
  let r := if h : 0 < p.val.1.val then cornerAt K n (zS n p h) z.val.1 z.val.2 else 0
  let l := if h : 0 < p.val.2.val then cornerAt K n (zZ n p h) z.val.1 z.val.2 else 0
  let χ : qI K n →ₗ[qE K] qI K n := zB
  rw [totalDifferential_on_path, endpointCoordinates_add, gridDifferential_coordinate_formula]
  change endpointCoordinates K n r a b q +
    endpointCoordinates K n ((if Even p.val.1.val then id else χ.toFun) l) a b q = _
  have hr := coordinate_step K n z.val.1 z.val.2 a b q (zd p.val)
    (0 < p.val.1.val) (zS n p) (rightTarget_val n p)
  have hl := coordinate_step K n z.val.1 z.val.2 a b q (zl p.val)
    (0 < p.val.2.val) (zZ n p) (leftTarget_val n p)
  have hsign : endpointCoordinates K n ((if Even p.val.1.val then id else χ.toFun) l) a b q =
      (if Even p.val.1.val then id else Neg.neg) (endpointCoordinates K n l a b q) := by
    split
    · rfl
    · exact endpointCoordinates_negate K n l a b q
  rw [hsign, hr, hl]
  simp only [right_grid_shift_iff, left_grid_shift_iff]
  rw [left_sign_lookup, zp, zp]
  by_cases hs : qX a b q <;>
    by_cases hParity : q.1.val % 2 = 0 <;>
    by_cases hr : q.1.val < 4 <;>
    by_cases hl : q.2.val < 4 <;>
    simp [qt, hs, hParity, hr, hl]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
theorem qn (n : ℕ) (x : qI K (n + 1))
    (a b : Vertex) (q : qC) :
    endpointCoordinates K n (totalDifferential K n x) a b q =
      qL               a b (endpointCoordinates K (n + 1) x a b) q := by
  let F := (endpointCoordinateLinear K n a b q).comp (totalDifferentialLinear K n)
  let G := (LinearMap.proj q).comp ((gridDifferentialLinear K a b).comp
    (LinearMap.pi (fun p => endpointCoordinateLinear K (n + 1) a b p)))
  have h : F = G := (totalPathBasis K (n + 1)).ext fun ⟨p, z⟩ => by
    change endpointCoordinateLinear K n a b q (totalDifferential K n
      (totalPathBasis K (n + 1) ⟨p, z⟩)) =
      qL a b (fun t => endpointCoordinateLinear K (n + 1) a b t
        (totalPathBasis K (n + 1) ⟨p, z⟩)) q
    simp only [qk]
    exact coordinate_differential_basis K n p z a b q
  have he := congrArg (fun f : qI K (n + 1) →ₗ[K] K => f x) h
  change endpointCoordinateLinear K n a b q (totalDifferential K n x) =
    qL a b (fun t => endpointCoordinateLinear K (n + 1) a b t x) q at he
  simpa only [qk] using he

end MO300462

/- BimoduleContractingMap -/
namespace MO300462

universe u

variable (K : Type u) [Field K]

private theorem coordinate_zero_off_degree (n : ℕ) (x : qI K n)
    (a b : Vertex) (p : qC) (h : p.1.val + p.2.val ≠ n) :
    endpointCoordinates K n x a b p = 0 := by
  rw [endpointCoordinates, dif_neg h]

private theorem contraction_zero_off_degree (n : ℕ) (a b : Vertex)
    (x : qC → K) (hx : ∀ p : qC, p.1.val + p.2.val ≠ n → x p = 0)
    (p : qC) (h : p.1.val + p.2.val ≠ n + 1) :
    qU              a b x p = 0 := by
  unfold qU qt
  split_ifs with hpaths hright hp hs hl ht
  all_goals try rfl
  · apply hx
    intro he
    have hpos : p.1 ≠ 0 := fun hzero => by
      have hh := congrArg Fin.val hzero
      change p.1.val = 0 at hh
      omega
    change (p.1 - 1).val + p.2.val = n at he
    rw [Fin.val_sub_one_of_ne_zero hpos] at he
    exact h (by omega)
  · apply hx
    intro he
    have hpos : p.2 ≠ 0 := fun hzero => by
      have hh := congrArg Fin.val hzero
      change p.2.val = 0 at hh
      have hh' := hl.2
      omega
    change p.1.val + (p.2 - 1).val = n at he
    rw [Fin.val_sub_one_of_ne_zero hpos] at he
    have hh := hl.2
    exact h (by omega)

noncomputable def totalContraction (n : ℕ) (x : qI K n) : qI K (n + 1) :=
  assembleCoordinates K (n + 1) fun a b => qU a b (endpointCoordinates K n x a b)

theorem endpointCoordinates_contraction (n : ℕ) (x : qI K n)
    (a b : Vertex) (p : qC) :
    endpointCoordinates K (n + 1) (totalContraction K n x) a b p =
      qU              a b (endpointCoordinates K n x a b) p := by
  rw [totalContraction, endpointCoordinates_assemble]
  by_cases hp : p.1.val + p.2.val = n + 1
  · by_cases hab : qX a b p
    · rw [if_pos ⟨hp, hab⟩]
    · rw [if_neg (fun h => hab h.2), qU, qt, if_neg hab]
  · rw [if_neg (fun h => hp h.1)]
    exact (contraction_zero_off_degree K n a b _ (fun q => coordinate_zero_off_degree K n x a b q)
      p hp).symm

end MO300462

/- BimoduleAugmentation -/
namespace MO300462

open CategoryTheory TensorProduct

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
def qq : qE K →ₐ[K] K :=
  Algebra.TensorProduct.lift (qf K 6) (zK K 0)
    (fun a b => show Commute (qf K 6 a) (zK K 0 b) from mul_comm _ _)

set_option synthInstance.maxHeartbeats 150000 in
def zA : ModuleCat.{u} (qE K) :=
  letI : Module (qE K) K := Module.compHom K (qq K).toRingHom
  ModuleCat.of _ K

set_option synthInstance.maxHeartbeats 150000 in
private theorem vertexCharacter_path (i j q : Vertex) (h : i ≤ j) :
    qf K q (qK K i j h) =
      if i = q ∧ j = q then 1 else 0 := rfl

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def simpleBimoduleAugmentation :
    qQ K 6 0 →ₗ[qE K] zA K :=
  qd K 6 0 (show zA K from (1 : K))

set_option synthInstance.maxHeartbeats 150000 in
theorem zt (a b : Vertex) (ha : a ≤ 6) (hb : 0 ≤ b) :
    (show K from simpleBimoduleAugmentation K (qh K 6 0 a b ha hb)) =
      if a = 6 ∧ b = 0 then 1 else 0 := by
  change qq K
    (qK K a 6 ha ⊗ₜ[K] MulOpposite.op (qK K 0 b hb)) * 1 = _
  rw [mul_one, qq, Algebra.TensorProduct.lift_tmul]
  change qf K 6 (qK K a 6 ha) *
    qf K 0 (qK K 0 b hb) = _
  rw [vertexCharacter_path, vertexCharacter_path]
  by_cases h : a = 6 <;> by_cases h' : b = 0 <;> simp [h, h']

set_option synthInstance.maxHeartbeats 150000 in
theorem simpleBimoduleAugmentation_surjective :
    Function.Surjective (simpleBimoduleAugmentation K) := by
  intro x
  let c : K := x
  let g := qh K 6 0 6 0 le_rfl le_rfl
  have hg : (show K from simpleBimoduleAugmentation K g) = (1 : K) := by
    exact (zt K 6 0 le_rfl le_rfl).trans (if_pos ⟨rfl, rfl⟩)
  apply Exists.intro ((algebraMap K (qE K) c) • g)
  rw [map_smul]
  change qq K (algebraMap K (qE K) c) *
    (show K from simpleBimoduleAugmentation K g) = c
  rw [(qq K).commutes, hg, mul_one]
  rfl

end MO300462

/- BimoduleTotalAugmentation -/
namespace MO300462

open TensorProduct DirectSum

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
def zh : qb 0 := ⟨(0, 0), rfl⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem eq_zeroBidegree (p : qb       0) : p = zh           := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have := p.property
    change p.val.1.val = 0
    omega
  · apply Fin.ext
    have := p.property
    change p.val.2.val = 0
    omega

set_option synthInstance.maxHeartbeats 150000 in
noncomputable def totalAugmentation : qI K 0 →ₗ[qE K] zA K :=
  (simpleBimoduleAugmentation K).comp
    (DirectSum.component (qE K) (qb 0) (qF K 0) zh)

set_option synthInstance.maxHeartbeats 150000 in
theorem totalAugmentation_apply_lof
    (x : qQ K 6 0) :
    totalAugmentation K (DirectSum.lof (qE K) _ _ zh x) =
      simpleBimoduleAugmentation K x := by
  let v : qI K 0 := DirectSum.lof (qE K) _ (qF K 0) zh x
  change simpleBimoduleAugmentation K (v zh) = simpleBimoduleAugmentation K x
  exact congrArg (simpleBimoduleAugmentation K)
    (DirectSum.lof_apply (M := qF K 0) (qE K) zh x)

set_option synthInstance.maxHeartbeats 150000 in
theorem totalAugmentation_surjective : Function.Surjective (totalAugmentation K) := by
  intro y
  obtain ⟨x, hx⟩ := simpleBimoduleAugmentation_surjective K y
  refine ⟨DirectSum.lof (qE K) _ _ zh x, ?_⟩
  exact (totalAugmentation_apply_lof K x).trans hx

end MO300462

/- BimoduleTotalExact -/
namespace MO300462

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
theorem totalDifferential_sq (n : ℕ) (x : qI K (n + 2)) :
    totalDifferential K n (totalDifferential K (n + 1) x) = 0 := by
  apply endpointCoordinates_ext K n
  intro a b p
  rw [qn, zD]
  have h : endpointCoordinates K (n + 1) (totalDifferential K (n + 1) x) a b =
      qL               a b (endpointCoordinates K (n + 2) x a b) := by
    funext q
    exact qn K (n + 1) x a b q
  rw [h, gridDifferential_sq_all]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
private theorem augmented_endpoints_grid {p : qC} (h : qX 6 0 p) :
    p = (0, 0) := by
  apply Prod.ext
  · apply Fin.ext
    have hr := (right_resolution_endpoint_support p.1 0).mp h.2
    exact hr
  · apply Fin.ext
    have hl := (left_resolution_endpoint_support p.2 6).mp h.1
    exact hl

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
private theorem totalAugmentation_coordinate (x : qI K 0) :
    (show K from totalAugmentation K x) = endpointCoordinates K 0 x 6 0 (0, 0) := by
  let : Module K (zA K) := inferInstanceAs (Module K K)
  let : IsScalarTower K (qE K) (zA K) :=
    IsScalarTower.of_algebraMap_smul (A := qE         K) (M := zA             K) fun c y => by
      change qq K (algebraMap K (qE K) c) * (show K from y) =
        c * (show K from y)
      have h := (qq K).commutes c
      exact congrArg (fun z : K => z * (show K from y)) h
  let f : qI K 0 →ₗ[K] K := (totalAugmentation K).restrictScalars K
  let g := endpointCoordinateLinear K 0 6 0 (0, 0)
  have he : f = g := (totalPathBasis K 0).ext fun ⟨p, z⟩ => by
    cases eq_zeroBidegree p
    rw [qk, zp]
    change (show K from totalAugmentation K (totalPathBasis K 0 ⟨zh, z⟩)) = _
    rw [totalPathBasis_apply]
    have hlof := congrArg (fun y : zA K => (show K from y))
      (totalAugmentation_apply_lof K (qc K _ _ z))
    exact hlof.trans ((zt K z.val.1 z.val.2
      z.property.1.1 z.property.2.1).trans (if_congr (by simp [zh, eq_comm]) rfl rfl))

  exact (congrArg (fun l : qI K 0 →ₗ[K] K => l x) he).trans
    (qk K 0 6 0 (0, 0) x)

set_option synthInstance.maxHeartbeats 150000 in
private theorem zI (n : ℕ) (x : qI K n)
    (h : ∀ p : qC, p = (0, 0) → p.1.val + p.2.val = n →
      endpointCoordinates K n x 6 0 p = 0) :
    endpointCoordinates K n x 6 0 = 0 := by
  funext p
  by_cases hp : p.1.val + p.2.val = n
  · by_cases hab : qX 6 0 p
    · exact h p (augmented_endpoints_grid hab) hp
    · rw [endpointCoordinates, dif_pos hp, dif_neg hab]
      rfl
  · rw [endpointCoordinates, dif_neg hp]
    rfl

set_option synthInstance.maxHeartbeats 150000 in
theorem totalAugmentation_annihilates (x : qI K 1) :
    totalAugmentation K (totalDifferential K 0 x) = 0 := by
  change (show K from totalAugmentation K (totalDifferential K 0 x)) = (0 : K)
  rw [totalAugmentation_coordinate, qn]
  have h := zI                                 K 1 x (by
    intro p hp hdeg
    rw [hp] at hdeg
    change 0 = 1 at hdeg
    omega)
  rw [h]
  exact congrFun (map_zero (gridDifferentialHom (G := K) 6 0)) (0, 0)

set_option synthInstance.maxHeartbeats 150000 in
private theorem totalContraction_solves (n : ℕ) (x : qI K n)
    (hcycle : ∀ a b, qL a b (endpointCoordinates K n x a b) = 0)
    (haug : endpointCoordinates K n x 6 0 = 0) :
    totalDifferential K n (totalContraction K n x) = x := by
  apply endpointCoordinates_ext K n
  intro a b p
  rw [qn]
  have hc : endpointCoordinates K (n + 1) (totalContraction K n x) a b =
      qU              a b (endpointCoordinates K n x a b) := by
    funext q
    exact endpointCoordinates_contraction K n x a b q
  rw [hc]
  have h := gridContraction_identity_all a b (endpointCoordinates K n x a b)
  rw [hcycle a b] at h
  change qL a b (qU a b (endpointCoordinates K n x a b)) +
    gridContractionHom a b 0 = _ at h
  rw [map_zero, add_zero] at h
  have hp := congrFun h p
  by_cases hab : a.val = 6 ∧ b.val = 0
  · have ha : a = 6 := Fin.ext hab.1
    have hb : b = 0 := Fin.ext hab.2
    subst a
    subst b
    rw [haug] at hp ⊢
    exact hp
  · rw [if_neg hab] at hp
    exact hp.trans (gridMask_endpointCoordinates K n x a b p)

set_option synthInstance.maxHeartbeats 150000 in
theorem totalDifferential_exact (n : ℕ) :
    Function.Exact (totalDifferential K (n + 1)) (totalDifferential K n) := by
  intro x
  constructor
  · intro hx
    refine ⟨totalContraction K (n + 1) x, totalContraction_solves K (n + 1) x ?_ ?_⟩
    · intro a b
      funext p
      rw [← qn, hx, zD]
      rfl
    · apply zI K
      intro p hp hdeg
      rw [hp] at hdeg
      change 0 = n + 1 at hdeg
      omega
  · rintro ⟨y, rfl⟩
    exact totalDifferential_sq K n y

set_option synthInstance.maxHeartbeats 150000 in
theorem totalAugmentation_exact :
    Function.Exact (totalDifferential K 0) (totalAugmentation K) := by
  intro x
  constructor
  · intro hx
    refine ⟨totalContraction K 0 x, totalContraction_solves K 0 x ?_ ?_⟩
    · intro a b
      -- There are no output coordinates one degree below degree zero.
      funext p
      have hr (h : p.1.val < 4) : endpointCoordinates K 0 x a b (zk            p) = 0 := by
        have hdeg := rightNext_degree p h
        rw [endpointCoordinates, dif_neg (by omega)]
      have hl (h : p.2.val < 4) : endpointCoordinates K 0 x a b (qy           p) = 0 := by
        have hdeg := leftNext_degree p h
        rw [endpointCoordinates, dif_neg (by omega)]
      by_cases h₁ : p.1.val < 4 <;> by_cases h₂ : p.2.val < 4 <;>
        simp [qL, qt, h₁, h₂, hr, hl]

    · apply zI K
      rintro p rfl _
      exact (totalAugmentation_coordinate K x).symm.trans hx
  · rintro ⟨y, rfl⟩
    exact totalAugmentation_annihilates K y

end MO300462

/- ResolutionOfExactAugmentation -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Package a sequence of projectives and an exact augmentation as a projective resolution. -/
noncomputable def resolutionOfExactAugmentation {X : C} (P : ℕ → C)
    (projective : ∀ n, Projective (P n)) (d : ∀ n, P (n + 1) ⟶ P n)
    (w : ∀ n, d (n + 1) ≫ d n = 0)
    (exactAt : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (w n)).Exact)
    (e : P 0 ⟶ X) [Epi e] (we : d 0 ≫ e = 0)
    (he : (ShortComplex.mk (d 0) e we).Exact) : ProjectiveResolution X where
  complex := ChainComplex.of P d w
  projective := projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨e,
    (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨he, ‹Epi e›⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 (P 1) ≫ d 0 = ChainComplex.of.d P d (0 + 1) 0 ≫ 𝟙 (P 0)
            rw [Category.id_comp, Category.comp_id]
            exact (ChainComplex.of_d P d (0 : ℕ)).symm)
          (by
            have hp : (ChainComplex.of P d w).d 1 0 ≫ e = 0 :=
              (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we
            change 𝟙 (P 0) ≫ e =
              ((ChainComplex.toSingle₀Equiv (ChainComplex.of P d w) X).symm ⟨e, hp⟩).f 0 ≫ 𝟙 X
            rw [Category.id_comp]
            exact (Category.comp_id e).symm.trans
              (congrArg (fun g : P 0 ⟶ X => g ≫ 𝟙 X)
                (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := ChainComplex.of P d w) (X := X) e hp).symm))

      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
        simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.of_d]
        exact exactAt n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end MO300462

/- BimoduleResolution -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]


set_option synthInstance.maxHeartbeats 150000 in
private abbrev resolutionTermGroup (n : ℕ) : AddCommGroup (qI K n) :=
  @DFinsupp.addCommGroup (qb n) (qF K n) fun p =>
    (qQ K (qH p.val.2) (qG p.val.1)).addCommGroup

set_option synthInstance.maxHeartbeats 150000 in
abbrev qr (n : ℕ) : ModuleCat.{u} (qE K) :=
  @ModuleCat.of (qE K) _ (qI K n) (resolutionTermGroup K n)
    (DFinsupp.module (γ := qE K) (β := qF K n))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
noncomputable def resolutionDifferential (n : ℕ) :
    qr K (n + 1) ⟶ qr K n :=
  ConcreteCategory.ofHom (C := ModuleCat (qE K))
    (X := qr K (n + 1)) (Y := qr K n)
    (totalDifferential K n)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
noncomputable def resolutionAugmentation : qr K 0 ⟶ zA K :=
  ConcreteCategory.ofHom (C := ModuleCat (qE K))
    (X := qr K 0) (Y := zA K) (totalAugmentation K)

set_option synthInstance.maxHeartbeats 150000 in
private theorem resolutionDifferential_sq (n : ℕ) :
    resolutionDifferential K (n + 1) ≫ resolutionDifferential K n = 0 := by
  apply ModuleCat.hom_injective
  exact LinearMap.ext (totalDifferential_sq K n)

set_option synthInstance.maxHeartbeats 150000 in
private theorem resolutionAugmentation_zero :
    resolutionDifferential K 0 ≫ resolutionAugmentation K = 0 := by
  apply ModuleCat.hom_injective
  exact LinearMap.ext (totalAugmentation_annihilates K)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
noncomputable def bimoduleResolution : ProjectiveResolution (zA             K) := by
  let : Epi (resolutionAugmentation K) :=
    (ModuleCat.epi_iff_surjective _).mpr (totalAugmentation_surjective K)
  refine resolutionOfExactAugmentation (qr K) (fun n => ?_)
    (resolutionDifferential K) (resolutionDifferential_sq K) (fun n => ?_)
    (resolutionAugmentation K) (resolutionAugmentation_zero K) ?_
  · have : Module.Projective (qE K) (qr K n) :=
      resolutionTerm_projective K n
    exact (qr K n).projective_of_categoryTheory_projective
  · exact ModuleCat.shortComplex_exact _ (totalDifferential_exact K n)
  · exact ModuleCat.shortComplex_exact _ (totalAugmentation_exact K)

set_option synthInstance.maxHeartbeats 150000 in
theorem bimoduleResolution_object (n : ℕ) :
    (bimoduleResolution K).complex.X n = qr K n := rfl

set_option synthInstance.maxHeartbeats 150000 in
theorem zv (n : ℕ) :
    (bimoduleResolution K).complex.d (n + 1) n = resolutionDifferential K n :=
  ChainComplex.of_d (qr K) (resolutionDifferential K) n

end MO300462

/- InjectiveDimensionWitness -/
namespace MO300462

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cocycle outside the previous coboundary range gives an injective-dimension bound. -/
theorem injectiveDimension_ge_of_cocycle {X Y : C} (P : ProjectiveResolution X)
    (n : ℕ) (f : P.complex.X (n + 1) ⟶ Y)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hn : ∀ g : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ g ≠ f) :
    (n + 1 : ℕ) ≤ injectiveDimension Y := by
  let := HasExt.standard C
  apply (injectiveDimension_ge_iff Y (n + 1)).mpr
  intro h
  let : HasInjectiveDimensionLT Y (n + 1) := h
  have hz := Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT
    (P.extMk f (n + 2) rfl hf) (n + 1) le_rfl
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mp hz
  exact hn g hg

end MO300462

/- VertexFiltration -/
namespace MO300462

universe u

variable (K : Type u) [Field K]
variable {M : Type u} [AddCommGroup M] [Module (qB K) M]

private theorem vertex_smul_path_of_ne (x : M) {i j q : Vertex} (h : i ≤ j) (hq : j ≠ q) :
    MulOpposite.op (qD         K q) • (MulOpposite.op (qK        K i j h) • x) = 0 := by
  rw [← mul_smul, ← MulOpposite.op_mul, zf K i j q q h le_rfl hq,
    MulOpposite.op_zero, zero_smul]

set_option maxHeartbeats 800000 in
private theorem scalar_preserves_cutoff (n : ℕ) (x : M)
    (hx : ∀ i : Vertex, i.val < n → MulOpposite.op (qD K i) • x = 0)
    (a : qB K) (q : Vertex) (hq : q.val < n) :
    MulOpposite.op (qD         K q) • (a • x) = 0 := by
  obtain ⟨c, hc⟩ := path_expansion K a.unop
  have ha := congrArg MulOpposite.op hc
  change a = _ at ha
  rw [ha]
  simp only [Finset.op_sum, Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : Allowed i j
  · rw [qi, dif_pos h]
    let p := qK K i j h.1
    let r := algebraMap K (qA K) (c i j)
    have hpath : MulOpposite.op (qD         K q) • (MulOpposite.op p • x) = 0 := by
      by_cases hj : j = q
      · have hi : i.val < n := lt_of_le_of_lt h.1 (hj ▸ hq)
        change MulOpposite.op (qD K q) • (MulOpposite.op (qK K i j h.1) • x) = 0
        rw [← path_smul_source K x h.1, hx i hi, smul_zero, smul_zero]
      · exact vertex_smul_path_of_ne K x h.1 hj
    change MulOpposite.op (qD K q) • (MulOpposite.op (c i j • p) • x) = 0
    rw [Algebra.smul_def]
    change MulOpposite.op (qD K q) • (MulOpposite.op (r * p) • x) = 0
    have hr : r * (p * qD K q) = (p * qD K q) * r :=
      Algebra.commutes (c i j) (p * qD K q)
    rw [← mul_smul, ← MulOpposite.op_mul, mul_assoc, hr, MulOpposite.op_mul, mul_smul,
      MulOpposite.op_mul, mul_smul, hpath, smul_zero]
  · rw [qi, dif_neg h, smul_zero, MulOpposite.op_zero, zero_smul, smul_zero]

/-- Vectors whose components below vertex n vanish form a right submodule. -/
def zH (n : ℕ) : Submodule (qB K) M where
  carrier := {x | ∀ i : Vertex, i.val < n → MulOpposite.op (qD K i) • x = 0}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' hx hy := fun i hi => by rw [smul_add, hx i hi, hy i hi, add_zero]
  smul_mem' a _ hx := scalar_preserves_cutoff K n _ hx a

theorem vertexTail_mono {m n : ℕ} (h : m ≤ n) :
    (zH K n : Submodule (qB K) M) ≤ zH K m :=
  fun _ hx i hi => hx i (lt_of_lt_of_le hi h)

theorem vertexTail_zero : (zH         K 0 : Submodule (qB              K) M) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ i h
  omega

theorem vertexTail_seven : (zH         K 7 : Submodule (qB              K) M) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  rw [← zq K x]
  exact Finset.sum_eq_zero fun i _ => hx i i.isLt

abbrev nextVertexTail (q : Vertex) :
    Submodule (qB K) (zH K q.val : Submodule (qB K) M) :=
  (zH K (q.val + 1)).comap (zH K q.val).subtype

/-- Each layer of the filtration is supported at its indexing vertex. -/
theorem vertexTail_layer_support (q : Vertex)
    (x : (zH K q.val : Submodule (qB K) M) ⧸
      (nextVertexTail K q)) :
    MulOpposite.op (qD         K q) • x = x := by
  obtain ⟨y, rfl⟩ := (nextVertexTail K q).mkQ_surjective x
  rw [← map_smul]
  apply (Submodule.Quotient.eq _).mpr
  change ∀ i : Vertex, i.val < q.val + 1 →
    MulOpposite.op (qD K i) •
      (MulOpposite.op (qD K q) • y.val - y.val) = 0
  intro i hi
  rw [smul_sub]
  by_cases h : i = q
  · subst i
    rw [vertex_smul_project K, sub_self]
  · have hlt : i.val < q.val := by
      have hne : i.val ≠ q.val := fun he => h (Fin.ext he)
      omega
    rw [vertex_smul_orthogonal K y.val (Ne.symm h), y.property i hlt, sub_zero]

end MO300462

/- FiltrationDimension -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]
variable {M : Type u} [AddCommGroup M] [Module (qB K) M]

set_option maxHeartbeats 800000 in
private theorem vertexTail_shortExact (q : Vertex) :
    ∃ S : ShortComplex (ModuleCat.{u} (qB K)),
      S.X₁ = ModuleCat.of (qB K)
        (zH K (q.val + 1) : Submodule (qB K) M) ∧
      S.X₂ = ModuleCat.of (qB K)
        (zH K q.val : Submodule (qB K) M) ∧
      S.X₃ = ModuleCat.of (qB K)
        ((zH K q.val : Submodule (qB K) M) ⧸ nextVertexTail K q) ∧
      S.ShortExact := by
  let L : Submodule (qB K) M := zH K (q.val + 1)
  let N : Submodule (qB K) M := zH K q.val
  let P := nextVertexTail (M := M) K q
  let f := L.inclusion (show L ≤ N from vertexTail_mono K (Nat.le_succ _))
  have hr : f.range = P := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hw : P.mkQ.comp f = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hr ▸ LinearMap.mem_range_self f x)
  let S := ModuleCat.shortComplexOfCompEqZero f P.mkQ hw
  refine ⟨S, rfl, rfl, rfl, ?_⟩
  refine {
    exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_,
    mono_f := ?_, epi_g := ?_ }
  · change f.range = LinearMap.ker P.mkQ
    rw [hr, Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (vertexTail_mono K (Nat.le_succ q.val)))
  · exact (ModuleCat.epi_iff_surjective _).mpr P.mkQ_surjective

set_option maxHeartbeats 800000 in
theorem hasProjectiveDimensionLE_of_vertex_layers (d : ℕ)
    (layer : ∀ q : Vertex, HasProjectiveDimensionLE
      (ModuleCat.of (qB K)
        ((zH K q.val : Submodule (qB K) M) ⧸ nextVertexTail K q)) d) :
    HasProjectiveDimensionLE (ModuleCat.of (qB              K) M) d := by
  have htail (k : ℕ) (hk : k ≤ 7) : HasProjectiveDimensionLE
      (ModuleCat.of (qB K)
        (zH         K (7 - k) : Submodule (qB              K) M)) d := by
    induction k with
    | zero =>
      rw [Nat.sub_zero, vertexTail_seven]
      let B := ModuleCat.of (qB K) (⊥ : Submodule (qB K) M)
      have hz : IsZero B := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
      let : HasProjectiveDimensionLT B 0 := hz.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge B 0 _ (by omega)
    | succ k ih =>
      let q : Vertex := ⟨7 - (k + 1), by omega⟩
      obtain ⟨S, h₁, h₂, h₃, hS⟩ := vertexTail_shortExact (M := M) K q
      have hn : q.val + 1 = 7 - k := by dsimp [q]; omega
      have hleft := ih (by omega)
      have hr := layer q
      rw [← hn, ← h₁] at hleft
      rw [← h₃] at hr
      exact h₂ ▸ hS.hasProjectiveDimensionLT_X₂ _ hleft hr
  have h := htail 7 (by omega)
  rw [Nat.sub_self, vertexTail_zero] at h
  let : HasProjectiveDimensionLE _ d := h
  exact hasProjectiveDimensionLT_of_iso (Submodule.topEquiv.toModuleIso) _

end MO300462

/- IntervalKernel -/
namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

theorem vertexEvaluation_kernel_coordinates (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0)
    (a : qM K i) :
    qO K i v a = 0 ↔
      ∀ j : qs        i, j.val.val - i.val ≤ last → (projectivePathBasis K i).repr a j = 0 := by
  classical
  let _ : Fintype (qs i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  let b := projectivePathBasis K i
  let F : qM K i →ₗ[K] M := (qO K i v).restrictScalars K
  change F a = 0 ↔ ∀ j : qs i, j.val.val - i.val ≤ last → b.repr a j = 0
  have he : F a = ∑ j : qs i,
      b.repr a j • (qJ       K ^ (j.val.val - i.val) : Module.End K M) v := by
    conv_lhs => rw [← b.sum_repr a]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change qO K i v (b j) = _
    rw [show b j = qT K i j from Module.Basis.mk_apply _ _ _,
      vertexEvaluation_path K i j v hv]
  rw [he]
  constructor
  · intro hs j hj
    have hh := congrArg (qP K j.val) hs
    simp only [map_sum, map_smul, map_zero] at hh
    rw [Finset.sum_eq_single j] at hh
    · have hle : i.val ≤ j.val.val := j.property.1
      rw [zX               K v i j.val (j.val.val - i.val) hv (by omega)] at hh
      refine (smul_eq_zero.mp hh).resolve_right ?_
      intro hz
      apply htop
      let n := j.val.val - i.val
      have hn : last = (last - n) + n := by omega
      rw [hn, pow_add, Module.End.mul_apply, hz, map_zero]
    · intro l _ hlj
      have hle : i.val ≤ l.val.val := l.property.1
      rw [qg K v i j.val (l.val.val - i.val) hv, smul_zero]
      intro h
      apply hlj
      exact Subtype.ext (Fin.ext (by omega))
    · simp
  · intro hc
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val.val - i.val ≤ last
    · rw [hc j hj, zero_smul]
    · rw [pow_eq_zero_of_le (by omega : last + 1 ≤ j.val.val - i.val) hnil,
        LinearMap.zero_apply, smul_zero]

theorem ze (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0) :
    (LinearMap.ker (qO K i v)).restrictScalars K =
      Submodule.span K {a | ∃ j : qs i,
        last < j.val.val - i.val ∧ qT             K i j = a} := by
  classical
  let _ : Fintype (qs i) := inferInstanceAs (Fintype {j : Vertex // Allowed i j})
  apply le_antisymm
  · intro a ha
    have ha' : qO K i v a = 0 := LinearMap.mem_ker.mp ha
    have hc := (vertexEvaluation_kernel_coordinates K i v hv last htop hnil a).mp ha'
    let b := projectivePathBasis K i
    rw [← b.sum_repr a]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val.val - i.val ≤ last
    · rw [show b.repr a j = 0 from hc j hj, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨j, by omega, (Module.Basis.mk_apply _ _ _).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr
      ((zL K i j v hv last htop hnil).mpr hj)

end

end MO300462

/- TailProjective -/
namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

theorem zY (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0)
    (hfull : lengths i ≤ last + 1) :
    LinearMap.ker (qO               K i v) = ⊥ := by
  have he := ze K i v hv last htop hnil
  have hempty : {a | ∃ j : qs i, last < j.val.val - i.val ∧ qT K i j = a} =
      (∅ : Set (qM               K i)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨j, hj, _⟩
    have hu := j.property.2
    omega
  rw [hempty, Submodule.span_empty] at he
  apply eq_bot_iff.mpr
  intro a ha
  have ha' : a ∈ (LinearMap.ker (qO K i v)).restrictScalars K := ha
  rw [he] at ha'
  simpa only [Submodule.mem_bot] using ha'

theorem tail_projective_range (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : qs i) (hj₀ : j₀.val.val = i.val + last + 1) :
    LinearMap.range (qO K j₀.val (qT K i j₀)) =
      LinearMap.ker (qO               K i v) := by
  let e := qO K i v
  let F := qO K j₀.val (qT K i j₀)
  have he0 : e (qT K i j₀) = 0 :=
    (zL                                K i j₀ v hv last htop hnil).mpr (by omega)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change ((a.val : qB K) * (qT K i j₀).val) • v = 0
    rw [mul_smul]
    change a.val • e (qT K i j₀) = 0
    rw [he0, smul_zero]
  · have hs : (LinearMap.ker e).restrictScalars K ≤ (LinearMap.range F).restrictScalars K := by
      change (LinearMap.ker (qO K i v)).restrictScalars K ≤ _
      rw [ze K i v hv last htop hnil]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hle : j₀.val ≤ j.val := by change j₀.val.val ≤ j.val.val; omega
      have htail : Allowed j₀.val j.val :=
        (allowed_subpaths j.property j₀.property.1 hle).2
      refine ⟨qT K j₀.val ⟨j.val, htail⟩, ?_⟩
      apply Subtype.ext
      change MulOpposite.op (qK K j₀.val j.val hle) *
        MulOpposite.op (qK K i j₀.val j₀.property.1) =
          MulOpposite.op (qK K i j.val j.property.1)
      rw [← MulOpposite.op_mul, qe]
    exact hs

theorem tail_projective_surjection (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : qs i) (hj₀ : j₀.val.val = i.val + last + 1) :
    ∃ f : qM K j₀.val →ₗ[qB K]
        LinearMap.ker (qO               K i v), Function.Surjective f := by
  let F := qO K j₀.val (qT K i j₀)
  have hr : F.range = (qO K i v).ker :=
    tail_projective_range K i v hv last htop hnil j₀ hj₀
  refine ⟨F.codRestrict _ (fun x => hr ▸ LinearMap.mem_range_self F x), ?_⟩
  intro y
  have hy : y.val ∈ F.range := hr.symm ▸ y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

end

end MO300462

/- PathShift -/
namespace MO300462

variable (K : Type*) [Field K]

theorem imageUnit_mul_arrow_pow (i j k : Vertex) (hij : i ≤ j) (hjk : j ≤ k)
    (n : ℕ) (hk : k.val = j.val + n) :
    qK        K i j hij * qZ       K ^ n = qK        K i k (hij.trans hjk) := by
  rw [arrowSum_pow]
  change qp K (qu K i j hij) * qp K (band K n) =
    qp K (qu K i k (hij.trans hjk))
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i j (1 : K) * (band K n).val = Matrix.single i k 1
  ext a b
  by_cases hai : a = i
  · subst a
    rw [Matrix.single_mul_apply_same, one_mul, zO, Matrix.single_apply]
    have hiff : b.val = j.val + n ↔ b = k := by
      rw [← hk]
      exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    simp [hiff, eq_comm]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hai]
    exact (Matrix.single_apply_of_row_ne (fun h => hai h.symm) k b (1 : K)).symm

theorem imageUnit_mul_arrow_pow_eq_zero (i j : Vertex) (hij : i ≤ j)
    (n : ℕ) (h : i.val + lengths i ≤ j.val + n) :
    qK        K i j hij * qZ       K ^ n = 0 := by
  rw [arrowSum_pow]
  change qp K (qu K i j hij) * qp K (band K n) = 0
  rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_asIdeal, mem_vanishing_iff]
  intro a b hab
  change (Matrix.single i j (1 : K) * (band K n).val) a b = 0
  by_cases hai : a = i
  · subst a
    rw [Matrix.single_mul_apply_same, one_mul, zO]
    exact if_neg (by have := hab.2; omega)
  · exact Matrix.single_mul_apply_of_ne _ _ _ _ _ hai _

theorem projectivePath_arrow_pow (i : Vertex) (j k : qs i) (n : ℕ)
    (hk : k.val.val = j.val.val + n) :
    (qJ K ^ n : Module.End K (qM K i)) (qT K i j) =
      qT             K i k := by
  rw [zP]
  apply Subtype.ext
  change MulOpposite.op (qZ K ^ n) * MulOpposite.op (qK K i j.val j.property.1) =
    MulOpposite.op (qK K i k.val k.property.1)
  have hjk : j.val ≤ k.val := by change j.val.val ≤ k.val.val; omega
  rw [← MulOpposite.op_mul, imageUnit_mul_arrow_pow K i j.val k.val j.property.1 hjk n hk]

theorem projectivePath_arrow_pow_eq_zero (i : Vertex) (j : qs i) (n : ℕ)
    (h : i.val + lengths i ≤ j.val.val + n) :
    (qJ       K ^ n : Module.End K (qM               K i)) (qT             K i j) = 0 := by
  rw [zP]
  apply Subtype.ext
  change MulOpposite.op (qZ K ^ n) * MulOpposite.op (qK K i j.val j.property.1) = 0
  rw [← MulOpposite.op_mul, imageUnit_mul_arrow_pow_eq_zero K i j.val j.property.1 n h,
    MulOpposite.op_zero]

end MO300462

/- TailChain -/
namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

theorem submodule_arrow_pow_coe {V : Type*} [AddCommGroup V] [Module K V]
    [Module (qB K) V] [IsScalarTower K (qB K) V]
    (S : Submodule (qB K) V) (n : ℕ) (x : S) :
    ((qJ       K (M := ↥S) ^ n : Module.End K S) x : V) = (qJ       K ^ n : Module.End K V) x := by
  rw [zP, zP]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem tail_is_chain (i : Vertex) (v : M)
    (hv : qP K i v = v) (last : ℕ)
    (htop : (qJ K ^ last : Module.End K M) v ≠ 0)
    (hnil : (qJ K : Module.End K M) ^ (last + 1) = 0)
    (j₀ : qs i) (hj₀ : j₀.val.val = i.val + last + 1) :
    let S : Submodule (qB K) (qM K i) := (qO K i v).ker
    let tailLast := lengths i - (last + 2)
    ∃ w : S, qP K j₀.val w = w ∧
      (qJ K (M := ↥S) ^ tailLast : Module.End K S) w ≠ 0 ∧
      (qJ K (M := ↥S) : Module.End K S) ^ (tailLast + 1) = 0 ∧
      Submodule.span K {x : S | ∃ n ≤ tailLast, (qJ       K (M := ↥S) ^ n : Module.End K S) w = x} = ⊤ := by
  dsimp only
  let S : Submodule (qB K) (qM K i) := (qO K i v).ker
  let tailLast := lengths i - (last + 2)
  change ∃ w : S, qP K j₀.val w = w ∧
      (qJ K (M := ↥S) ^ tailLast : Module.End K S) w ≠ 0 ∧
      (qJ K (M := ↥S) : Module.End K S) ^ (tailLast + 1) = 0 ∧
      Submodule.span K {x : S | ∃ n ≤ tailLast, (qJ K (M := ↥S) ^ n : Module.End K S) w = x} = ⊤
  have hjbound := j₀.property.2
  have hend : i.val + lengths i ≤ 7 := (show ∀ x : Vertex, x.val + lengths x ≤ 7 by decide) i
  have he0 : qT K i j₀ ∈ S := LinearMap.mem_ker.mpr
    ((zL                                K i j₀ v hv last htop hnil).mpr (by omega))
  let w : S := ⟨qT K i j₀, he0⟩
  have hS := ze K i v hv last htop hnil
  let jend : qs i :=
    ⟨⟨j₀.val.val + tailLast, by dsimp [tailLast]; omega⟩,
      ⟨by change i.val ≤ j₀.val.val + tailLast; omega, by dsimp [tailLast]; omega⟩⟩
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    change MulOpposite.op (qD K j₀.val) *
      MulOpposite.op (qK K i j₀.val j₀.property.1) =
        MulOpposite.op (qK K i j₀.val j₀.property.1)
    rw [← MulOpposite.op_mul, qe]
  · intro h
    have hh := congrArg (fun x : S => x.val) h
    change ((qJ K (M := ↥S) ^ tailLast : Module.End K S) w : qM K i) = 0 at hh
    rw [submodule_arrow_pow_coe] at hh
    change (qJ K ^ tailLast : Module.End K (qM K i))
      (qT K i j₀) = 0 at hh
    rw [projectivePath_arrow_pow K i j₀ jend tailLast rfl] at hh
    exact (projectivePath_independent K i).ne_zero jend hh
  · let T : Module.End K (qM K i) := qJ K ^ (tailLast + 1)
    have hker : S.restrictScalars K ≤ T.ker := by
      change ((qO K i v).ker.restrictScalars K) ≤ _
      rw [hS]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact LinearMap.mem_ker.mpr (projectivePath_arrow_pow_eq_zero K i j (tailLast+1)
        (by dsimp [tailLast]; omega))
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((qJ K (M := ↥S) ^ (tailLast + 1) : Module.End K S) x : qM K i) = 0
    rw [submodule_arrow_pow_coe]
    exact LinearMap.mem_ker.mp (hker x.property)
  · let W := Submodule.span K {x : S | ∃ n ≤ tailLast, (qJ K (M := ↥S) ^ n : Module.End K S) w = x}
    let inc : S →ₗ[K] qM K i := S.subtype.restrictScalars K
    have hW : S.restrictScalars K ≤ W.map inc := by
      change ((qO K i v).ker.restrictScalars K) ≤ _
      rw [hS]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      let n := j.val.val - j₀.val.val
      have hj' := j.property.2
      have hn : n ≤ tailLast := by dsimp [n, tailLast]; omega
      have hjn : j.val.val = j₀.val.val + n := by dsimp [n]; omega
      refine ⟨(qJ K (M := ↥S) ^ n : Module.End K S) w, Submodule.subset_span ⟨n, hn, rfl⟩, ?_⟩
      change ((qJ K (M := ↥S) ^ n : Module.End K S) w : qM K i) = qT K i j
      rw [submodule_arrow_pow_coe]
      exact projectivePath_arrow_pow K i j₀ j n hjn
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (hW x.property)
    have hyx : y = x := Subtype.ext (show y.val = x.val from he)
    exact hyx ▸ hy

end

end MO300462

/- IntervalDimension -/
namespace MO300462

open CategoryTheory

universe u

theorem lengths_endpoint (i : Vertex) : i.val + lengths i ≤ 7 :=
  (show ∀ x : Vertex, x.val + lengths x ≤ 7 by decide) i

def tailStart (i : Vertex) (last : ℕ) (h : last + 1 < lengths i) : Vertex :=
  ⟨i.val + last + 1, by have := lengths_endpoint i; omega⟩

theorem tailStart_allowed (i : Vertex) (last : ℕ) (h : last + 1 < lengths i) :
    Allowed i (tailStart i last h) := by
  constructor
  · change i.val ≤ i.val + last + 1
    omega
  · change i.val + last + 1 < i.val + lengths i
    omega

def qm : ℕ → Vertex → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, i, last =>
    if h : last + 1 < lengths i then
      qm fuel (tailStart i last h) (lengths i - (last + 2)) + 1
    else 0

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem zo (fuel : ℕ) :
    ∀ (i : Vertex) (last : ℕ) (M : Type u) [AddCommGroup M] [Module K M]
      [Module (qB K) M] [IsScalarTower K (qB K) M],
      7 ≤ i.val + fuel →
      ∀ v : M, qP K i v = v →
      (qJ K ^ last : Module.End K M) v ≠ 0 →
      (qJ K : Module.End K M) ^ (last + 1) = 0 →
      Submodule.span K {x | ∃ n ≤ last, (qJ K ^ n : Module.End K M) v = x} = ⊤ →
      HasProjectiveDimensionLE (ModuleCat.of (qB              K) M) (qm            fuel i last) := by
  induction fuel with
  | zero =>
    intro i last M _ _ _ _ h
    have := i.isLt
    omega
  | succ fuel ih =>
    intro i last M _ _ _ _ hfuel v hv htop hnil hspan
    let e := qO K i v
    have hsurj := vertexEvaluation_surjective K i v last hv hspan
    unfold qm
    by_cases h : last + 1 < lengths i
    · rw [dif_pos h]
      let j : qs i := ⟨tailStart i last h, tailStart_allowed i last h⟩
      obtain ⟨w, hw, hwtop, hwnil, hwspan⟩ := tail_is_chain K i v hv last htop hnil j rfl
      have hfuel' : 7 ≤ j.val.val + fuel := by
        change 7 ≤ i.val + last + 1 + fuel
        omega
      have hker := ih j.val (lengths i - (last+2)) (↥e.ker) hfuel' w hw hwtop hwnil hwspan
      have hshort := LinearMap.shortExact_shortComplexKer hsurj
      exact (hshort.hasProjectiveDimensionLT_X₃_iff _ (zi K i)).2 hker
    · rw [dif_neg h, ← projective_iff_hasProjectiveDimensionLE_zero]
      have hker := zY                             K i v hv last htop hnil (by omega)
      have hinj := LinearMap.ker_eq_bot.mp hker
      let iso := (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).toModuleIso
      exact Projective.of_iso iso (zi K i)

theorem intervalSteps_le_four (i : Vertex) (last : Fin 3) :
    qm 7 i last.val ≤ 4 :=
  (show ∀ (i : Vertex) (last : Fin 3), qm            7 i last.val ≤ 4 by decide) i last

def reflectedStart (i : Vertex) (last : ℕ) : Vertex :=
  ⟨6 - (i.val + last), by omega⟩

theorem intervalSteps_pair_le_four (i : Vertex) (last : Fin 3)
    (h : last.val < lengths i) :
    qm 7 i last.val + qm 7 (reflectedStart i last.val) last.val ≤ 4 :=
  (show ∀ (i : Vertex) (last : Fin 3), last.val < lengths i →
    qm            7 i last.val + qm            7 (reflectedStart i last.val) last.val ≤ 4 by decide)
    i last h

end MO300462

/- DirectSumDimension -/
namespace MO300462

open CategoryTheory DirectSum

universe u

variable {R : Type u} [Ring R] {ι : Type u}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem directSum_hasProjectiveDimensionLE (d : ℕ) :
    ∀ (M : ι → ModuleCat.{u} R),
      (∀ i, HasProjectiveDimensionLE (M i) d) →
      HasProjectiveDimensionLE (ModuleCat.of R (⨁ i, M i)) d := by
  induction d with
  | zero =>
    intro M h
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    have (i : ι) : Module.Projective R (M i) := by
      let : Projective (M i) := (projective_iff_hasProjectiveDimensionLE_zero (M i)).mpr (h i)
      infer_instance
    infer_instance
  | succ d ih =>
    intro M h
    let P (i : ι) := Projective.over (M i)
    let e (i : ι) : P i →ₗ[R] M i := (Projective.π (M i)).hom
    have surj (i : ι) : Function.Surjective (e i) :=
      (ModuleCat.epi_iff_surjective (Projective.π (M i))).mp inferInstance
    let N (i : ι) := ModuleCat.of R (e i).ker
    have hker (i : ι) : HasProjectiveDimensionLE (N i) d :=
      ((LinearMap.shortExact_shortComplexKer (surj i)).hasProjectiveDimensionLT_X₃_iff
        d (Projective.projective_over (M i))).mp (h i)
    let f := DirectSum.lmap (fun i => (e i).ker.subtype)
    let g := DirectSum.lmap e
    have w : g.comp f = 0 := by
      ext x i
      exact LinearMap.mem_ker.mp (x i).property
    let S := ModuleCat.shortComplexOfCompEqZero f g w
    have hS : S.ShortExact := by
      refine {
        exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr ?_,
        mono_f := ?_, epi_g := ?_ }
      · change f.range = g.ker
        rw [DirectSum.range_lmap, DirectSum.ker_lmap]
        simp only [Submodule.range_subtype]
      · exact (ModuleCat.mono_iff_injective _).mpr
          ((DirectSum.lmap_injective _).mpr fun i => (e i).ker.injective_subtype)
      · exact (ModuleCat.epi_iff_surjective _).mpr ((DirectSum.lmap_surjective _).mpr surj)
    have (i : ι) : Module.Projective R (P i) := by
      let : Projective (P i) := Projective.projective_over (M i)
      infer_instance
    exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr (ih N hker)

end MO300462

/- LayerDimension -/
namespace MO300462

open CategoryTheory DirectSum

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem supported_hasProjectiveDimensionLE (X : ModuleCat.{u} (qB K))
    (q : Vertex) (hq : ∀ x : X, MulOpposite.op (qD K q) • x = x) :
    HasProjectiveDimensionLE X 4 := by
  classical
  let R := qB K
  let : Module K X := Module.compHom X (algebraMap K R)
  let : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let χ := zK K q
  let : Module R K := Module.compHom K χ.toRingHom
  let : IsScalarTower K R K := IsScalarTower.of_algebraMap_smul fun c x => by
    change χ (algebraMap K R c) • x = c • x
    rw [χ.commutes]
    rfl
  have hv : qP        K q (1 : K) = 1 := by
    change qf K q (qD K q) * 1 = 1
    rw [vertexCharacter_unit, one_mul]
  have hnil : (qJ       K : Module.End K K) ^ (0 + 1) = 0 := by
    rw [Nat.zero_add, pow_one]
    apply LinearMap.ext
    intro x
    change qf K q (qZ K) * x = 0
    rw [vertexCharacter_arrow, zero_mul]
  have hspan : Submodule.span K {x : K | ∃ n ≤ 0,
      (qJ       K ^ n : Module.End K K) (1 : K) = x} = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have h1 : (1 : K) ∈ Submodule.span K {x : K | ∃ n ≤ 0,
        (qJ K ^ n : Module.End K K) (1 : K) = x} :=
      Submodule.subset_span ⟨0, le_rfl, by simp⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ x h1
  have hp := zo                                K 7 q 0 K (by omega) 1 hv
    (by simp) hnil hspan
  have hp4 : HasProjectiveDimensionLE (ModuleCat.of R K) 4 := by
    let : HasProjectiveDimensionLE (ModuleCat.of R K) (qm 7 q 0) := hp
    have hle : qm 7 q 0 ≤ 4 := intervalSteps_le_four q 0
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R K) (qm            7 q 0 + 1) 5 (by omega)
  let b := Module.Basis.ofVectorSpace K X
  let ι := Module.Basis.ofVectorSpaceIndex K X
  let φ : X ≃ₗ[K] (⨁ _ : ι, K) := b.repr.trans (finsuppLequivDFinsupp K)
  let e : X ≃ₗ[R] (⨁ _ : ι, K) :=
    { φ.toAddEquiv with
      map_smul' := fun a x => by
        change φ (a • x) = a • φ x
        rw [supported_smul K q hq]
        apply DFinsupp.ext
        intro i
        rw [φ.map_smul]
        rfl }
  let : HasProjectiveDimensionLE (ModuleCat.of R (⨁ _ : ι, K)) 4 :=
    directSum_hasProjectiveDimensionLE 4 (fun _ : ι => ModuleCat.of R K) fun _ => hp4
  exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso _

end MO300462

/- Reflection -/
namespace MO300462

variable (K : Type*) [Field K]

theorem allowed_rev (i j : Vertex) : Allowed j.rev i.rev ↔ Allowed i j :=
  (show ∀ i j : Vertex, Allowed j.rev i.rev ↔ Allowed i j by decide) i j

def qw (A : Tri K) : Tri K :=
  ⟨Matrix.of fun i j => A.val j.rev i.rev, by
    intro i j h
    exact A.property j.rev i.rev (Fin.rev_lt_rev.mpr h)⟩

theorem reverseTri_apply (A : Tri K) (i j : Vertex) :
    (qw K A).val i j = A.val j.rev i.rev := rfl

theorem reverseTri_twice (A : Tri K) : qw         K (qw         K A) = A := by
  apply Subtype.ext
  ext i j
  simp only [reverseTri_apply, Fin.rev_rev]

theorem reverseTri_mul (A B : Tri K) :
    qw         K (A * B) = qw         K B * qw         K A := by
  apply Subtype.ext
  change (qw K (A * B)).val = (qw K B).val * (qw K A).val
  ext i j
  simp only [reverseTri_apply, Subalgebra.coe_mul, Matrix.mul_apply]
  calc
    (∑ k : Vertex, A.val j.rev k * B.val k i.rev) =
        ∑ k : Vertex, A.val j.rev k.rev * B.val k.rev i.rev :=
      (Equiv.sum_comp Fin.revPerm (fun k => A.val j.rev k * B.val k i.rev)).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem reverseTri_algebraMap (c : K) :
    qw         K (algebraMap K (Tri K) c) = algebraMap K (Tri K) c := by
  apply Subtype.ext
  change (qw K (algebraMap K (Tri K) c)).val = algebraMap K (Mat K) c
  ext i j
  rw [reverseTri_apply]
  change (algebraMap K (Mat K) c) j.rev i.rev = _
  simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, eq_comm]

def reverseTriHom : Tri K →ₐ[K] (Tri K)ᵐᵒᵖ where
  toFun A := MulOpposite.op (qw K A)
  map_one' := by
    change MulOpposite.op (qw K 1) = MulOpposite.op 1
    have h := reverseTri_algebraMap K 1
    simp only [map_one] at h
    rw [h]
  map_mul' A B := by rw [reverseTri_mul, MulOpposite.op_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := congrArg MulOpposite.op (reverseTri_algebraMap K c)

theorem reverseTri_mem_vanishing (A : Tri K) (h : A ∈ (qo K).asIdeal) :
    qw         K A ∈ (qo        K).asIdeal := by
  rw [TwoSidedIdeal.mem_asIdeal, mem_vanishing_iff]
  intro i j hij
  exact LinearMap.mem_ker.mp (vanishing_coordinate K j.rev i.rev ((allowed_rev i j).mpr hij) h)

def qa : qA K →ₐ[K] (qA K)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (qo K).asIdeal
    ((AlgHom.op (qp         K)).comp (reverseTriHom K)) (by
      intro A h
      change MulOpposite.op (Ideal.Quotient.mk (qo K).asIdeal (qw K A)) = 0
      rw [← MulOpposite.op_zero]
      exact congrArg MulOpposite.op
        ((Ideal.Quotient.eq_zero_iff_mem).mpr (reverseTri_mem_vanishing K A h)))

theorem reflectionHom_mk (A : Tri K) :
    qa K (qp K A) = MulOpposite.op (qp K (qw K A)) :=
  rfl

theorem reflection_twice (a : qA K) :
    (qa            K ((qa            K a).unop)).unop = a := by
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (qo K).asIdeal a
  change (qa K ((qa K (qp K A)).unop)).unop = qp K A
  simp only [reflectionHom_mk, MulOpposite.unop_op, reverseTri_twice]

def zE : qA K ≃ₐ[K] (qA K)ᵐᵒᵖ where
  __ := qa K
  invFun a := (qa K a.unop).unop
  left_inv := reflection_twice K
  right_inv a := by
    apply MulOpposite.unop_injective
    exact reflection_twice K a.unop

theorem reverseTri_unit (i j : Vertex) (h : i ≤ j) :
    qw K (qu K i j h) =
      qu         K j.rev i.rev (Fin.rev_le_rev.mpr h) := by
  apply Subtype.ext
  ext a b
  rw [reverseTri_apply]
  change Matrix.single i j (1 : K) b.rev a.rev = Matrix.single j.rev i.rev 1 a b
  simp only [Matrix.single_apply, ← Fin.rev_eq_iff]
  simp only [and_comm]

theorem reflection_vertex (i : Vertex) :
    qa            K (qD         K i) = MulOpposite.op (qD         K i.rev) := by
  change qa K (qp K (qu K i i le_rfl)) = _
  rw [reflectionHom_mk, reverseTri_unit]
  rfl

theorem reflection_arrow : qa            K (qZ       K) = MulOpposite.op (qZ       K) := by
  rw [reflectionHom_mk]
  congr 2
  apply Subtype.ext
  ext i j
  rw [reverseTri_apply, zO, zO]
  have h : i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 :=
    (show ∀ i j : Vertex, i.rev.val = j.rev.val + 1 ↔ j.val = i.val + 1 by decide) i j
  simp only [h]

end MO300462

/- GlobalDimension -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
private theorem mapped_dimension_bound {R S : Type u} [Ring R] [Ring S]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.IsEquivalence] [F.Additive]
    (d : ℕ) : ∀ X : ModuleCat.{u} R, HasProjectiveDimensionLE X d →
      HasProjectiveDimensionLE (F.obj X) d := by
  induction d with
  | zero =>
    intro X h
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    exact Functor.PreservesProjectiveObjects.projective_obj h
  | succ d ih =>
    intro X h
    let P := Projective.over X
    let e := Projective.π X
    have he := (ModuleCat.epi_iff_surjective e).mp inferInstance
    let T := e.hom.shortComplexKer
    have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer he
    have hP : Projective T.X₂ := Projective.projective_over X
    have hker : HasProjectiveDimensionLE T.X₁ d :=
      (hT.hasProjectiveDimensionLT_X₃_iff d hP).mp h
    have hF : Projective (F.obj T.X₂) := Functor.PreservesProjectiveObjects.projective_obj hP
    exact ((hT.map_of_exact F).hasProjectiveDimensionLT_X₃_iff d hF).mpr (ih T.X₁ hker)

theorem right_global_dimension_le_four (X : ModuleCat.{u} (qB K)) :
    HasProjectiveDimensionLE X 4 := by
  apply hasProjectiveDimensionLE_of_vertex_layers K
  intro q
  exact supported_hasProjectiveDimensionLE K _ q (vertexTail_layer_support K q)

theorem left_global_dimension_le_four (X : ModuleCat.{u} (qA K)) :
    HasProjectiveDimensionLE X 4 := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (zE K).symm.toRingEquiv
  let : HasProjectiveDimensionLE (E.inverse.obj (E.functor.obj X)) 4 :=
    mapped_dimension_bound E.inverse 4 _ (right_global_dimension_le_four K _)
  let e : E.inverse.obj (E.functor.obj X) ≅ X := (E.unitIso.app X).symm
  exact hasProjectiveDimensionLT_of_iso e 5

end MO300462

/- ReflectedDual -/
namespace MO300462

variable (K : Type*) [Field K]

abbrev qR (r : qB K) : qB K :=
  qa K r.unop

theorem reflectScalar_mul (r s : qB K) :
    qR            K (r * s) = qR            K s * qR            K r := by
  change qa K (s.unop * r.unop) = _
  rw [map_mul]

theorem reflectScalar_twice (r : qB K) :
    qR            K (qR            K r) = r := by
  apply MulOpposite.unop_injective
  exact reflection_twice K r.unop

theorem reflectScalar_algebraMap (c : K) :
    qR K (algebraMap K (qB K) c) =
      algebraMap K (qB              K) c := by
  change qa K (algebraMap K (qA K) c) = _
  exact (qa K).commutes c

section

variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

scoped instance reflectedDualModule : Module (qB K) (Module.Dual K M) where
  smul r f := f.comp (DistribSMul.toLinearMap K M (qR K r))
  one_smul f := by
    ext x
    change f (qa K 1 • x) = f x
    rw [map_one, one_smul]
  mul_smul r s f := by
    ext x
    change f (qR K (r*s) • x) = f (qR K s • (qR K r • x))
    rw [reflectScalar_mul, mul_smul]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  zero_smul f := by
    ext x
    change f (qa K 0 • x) = 0
    rw [map_zero, zero_smul, map_zero]
  add_smul r s f := by
    ext x
    change f (qa K (r.unop+s.unop) • x) =
      f (qR K r • x) + f (qR K s • x)
    rw [map_add, add_smul, map_add]

theorem zs (r : qB K) (f : Module.Dual K M) (x : M) :
    (r • f) x = f (qR K r • x) := rfl

scoped instance reflectedDualScalarTower : IsScalarTower K (qB              K) (Module.Dual K M) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c f
  ext x
  rw [zs, reflectScalar_algebraMap, algebraMap_smul, map_smul]
  rfl

theorem reflectedDual_vertex (i : Vertex) (f : Module.Dual K M) (x : M) :
    qP        K i f x = f (qP        K i.rev x) := by
  change f (qa K (qD K i) • x) = _
  rw [reflection_vertex]
  rfl

theorem reflectedDual_arrow (f : Module.Dual K M) (x : M) :
    qJ       K f x = f (qJ       K x) := by
  change f (qa K (qZ K) • x) = _
  rw [reflection_arrow]
  rfl

theorem reflectedDual_arrow_pow (n : ℕ) (f : Module.Dual K M) (x : M) :
    ((qJ K ^ n : Module.End K (Module.Dual K M)) f) x =
      f ((qJ       K ^ n : Module.End K M) x) := by
  rw [zP, zP, zs]
  change f (qa K (qZ K ^ n) • x) = _
  rw [map_pow, reflection_arrow, MulOpposite.op_pow]

variable {N : Type*} [AddCommGroup N] [Module K N]
variable [Module (qB K) N] [IsScalarTower K (qB K) N]

def zJ (f : M →ₗ[qB K] N) :
    Module.Dual K N →ₗ[qB K] Module.Dual K M where
  toFun g := g.comp (f.restrictScalars K)
  map_add' _ _ := by ext; rfl
  map_smul' a g := by
    ext x
    change g (qR K a • f x) = g (f (qR K a • x))
    exact congrArg g (f.map_smul (qR K a) x).symm

theorem reflectedDualMap_apply (f : M →ₗ[qB K] N)
    (g : Module.Dual K N) (x : M) : zJ K f g x = g (f x) := rfl

theorem reflectedDualMap_injective (f : M →ₗ[qB K] N)
    (hf : Function.Surjective f) : Function.Injective (zJ K f) :=
  LinearMap.dualMap_injective_of_surjective (f := f.restrictScalars K) hf

theorem reflectedDualMap_surjective (f : M →ₗ[qB K] N)
    (hf : Function.Injective f) : Function.Surjective (zJ K f) :=
  LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars K) hf

def reflectedDualEval :
    M →ₗ[qB K] Module.Dual K (Module.Dual K M) where
  toFun x := Module.Dual.eval K M x
  map_add' x y := (Module.Dual.eval K M).map_add x y
  map_smul' a x := by
    ext f
    change f (a • x) = f (qR K (qR K a) • x)
    rw [reflectScalar_twice]

noncomputable def reflectedDualEvalEquiv [Module.Finite K M] :
    M ≃ₗ[qB K] Module.Dual K (Module.Dual K M) :=
  LinearEquiv.ofBijective (reflectedDualEval K)
    (Module.evalEquiv K M).bijective

end

end MO300462

/- IntervalClassification -/
namespace MO300462

open CategoryTheory Limits
open OMA.S_mo_300462

variable (K : Type*) [Field K]

theorem indecomposable_projection_range
    (X : ModuleCat (qA K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    (P : Module.End (qA K)ᵐᵒᵖ X)
    (hP : P * P = P) (hNZ : P ≠ 0) : LinearMap.range P = ⊤ := by
  let R := (qA K)ᵐᵒᵖ
  let Y := ModuleCat.of R (LinearMap.range P)
  let Z := ModuleCat.of R (LinearMap.ker P)
  have hc : IsCompl (LinearMap.range P) (LinearMap.ker P) :=
    LinearMap.IsIdempotentElem.isCompl hP
  let e : (Y ⊞ Z) ≅ X := (ModuleCat.biprodIsoProd Y Z) ≪≫
    (Submodule.prodEquivOfIsCompl _ _ hc).toModuleIso
  have hnY : ¬ IsZero Y := by
    intro hy
    let _ : Subsingleton Y := ModuleCat.isZero_iff_subsingleton.mp hy
    apply hNZ
    ext x
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨P x, ⟨x, rfl⟩⟩ : Y) (0 : Y))
  have hz : IsZero Z := (hX.2 Y Z ⟨e.symm⟩).resolve_left hnY
  let _ : Subsingleton Z := ModuleCat.isZero_iff_subsingleton.mp hz
  have hker : LinearMap.ker P = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have eq := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Z) (0 : Z))
    change x = (0 : X) at eq
    simpa only [Submodule.mem_bot] using eq
  have hsup := hc.sup_eq_top
  rwa [hker, sup_bot_eq] at hsup

theorem indecomposable_chain_span
    (X : ModuleCat (qA K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    [Module K X] [IsScalarTower K (qA K)ᵐᵒᵖ X] :
    ∃ (last : ℕ) (start finish : Vertex) (v : X),
      finish.val = start.val + last ∧ Allowed start finish ∧
      qP K start v = v ∧ (qJ K ^ last : Module.End K X) v ≠ 0 ∧
      (qJ K : Module.End K X) ^ (last + 1) = 0 ∧
      Submodule.span K {x | ∃ i ≤ last, (qJ       K ^ i : Module.End K X) v = x} = ⊤ := by
  let _ : Nontrivial X := not_subsingleton_iff_nontrivial.mp
    (fun hs => hX.1 (ModuleCat.isZero_iff_subsingleton.mpr hs))
  obtain ⟨last, start, v, hv, htop, hnil⟩ := exists_longest_homogeneous_chain K (M := X)
  obtain ⟨finish, hf⟩ : ∃ j : Vertex, j.val = start.val + last := by
    by_contra! h
    apply htop
    rw [← zq K ((qJ K ^ last : Module.End K X) v)]
    apply Finset.sum_eq_zero
    intro j _
    exact qg K v start j last hv (h j)
  have allowed : Allowed start finish := by
    by_contra hn
    apply htop
    rw [← zX K v start finish last hv hf, zP]
    change MulOpposite.op (qD K finish) • (MulOpposite.op (qZ K ^ last) • v) = 0
    rw [vertex_after_arrow K v start finish last hv,
      vertex_arrow_path K start finish last hf, (zV K _ _ _).mpr hn,
      MulOpposite.op_zero, zero_smul]
  obtain ⟨P, hP, hrange⟩ := exists_module_chain_projection K v start last hv htop hnil
  let w := (qJ K ^ last : Module.End K X) v
  have hw : w ∈ LinearMap.range P :=
    (hrange w).2 (Submodule.subset_span ⟨last, le_rfl, rfl⟩)
  have hp0 : P ≠ 0 := by
    intro h
    rw [h, LinearMap.range_zero, Submodule.mem_bot] at hw
    exact htop hw
  have hR := indecomposable_projection_range K X hX P hP hp0
  refine ⟨last, start, finish, v, hf, allowed, hv, htop, hnil, ?_⟩
  apply eq_top_iff.mpr
  intro x _
  exact (hrange x).mp (hR ▸ Submodule.mem_top)

theorem homogeneous_chain_independent
    {X : Type*} [AddCommGroup X] [Module K X]
    [Module (qA K)ᵐᵒᵖ X]
    [IsScalarTower K (qA K)ᵐᵒᵖ X]
    (v : X) (start finish : Vertex) (last : ℕ)
    (hf : finish.val = start.val + last) (hv : qP K start v = v)
    (htop : (qJ K ^ last : Module.End K X) v ≠ 0) :
    LinearIndependent K (fun i : Fin (last+1) => (qJ       K ^ i.val : Module.End K X) v) := by
  let T : Module.End K X := qJ K
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hi : i.val ≤ last := Nat.le_of_lt_succ i.isLt
  have hz : (T ^ i.val) v ≠ 0 := by
    intro h
    apply htop
    change (T ^ last) v = 0
    rw [show last = (last - i.val) + i.val by omega, pow_add, Module.End.mul_apply, h, map_zero]
  let j : Vertex := ⟨start.val + i.val, by have := finish.isLt; omega⟩
  have hsum := congrArg (qP K j) hc
  simp only [map_sum, map_smul, map_zero] at hsum
  rw [Finset.sum_eq_single i] at hsum
  · rw [zX K v start j i.val hv rfl] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right hz
  · intro l _ hli
    rw [qg K v start j l.val hv, smul_zero]
    intro he
    apply hli
    apply Fin.ext
    have hh : start.val + i.val = start.val + l.val := he
    omega
  · simp

theorem indecomposable_interval_basis
    (X : ModuleCat (qA K)ᵐᵒᵖ) (hX : IsIndecomposable X)
    [Module K X] [IsScalarTower K (qA K)ᵐᵒᵖ X] :
    ∃ (last : ℕ) (start finish : Vertex) (b : Module.Basis (Fin (last + 1)) K X),
      finish.val = start.val + last ∧ Allowed start finish ∧
      (∀ (i : Fin (last + 1)) (j : Vertex),
        qP K j (b i) = if j.val = start.val + i.val then b i else 0) ∧
      (∀ i : Fin (last + 1),
        qJ       K (b i) = if hi : i.val + 1 < last + 1 then b ⟨i.val + 1, hi⟩ else 0) := by
  obtain ⟨last, start, finish, v, hf, hallow, hv, htop, hnil, hspan⟩ :=
    indecomposable_chain_span K X hX
  let w (i : Fin (last+1)) : X := (qJ K ^ i.val : Module.End K X) v
  have hw : Set.range w = {x | ∃ i ≤ last, (qJ       K ^ i : Module.End K X) v = x} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  have hb : ⊤ ≤ Submodule.span K (Set.range w) := by rw [hw, hspan]
  let b := Module.Basis.mk (homogeneous_chain_independent K v start finish last hf hv htop) hb
  refine ⟨last, start, finish, b, hf, hallow, ?_, ?_⟩
  · intro i j
    simp only [b, Module.Basis.mk_apply]
    by_cases h : j.val = start.val + i.val
    · rw [if_pos h, zX K v start j i.val hv h]
    · rw [if_neg h, qg K v start j i.val hv h]
  · intro i
    simp only [b, Module.Basis.mk_apply]
    by_cases hi : i.val + 1 < last + 1
    · rw [dif_pos hi, pow_succ', Module.End.mul_apply]
    · have hlast : i.val = last := by have := i.isLt; omega
      rw [dif_neg hi, hlast, ← Module.End.mul_apply, ← pow_succ', hnil, LinearMap.zero_apply]

end MO300462

/- ReflectedInterval -/
namespace MO300462

section

variable (K : Type*) [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

theorem zC (last : ℕ) (b : Module.Basis (Fin (last+1)) K M)
    (step : ∀ i : Fin (last+1),
      qJ K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0)
    (n : ℕ) (i : Fin (last+1)) :
    (qJ K ^ n : Module.End K M) (b i) =
      if h : i.val+n < last+1 then b ⟨i.val+n, h⟩ else 0 := by
  induction n with
  | zero => simp [i.isLt]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases h : i.val+n < last+1
    · rw [dif_pos h, step]
      rfl
    · have h' : ¬ i.val+(n+1) < last+1 := by omega
      rw [dif_neg h, dif_neg h', map_zero]

theorem interval_basis_chain (last : ℕ) (start : Vertex) (b : Module.Basis (Fin (last+1)) K M)
    (grade : ∀ (i : Fin (last+1)) (j : Vertex),
      qP K j (b i) = if j.val = start.val+i.val then b i else 0)
    (step : ∀ i : Fin (last+1),
      qJ K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0) :
    ∃ v : M, qP K start v = v ∧
      (qJ K ^ last : Module.End K M) v ≠ 0 ∧
      (qJ K : Module.End K M) ^ (last+1) = 0 ∧
      Submodule.span K {x | ∃ n ≤ last, (qJ       K ^ n : Module.End K M) v = x} = ⊤ := by
  refine ⟨b 0, ?_, ?_, ?_, ?_⟩
  · rw [grade]; simp
  · rw [zC K last b step last 0]
    rw [dif_pos (by simp)]
    exact b.ne_zero _
  · apply b.ext
    intro i
    rw [zC                       K last b step, dif_neg (by omega), LinearMap.zero_apply]
  · apply eq_top_iff.mpr
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨i.val, Nat.le_of_lt_succ i.isLt, ?_⟩
    rw [zC K last b step]
    simp [i.isLt]

theorem reflected_interval_basis (last : ℕ) (start finish : Vertex)
    (hf : finish.val = start.val + last) (b : Module.Basis (Fin (last+1)) K M)
    (grade : ∀ (i : Fin (last+1)) (j : Vertex),
      qP K j (b i) = if j.val = start.val+i.val then b i else 0)
    (step : ∀ i : Fin (last+1),
      qJ K (b i) = if h : i.val+1 < last+1 then b ⟨i.val+1, h⟩ else 0) :
    ∃ v : Module.Dual K M, qP K finish.rev v = v ∧
      (qJ K ^ last : Module.End K (Module.Dual K M)) v ≠ 0 ∧
      (qJ K : Module.End K (Module.Dual K M)) ^ (last+1) = 0 ∧
      Submodule.span K
        {x | ∃ n ≤ last, (qJ       K ^ n : Module.End K (Module.Dual K M)) v = x} = ⊤ := by
  let v := b.dualBasis (Fin.last last)
  have hp (n : ℕ) (hn : n ≤ last) :
      (qJ K ^ n : Module.End K (Module.Dual K M)) v =
        b.dualBasis ⟨last-n, by omega⟩ := by
    apply b.ext
    intro i
    rw [reflectedDual_arrow_pow, zC K last b step n i]
    by_cases hi : i.val+n < last+1
    · rw [dif_pos hi]
      simp only [v, Module.Basis.dualBasis_apply_self]
      have hiff : (⟨i.val+n, hi⟩ : Fin (last+1)) = Fin.last last ↔
          i = (⟨last-n, by omega⟩ : Fin (last+1)) := by
        rw [← Fin.val_inj, ← Fin.val_inj]
        change i.val+n = last ↔ i.val = last-n
        omega
      simp only [hiff]
    · rw [dif_neg hi, map_zero, Module.Basis.dualBasis_apply_self, if_neg]
      intro he
      have hh := congrArg Fin.val he
      change i.val = last-n at hh
      omega
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · apply b.ext
    intro i
    rw [reflectedDual_vertex, Fin.rev_rev, grade]
    by_cases hi : i = Fin.last last
    · subst i
      rw [if_pos (show finish.val = start.val + (Fin.last last).val from hf)]
    · have hh : finish.val ≠ start.val+i.val := by
        intro he
        apply hi
        apply Fin.ext
        change i.val = last
        omega
      rw [if_neg hh, map_zero]
      simp [v, hi]
  · rw [hp last le_rfl]
    exact b.dualBasis.ne_zero _
  · apply b.dualBasis.ext
    intro i
    apply b.ext
    intro j
    rw [reflectedDual_arrow_pow, zC                       K last b step, dif_neg (by omega),
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · apply eq_top_iff.mpr
    rw [← b.dualBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    have hi : i.val ≤ last := Nat.le_of_lt_succ i.isLt
    refine ⟨last-i.val, by omega, ?_⟩
    rw [hp _ (by omega)]
    congr 1
    apply Fin.ext
    change last - (last-i.val) = i.val
    omega

end

end MO300462

/- SimpleSupport -/
namespace MO300462

open CategoryTheory
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_right_vertex_support (X : ModuleCat.{u} (qB K)) [Simple X]
    [Module K X] [IsScalarTower K (qB K) X] :
    ∃ i : Vertex, ∀ x : X, qP        K i x = x ∧ qJ       K x = 0 := by
  have hX : IsIndecomposable X := by
    refine ⟨Simple.not_isZero X, ?_⟩
    rintro Y Z ⟨e⟩
    exact (indecomposable_of_simple X).2 Y Z e
  obtain ⟨last, start, finish, b, hf, hall, hg, ha⟩ :=
    indecomposable_interval_basis K X hX
  let w := b (Fin.last last)
  have hw : w ≠ 0 := b.ne_zero _
  have hgrade : qP        K finish w = w := by
    change qP K finish (b (Fin.last last)) = _
    rw [hg, if_pos (show finish.val = start.val + (Fin.last last).val from hf)]
  have hkill : qJ       K w = 0 := by
    change qJ K (b (Fin.last last)) = _
    rw [ha, dif_neg (by simp)]
  let F := qO K finish w
  have he : w ∈ F.range := by
    have h := zT K finish w hgrade 0
    simpa using h
  have hF : F.range = ⊤ := (eq_bot_or_eq_top F.range).resolve_left (fun h => by
    rw [h, Submodule.mem_bot] at he
    exact hw he)
  have line : F.range.restrictScalars K ≤ K ∙ w := by
    rintro _ ⟨a, rfl⟩
    classical
    let _ : Fintype (qs finish) :=
      inferInstanceAs (Fintype {j : Vertex // Allowed finish j})
    let basis := projectivePathBasis K finish
    let G : qM K finish →ₗ[K] X := F.restrictScalars K
    change G a ∈ K ∙ w
    have hsum : G a = ∑ j : qs        finish, G (basis.repr a j • basis j) := by
      rw [← map_sum, basis.sum_repr]
    rw [hsum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    change qO K finish w (basis j) ∈ K ∙ w
    rw [show basis j = qT K finish j from Module.Basis.mk_apply _ _ _,
      vertexEvaluation_path K finish j w hgrade]
    cases h : j.val.val - finish.val with
    | zero => simpa only [pow_zero, Module.End.one_apply] using Submodule.mem_span_singleton_self w (R := K)
    | succ n =>
      rw [pow_succ, Module.End.mul_apply, hkill, map_zero]
      exact Submodule.zero_mem _
  refine ⟨finish, ?_⟩
  intro x
  have hx : x ∈ F.range := hF ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (line hx)
  rw [map_smul, hgrade, map_smul, hkill, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Reflection transfers the vertex support statement to left simple modules. -/
theorem simple_left_vertex_support (X : ModuleCat.{u} (qA K)) [Simple X] :
    ∃ i : Vertex, ∀ x : X, qD         K i • x = x ∧ qZ       K • x = 0 := by
  let e := (zE K).symm.toRingEquiv
  let F := ModuleCat.restrictScalars e.toRingHom
  let : F.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  let Y := F.obj X
  let : Simple Y := simple_obj F X
  let : Module K Y := Module.compHom Y (algebraMap K (qB K))
  let : IsScalarTower K (qB K) Y :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨i, hi⟩ := simple_right_vertex_support K Y
  refine ⟨i.rev, fun x => ?_⟩
  have hv : e (MulOpposite.op (qD         K i)) = qD         K i.rev := by
    apply (zE K).injective
    change (zE K) ((zE K).symm _) = qa K (qD K i.rev)
    rw [AlgEquiv.apply_symm_apply, reflection_vertex, Fin.rev_rev]
  have ha : e (MulOpposite.op (qZ       K)) = qZ       K := by
    apply (zE K).injective
    change (zE K) ((zE K).symm _) = qa K (qZ K)
    rw [AlgEquiv.apply_symm_apply, reflection_arrow]
  have h := hi (show Y from x)
  change e (MulOpposite.op (qD K i)) • x = x ∧
    e (MulOpposite.op (qZ K)) • x = 0 at h
  simpa only [hv, ha] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A map from a vertex projective to a module supported at another vertex vanishes. -/
theorem vertexProjective_hom_eq_zero {X : Type u} [AddCommGroup X]
    [Module (qB K) X] {i j : Vertex} (hij : i ≠ j)
    (hj : ∀ x : X, MulOpposite.op (qD K j) • x = x)
    (f : qM               K i →ₗ[qB              K] X) : f = 0 := by
  let e : qM K i :=
    ⟨MulOpposite.op (qD K i), (qv K i _).mpr
      (by rw [← MulOpposite.op_mul, zQ])⟩
  have he : (MulOpposite.op (qD         K i) • e : qM               K i) = e := by
    apply Subtype.ext
    change MulOpposite.op (qD K i) * MulOpposite.op (qD K i) =
      MulOpposite.op (qD K i)
    rw [← MulOpposite.op_mul, zQ]
  have hzero : f e = 0 := by
    calc
      f e = MulOpposite.op (qD         K i) • f e := by rw [← map_smul, he]
      _ = 0 := by
        conv_lhs => rw [← hj (f e)]
        rw [← mul_smul, ← MulOpposite.op_mul, vertexUnit_mul_of_ne K hij.symm,
          MulOpposite.op_zero, zero_smul]
  ext a
  have ha : (a.val • e : qM               K i) = a := by
    apply Subtype.ext
    exact (qv K i a.val).mp a.property
  change f a = 0
  calc
    f a = f (a.val • e) := congrArg f ha.symm
    _ = a.val • f e := f.map_smul _ _
    _ = 0 := by rw [hzero, smul_zero]

end MO300462

/- SimpleSyzygy -/
namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_evaluation_syzygy
    (X : ModuleCat.{u} (qB K)) [Simple X]
    [Module K X] [IsScalarTower K (qB K) X]
    (i : Vertex) (hi : ∀ x : X, qP K i x = x ∧ qJ K x = 0)
    (v : X) (hv : v ≠ 0) :
    Function.Surjective (qO K i v) ∧
    ((LinearMap.ker (qO K i v) = ⊥) ∨
      ∃ (j : Vertex) (_ : j.val = i.val + 1)
        (f : qM K j →ₗ[qB K]
          LinearMap.ker (qO               K i v)), Function.Surjective f) := by
  let e := qO K i v
  have he : v ∈ e.range := by
    simpa using zT K i v (hi v).1 0
  have her : e.range = ⊤ := (eq_bot_or_eq_top e.range).resolve_left (fun h => by
    rw [h, Submodule.mem_bot] at he
    exact hv he)
  refine ⟨LinearMap.range_eq_top.mp her, ?_⟩
  have htop : (qJ       K ^ 0 : Module.End K X) v ≠ 0 := by simpa using hv
  have hnil : (qJ       K : Module.End K X) ^ (0 + 1) = 0 := by
    rw [Nat.zero_add, pow_one]
    exact LinearMap.ext fun x => (hi x).2
  by_cases h : 0 + 1 < lengths i
  · let j : qs i := ⟨tailStart i 0 h, tailStart_allowed i 0 h⟩
    obtain ⟨f, hf⟩ := tail_projective_surjection K i v (hi v).1 0 htop hnil j rfl
    exact Or.inr ⟨j.val, rfl, f, hf⟩
  · exact Or.inl (zY K i v (hi v).1 0 htop hnil
      (Nat.le_of_not_gt h))

end MO300462

/- ResolutionStart -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits CategoryTheory.Projective

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
variable {P₁ P₀ X : C} (d : P₁ ⟶ P₀)

private def extendStep : ℕ → Arrow C
  | 0 => Arrow.mk d
  | n + 1 => Arrow.mk (Projective.d (extendStep n).hom)

private abbrev extendObject (n : ℕ) : C := (extendStep d n).right

private abbrev extendDifferential (n : ℕ) : extendObject d (n + 1) ⟶ extendObject d n :=
  (extendStep d n).hom

private theorem extendSquare (n : ℕ) :
    extendDifferential d (n + 1) ≫ extendDifferential d n = 0 := by
  let f := (extendStep d n).hom
  change (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0
  rw [Category.assoc, kernel.condition, comp_zero]

/-- Extend two prescribed projective terms and an exact augmentation to a resolution. -/
def extendResolution [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) : ProjectiveResolution X := by
  refine @resolutionOfExactAugmentation C _ _ X (extendObject d) (fun n => ?_)
    (extendDifferential d) (extendSquare d) (fun n => ?_) e ‹Epi e› w h
  · rcases n with _ | _ | n
    · exact ‹Projective P₀›
    · exact ‹Projective P₁›
    · exact Projective.projective_over _
  · exact exact_d_f (extendStep d n).hom

theorem extendResolution_X_one [Projective P₀] [Projective P₁]
    (e : P₀ ⟶ X) [Epi e] (w : d ≫ e = 0)
    (h : (ShortComplex.mk d e w).Exact) :
    (extendResolution d e w h).complex.X 1 = P₁ := rfl

end

end MO300462

/- SimpleResolution -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem simple_resolution_start
    (X : ModuleCat.{u} (qB K)) [Simple X]
    (i : Vertex)
    (hi : ∀ x : X, MulOpposite.op (qD K i) • x = x ∧
      MulOpposite.op (qZ K) • x = 0) :
    Projective X ∨
      ∃ (j : Vertex) (_ : j.val = i.val + 1)
        (P : ProjectiveResolution X),
        P.complex.X 1 = ModuleCat.of (qB              K) (qM               K j) := by
  let R := qB K
  let : Module K X := Module.compHom X (algebraMap K R)
  let : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hn : ¬ Subsingleton X := fun h =>
    Simple.not_isZero X (ModuleCat.isZero_iff_subsingleton.mpr h)
  let : Nontrivial X := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let e := qO K i v
  obtain ⟨hs, he | ⟨j, hj, f, hf⟩⟩ := simple_evaluation_syzygy K X i hi v hv
  · have hinj := LinearMap.ker_eq_bot.mp he
    exact Or.inl (Projective.of_iso (LinearEquiv.ofBijective e ⟨hinj, hs⟩).toModuleIso
      (zi K i))
  · let d := e.ker.subtype.comp f
    have hr : d.range = e.ker := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact (f x).property
      · intro x hx
        obtain ⟨y, hy⟩ := hf ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
    let a := ModuleCat.ofHom e
    let b := ModuleCat.ofHom d
    have w : b ≫ a = 0 := by
      ext x
      exact LinearMap.mem_ker.mp (f x).property
    let : Epi a := (ModuleCat.epi_iff_surjective a).mpr hs
    have h : (ShortComplex.mk b a w).Exact :=
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hr
    exact Or.inr ⟨j, hj, extendResolution b a w h, extendResolution_X_one b a w h⟩

end MO300462

/- ExtQuiver -/
namespace MO300462

open CategoryTheory CategoryTheory.Limits

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
private theorem mapped_ext_one_zero
    (F : ModuleCat.{u} (qB K) ⥤ ModuleCat.{u} (qA K))
    [F.IsEquivalence] [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]
    (X Y : ModuleCat.{u} (qB K)) [Simple X]
    (i j : Vertex)
    (hi : ∀ x : X, MulOpposite.op (qD K i) • x = x ∧
      MulOpposite.op (qZ K) • x = 0)
    (hj : ∀ y : Y, MulOpposite.op (qD K j) • y = y)
    (hle : j.val ≤ i.val) :
    IsZero (((Ext K (ModuleCat.{u} (qA K)) 1).obj
      (.op (F.obj X))).obj (F.obj Y)) := by
  obtain hX | ⟨k, hk, P, hP⟩ := simple_resolution_start K X i hi
  · let : Projective (F.obj X) := Functor.PreservesProjectiveObjects.projective_obj hX
    exact isZero_Ext_succ_of_projective (F.obj X) (F.obj Y) 0
  · let Q := F.mapProjectiveResolution P
    refine IsZero.of_iso ?_ (Q.isoExt 1 (F.obj Y))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    rw [IsZero.iff_id_eq_zero]
    ext (f : F.obj (P.complex.X 1) ⟶ F.obj Y)
    change f = 0
    have hz : ∀ g : P.complex.X 1 ⟶ Y, g = 0 := by
      rw [hP]
      intro g
      apply ModuleCat.hom_injective
      exact vertexProjective_hom_eq_zero K (fun he => by
        have := congrArg Fin.val he
        omega) hj g.hom
    rw [← F.map_preimage f, hz (F.preimage f), F.map_zero]

open OMA.S_mo_300462

set_option maxHeartbeats 800000 in
theorem counterexample_acyclic_ext_quiver :
    IsAcyclicExtQuiver (k := K) (A := qA                    K) := by
  classical
  intro n hn S hS hExt
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (zE K).symm.toRingEquiv
  let F := E.inverse
  let T (a : Fin n) := E.functor.obj (S a)
  have simpleT (a : Fin n) : Simple (T a) := by
    let : Simple (S a) := hS a
    exact simple_obj E.functor (S a)
  have supports (a : Fin n) : ∃ i : Vertex, ∀ x : T a,
      MulOpposite.op (qD         K i) • x = x ∧ MulOpposite.op (qZ       K) • x = 0 := by
    let : Simple (T a) := simpleT a
    let : Module K (T a) := Module.compHom (T a) (algebraMap K (qB K))
    let : IsScalarTower K (qB K) (T a) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact simple_right_vertex_support K (T a)
  choose rank hrank using supports
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun a => (rank a).val) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let b : Fin n := ⟨(a.val + 1) % n, Nat.mod_lt _ hn⟩
  apply hExt a
  let : Simple (T a) := simpleT a
  have hz := mapped_ext_one_zero K F (T a) (T b) (rank a) (rank b)
    (hrank a) (fun x => (hrank b x).1) (ha b (Finset.mem_univ _))
  let aIso : S a ≅ F.obj (T a) := E.unitIso.app (S a)
  let bIso : S b ≅ F.obj (T b) := E.unitIso.app (S b)
  let extFunctor := Ext K (ModuleCat.{u} (qA K)) 1
  exact hz.of_iso (((extFunctor.mapIso aIso.op.symm).app (S b)) ≪≫
    ((extFunctor.obj (.op (F.obj (T a)))).mapIso bIso))

end MO300462

/- DualInjective -/
namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

theorem reflectScalar_smul (c : K) (r : qB K) :
    qR            K (c • r) = c • qR            K r := by
  change qa K (c • r.unop) = _
  rw [map_smul]

section

variable {M : Type u} [AddCommGroup M] [Module K M]
variable [Module (qB K) M] [IsScalarTower K (qB K) M]

def regularDualFromFunctional (l : Module.Dual K M) :
    M →ₗ[qB K] Module.Dual K (qB K) where
  toFun x :=
    { toFun := fun r => l (qR K r • x)
      map_add' r s := by
        change l (qa K (r.unop+s.unop) • x) = _
        rw [map_add, add_smul, map_add]
      map_smul' c r := by
        rw [reflectScalar_smul, smul_assoc, map_smul]
        rfl }
  map_add' x y := by
    ext r
    change l (qR K r • (x+y)) =
      l (qR K r • x) + l (qR K r • y)
    rw [smul_add, map_add]
  map_smul' a x := by
    ext r
    change l (qR K r • (a • x)) =
      l (qR K (qR K a * r) • x)
    rw [reflectScalar_mul, reflectScalar_twice, mul_smul]

theorem regularDualFromFunctional_apply (l : Module.Dual K M) (x : M) (r : qB K) :
    regularDualFromFunctional K l x r = l (qR K r • x) := rfl

end

theorem regularDual_injective :
    Module.Injective (qB              K) (Module.Dual K (qB              K)) := by
  let R := qB K
  constructor
  intro X Y _ _ _ _ f hf g
  let _ : Module K X := Module.compHom X (algebraMap K R)
  let _ : Module K Y := Module.compHom Y (algebraMap K R)
  let _ : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : IsScalarTower K R Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let gx : Module.Dual K X :=
    (Module.Dual.eval K R 1).comp (g.restrictScalars K)
  obtain ⟨l, hl⟩ :=
    LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars K) hf gx
  refine ⟨regularDualFromFunctional K l, ?_⟩
  intro x
  ext r
  rw [regularDualFromFunctional_apply, ← f.map_smul]
  have h := LinearMap.congr_fun hl (qR K r • x)
  change l (f (qR K r • x)) = g (qR K r • x) 1 at h
  rw [h, g.map_smul, zs, reflectScalar_twice, smul_eq_mul, mul_one]

theorem vertexProjectiveDual_injective (i : Vertex) :
    Injective (ModuleCat.of (qB              K) (Module.Dual K (qM               K i))) := by
  let R := qB K
  let S := qM K i
  let toRegular : S →ₗ[R] R := (qM K i).subtype
  let fromRegular : R →ₗ[R] S := (ql K i).rangeRestrict
  have split (a : S) : fromRegular (toRegular a) = a := by
    apply Subtype.ext
    exact (qv K i a.val).mp a.property
  let _ : Module.Injective R (Module.Dual K R) := regularDual_injective K
  let _ : Injective (ModuleCat.of R (Module.Dual K R)) :=
    Module.injective_object_of_injective_module R (Module.Dual K R)
  let retraction : Retract (ModuleCat.of R (Module.Dual K S)) (ModuleCat.of R (Module.Dual K R)) :=
    { i := ModuleCat.ofHom (zJ K fromRegular)
      r := ModuleCat.ofHom (zJ K toRegular)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        ext a
        change g (fromRegular (toRegular a)) = g a
        rw [split] }
  exact retraction.injective

end MO300462

/- DualExact -/
namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]
variable {P X : Type u} [AddCommGroup P] [AddCommGroup X]
variable [Module K P] [Module K X]
variable [Module (qB K) P] [Module (qB K) X]
variable [IsScalarTower K (qB K) P] [IsScalarTower K (qB K) X]

def dualKernelComplex (f : P →ₗ[qB K] X) :
    ShortComplex (ModuleCat (qB K)) :=
  ShortComplex.mk
    (ModuleCat.ofHom (zJ K f))
    (ModuleCat.ofHom (zJ K f.ker.subtype))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      ext x
      change g (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero])

theorem dualKernelComplex_shortExact (f : P →ₗ[qB K] X)
    (hf : Function.Surjective f) : (dualKernelComplex K f).ShortExact := by
  let S := dualKernelComplex K f
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mpr
    ext g
    let a : P →ₗ[K] X := f.restrictScalars K
    let b : f.ker →ₗ[K] P := f.ker.subtype.restrictScalars K
    change g ∈ LinearMap.range a.dualMap ↔ g ∈ LinearMap.ker b.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    have eq : a.ker = b.range := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.property
    rw [eq]
  · exact (ModuleCat.mono_iff_injective S.f).mpr (reflectedDualMap_injective K f hf)
  · exact (ModuleCat.epi_iff_surjective S.g).mpr
      (reflectedDualMap_surjective K f.ker.subtype f.ker.injective_subtype)

end MO300462

/- IntervalDualDimension -/
namespace MO300462

open CategoryTheory

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem intervalDual_hasInjectiveDimensionLE (fuel : ℕ) :
    ∀ (i : Vertex) (last : ℕ) (M : Type u) [AddCommGroup M] [Module K M]
      [Module (qB K) M] [IsScalarTower K (qB K) M],
      7 ≤ i.val + fuel →
      ∀ v : M, qP K i v = v →
      (qJ K ^ last : Module.End K M) v ≠ 0 →
      (qJ K : Module.End K M) ^ (last + 1) = 0 →
      Submodule.span K {x | ∃ n ≤ last, (qJ K ^ n : Module.End K M) v = x} = ⊤ →
      HasInjectiveDimensionLE (ModuleCat.of (qB K) (Module.Dual K M))
        (qm            fuel i last) := by
  induction fuel with
  | zero =>
    intro i last M _ _ _ _ h
    have := i.isLt
    omega
  | succ fuel ih =>
    intro i last M _ _ _ _ hfuel v hv htop hnil hspan
    let e := qO K i v
    have hsurj := vertexEvaluation_surjective K i v last hv hspan
    unfold qm
    by_cases h : last + 1 < lengths i
    · rw [dif_pos h]
      let j : qs i := ⟨tailStart i last h, tailStart_allowed i last h⟩
      obtain ⟨w, hw, hwtop, hwnil, hwspan⟩ := tail_is_chain K i v hv last htop hnil j rfl
      have hfuel' : 7 ≤ j.val.val + fuel := by
        change 7 ≤ i.val + last + 1 + fuel
        omega
      have hker := ih j.val (lengths i - (last+2)) (↥e.ker) hfuel' w hw hwtop hwnil hwspan
      have hshort := dualKernelComplex_shortExact K e hsurj
      exact (hshort.hasInjectiveDimensionLT_X₃_iff _ (vertexProjectiveDual_injective K i)).1 hker
    · rw [dif_neg h]
      change HasInjectiveDimensionLT (ModuleCat.of (qB K) (Module.Dual K M)) 1
      rw [← injective_iff_hasInjectiveDimensionLT_one]
      have hker := zY                             K i v hv last htop hnil (by omega)
      have hinj := LinearMap.ker_eq_bot.mp hker
      let f := zJ K e
      let iso := (LinearEquiv.ofBijective f
        ⟨reflectedDualMap_injective K e hsurj, reflectedDualMap_surjective K e hinj⟩).toModuleIso
      exact Injective.of_iso iso.symm (vertexProjectiveDual_injective K i)

end MO300462

/- DimensionSum -/
namespace MO300462

open CategoryTheory
open OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 800000 in
theorem indecomposable_dimension_sum_le_four
    (X : ModuleCat.{u} (qB K)) (hX : IsIndecomposable X) :
    projectiveDimension X + injectiveDimension X ≤ 4 := by
  let R := qB K
  let _ : Module K X := Module.compHom X (algebraMap K R)
  let _ : IsScalarTower K R X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨last, start, finish, b, hf, hall, hg, ha⟩ := indecomposable_interval_basis K X hX
  have hlen : last < lengths start := by have := hall.2; omega
  have hthree : last < 3 := hlen.trans_le ((show ∀ i : Vertex, lengths i ≤ 3 by decide) start)
  obtain ⟨v, hv, ht, hn, hs⟩ := interval_basis_chain K last start b hg ha
  have hpd : projectiveDimension X ≤ qm 7 start last :=
    (projectiveDimension_le_iff X _).mpr
      (zo                                K 7 start last X (by omega) v hv ht hn hs)
  obtain ⟨w, hw, hwt, hwn, hws⟩ := reflected_interval_basis K last start finish hf b hg ha
  have hdr := intervalDual_hasInjectiveDimensionLE K 7 finish.rev last (Module.Dual K X)
    (by omega) w hw hwt hwn hws
  let _ := hdr
  let _ : Module.Finite K X := Module.Finite.of_basis b
  let e := (reflectedDualEvalEquiv K (M := X)).toModuleIso
  have hid : injectiveDimension X ≤ qm 7 finish.rev last :=
    (injectiveDimension_le_iff X _).mpr (hasInjectiveDimensionLT_of_iso e.symm _)
  have he : finish.rev = reflectedStart start last := by
    apply Fin.ext
    simp [reflectedStart, hf]
  rw [he] at hid
  have hsum := intervalSteps_pair_le_four start ⟨last, hthree⟩ hlen
  refine (add_le_add hpd hid).trans ?_
  exact_mod_cast hsum

open scoped ModuleCat in
theorem indecomposable_dimension_sup_le_four :
    (⨆ X : {N : ModuleCat.{u} (qB K) //
        Module.Finite K N ∧ IsIndecomposable N},
      projectiveDimension X.1 + injectiveDimension X.1) ≤ 4 := by
  apply iSup_le
  intro X
  exact indecomposable_dimension_sum_le_four K X.1 X.2.2

end MO300462

/- Counterexample -/
namespace MO300462

open CategoryTheory OMA.S_mo_300462

universe u

variable (K : Type u) [Field K]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
theorem regular_injective_dimension_ge_five :
    (5 : WithBot ℕ∞) ≤ injectiveDimension (regularBimodule K (qA                    K)) := by
  let R := bimoduleResolution K
  let Y := regularBimodule K (qA K)
  let f : R.complex.X 5 ⟶ Y := ConcreteCategory.ofHom
    (C := ModuleCat (qE K)) (X := R.complex.X 5) (Y := Y) (fiveCocycle K)
  have hc : R.complex.d 6 5 ≫ f = 0 := by
    change (bimoduleResolution K).complex.d (5 + 1) 5 ≫ f = 0
    rw [zv K 5]
    apply ModuleCat.hom_injective
    exact fiveCocycle_closed K
  refine injectiveDimension_ge_of_cocycle R 4 f hc ?_
  intro g h
  change (bimoduleResolution K).complex.d (4 + 1) 4 ≫ g = f at h
  rw [zv K 4] at h
  have hh := congrArg ModuleCat.Hom.hom h
  exact fiveCocycle_not_boundary K g.hom hh

open scoped ModuleCat in
set_option synthInstance.maxHeartbeats 150000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem registered_disproof : ¬ (type_of% @OMA.S_mo_300462.main.{u}) := by
  intro h
  let K := AlgebraicClosure (ULift.{u} ℚ)
  let A := qA K
  have h₁ := h K A ⟨4, left_global_dimension_le_four K⟩ (counterexample_acyclic_ext_quiver K)
  have h₂ := (regular_injective_dimension_ge_five K).trans
    (h₁.trans (indecomposable_dimension_sup_le_four K))
  exact (by decide : ¬ ((5 : WithBot ℕ∞) ≤ 4)) h₂

end MO300462

set_option synthInstance.maxHeartbeats 150000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300462.main) :=
  MO300462.registered_disproof
