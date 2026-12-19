import OMAReductions.R_mo_420865_R1
open Finset renaming range → 𝒜,mem_filter → 𝒞,mem_range → 𝒢,mem_insert → 𝒥,mem_image → 𝒦,card_insert_of_notMem → 𝒬,sum_le_sum_of_subset_of_nonneg → 𝒰,mem_univ → 𝒳,Ico → 𝒴,sum_congr → 𝒵,sum_le_sum → 𝒶,card_range → 𝒷,mem_Ico → 𝒸,mem_of_mem_erase → 𝒻,card_le_card → 𝒽,mem_erase → 𝒾,univ → 𝓀,mem_singleton → 𝓅,filter_eq_empty_iff → 𝓆,card_image_of_injective → 𝓈,sum_insert → 𝓊,Icc → 𝓍,erase_insert → 𝓒,mul_sum → 𝓓,sum_empty → 𝓔,eq_of_subset_of_card_le → 𝓖,disjoint_left → 𝓚,sum_const → 𝓛,mem_sdiff → 𝓜,mem_insert_of_mem → 𝓢,card_erase_of_mem → 𝓣,mem_Icc → 𝓥,sum_image → 𝓧,single_le_sum → 𝓨,notMem_empty → 𝓩,card_eq_zero → 𝓪,Ioi → 𝓬,length_sort → 𝓮,mem_union → 𝓷,sum_add_distrib → 𝓹,mem_insert_self → 𝓺,mem_coe → 𝓼,mem_Ioo → 𝓽,mem_Ioc → 𝓾,sum_singleton → 𝓿,sum_eq_zero → 𝔄,mem_biUnion → 𝔅,card_filter → 𝔇,range_mono → 𝔍,not_nonempty_iff_eq_empty → 𝔎,sum_union → 𝔒,min'_mem → 𝔗,card_pos → 𝔘,min'_le → 𝔚,abs_sum_le_sum_abs → 𝔜,prod_mul_distrib → 𝔢,sum_range_succ → 𝔦,add_sum_erase → 𝔩,insert_erase → 𝔭,filter_image → 𝔮,card_attach → 𝔯,sum_attach → 𝔴,mem_attach → 𝔵,sum_nbij' → 𝔸,card_univ → 𝔹,sum_pair → 𝕀,mem_sort → 𝕁,Ioo → 𝕎,Ioc → 𝕏,sum_subset → 𝕼,sum_range_zero → 𝕽,sum_range_id → 𝕾,sum_lt_sum → 𝕿,sum_ite_eq' → 𝖀,sum_filter → 𝖁,sum_eq_single → 𝖂,sum_eq_multiset_sum → 𝖃,sum_comm → 𝖄,sum_biUnion → 𝖅,sdiff_eq_empty_iff_subset → 𝖆,prod_range_succ → 𝖇,prod_pow_eq_pow_sum → 𝖈,prod_nonneg → 𝖉,prod_neg → 𝖊,prod_le_prod → 𝖋,prod_const → 𝖌,prod_congr → 𝖍,notMem_erase → 𝖎,nonempty_iff_ne_empty → 𝖏,mem_image_of_mem → 𝖐,insert_subset_iff → 𝖑,image_univ_of_surjective → 𝖒,image_comp → 𝖓,filter_subset → 𝖔,ext_iff → 𝖕,card_union_of_disjoint → 𝖖,card_sdiff_of_subset → 𝖗,card_nbij' → 𝖘,card_image_of_injOn → 𝖙,card_filter_add_card_filter_not → 𝖚,Icc_eq_empty → 𝖛
open Fintype renaming sum_equiv → 𝔉,card_fin → 𝔳,prod_equiv → 𝕲
open Function renaming update_of_ne → 𝓇,update_self → 𝔣,update → 𝔲,onFun → 𝕯,comp → 𝕰,Injective → 𝕱
open Int renaming cast_sum → 𝕒,cast_pow → 𝕓,cast_one → 𝕔,cast_neg → 𝕕,cast_mul → 𝕖,cast_add → 𝕗
open List renaming getElem?_eq_getElem → 𝒱,getElem?_eq_none → 𝓙,getElem_mem → 𝔖,range → 𝔞,ofFn → 𝔤,pairwise_iff_get → 𝔬,sum_ofFn → 𝖝,perm_ext_iff_of_nodup → 𝖞,pairwise_map → 𝖟,pairwise_lt_range → Ā,pairwise_iff_getElem → ā,ofFn_getElem → Ă,nodup_ofFn → ă,nodup_iff_injective_get → Ą,mem_ofFn → ą,mem_iff_getElem → Ć,length_cons → ć,get_ofFn → Ĉ,get_mem → ĉ,getElem_range → Ċ,getElem_map → ċ,getElem?_ofFn → Č,ext_getElem? → č,countP_cons → Ď,cons_append → ď
open Matrix renaming of → 𝔡,of_apply → 𝔾,vandermonde_apply → 𝕴,vandermonde → 𝕵,submatrix_apply → 𝕶,det_vandermonde → 𝕷,det_permute' → 𝕸,det_permute → 𝕹,det_apply → 𝕺,det → 𝕻
open Multiset renaming sum_cons → 𝒪,induction_on → 𝒹,map_cons → 𝒿,mem_cons_of_mem → 𝓁,mem_cons_self → 𝓂,prod_cons → 𝓃,mem_filter → 𝓋,single_le_sum → 𝓌,length_sort → 𝓎,count_filter → 𝓗,replicate → 𝓠,exists_mem_of_ne_zero → 𝓦,prod_zero → 𝓫,sum_zero → 𝓰,prod_add → 𝓱,mem_sort → 𝓲,map_zero → 𝓳,mem_map → 𝓴,map_add → 𝓵,filter_add_not → 𝓶,sup_le → 𝓸,prod_nonneg → 𝓻,sum → 𝔃,sum_add → 𝔊,count_replicate → 𝔛,count_eq_zero → 𝔟,filter_le → 𝔧,card_cons → 𝔨,le_sup → 𝔱,sum_coe → 𝕜,sort_eq → 𝕝,prod_replicate → 𝕞,map_replicate → 𝕟,filter_map → 𝕠,filter_eq_self → 𝕡,filter_cons_of_pos → 𝕢,filter_cons_of_neg → 𝕣,count_le_of_le → 𝕤,count_cons → 𝕥,count_add → 𝕦,countP_pos → 𝕧,countP_eq_card_filter → 𝕨,cons_ne_zero → 𝕩,cons_erase → 𝕪,coe_eq_coe → 𝕫,coe_countP → 𝕬,card_pos → 𝕭,card_eq_zero → 𝕮
open Nat renaming sqrt → 𝒩,choose → 𝒯,zero_le → 𝒲,lt_irrefl → 𝓉,cast_nonneg → 𝓐,pow_le_pow_right → 𝓑,descFactorial_succ → 𝓘,mul_le_mul_left → 𝓭,card_Ico → 𝓯,choose_zero_right → 𝔀,mul_le_mul_right → 𝔁,choose_succ_succ → 𝔂,pow_le_pow_left → 𝔈,factorial_succ → 𝔏,add_sub_cancel → 𝔐,log2 → 𝔓,sqrt_le → 𝔙,choose_eq_zero_of_lt → 𝔥,cast_sum → 𝔪,cast_mul → 𝔫,factorial_pos → 𝕂,sqrt_le_self → 𝕄,zero_lt_two → 𝕆,div_le_self → 𝕊,add_le_add → 𝕌,card_Ioc → 𝕐,le_sqrt → 𝕘
open Option renaming getD_some → 𝔑,getD_none → 𝕳
open Real renaming exp → 𝓏,exp_nat_mul → 𝔔,add_one_le_exp → 𝔰,exp_one_lt_d9 → 𝔶,exp_le_exp → 𝕃,exp_pos → 𝕍,exp_add → 𝖜


-- Step mo-420865.R1.H2: hypothesis H2 of reduction mo-420865.R1
-- Credit: @longvvy

namespace OMA.P_mo_420865_R1_H2

open OMA.R_mo_420865_R1 MvPolynomial Finset

/-! ### Module 1: Vandermonde determinant, antisymmetry, and beta-set Murnaghan–Nakayama -/

/-- The Vandermonde polynomial `∏_{i < j} (X i - X j)` in `n` variables. -/
noncomputable def Δ (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ 𝓀.filter           (i < ·), (X i - X j)

/-- The `k`-th power sum symmetric polynomial `∑_i X_i^k`. -/
noncomputable def psum (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ k

/-- Symmetric polynomial predicate. -/
def IsSymm {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ P = P

lemma isSymm_one (n : ℕ) : IsSymm (1 : MvPolynomial (Fin n) ℤ) := by
  intro σ; simp

lemma isSymm_mul {n : ℕ} {P Q : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) (hQ : IsSymm Q) :
    IsSymm (P * Q) := by
  intro σ; rw [map_mul, hP σ, hQ σ]

lemma isSymm_psum (n k : ℕ) : IsSymm (psum n k) := by
  intro σ
  unfold psum
  rw [map_sum]
  simpa only [map_pow, rename_X] using
    𝔉                 σ (fun i => (X (σ i) : MvPolynomial (Fin n) ℤ) ^ k)
      (fun i => (X i : MvPolynomial (Fin n) ℤ) ^ k) (fun _ => rfl)

lemma isSymm_multiset_prod {n : ℕ} (s : Multiset (MvPolynomial (Fin n) ℤ))
    (hs : ∀ P ∈ s, IsSymm P) : IsSymm s.prod := by
  induction s using 𝒹                     with
  | empty => simpa using isSymm_one n
  | cons a s ih =>
    rw [𝓃                 ]
    exact isSymm_mul (hs a (𝓂                      _ _))
      (ih (fun P hP => hs P (𝓁                        hP)))

lemma isSymm_psum_prod (n : ℕ) (ms : Multiset ℕ) :
    IsSymm (ms.map (psum n)).prod :=
  isSymm_multiset_prod _ (by
    intro P hP
    obtain ⟨k, _, rfl⟩ := 𝓴.mp                hP
    exact isSymm_psum n k)

/-- Cyclic shift moving position `r` right by `h` steps (`r ↦ r+1 ↦ ... ↦ r+h ↦ r`). -/
def cycleShift {n : ℕ} (r h : ℕ) (hrh : r + h < n) : Equiv.Perm (Fin n) :=
  match h with
  | 0 => 1
  | h' + 1 =>
    cycleShift r h' (by omega) *
      Equiv.swap ⟨r + h', by omega⟩ ⟨r + h' + 1, by omega⟩

lemma sign_cycleShift {n : ℕ} (r h : ℕ) (hrh : r + h < n) :
    (Equiv.Perm.sign (cycleShift r h hrh) : ℤ) = (-1 : ℤ) ^ h := by
  induction h with
  | zero => simp [cycleShift]
  | succ h ih =>
    rw [cycleShift, map_mul, Units.val_mul, ih (by omega), Equiv.Perm.sign_swap]
    · simp [pow_succ]
    · intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega

lemma cycleShift_apply {n : ℕ} (r h : ℕ) (hrh : r + h < n) (i : Fin n) :
    (cycleShift r h hrh i).val =
      if i.val < r then i.val
      else if i.val < r + h then i.val + 1
      else if i.val = r + h then r
      else i.val := by
  induction h generalizing i with
  | zero =>
    simp only [cycleShift, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | succ h ih =>
    rw [cycleShift, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases h1 : i.val = r + h
    · have hi : i = ⟨r + h, by omega⟩ := Fin.ext h1
      rw [hi, Equiv.swap_apply_left]
      dsimp
      split_ifs <;> omega
    · by_cases h2 : i.val = r + h + 1
      · have hi : i = ⟨r + h + 1, by omega⟩ := Fin.ext h2
        rw [hi, Equiv.swap_apply_right]
        dsimp
        split_ifs <;> omega
      · have hi1 : i ≠ ⟨r + h, by omega⟩ := fun e => h1 (congrArg Fin.val e)
        have hi2 : i ≠ ⟨r + h + 1, by omega⟩ := fun e => h2 (congrArg Fin.val e)
        rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        split_ifs <;> omega

/-- Lift a permutation on `Fin n` to `Fin (n + 1)` fixing `0`. -/
def liftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ⁻¹ j).succ)
  left_inv := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[simp] lemma liftSucc_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) : liftSucc τ 0 = 0 := rfl
@[simp] lemma liftSucc_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftSucc τ j.succ = (τ j).succ := rfl

lemma liftSucc_one (n : ℕ) : liftSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma liftSucc_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    liftSucc (τ₁ * τ₂) = liftSucc τ₁ * liftSucc τ₂ := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma liftSucc_swap {n : ℕ} (x y : Fin n) :
    liftSucc (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
  · simp only [liftSucc_succ]
    by_cases h1 : j = x
    · subst h1; simp
    · by_cases h2 : j = y
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h1)
              (Fin.succ_injective _ |>.ne h2)]

lemma sign_liftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (liftSucc τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [liftSucc_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftSucc_mul, liftSucc_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy)]

lemma sign_revPerm (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Fin.revPerm (n := 0)) 1]
    simp
  | succ n ih =>
    have hdecomp : Fin.revPerm (n := n + 1) =
        liftSucc (Fin.revPerm (n := n)) * cycleShift 0 n (by omega) := by
      ext i
      rw [Equiv.Perm.mul_apply]
      have hc := cycleShift_apply (n := n + 1) 0 n (by omega) i
      by_cases hi : i.val = n
      · have hci : cycleShift 0 n (by omega) i = 0 := Fin.ext (by rw [hc]; simp [hi])
        rw [hci, liftSucc_zero]
        simp [Fin.revPerm, Fin.rev, hi]
      · have hlt : i.val < n := by omega
        have hci : cycleShift 0 n (by omega) i = Fin.succ ⟨i.val, hlt⟩ := Fin.ext (by
          rw [hc]; simp only [Fin.val_succ]; split_ifs <;> omega)
        rw [hci, liftSucc_succ]
        simp [Fin.revPerm, Fin.rev]
        omega
    rw [hdecomp, map_mul, Units.val_mul, sign_liftSucc, ih, sign_cycleShift, ← pow_add]
    congr 1
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [𝔐                 , 𝔐                 , h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- The Vandermonde polynomial equals the determinant of `(X_i ^ (n - 1 - j))`. -/
lemma Δ_eq_det (n : ℕ) :
    Δ n = (𝔡         (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))).det := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    𝔡         (fun i j => (X i) ^ (n - 1 - j.1))
  let V : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
    𝕵                  (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))
  have hM : M = V.submatrix id Fin.revPerm := by
    ext i j
    simp only [M, V, 𝔾              , 𝕶                     , id_eq, 𝕴                       ,
      Fin.revPerm_apply, Fin.val_rev]
    rw [show n - (j.1 + 1) = n - 1 - j.1 by omega]
  change Δ n = M.det
  rw [hM, 𝕸                   Fin.revPerm V, 𝕷                     ]
  have hcard : ∑ i : Fin n, (𝓬          i).card = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi]
    have hsum : ∑ i : Fin n, (n - 1 - i.1) = ∑ k ∈ 𝒜            n, k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact 𝔉                 Fin.revPerm _ _ (fun i => by simp [Fin.revPerm, Fin.rev]; omega)
    rw [hsum, 𝕾                  ]
  have hneg : Δ n = (-1 : MvPolynomial (Fin n) ℤ) ^ (n * (n - 1) / 2) *
      ∏ i : Fin n, ∏ j ∈ 𝓬          i, (X j - X i) := by
    unfold Δ
    have hfilt : ∀ i : Fin n, 𝓀.filter           (i < ·) = 𝓬          i := fun i => by
      ext j; simp
    simp_rw [hfilt]
    have hstep : ∀ i : Fin n, ∏ j ∈ 𝓬          i, ((X i : MvPolynomial (Fin n) ℤ) - X j) =
        (-1 : MvPolynomial (Fin n) ℤ) ^ (𝓬          i).card * ∏ j ∈ 𝓬          i, (X j - X i) := by
      intro i
      rw [← 𝖊              ]
      apply 𝖍                 rfl
      intro j _
      ring
    simp_rw [hstep, 𝔢                      , 𝖈                         , hcard]
  rw [hneg]
  have hs : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : MvPolynomial (Fin n) ℤ) =
      (-1 : MvPolynomial (Fin n) ℤ) ^ (n * (n - 1) / 2) := by
    rw [sign_revPerm]; push_cast; rfl
  rw [hs]

lemma Δ_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (Δ n) = (Equiv.Perm.sign σ : ℤ) • Δ n := by
  rw [Δ_eq_det]
  change (rename σ).toRingHom (𝕻          _) = _
  rw [RingHom.map_det]
  have hmat : (rename σ).toRingHom.mapMatrix
      (𝔡         (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))) =
      (𝔡         (fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.1))).submatrix σ id := by
    ext i j
    simp
  rw [hmat, 𝕹                 , zsmul_eq_mul]

/-- Converting a tuple `w : Fin n → ℕ` to a `Finsupp`. -/
noncomputable def toFinsupp {n : ℕ} (w : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm w

@[simp]
lemma toFinsupp_apply {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : toFinsupp w i = w i := rfl

lemma coeff_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ)
    (Q : MvPolynomial (Fin n) ℤ) :
    coeff (toFinsupp w) (rename σ Q) = coeff (toFinsupp (w ∘ σ)) Q := by
  have h : Finsupp.mapDomain σ (toFinsupp (w ∘ σ)) = toFinsupp w := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp [toFinsupp]
  rw [← h, coeff_rename_mapDomain σ σ.injective]

lemma coeff_Δ_mul_perm {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P)
    (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ) :
    coeff (toFinsupp (w ∘ σ)) (Δ n * P) =
      (Equiv.Perm.sign σ : ℤ) * coeff (toFinsupp w) (Δ n * P) := by
  rw [← coeff_rename_perm σ w (Δ n * P), map_mul, Δ_rename, hP σ,
      smul_mul_assoc, coeff_smul, smul_eq_mul]

lemma coeff_Δ_mul_eq_zero_of_eq {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P)
    {w : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) (hw : w i = w j) :
    coeff (toFinsupp w) (Δ n * P) = 0 := by
  have hcomp : w ∘ Equiv.swap i j = w := by
    funext k
    by_cases hk1 : k = i
    · subst hk1; simp [hw]
    · by_cases hk2 : k = j
      · subst hk2; simp [hw]
      · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have h := coeff_Δ_mul_perm hP (Equiv.swap i j) w
  rw [hcomp, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
  omega

lemma coeff_Δ_strictAnti {n : ℕ} {w : Fin n → ℕ} (hw : StrictAnti w) :
    coeff (toFinsupp w) (Δ n) = if w = (fun i : Fin n => n - 1 - i.1) then 1 else 0 := by
  rw [Δ_eq_det, 𝕺               , coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      coeff (toFinsupp w) (Equiv.Perm.sign σ • ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1)) =
        if w = (fun i : Fin n => n - 1 - (σ⁻¹ i).1) then (Equiv.Perm.sign σ : ℤ) else 0 := by
    intro σ
    rw [coeff_smul, Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1) =
        monomial (toFinsupp (fun i : Fin n => n - 1 - (σ⁻¹ i).1)) (1 : ℤ) := by
      have hreidx : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.1) =
          ∏ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ⁻¹ j).1) :=
        𝕲                  σ _ _ (fun i => by simp)
      rw [hreidx, monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp [toFinsupp]
      · intro i; simp
    rw [hprod, coeff_monomial]
    have heq : (toFinsupp (fun i : Fin n => n - 1 - (σ⁻¹ i).1) = toFinsupp w) ↔
        (w = fun i : Fin n => n - 1 - (σ⁻¹ i).1) := by
      constructor
      · intro h; funext i; exact (congrArg (fun f => f i) h).symm
      · intro h; ext i; exact (congrFun h i).symm
    by_cases h1 : w = fun i : Fin n => n - 1 - (σ⁻¹ i).1
    · rw [if_pos (heq.mpr h1), if_pos h1, mul_one]; simp
    · rw [if_neg (mt heq.mp h1), if_neg h1, mul_zero]
  simp_rw [𝔾              , hterm]
  have huniq : ∀ σ : Equiv.Perm (Fin n), w = (fun i : Fin n => n - 1 - (σ⁻¹ i).1) → σ = 1 := by
    intro σ hσ
    have hstrict : StrictMono (⇑(σ⁻¹ : Equiv.Perm (Fin n))) := by
      intro i j hij
      have hlt : n - 1 - (σ⁻¹ j).1 < n - 1 - (σ⁻¹ i).1 := by
        have := hw hij
        rw [hσ] at this
        exact this
      have hi_lt : (σ⁻¹ i).1 < n := (σ⁻¹ i).2
      have hj_lt : (σ⁻¹ j).1 < n := (σ⁻¹ j).2
      show (σ⁻¹ i).1 < (σ⁻¹ j).1
      omega
    have hid : (σ⁻¹ : Equiv.Perm (Fin n)) = 1 := Equiv.ext (congrFun hstrict.eq_id)
    exact inv_eq_one.mp hid
  rw [𝖂                    (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hne
    rw [if_neg (fun h => hne (huniq σ h))]
  · intro h; exact absurd (𝒳               _) h

/-- Strictly decreasing enumeration of a `Finset ℕ` of cardinality `n`. -/
noncomputable def descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n → ℕ :=
  fun i => (S.sort (· ≥ ·)).get ⟨i.1, by rw [𝓮                 , hS]; exact i.2⟩

lemma descVec_strictAnti {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    StrictAnti (descVec S hS) := by
  intro i j hij
  have hpw := S.pairwise_sort (· ≥ ·)
  have hnodup := S.sort_nodup (· ≥ ·)
  have hge : descVec S hS i ≥ descVec S hS j :=
    𝔬.mp                     hpw ⟨i.1, by rw [𝓮                 , hS]; exact i.2⟩
      ⟨j.1, by rw [𝓮                 , hS]; exact j.2⟩ hij
  have hne : descVec S hS i ≠ descVec S hS j := by
    intro heq
    have hidx := (Ą.mp                            hnodup) heq
    have hval := congrArg Fin.val hidx
    dsimp at hval
    exact hij.ne (Fin.ext hval)
  omega

lemma descVec_mem {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    descVec S hS i ∈ S := by
  rw [← 𝕁               (r := (· ≥ ·))]
  exact ĉ            _ _

lemma image_descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    𝓀.image           (descVec S hS) = S := by
  apply 𝓖                             
  · intro x hx
    obtain ⟨i, _, rfl⟩ := 𝒦.mp                hx
    exact descVec_mem S hS i
  · rw [𝓈                              _ (descVec_strictAnti S hS).injective,
        𝔹               , 𝔳               , hS]

lemma descVec_unique {n : ℕ} {S : Finset ℕ} {hS : S.card = n} {w : Fin n → ℕ}
    (hw : StrictAnti w) (him : 𝓀.image           w = S) :
    w = descVec S hS := by
  have hperm : (𝔤         w).Perm (S.sort (· ≥ ·)) := by
    have hnd1 : (𝔤         w).Nodup := ă.mpr               hw.injective
    have hnd2 : (S.sort (· ≥ ·)).Nodup := S.sort_nodup (· ≥ ·)
    apply (𝖞                          hnd1 hnd2).mpr
    intro x
    rw [ą            , 𝕁              , ← him, 𝒦               ]
    simp
  have hpw1 : (𝔤         w).Pairwise (· ≥ ·) := by
    rw [𝔬                    ]
    intro i j hij
    simp only [Ĉ            ]
    exact (hw hij).le
  have hpw2 : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := S.pairwise_sort (· ≥ ·)
  have heq : 𝔤         w = S.sort (· ≥ ·) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2
  funext i
  have := congrArg (fun l : List ℕ => l[i.1]?) heq
  simp only [Č                 , i.2, ↓reduceDIte] at this
  have hlen : i.1 < (S.sort (· ≥ ·)).length := by rw [𝓮                 , hS]; exact i.2
  rw [𝒱                        hlen] at this
  exact Option.some.inj this

/-- Beta-set coefficient `[x^{descVec S}] (Δ_n * P)`, returning `0` if `S.card ≠ n`. -/
noncomputable def betaCoeff (n : ℕ) (S : Finset ℕ) (P : MvPolynomial (Fin n) ℤ) : ℤ :=
  if hS : S.card = n then coeff (toFinsupp (descVec S hS)) (Δ n * P) else 0

lemma betaCoeff_eq {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (P : MvPolynomial (Fin n) ℤ) :
    betaCoeff n S P = coeff (toFinsupp (descVec S hS)) (Δ n * P) := by
  simp [betaCoeff, hS]

lemma betaCoeff_one {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    betaCoeff n S 1 = if S = 𝒜            n then 1 else 0 := by
  rw [betaCoeff_eq S hS, mul_one, coeff_Δ_strictAnti (descVec_strictAnti S hS)]
  have hiff : descVec S hS = (fun i : Fin n => n - 1 - i.1) ↔ S = 𝒜            n := by
    constructor
    · intro h
      rw [← image_descVec S hS, h]
      ext x
      simp only [𝒦               , 𝒳              , true_and, 𝒢               ]
      constructor
      · rintro ⟨i, rfl⟩; omega
      · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
    · intro h
      symm
      apply descVec_unique
      · intro i j hij; dsimp; omega
      · rw [h]
        ext x
        simp only [𝒦               , 𝒳              , true_and, 𝒢               ]
        constructor
        · rintro ⟨i, rfl⟩; omega
        · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
  by_cases h1 : S = 𝒜            n
  · rw [if_pos (hiff.mpr h1), if_pos h1]
  · rw [if_neg (mt hiff.mp h1), if_neg h1]

/-- Fundamental Murnaghan–Nakayama recursion on beta-sets (`Finset ℕ`). -/
lemma betaCoeff_mul_psum {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) {k : ℕ} (hk : 0 < k) :
    betaCoeff n S (P * psum n k) =
      ∑ a ∈ S.filter (fun a => k ≤ a ∧ a - k ∉ S),
        (-1 : ℤ) ^ ((S.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert (a - k) (S.erase a)) P := by
  rw [betaCoeff_eq S hS]
  let w := descVec S hS
  have hw_anti : StrictAnti w := descVec_strictAnti S hS
  have hw_im : 𝓀.image           w = S := image_descVec S hS
  have hmul : Δ n * (P * psum n k) = ∑ r : Fin n, (Δ n * P) * (X r : MvPolynomial (Fin n) ℤ) ^ k := by
    unfold psum
    rw [← mul_assoc, 𝓓             ]
  rw [hmul, coeff_sum]
  have hterm : ∀ r : Fin n,
      coeff (toFinsupp w) ((Δ n * P) * (X r : MvPolynomial (Fin n) ℤ) ^ k) =
        if k ≤ w r ∧ w r - k ∉ S then
          (-1 : ℤ) ^ ((S.filter (fun b => w r - k < b ∧ b < w r)).card) *
            betaCoeff n (insert (w r - k) (S.erase (w r))) P
        else 0 := by
    intro r
    have hXk : (X r : MvPolynomial (Fin n) ℤ) ^ k = monomial (Finsupp.single r k) (1 : ℤ) := by
      rw [X_pow_eq_monomial]
    rw [hXk, coeff_mul_monomial']
    by_cases hle : Finsupp.single r k ≤ toFinsupp w
    · have hkw : k ≤ w r := by simpa [Finsupp.single_le_iff] using hle
      rw [if_pos hle, mul_one]
      by_cases hnm : w r - k ∉ S
      · rw [if_pos ⟨hkw, hnm⟩]
        let h := (𝓀.filter           (fun j : Fin n => r < j ∧ w r - k < w j)).card
        have hrh : r.1 + h < n := by
          have hsub : 𝓀.filter           (fun j : Fin n => r < j ∧ w r - k < w j) ⊆
              𝓀.filter           (fun j : Fin n => r < j) := by
            intro j hj
            simp only [𝒞                , 𝒳              , true_and] at hj ⊢
            exact hj.1
          have h1 := 𝒽                   hsub
          have h2 : (𝓀.filter           (fun j : Fin n => r < j)).card = n - 1 - r.1 := by
            have : 𝓀.filter           (fun j : Fin n => r < j) = 𝓬          r := by ext j; simp
            rw [this, Fin.card_Ioi]
          dsimp [h]; omega
        let S' := insert (w r - k) (S.erase (w r))
        have hS' : S'.card = n := by
          rw [𝒬                           , 𝓣                        (descVec_mem S hS r), hS]
          · omega
          · intro hmem
            exact hnm (𝒻                       hmem)
        have hcard_eq : (S.filter (fun b => w r - k < b ∧ b < w r)).card = h := by
          dsimp [h]
          rw [← hw_im, 𝔮                  , 𝓈                              _ hw_anti.injective]
          congr 1
          ext j
          simp only [𝒞                , 𝒳              , true_and]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨hw_anti.lt_iff_gt.mp h2, h1⟩
          · intro ⟨h1, h2⟩; exact ⟨h2, hw_anti h1⟩
        let w' : Fin n → ℕ := 𝔲               w r (w r - k)
        have hsub_eq : toFinsupp w - Finsupp.single r k = toFinsupp w' := by
          ext i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, toFinsupp_apply, Finsupp.single_apply, w']
          by_cases hi : i = r
          · subst hi; simp
          · simp [𝓇                     hi, Ne.symm hi]
        rw [hsub_eq, hcard_eq, betaCoeff_eq S' hS']
        let σ := cycleShift r.1 h hrh
        have hdesc : w' ∘ σ = descVec S' hS' := by
          apply descVec_unique
          · have hblock : ∀ j : Fin n, r < j → (j.1 ≤ r.1 + h ↔ w r - k < w j) := by
              intro j hj
              have hset : 𝓀.filter           (fun i : Fin n => r < i ∧ w r - k < w i) =
                  𝓀.filter           (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h) := by
                have hcard_rhs : (𝓀.filter           (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h)).card = h := by
                  have heq : 𝓀.filter           (fun i : Fin n => r.1 < i.1 ∧ i.1 ≤ r.1 + h) =
                      (𝕏          r.1 (r.1 + h)).attach.image
                        (fun x => ⟨x.1, by have := (𝓾.mp              x.2).2; omega⟩) := by
                    ext i
                    simp only [𝒞                , 𝒳              , true_and, 𝒦               ,
                      𝔵                , Subtype.exists, 𝓾             ]
                    constructor
                    · intro hi; exact ⟨i.1, hi, rfl⟩
                    · rintro ⟨x, hx, hxi⟩; rw [← hxi]; exact hx
                  rw [heq, 𝓈                             ]
                  · rw [𝔯                 , 𝕐           ]; omega
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
                apply 𝓖                              _ (by rw [hcard_rhs])
                intro i hi
                simp only [𝒞                , 𝒳              , true_and] at hi ⊢
                refine ⟨hi.1, ?_⟩
                by_contra hgt
                have hsub2 : 𝓀.filter           (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1) ⊆
                    𝓀.filter           (fun x : Fin n => r < x ∧ w r - k < w x) := by
                  intro x hx
                  simp only [𝒞                , 𝒳              , true_and] at hx ⊢
                  exact ⟨hx.1, lt_of_lt_of_le hi.2 (hw_anti.antitone hx.2)⟩
                have hc2 := 𝒽                   hsub2
                have hcard_i : (𝓀.filter           (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1)).card = i.1 - r.1 := by
                  have heq : 𝓀.filter           (fun x : Fin n => r.1 < x.1 ∧ x.1 ≤ i.1) =
                      (𝕏          r.1 i.1).attach.image
                        (fun x => ⟨x.1, by have := (𝓾.mp              x.2).2; omega⟩) := by
                    ext x
                    simp only [𝒞                , 𝒳              , true_and, 𝒦               ,
                      𝔵                , Subtype.exists, 𝓾             ]
                    constructor
                    · intro hx; exact ⟨x.1, hx, rfl⟩
                    · rintro ⟨y, hy, hyx⟩; rw [← hyx]; exact hy
                  rw [heq, 𝓈                             ]
                  · rw [𝔯                 , 𝕐           ]
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
                rw [hcard_i] at hc2
                dsimp [h] at hgt
                omega
              have hmem := 𝖕.mp              hset j
              simp only [𝒞                , 𝒳              , true_and] at hmem
              exact ⟨fun h1 => (hmem.mpr ⟨hj, h1⟩).2, fun h2 => (hmem.mp ⟨hj, h2⟩).2⟩
            have hw'_σ : ∀ i : Fin n, (w' ∘ σ) i =
                if hi1 : i.val < r.1 then w i
                else if hi2 : i.val < r.1 + h then w ⟨i.val + 1, by omega⟩
                else if hi3 : i.val = r.1 + h then w r - k
                else w i := by
              intro i
              dsimp [𝕰            , w']
              have hc := cycleShift_apply r.1 h hrh i
              split_ifs with h1 h2 h3
              · have hσ : σ i = i := Fin.ext (by rw [hc]; simp [h1])
                rw [hσ, 𝓇                     (fun e => by subst e; omega)]
              · have hσ : σ i = ⟨i.val + 1, by omega⟩ := Fin.ext (by rw [hc]; simp [h1, h2])
                rw [hσ, 𝓇                     (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              · have hσ : σ i = r := Fin.ext (by rw [hc, if_neg h1, if_neg h2, if_pos h3])
                rw [hσ, 𝔣                   ]
              · have hσ : σ i = i := Fin.ext (by rw [hc, if_neg h1, if_neg h2, if_neg h3])
                rw [hσ, 𝓇                     (fun e => by subst e; omega)]
            intro i j hij
            rw [hw'_σ i, hw'_σ j]
            have hlt_val : i.1 < j.1 := hij
            have hwr_gt : w r - k < w r := by omega
            by_cases hi1 : i.1 < r.1
            · rw [dif_pos hi1]
              by_cases hj1 : j.1 < r.1
              · rw [dif_pos hj1]; exact hw_anti hij
              · rw [dif_neg hj1]
                by_cases hj2 : j.1 < r.1 + h
                · rw [dif_pos hj2]
                  exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
                · rw [dif_neg hj2]
                  by_cases hj3 : j.1 = r.1 + h
                  · rw [dif_pos hj3]
                    exact lt_trans hwr_gt (hw_anti (Fin.mk_lt_mk.mpr hi1))
                  · rw [dif_neg hj3]; exact hw_anti hij
            · rw [dif_neg hi1]
              have hj1 : ¬ j.1 < r.1 := by omega
              rw [dif_neg hj1]
              by_cases hi2 : i.1 < r.1 + h
              · rw [dif_pos hi2]
                by_cases hj2 : j.1 < r.1 + h
                · rw [dif_pos hj2]
                  exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
                · rw [dif_neg hj2]
                  by_cases hj3 : j.1 = r.1 + h
                  · rw [dif_pos hj3]
                    exact (hblock ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).mp (by dsimp; omega)
                  · rw [dif_neg hj3]
                    exact hw_anti (Fin.mk_lt_mk.mpr (by omega))
              · rw [dif_neg hi2]
                have hj2 : ¬ j.1 < r.1 + h := by omega
                rw [dif_neg hj2]
                by_cases hi3 : i.1 = r.1 + h
                · rw [dif_pos hi3]
                  have hj3 : j.1 ≠ r.1 + h := by omega
                  rw [dif_neg hj3]
                  have hnot : ¬ (w r - k < w j) := by
                    rw [← hblock j (Fin.mk_lt_mk.mpr (by omega))]; omega
                  have hne : w j ≠ w r - k := fun e => hnm (e ▸ descVec_mem S hS j)
                  omega
                · rw [dif_neg hi3]
                  have hj3 : j.1 ≠ r.1 + h := by omega
                  rw [dif_neg hj3]; exact hw_anti hij
          · rw [𝖓                , 𝖒                               σ.surjective]
            ext x
            simp only [𝒦               , 𝒳              , true_and, S', 𝒥                ,
              𝒾               , w']
            constructor
            · rintro ⟨i, rfl⟩
              by_cases hi : i = r
              · subst hi; simp
              · rw [𝓇                     hi]
                exact Or.inr ⟨hw_anti.injective.ne hi, descVec_mem S hS i⟩
            · rintro (rfl | ⟨hne, hx⟩)
              · exact ⟨r, by simp⟩
              · rw [← hw_im] at hx
                obtain ⟨i, _, rfl⟩ := 𝒦.mp                hx
                exact ⟨i, 𝓇                     (fun e => hne (congrArg w e)) _ _⟩
        have hperm := coeff_Δ_mul_perm hP σ w'
        rw [hdesc, sign_cycleShift] at hperm
        have hsq : ((-1 : ℤ) ^ h) * ((-1 : ℤ) ^ h) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hmul_eq := congrArg (fun z : ℤ => (-1 : ℤ) ^ h * z) hperm
        rw [← mul_assoc, hsq, one_mul] at hmul_eq
        exact hmul_eq.symm
      · push Not at hnm
        rw [if_neg (fun hc => hc.2 hnm)]
        rw [← hw_im] at hnm
        obtain ⟨j, _, hj⟩ := 𝒦.mp                hnm
        have hjne : j ≠ r := by
          intro heq; subst heq; omega
        let w' : Fin n → ℕ := 𝔲               w r (w r - k)
        have hsub_eq : toFinsupp w - Finsupp.single r k = toFinsupp w' := by
          ext i
          simp only [Finsupp.coe_tsub, Pi.sub_apply, toFinsupp_apply, Finsupp.single_apply, w']
          by_cases hi : i = r
          · subst hi; simp
          · simp [𝓇                     hi, Ne.symm hi]
        rw [hsub_eq]
        exact coeff_Δ_mul_eq_zero_of_eq hP hjne (by
          dsimp [w']
          rw [𝓇                     hjne, 𝔣                   ]
          exact hj)
    · rw [if_neg hle]
      have hnk : ¬ (k ≤ w r) := by
        intro hkw; exact hle (Finsupp.single_le_iff.mpr hkw)
      rw [if_neg (fun hc => hnk hc.1)]
  rw [𝒵                rfl (fun r _ => hterm r)]
  rw [← 𝖁                ]
  have hmap : (𝓀.filter           (fun r : Fin n => k ≤ w r ∧ w r - k ∉ S)).image w =
      S.filter (fun a => k ≤ a ∧ a - k ∉ S) := by
    rw [← hw_im, 𝔮                  ]
  rw [← hmap, 𝓧                (fun i _ j _ hij => hw_anti.injective hij)]

/-! ### Module 2: Partition beta-sets, `myEntry`, and Part 1 (`n - sup = 0`) -/

/-- The `i`-th part (0-indexed, descending) of a partition `shape`, padded with `0`. -/
def shapePart {n : ℕ} (shape : n.Partition) (i : ℕ) : ℕ :=
  (shape.parts.sort (· ≥ ·))[i]?.getD 0

lemma shapePart_antitone {n : ℕ} (shape : n.Partition) : Antitone (shapePart shape) := by
  intro i j hij
  unfold shapePart
  set l := shape.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := shape.parts.pairwise_sort (· ≥ ·)
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [𝒱                        hi, 𝒱                        hj]
    simp only [𝔑               ]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact ā.mp                         hpw i j hi hj hlt
  · rw [𝓙                     (not_lt.mp hj)]
    simp

lemma shapePart_eq_zero_of_ge_card {n : ℕ} (shape : n.Partition) {i : ℕ}
    (hi : shape.parts.card ≤ i) : shapePart shape i = 0 := by
  unfold shapePart
  have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := 𝓎                    _
  rw [𝓙                     (by omega)]
  rfl

lemma shapePart_pos_of_lt_card {n : ℕ} (shape : n.Partition) {i : ℕ}
    (hi : i < shape.parts.card) : 0 < shapePart shape i := by
  unfold shapePart
  have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := 𝓎                    _
  rw [𝒱                        (by omega)]
  simp only [𝔑               ]
  have hmem : (shape.parts.sort (· ≥ ·))[i]'(by omega) ∈ shape.parts := by
    rw [← 𝓲                 (r := (· ≥ ·))]
    exact 𝔖                _
  exact shape.parts_pos hmem

lemma shape_card_le {n : ℕ} (shape : n.Partition) : shape.parts.card ≤ n := by
  have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := by
    intro s hs
    induction s using 𝒹                     with
    | empty => simp
    | cons a s ih =>
      simp only [𝔨                 , 𝒪                ]
      have ha := hs a (𝓂                      _ _)
      have hih := ih (fun x hx => hs x (𝓁                        hx))
      omega
  exact (haux shape.parts (fun x hx => shape.parts_pos hx)).trans_eq shape.parts_sum

lemma shapePart_sum {n : ℕ} (shape : n.Partition) :
    ∑ i ∈ 𝒜            n, shapePart shape i = n := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := 𝓎                    _
  have hle : l.length ≤ n := hlen ▸ shape_card_le shape
  have hsplit : ∑ i ∈ 𝒜            n, shapePart shape i =
      ∑ i ∈ 𝒜            l.length, shapePart shape i := by
    symm
    apply 𝕼                 (𝔍                 hle)
    intro i _ hi
    exact shapePart_eq_zero_of_ge_card shape (by rw [← hlen]; exact not_lt.mp (𝒢.not.mp                hi))
  rw [hsplit]
  have hsum : ∑ i ∈ 𝒜            l.length, shapePart shape i = l.sum := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : (∑ i : Fin l.length, shapePart shape i.1) = ∑ i : Fin l.length, l[i.1] := by
      apply 𝒵                rfl
      intro i _
      unfold shapePart
      rw [𝒱                        i.2]
      rfl
    rw [hcongr, ← 𝖝            , Ă                ]
  have hlsum : l.sum = shape.parts.sum := by
    rw [← 𝕜               , shape.parts.sort_eq (· ≥ ·)]
  rw [hsum, hlsum, shape.parts_sum]

lemma shapePart_zero_eq_sup {n : ℕ} (shape : n.Partition) :
    shapePart shape 0 = shape.parts.sup := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := 𝓎                    _
  cases h : shape.parts.card with
  | zero =>
    have hempty : shape.parts = 0 := 𝕮.mp                     h
    rw [shapePart_eq_zero_of_ge_card shape (by omega), hempty]
    rfl
  | succ m =>
    have h0 : 0 < l.length := by omega
    have hval : shapePart shape 0 = l[0]'h0 := by
      unfold shapePart
      rw [𝒱                        h0]
      rfl
    rw [hval]
    apply le_antisymm
    · have hmem : l[0]'h0 ∈ shape.parts := by
        rw [← 𝓲                 (r := (· ≥ ·))]
        exact 𝔖                h0
      exact 𝔱               hmem
    · refine 𝓸.mpr               ?_
      intro a ha
      have ha' : a ∈ l := (𝓲                 (r := (· ≥ ·))).mpr ha
      obtain ⟨i, hi, rfl⟩ := Ć.mp                    ha'
      have := shapePart_antitone shape (𝒲           i)
      rw [hval] at this
      unfold shapePart at this
      rw [𝒱                        hi] at this
      exact this

lemma countP_shapePart {n : ℕ} (shape : n.Partition) (j : ℕ) :
    shape.parts.countP (j < ·) = ((𝒜            n).filter (fun i => j < shapePart shape i)).card := by
  set l := shape.parts.sort (· ≥ ·)
  have hlen : l.length = shape.parts.card := 𝓎                    _
  have hle : l.length ≤ n := hlen ▸ shape_card_le shape
  have hcoe : (l : Multiset ℕ) = shape.parts := shape.parts.sort_eq (· ≥ ·)
  rw [← hcoe, 𝕬                  ]
  have hfilt : (𝒜            n).filter (fun i => j < shapePart shape i) =
      (𝒜            l.length).filter (fun i => j < shapePart shape i) := by
    ext i
    simp only [𝒞                , 𝒢               ]
    constructor
    · intro ⟨_, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hge
      have h0 := shapePart_eq_zero_of_ge_card shape (show shape.parts.card ≤ i by omega)
      omega
    · intro ⟨hi, hlt⟩
      exact ⟨lt_of_lt_of_le hi hle, hlt⟩
  rw [hfilt]
  have hlist_aux : ∀ L : List ℕ, L.countP (fun x => decide (j < x)) =
      ∑ i : Fin L.length, if j < L[i.1] then 1 else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [Ď               , ć               , Fin.sum_univ_succ, ih]
      by_cases hja : j < a
      · simp [hja, add_comm]
      · simp [hja]
  have hlist : l.countP (fun x => decide (j < x)) =
      ((𝒜            l.length).filter (fun i => j < shapePart shape i)).card := by
    rw [hlist_aux l, 𝔇                 , ← Fin.sum_univ_eq_sum_range]
    apply 𝒵                rfl
    intro i _
    have hsp : shapePart shape i.1 = l[i.1] := by
      unfold shapePart
      rw [𝒱                        i.2]
      rfl
    rw [hsp]
  exact hlist

/-- The beta-vector `β_i = λ_i + (n - 1 - i)` of a partition `shape : n.Partition`. -/
def beta {n : ℕ} (shape : n.Partition) (i : Fin n) : ℕ :=
  shapePart shape i.1 + (n - 1 - i.1)

lemma beta_strictAnti {n : ℕ} (shape : n.Partition) : StrictAnti (beta shape) := by
  intro i j hij
  unfold beta
  have h1 : shapePart shape j.1 ≤ shapePart shape i.1 := shapePart_antitone shape (le_of_lt hij)
  have h2 : j.1 < n := j.2
  have h3 : i.1 < j.1 := hij
  omega

/-- The beta-set `{λ_i + n - 1 - i | i : Fin n}` of a partition `shape : n.Partition`. -/
def betaSet {n : ℕ} (shape : n.Partition) : Finset ℕ :=
  𝓀.image           (beta shape)

lemma betaSet_card {n : ℕ} (shape : n.Partition) : (betaSet shape).card = n := by
  unfold betaSet
  rw [𝓈                              _ (beta_strictAnti shape).injective,
      𝔹               , 𝔳               ]

lemma descVec_betaSet {n : ℕ} (shape : n.Partition) :
    descVec (betaSet shape) (betaSet_card shape) = beta shape :=
  (descVec_unique (beta_strictAnti shape) rfl).symm

lemma betaSet_subset_range {n : ℕ} (shape : n.Partition) :
    betaSet shape ⊆ 𝒜            (2 * n) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := 𝒦.mp                hx
  rw [𝒢               ]
  have hle : shapePart shape i.1 ≤ n := by
    have := shapePart_sum shape
    have hmem : i.1 ∈ 𝒜            n := 𝒢.mpr                i.2
    exact (𝓨                    (fun _ _ => 𝒲           _) hmem).trans_eq this
  unfold beta
  have hi : i.1 < n := i.2
  omega

/-- Local replica of `entry` via `betaCoeff`, matching `entry_formula`. -/
noncomputable def myEntry {n : ℕ} (shape cycles : n.Partition) : ℤ :=
  betaCoeff n (betaSet shape) (cycles.parts.map (psum n)).prod

lemma myEntry_eq_formula {n : ℕ} (shape cycles : n.Partition) :
    myEntry shape cycles =
      let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
      let weight : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i ↦ (shape.parts.sort (· ≥ ·))[(i : ℕ)]?.getD 0 + (n - 1 - i))
      MvPolynomial.coeff weight <|
        (∏ i : Fin n, ∏ j ∈ 𝓀.filter           (i < ·), (X i - X j)) *
          (cycles.parts.map (fun k ↦ ∑ i : Fin n, X i ^ k)).prod := by
  unfold myEntry
  rw [betaCoeff_eq (betaSet shape) (betaSet_card shape), descVec_betaSet]
  rfl

/-- Part 1 helper: peeling any multiset `ms` of positive parts summing to `m` from
`insert (n - 1 + m) (Finset.range (n - 1))` always yields `1`. -/
lemma betaCoeff_single_row {n : ℕ} (hn : 1 ≤ n) (ms : Multiset ℕ)
    (hpos : ∀ k ∈ ms, 0 < k) :
    betaCoeff n (insert (n - 1 + ms.sum) (𝒜            (n - 1))) (ms.map (psum n)).prod = 1 := by
  induction ms using 𝒹                     with
  | empty =>
    have hset : insert (n - 1 + 0) (𝒜            (n - 1)) = 𝒜            n := by
      ext x
      simp only [add_zero, 𝒥                , 𝒢               ]
      omega
    rw [𝓰                , 𝓳                , 𝓫                 , hset, betaCoeff_one]
    · simp
    · exact 𝒷                 n
  | cons k s ih =>
    have hk : 0 < k := hpos k (𝓂                      _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (𝓁                        hx)
    rw [𝒿                , 𝓃                 , mul_comm]
    set S := insert (n - 1 + (k ::ₘ s).sum) (𝒜            (n - 1))
    have hS : S.card = n := by
      rw [𝒬                           , 𝒷                ]
      · omega
      · simp only [𝒢               , 𝒪                ]; omega
    rw [betaCoeff_mul_psum S hS (isSymm_psum_prod n s) hk]
    have hfilt : S.filter (fun a => k ≤ a ∧ a - k ∉ S) = {n - 1 + (k ::ₘ s).sum} := by
      ext a
      simp only [𝒞                , 𝓅                   , S, 𝒥                , 𝒢               ,
        𝒪                ]
      constructor
      · rintro ⟨rfl | hlt, hka, hnm⟩
        · rfl
        · exfalso; apply hnm; right; omega
      · rintro rfl
        refine ⟨Or.inl rfl, by omega, ?_⟩
        rintro (heq | hlt) <;> omega
    rw [hfilt, 𝓿                   ]
    have hmid : (S.filter (fun b => n - 1 + (k ::ₘ s).sum - k < b ∧ b < n - 1 + (k ::ₘ s).sum)).card = 0 := by
      rw [𝓪                  , 𝓆                         ]
      intro b hb
      simp only [S, 𝒥                , 𝒢               , 𝒪                ] at hb ⊢
      omega
    have herase : insert (n - 1 + (k ::ₘ s).sum - k) (S.erase (n - 1 + (k ::ₘ s).sum)) =
        insert (n - 1 + s.sum) (𝒜            (n - 1)) := by
      have h1 : S.erase (n - 1 + (k ::ₘ s).sum) = 𝒜            (n - 1) := by
        apply 𝓒                  
        simp only [𝒢               , 𝒪                ]; omega
      rw [h1, show n - 1 + (k ::ₘ s).sum - k = n - 1 + s.sum by simp [𝒪                ]; omega]
    rw [hmid, pow_zero, one_mul, herase]
    exact ih hs

/-- Part 1 of `H2`: if `n - shape.parts.sup = 0`, then `myEntry shape p = 1` for all `p`. -/
lemma part1_rowDefect_zero {n : ℕ} (hn : 1 ≤ n) (shape : n.Partition)
    (hdef : n - shape.parts.sup = 0) (p : n.Partition) :
    myEntry shape p = 1 := by
  unfold myEntry
  have hsup : shapePart shape 0 = n := by
    rw [shapePart_zero_eq_sup]
    have hle : shape.parts.sup ≤ n := 𝓸.mpr               (fun a ha => by
      have := 𝓌                      (fun x _ => 𝒲           x) a ha
      rw [shape.parts_sum] at this
      exact this)
    omega
  have hrest : ∀ i : ℕ, 1 ≤ i → shapePart shape i = 0 := by
    intro i hi
    by_contra hne
    by_cases hilt : i < n
    · have hsum := shapePart_sum shape
      have h0 : 0 ∈ 𝒜            n := 𝒢.mpr                (by omega)
      have hi' : i ∈ 𝒜            n := 𝒢.mpr                hilt
      have hsub : ({0, i} : Finset ℕ) ⊆ 𝒜            n := by
        intro x hx; simp only [𝒥                , 𝓅                   ] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := 𝒰                                     (f := shapePart shape) hsub (fun _ _ _ => 𝒲           _)
      rw [𝕀               (by omega : 0 ≠ i), hsup, hsum] at hle
      omega
    · exact hne (shapePart_eq_zero_of_ge_card shape (le_trans (shape_card_le shape) (not_lt.mp hilt)))
  have hB : betaSet shape = insert (n - 1 + p.parts.sum) (𝒜            (n - 1)) := by
    rw [p.parts_sum]
    ext x
    simp only [betaSet, 𝒦               , 𝒳              , true_and, 𝒥                ,
      𝒢               ]
    constructor
    · rintro ⟨i, rfl⟩
      unfold beta
      by_cases hi : i.1 = 0
      · left; rw [hi, hsup]; omega
      · right; rw [hrest i.1 (by omega)]; omega
    · rintro (rfl | hlt)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        unfold beta; dsimp; rw [hsup]; omega
      · refine ⟨⟨n - 1 - x, by omega⟩, ?_⟩
        unfold beta; rw [hrest (n - 1 - x) (by omega)]; dsimp; omega
  rw [hB]
  exact betaCoeff_single_row hn p.parts (fun k hk => p.parts_pos hk)

/-! ### Module 3: Conjugate partitions, Transpose Identity (Part 3), and Self-Transpose (Part 4) -/

/-- The conjugate (transpose) partition of `shape : n.Partition`. -/
def conjPartition {n : ℕ} (shape : n.Partition) : n.Partition where
  parts := ((𝒜            n).val.map (fun j => shape.parts.countP (j < ·))).filter (0 < ·)
  parts_pos := by
    intro a ha
    exact (𝓋.mp                   ha).2
  parts_sum := by
    have hzero : ∀ s : Multiset ℕ, (s.filter (0 < ·)).sum = s.sum := by
      intro s
      induction s using 𝒹                     with
      | empty => simp
      | cons a s ih =>
        by_cases ha : 0 < a
        · simp [𝕢                          , ha, ih]
        · have ha0 : a = 0 := by omega
          subst ha0
          simp [𝕣                          , ih]
    rw [hzero, ← 𝖃                         ]
    have hcount : ∀ j ∈ 𝒜            n,
        shape.parts.countP (j < ·) = ∑ i ∈ 𝒜            n, if j < shapePart shape i then 1 else 0 := by
      intro j _
      rw [countP_shapePart, 𝔇                 ]
    rw [𝒵                rfl hcount, 𝖄              ]
    have hinner : ∀ i ∈ 𝒜            n,
        (∑ j ∈ 𝒜            n, if j < shapePart shape i then 1 else 0) = shapePart shape i := by
      intro i hi
      have hle : shapePart shape i ≤ n :=
        (𝓨                    (fun _ _ => 𝒲           _) hi).trans_eq (shapePart_sum shape)
      rw [← 𝔇                 ]
      have : (𝒜            n).filter (fun j => j < shapePart shape i) = 𝒜            (shapePart shape i) := by
        ext j; simp only [𝒞                , 𝒢               ]; omega
      rw [this, 𝒷                ]
    rw [𝒵                rfl hinner, shapePart_sum]

lemma shapePart_conjPartition {n : ℕ} (shape : n.Partition) (j : ℕ) :
    shapePart (conjPartition shape) j = shape.parts.countP (j < ·) := by
  let f : ℕ → ℕ := fun r => shape.parts.countP (r < ·)
  have hf_anti : Antitone f := by
    intro a b hab
    simp only [f, countP_shapePart]
    apply 𝒽                  
    intro i hi
    simp only [𝒞                , 𝒢               ] at hi ⊢
    exact ⟨hi.1, lt_of_le_of_lt hab hi.2⟩
  let m := shape.parts.sup
  have hm_le : m ≤ n := 𝓸.mpr               (fun a ha => by
    have := 𝓌                      (fun x _ => 𝒲           x) a ha
    rw [shape.parts_sum] at this; exact this)
  have hf_pos : ∀ r, 0 < f r ↔ r < m := by
    intro r
    simp only [f, 𝕧                  ]
    constructor
    · rintro ⟨a, ha, hra⟩
      exact lt_of_lt_of_le hra (𝔱               ha)
    · intro hrm
      have hne : shape.parts ≠ 0 := by
        intro h0; simp [m, h0] at hrm
      obtain ⟨a, ha, heq⟩ : ∃ a ∈ shape.parts, a = m := by
        have h0 : 0 < shape.parts.card := 𝕭.mpr                 hne
        refine ⟨shapePart shape 0, ?_, shapePart_zero_eq_sup shape⟩
        unfold shapePart
        have hlen : (shape.parts.sort (· ≥ ·)).length = shape.parts.card := 𝓎                    _
        rw [𝒱                        (by omega)]
        simp only [𝔑               ]
        exact (𝓲                 (r := (· ≥ ·))).mp (𝔖                _)
      exact ⟨a, ha, heq.symm ▸ hrm⟩
  have hlist : ((conjPartition shape).parts.sort (· ≥ ·)) = (𝔞          m).map f := by
    have hperm : ((conjPartition shape).parts.sort (· ≥ ·)).Perm ((𝔞          m).map f) := by
      rw [← 𝕫                  , 𝕝               ]
      change (((𝒜            n).val.map f).filter (0 < ·)) = ((𝔞          m).map f : Multiset ℕ)
      have hfilt : ((𝒜            n).val.map f).filter (0 < ·) =
          (((𝒜            n).val.filter (fun r => 0 < f r)).map f) := by
        rw [𝕠                  ]; rfl
      rw [hfilt]
      have hrf : (𝒜            n).filter (fun r => 0 < f r) = 𝒜            m := by
        ext r
        simp only [𝒞                , 𝒢               , hf_pos]
        omega
      rw [show ((𝒜            n).val.filter (fun r => 0 < f r)) =
          ((𝒜            n).filter (fun r => 0 < f r)).val from rfl, hrf]
      rfl
    have hpw1 : ((conjPartition shape).parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      (conjPartition shape).parts.pairwise_sort (· ≥ ·)
    have hpw2 : ((𝔞          m).map f).Pairwise (· ≥ ·) := by
      rw [𝖟                ]
      exact Ā.imp                      (fun h => hf_anti (le_of_lt h))
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2
  unfold shapePart
  rw [hlist]
  by_cases hjm : j < m
  · rw [𝒱                        (by simp [hjm]), ċ               , Ċ                 ]
    rfl
  · rw [𝓙                     (by simp; omega)]
    have h0 : ¬ 0 < f j := by rw [hf_pos]; exact hjm
    dsimp [f] at h0
    simp only [𝕳               ]
    omega

lemma sup_conjPartition {n : ℕ} (shape : n.Partition) :
    (conjPartition shape).parts.sup = shape.parts.card := by
  rw [← shapePart_zero_eq_sup, shapePart_conjPartition, 𝕨                             ]
  have : shape.parts.filter (fun x => 0 < x) = shape.parts :=
    𝕡.mpr                       (fun a ha => shape.parts_pos ha)
  rw [this]

/-- The reversed complement of a `Finset ℕ` inside `{0, ..., 2n - 1}`. -/
def revCompl (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (𝒜            (2 * n) \ S).image (fun x => 2 * n - 1 - x)

lemma revCompl_card {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ 𝒜            (2 * n)) (hS : S.card = n) :
    (revCompl n S).card = n := by
  unfold revCompl
  rw [𝖙                         , 𝖗                           hsub, 𝒷                , hS]
  · omega
  · intro x hx y hy heq
    have hx' := 𝒢.mp                (𝓜.mp                hx).1
    have hy' := 𝒢.mp                (𝓜.mp                hy).1
    dsimp at heq
    omega

lemma revCompl_subset {n : ℕ} (S : Finset ℕ) : revCompl n S ⊆ 𝒜            (2 * n) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒦.mp                hy
  have hx' := 𝒢.mp                (𝓜.mp                hx).1
  rw [𝒢               ]
  omega

lemma mem_revCompl_iff {n : ℕ} (S : Finset ℕ) {y : ℕ} (hy : y < 2 * n) :
    y ∈ revCompl n S ↔ 2 * n - 1 - y ∉ S := by
  unfold revCompl
  simp only [𝒦               , 𝓜               , 𝒢               ]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    rw [show 2 * n - 1 - (2 * n - 1 - x) = x by omega]
    exact hx2
  · intro hnm
    exact ⟨2 * n - 1 - y, ⟨by omega, hnm⟩, by omega⟩

lemma revCompl_range (n : ℕ) : revCompl n (𝒜            n) = 𝒜            n := by
  ext y
  by_cases hy : y < 2 * n
  · rw [mem_revCompl_iff _ hy, 𝒢               , 𝒢               ]
    omega
  · constructor
    · intro h; exact absurd (𝒢.mp                (revCompl_subset _ h)) hy
    · intro h; exact absurd (lt_of_lt_of_le (𝒢.mp                h) (by omega)) hy

lemma revCompl_invol {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ 𝒜            (2 * n)) :
    revCompl n (revCompl n S) = S := by
  ext y
  by_cases hy : y < 2 * n
  · rw [mem_revCompl_iff _ hy, mem_revCompl_iff _ (by omega : 2 * n - 1 - y < 2 * n),
        show 2 * n - 1 - (2 * n - 1 - y) = y by omega, not_not]
  · constructor
    · intro h; exact absurd (𝒢.mp                (revCompl_subset _ h)) hy
    · intro h; exact absurd (𝒢.mp                (hsub h)) hy

/-- The beta-set of the conjugate partition is the reversed complement of the beta-set. -/
lemma betaSet_conjPartition {n : ℕ} (shape : n.Partition) :
    betaSet (conjPartition shape) = revCompl n (betaSet shape) := by
  apply 𝓖                             
  · intro y hy
    have hylt : y < 2 * n := 𝒢.mp                (betaSet_subset_range _ hy)
    rw [mem_revCompl_iff _ hylt]
    obtain ⟨j, _, rfl⟩ := 𝒦.mp                hy
    intro hmem
    obtain ⟨i, _, hi⟩ := 𝒦.mp                hmem
    have hsum : shapePart shape i.1 + shapePart (conjPartition shape) j.1 = i.1 + j.1 + 1 := by
      unfold beta at hi
      have hi' : i.1 < n := i.2
      have hj' : j.1 < n := j.2
      have hylt' : shapePart (conjPartition shape) j.1 + (n - 1 - j.1) < 2 * n := hylt
      omega
    rw [shapePart_conjPartition, countP_shapePart] at hsum
    by_cases hgt : j.1 < shapePart shape i.1
    · have hsub : 𝒜            (i.1 + 1) ⊆ (𝒜            n).filter (fun r => j.1 < shapePart shape r) := by
        intro r hr
        rw [𝒢               ] at hr
        rw [𝒞                , 𝒢               ]
        exact ⟨by have := i.2; omega, lt_of_lt_of_le hgt (shapePart_antitone shape (by omega))⟩
      have hcard := 𝒽                   hsub
      rw [𝒷                ] at hcard
      omega
    · have hsub : (𝒜            n).filter (fun r => j.1 < shapePart shape r) ⊆ 𝒜            i.1 := by
        intro r hr
        rw [𝒞                , 𝒢               ] at hr
        rw [𝒢               ]
        by_contra hge
        have := shapePart_antitone shape (not_lt.mp hge)
        omega
      have hcard := 𝒽                   hsub
      rw [𝒷                ] at hcard
      omega
  · rw [revCompl_card (betaSet_subset_range shape) (betaSet_card shape), betaSet_card]

/-- Reversed-complement sign identity for `betaCoeff` along any multiset of positive parts. -/
lemma betaCoeff_revCompl {n : ℕ} (ms : Multiset ℕ) (hpos : ∀ k ∈ ms, 0 < k) :
    ∀ S : Finset ℕ, S ⊆ 𝒜            (2 * n) → S.card = n →
      betaCoeff n (revCompl n S) (ms.map (psum n)).prod =
        (-1 : ℤ) ^ ((ms.map (fun k => k - 1)).sum) *
          betaCoeff n S (ms.map (psum n)).prod := by
  induction ms using 𝒹                     with
  | empty =>
    intro S hsub hS
    simp only [𝓳                , 𝓫                 , 𝓰                , pow_zero, one_mul]
    rw [betaCoeff_one _ (revCompl_card hsub hS), betaCoeff_one _ hS]
    have hiff : revCompl n S = 𝒜            n ↔ S = 𝒜            n := by
      constructor
      · intro h
        rw [← revCompl_invol hsub, h, revCompl_range]
      · rintro rfl; exact revCompl_range n
    by_cases h : S = 𝒜            n
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  | cons k s ih =>
    intro S hsub hS
    have hk : 0 < k := hpos k (𝓂                      _ _)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (𝓁                        hx)
    rw [𝒿                , 𝓃                 , mul_comm,
        𝒿                , 𝒪                , pow_add]
    rw [betaCoeff_mul_psum (revCompl n S) (revCompl_card hsub hS) (isSymm_psum_prod n s) hk,
        betaCoeff_mul_psum S hS (isSymm_psum_prod n s) hk]
    rw [𝓓             ]
    refine 𝔸                (fun b => 2 * n - 1 - (b - k)) (fun a => 2 * n - 1 - (a - k)) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [𝒞                ] at hb ⊢
      obtain ⟨hbS, hkb, hbnm⟩ := hb
      have hblt : b < 2 * n := 𝒢.mp                (revCompl_subset S hbS)
      have ha_mem : 2 * n - 1 - (b - k) ∈ S := by
        by_contra hnm
        exact hbnm ((mem_revCompl_iff S (by omega : b - k < 2 * n)).mpr hnm)
      have ha_nm : 2 * n - 1 - (b - k) - k ∉ S := by
        rw [show 2 * n - 1 - (b - k) - k = 2 * n - 1 - b by omega]
        exact (mem_revCompl_iff S hblt).mp hbS
      exact ⟨ha_mem, by omega, ha_nm⟩
    · intro a ha
      simp only [𝒞                ] at ha ⊢
      obtain ⟨haS, hka, hanm⟩ := ha
      have halt : a < 2 * n := 𝒢.mp                (hsub haS)
      have hb_mem : 2 * n - 1 - (a - k) ∈ revCompl n S :=
        (mem_revCompl_iff S (by omega : 2 * n - 1 - (a - k) < 2 * n)).mpr
          (by rw [show 2 * n - 1 - (2 * n - 1 - (a - k)) = a - k by omega]; exact hanm)
      have hb_nm : 2 * n - 1 - (a - k) - k ∉ revCompl n S := by
        rw [show 2 * n - 1 - (a - k) - k = 2 * n - 1 - a by omega,
            mem_revCompl_iff S (by omega : 2 * n - 1 - a < 2 * n),
            show 2 * n - 1 - (2 * n - 1 - a) = a by omega, not_not]
        exact haS
      exact ⟨hb_mem, by omega, hb_nm⟩
    · intro b hb
      have hblt : b < 2 * n := 𝒢.mp                (revCompl_subset S (𝒞.mp                 hb).1)
      have hkb : k ≤ b := (𝒞.mp                 hb).2.1
      omega
    · intro a ha
      have halt : a < 2 * n := 𝒢.mp                (hsub (𝒞.mp                 ha).1)
      have hka : k ≤ a := (𝒞.mp                 ha).2.1
      omega
    · intro b hb
      simp only [𝒞                ] at hb
      obtain ⟨hbS, hkb, hbnm⟩ := hb
      have hblt : b < 2 * n := 𝒢.mp                (revCompl_subset S hbS)
      set a := 2 * n - 1 - (b - k)
      have halt : a < 2 * n := by dsimp [a]; omega
      have hka : k ≤ a := by dsimp [a]; omega
      have haS : a ∈ S := by
        by_contra hnm
        exact hbnm ((mem_revCompl_iff S (by omega : b - k < 2 * n)).mpr hnm)
      have hanm : a - k ∉ S := by
        rw [show a - k = 2 * n - 1 - b by dsimp [a]; omega]
        exact (mem_revCompl_iff S hblt).mp hbS
      set S' := insert (a - k) (S.erase a)
      have hS'_sub : S' ⊆ 𝒜            (2 * n) := by
        intro x hx
        rcases 𝒥.mp                 hx with rfl | hx'
        · exact 𝒢.mpr                (by omega)
        · exact hsub (𝒻                       hx')
      have hS'_card : S'.card = n := by
        rw [𝒬                            (fun h => hanm (𝒻                       h)),
            𝓣                        haS, hS]
        have : 0 < S.card := 𝔘.mpr               ⟨a, haS⟩
        omega
      have hrev_eq : insert (b - k) ((revCompl n S).erase b) = revCompl n S' := by
        ext y
        by_cases hylt : y < 2 * n
        · rw [𝒥                , 𝒾               , mem_revCompl_iff S' hylt,
              mem_revCompl_iff S hylt]
          simp only [S', 𝒥                , 𝒾               , not_or, not_and]
          constructor
          · rintro (rfl | ⟨hyb, hnm⟩)
            · refine ⟨by dsimp [a]; omega, fun hne _ => hne rfl⟩
            · refine ⟨by dsimp [a]; omega, fun _ hmem => hnm hmem⟩
          · rintro ⟨h1, h2⟩
            by_cases hy : y = b - k
            · exact Or.inl hy
            · refine Or.inr ⟨by dsimp [a] at h1; omega, ?_⟩
              intro hmem
              exact h2 (by dsimp [a]; omega) hmem
        · constructor
          · intro hy
            rcases 𝒥.mp                 hy with rfl | hy'
            · omega
            · exact absurd (𝒢.mp                (revCompl_subset S (𝒻                       hy'))) hylt
          · intro hy
            exact absurd (𝒢.mp                (revCompl_subset S' hy)) hylt
      rw [hrev_eq, ih hs S' hS'_sub hS'_card]
      have hsum_card :
          ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card +
          (S.filter (fun x => a - k < x ∧ x < a)).card = k - 1 := by
        have h1 : ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card =
            ((𝕎          (a - k) a).filter (fun y => y ∉ S)).card := by
          refine 𝖘                 (fun x => 2 * n - 1 - x) (fun y => 2 * n - 1 - y) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [𝓼             , 𝒞                , 𝓽             ] at hx ⊢
            exact ⟨⟨by dsimp [a]; omega, by dsimp [a]; omega⟩,
              (mem_revCompl_iff S (by omega : x < 2 * n)).mp hx.1⟩
          · intro y hy
            simp only [𝓼             , 𝒞                , 𝓽             ] at hy ⊢
            exact ⟨(mem_revCompl_iff S (by dsimp [a] at hy; omega)).mpr
              (by rw [show 2 * n - 1 - (2 * n - 1 - y) = y by dsimp [a] at hy; omega]; exact hy.2),
              by dsimp [a] at hy; omega, by dsimp [a] at hy; omega⟩
          · intro x hx
            simp only [𝓼             , 𝒞                ] at hx
            dsimp only
            omega
          · intro y hy
            simp only [𝓼             , 𝒞                , 𝓽             ] at hy
            dsimp only [a] at hy ⊢
            omega
        have h2 : S.filter (fun x => a - k < x ∧ x < a) =
            (𝕎          (a - k) a).filter (fun y => y ∈ S) := by
          ext y; simp [𝓽             , and_comm]
        rw [h1, h2, add_comm, 𝖚                                     , Nat.card_Ioo]
        omega
      have hsign : (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card =
          (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by
        have hsq : ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
            ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card
            = (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card * 1 := (mul_one _).symm
          _ = (-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card *
                (((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
                 ((-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card)) := by rw [hsq]
          _ = ((-1 : ℤ) ^ ((revCompl n S).filter (fun x => b - k < x ∧ x < b)).card *
                (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card) *
                (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by ring
          _ = (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (S.filter (fun x => a - k < x ∧ x < a)).card := by
              rw [← pow_add, hsum_card]
      rw [hsign]
      ring

lemma parity_parts_sub_one {n : ℕ} (p : n.Partition) :
    (p.parts.map (fun k => k - 1)).sum + p.parts.card = n := by
  have haux : ∀ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) → (s.map (fun k => k - 1)).sum + s.card = s.sum := by
    intro s hs
    induction s using 𝒹                     with
    | empty => simp
    | cons a s ih =>
      simp only [𝒿                , 𝒪                , 𝔨                 ]
      have ha := hs a (𝓂                      _ _)
      have hih := ih (fun k hk => hs k (𝓁                        hk))
      omega
  exact (haux p.parts (fun k hk => p.parts_pos hk)).trans p.parts_sum

/-- Part 3 of `H2`: transpose identity for `myEntry`. -/
lemma part3_transpose {n : ℕ} (shape : n.Partition) :
    ∃ ν : n.Partition, n - ν.parts.sup = n - shape.parts.card ∧
      ∀ p : n.Partition, myEntry shape p =
        if (n + p.parts.card) % 2 = 1 then - myEntry ν p else myEntry ν p := by
  refine ⟨conjPartition shape, by rw [sup_conjPartition], ?_⟩
  intro p
  unfold myEntry
  rw [betaSet_conjPartition shape,
      betaCoeff_revCompl p.parts (fun k hk => p.parts_pos hk) (betaSet shape)
        (betaSet_subset_range shape) (betaSet_card shape)]
  have hpar := parity_parts_sub_one p
  by_cases hodd : (n + p.parts.card) % 2 = 1
  · rw [if_pos hodd]
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = -1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 1 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) + 1 by omega,
          pow_succ, pow_mul]
      norm_num
    rw [hpow]; ring
  · rw [if_neg hodd]
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = 1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 0 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) by omega,
          pow_mul]
      norm_num
    rw [hpow]; ring

/-- Part 4 of `H2`: self-transpose vanishing on odd partitions and hook gap on the diagonal. -/
lemma part4_selfTranspose {n : ℕ} (hn : 12 ≤ n) (shape : n.Partition)
    (hself : ∀ i : ℕ, shapePart shape i = shape.parts.countP (i < ·)) :
    (∀ p : n.Partition, (n + p.parts.card) % 2 = 1 → myEntry shape p = 0) ∧
    ∃ k : ℕ, (2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k) ∧
      ∀ p : n.Partition, k ∈ p.parts → myEntry shape p = 0 := by
  have hshape_eq : shape = conjPartition shape := by
    have hparts_eq : ∀ i, shapePart shape i = shapePart (conjPartition shape) i := fun i => by
      rw [shapePart_conjPartition]; exact hself i
    have hsort : shape.parts.sort (· ≥ ·) = (conjPartition shape).parts.sort (· ≥ ·) := by
      apply č                
      intro i
      have h1 := hparts_eq i
      set l1 := shape.parts.sort (· ≥ ·)
      set l2 := (conjPartition shape).parts.sort (· ≥ ·)
      have hl1 : l1.length = shape.parts.card := shape.parts.length_sort (· ≥ ·)
      have hl2 : l2.length = (conjPartition shape).parts.card := (conjPartition shape).parts.length_sort (· ≥ ·)
      by_cases hi1 : i < l1.length
      · have hpos1 : 0 < shapePart shape i := shapePart_pos_of_lt_card shape (by omega)
        have hi2 : i < l2.length := by
          by_contra hge
          have h0 : shapePart (conjPartition shape) i = 0 :=
            shapePart_eq_zero_of_ge_card (conjPartition shape) (by omega)
          omega
        unfold shapePart at h1
        rw [𝒱                        hi1, 𝒱                        hi2] at h1 ⊢
        simpa using h1
      · by_cases hi2 : i < l2.length
        · have hpos2 : 0 < shapePart (conjPartition shape) i :=
            shapePart_pos_of_lt_card (conjPartition shape) (by omega)
          have h0 : shapePart shape i = 0 :=
            shapePart_eq_zero_of_ge_card shape (by omega)
          omega
        · rw [𝓙                     (not_lt.mp hi1), 𝓙                     (not_lt.mp hi2)]
    ext1
    rw [← shape.parts.sort_eq (· ≥ ·), ← (conjPartition shape).parts.sort_eq (· ≥ ·), hsort]
  have hbeta_self : betaSet shape = revCompl n (betaSet shape) := by
    rw [← betaSet_conjPartition shape, ← hshape_eq]
  constructor
  · intro p hodd
    have h1 := betaCoeff_revCompl p.parts (fun k hk => p.parts_pos hk) (betaSet shape)
      (betaSet_subset_range shape) (betaSet_card shape)
    rw [← hbeta_self] at h1
    have hpar := parity_parts_sub_one p
    have hpow : (-1 : ℤ) ^ ((p.parts.map (fun k => k - 1)).sum) = -1 := by
      have hm : (p.parts.map (fun k => k - 1)).sum % 2 = 1 := by omega
      rw [show (p.parts.map (fun k => k - 1)).sum = 2 * ((p.parts.map (fun k => k - 1)).sum / 2) + 1 by omega,
          pow_succ, pow_mul]
      norm_num
    rw [hpow] at h1
    unfold myEntry
    omega
  · let a := shapePart shape 0
    let b := shapePart shape 1
    let k₁ := if (2 * n / 3) % 2 = 1 then 2 * n / 3 else 2 * n / 3 + 1
    let k₂ := k₁ + 2
    let k := if k₁ = 2 * a - 1 then k₂ else k₁
    have hk_long : 2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k := by
      dsimp [k, k₂, k₁]
      split_ifs <;> refine ⟨by omega, by omega, Nat.odd_iff.mpr (by omega)⟩
    have hk_ne : k ≠ 2 * a - 1 := by
      dsimp [k, k₂, k₁]
      split_ifs <;> omega
    have hab_bound : a + b ≤ n / 2 + 2 := by
      have ha_cnt : ((𝒜            n).filter (fun i => 0 < shapePart shape i)).card = a := by
        rw [← countP_shapePart]; exact (hself 0).symm
      have hb_cnt : ((𝒜            n).filter (fun i => 1 < shapePart shape i)).card = b := by
        rw [← countP_shapePart]; exact (hself 1).symm
      have ha_le : a ≤ n := by
        rw [← ha_cnt]; exact (𝒽                   (𝖔                    _ _)).trans (by simp)
      have hb_le_a : b ≤ a := shapePart_antitone shape (by omega : 0 ≤ 1)
      have hsum := shapePart_sum shape
      by_cases hb2 : 2 ≤ b
      · have hge1 : ∀ i < a, 1 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (𝒜            n).filter (fun r => 0 < shapePart shape r) ⊆ 𝒜            i := by
            intro r hr
            rw [𝒞                , 𝒢               ] at hr
            rw [𝒢               ]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (𝒽                   hsub).trans_eq (𝒷                 i)
          omega
        have hge2 : ∀ i < b, 2 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (𝒜            n).filter (fun r => 1 < shapePart shape r) ⊆ 𝒜            i := by
            intro r hr
            rw [𝒞                , 𝒢               ] at hr
            rw [𝒢               ]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (𝒽                   hsub).trans_eq (𝒷                 i)
          omega
        have hsub_a : 𝒜            a ⊆ 𝒜            n := 𝔍                 ha_le
        have h1 : ∑ i ∈ 𝒜            a, shapePart shape i ≤ n :=
          (𝒰                                     hsub_a (fun _ _ _ => 𝒲           _)).trans_eq hsum
        have h2 : ∑ i ∈ 𝒜            a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) ≤
            ∑ i ∈ 𝒜            a, shapePart shape i := by
          apply 𝒶                
          intro i hi
          rw [𝒢               ] at hi
          split_ifs with h0 h1' hlt
          · subst h0; exact le_rfl
          · subst h1'; exact le_rfl
          · exact hge2 i hlt
          · exact hge1 i hi
        have hcalc : ∑ i ∈ 𝒜            a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
            a + b + 2 * (b - 2) + (a - b) := by
          have hsplit1 : 𝒜            a = {0, 1} ∪ 𝒴          2 b ∪ 𝒴          b a := by
            ext i; simp only [𝒢               , 𝓷               , 𝒥                ,
              𝓅                   , 𝒸             ]; omega
          rw [hsplit1, 𝔒               , 𝔒               ]
          · rw [𝕀               (by omega : 0 ≠ 1)]
            simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
            have hs1 : ∑ i ∈ 𝒴          2 b, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
                2 * (b - 2) := by
              rw [𝒵                rfl (g := fun _ => 2) (fun i hi => by
                rw [𝒸             ] at hi; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]),
                𝓛               , 𝓯           ]
              ring
            have hs2 : ∑ i ∈ 𝒴          b a, (if i = 0 then a else if i = 1 then b else if i < b then 2 else 1) =
                a - b := by
              rw [𝒵                rfl (g := fun _ => 1) (fun i hi => by
                rw [𝒸             ] at hi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]),
                𝓛               , 𝓯           ]
              ring
            rw [hs1, hs2]
          · rw [𝓚                   ]; intro i hi1 hi2
            simp only [𝒥                , 𝓅                   , 𝒸             ] at hi1 hi2; omega
          · rw [𝓚                   ]; intro i hi1 hi2
            simp only [𝓷               , 𝒥                , 𝓅                   , 𝒸             ] at hi1 hi2; omega
        omega
      · have hge1 : ∀ i < a, 1 ≤ shapePart shape i := by
          intro i hi
          by_contra hlt
          have hsub : (𝒜            n).filter (fun r => 0 < shapePart shape r) ⊆ 𝒜            i := by
            intro r hr
            rw [𝒞                , 𝒢               ] at hr
            rw [𝒢               ]
            by_contra hge
            have := shapePart_antitone shape (not_lt.mp hge)
            omega
          have := (𝒽                   hsub).trans_eq (𝒷                 i)
          omega
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have hzero : ∀ i ∈ 𝒜            n, shapePart shape i = 0 := fun i _ => by
            have := shapePart_antitone shape (𝒲           i); omega
          rw [𝔄                  hzero] at hsum; omega
        have hsub_a : 𝒜            a ⊆ 𝒜            n := 𝔍                 ha_le
        have h1 : ∑ i ∈ 𝒜            a, shapePart shape i ≤ n :=
          (𝒰                                     hsub_a (fun _ _ _ => 𝒲           _)).trans_eq hsum
        have h2 : ∑ i ∈ 𝒜            a, (if i = 0 then a else 1) ≤ ∑ i ∈ 𝒜            a, shapePart shape i := by
          apply 𝒶                
          intro i hi
          rw [𝒢               ] at hi
          split_ifs with h0
          · subst h0; exact le_rfl
          · exact hge1 i hi
        have hcalc : ∑ i ∈ 𝒜            a, (if i = 0 then a else 1) = a + (a - 1) := by
          have hsplit : 𝒜            a = insert 0 (𝒴          1 a) := by
            ext i; simp only [𝒢               , 𝒥                , 𝒸             ]; omega
          rw [hsplit, 𝓊                 (by simp), if_pos rfl,
              𝒵                rfl (g := fun _ => 1) (fun i hi => by rw [𝒸             ] at hi; rw [if_neg (by omega)]),
              𝓛               , 𝓯           ]
          ring
        omega
    refine ⟨k, hk_long, ?_⟩
    intro p hkp
    unfold myEntry
    have hp_decomp : p.parts = k ::ₘ (p.parts.erase k) := (𝕪                   hkp).symm
    rw [hp_decomp, 𝒿                , 𝓃                 , mul_comm,
        betaCoeff_mul_psum (betaSet shape) (betaSet_card shape) (isSymm_psum_prod n _) (p.parts_pos hkp)]
    apply 𝔄                 
    intro x hx
    exfalso
    simp only [𝒞                ] at hx
    obtain ⟨hxB, hkx, hynm⟩ := hx
    have hxlt : x < 2 * n := 𝒢.mp                (betaSet_subset_range shape hxB)
    have hylt : x - k < 2 * n := by omega
    have hzB : 2 * n - 1 - (x - k) ∈ betaSet shape := by
      have : x - k ∉ revCompl n (betaSet shape) := hbeta_self ▸ hynm
      rw [mem_revCompl_iff _ hylt, not_not] at this
      exact this
    obtain ⟨ix, _, rfl⟩ := 𝒦.mp                hxB
    obtain ⟨iz, _, hiz⟩ := 𝒦.mp                hzB
    have hk_eq : k = beta shape ix + beta shape iz - (2 * n - 1) := by
      have h1 : beta shape ix < 2 * n := hxlt
      omega
    have hβ0 : beta shape ⟨0, by omega⟩ = a + n - 1 := by
      unfold beta; dsimp [a]; omega
    have hβ1 : beta shape ⟨1, by omega⟩ = b + n - 2 := by
      unfold beta; dsimp [b]; omega
    have hk_ge : 2 * n / 3 ≤ k := hk_long.1
    by_cases hix0 : ix.1 = 0
    · by_cases hiz0 : iz.1 = 0
      · have h1 : beta shape ix = a + n - 1 := by
          have : ix = ⟨0, by omega⟩ := Fin.ext hix0
          rw [this, hβ0]
        have h2 : beta shape iz = a + n - 1 := by
          have : iz = ⟨0, by omega⟩ := Fin.ext hiz0
          rw [this, hβ0]
        rw [h1, h2] at hk_eq
        omega
      · have h1 : beta shape ix = a + n - 1 := by
          have : ix = ⟨0, by omega⟩ := Fin.ext hix0
          rw [this, hβ0]
        have h2 : beta shape iz ≤ b + n - 2 := by
          have := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ iz from by
            change 1 ≤ iz.1; omega)
          rwa [hβ1] at this
        omega
    · have h1 : beta shape ix ≤ b + n - 2 := by
        have := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ ix from by
          change 1 ≤ ix.1; omega)
        rwa [hβ1] at this
      have h2 : beta shape iz ≤ a + n - 1 := by
        have := (beta_strictAnti shape).antitone (show (⟨0, by omega⟩ : Fin n) ≤ iz from 𝒲           _)
        rwa [hβ0] at this
      omega

/-! ### Module 4A: Big-parts collapse (`shortLocal`, `rough`), `sytCount`, and hook-path inequality -/

/-- Excess (partition weight) of a `Finset ℕ` of cardinality `n`: `∑ S - ∑ range n`. -/
def excess (n : ℕ) (S : Finset ℕ) : ℕ :=
  S.sum id - (𝒜            n).sum id

lemma descVec_ge {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    n - 1 - i.1 ≤ descVec S hS i := by
  have haux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.1 = d → d ≤ descVec S hS i := by
    intro d
    induction d with
    | zero => intro i _; exact 𝒲           _
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < n := by omega
      have hnext : d ≤ descVec S hS ⟨i.1 + 1, hlt⟩ := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      have hanti : descVec S hS ⟨i.1 + 1, hlt⟩ < descVec S hS i :=
        descVec_strictAnti S hS (Fin.mk_lt_mk.mpr (by omega))
      omega
  exact haux (n - 1 - i.1) i rfl

lemma sum_id_eq_sum_descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    S.sum id = ∑ i : Fin n, descVec S hS i := by
  conv_lhs => rw [← image_descVec S hS]
  rw [𝓧                (fun a _ b _ h => (descVec_strictAnti S hS).injective h)]
  rfl

lemma sum_range_id_rev (n : ℕ) :
    (𝒜            n).sum id = ∑ i : Fin n, (n - 1 - i.1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact 𝔉                 Fin.revPerm _ _ (fun i => by
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]; omega)

lemma sum_range_le_sum {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    (𝒜            n).sum id ≤ S.sum id := by
  rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n]
  exact 𝒶                 (fun i _ => descVec_ge S hS i)

lemma excess_eq_zero_iff {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    excess n S = 0 ↔ S = 𝒜            n := by
  unfold excess
  have hle := sum_range_le_sum S hS
  constructor
  · intro h0
    have heq : S.sum id = (𝒜            n).sum id := by omega
    rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n] at heq
    have hall : ∀ i : Fin n, descVec S hS i = n - 1 - i.1 := by
      intro i
      by_contra hne
      have hgt : n - 1 - i.1 < descVec S hS i := lt_of_le_of_ne (descVec_ge S hS i) (Ne.symm hne)
      have hlt := 𝕿                 (fun j _ => descVec_ge S hS j) ⟨i, 𝒳               i, hgt⟩
      omega
    rw [← image_descVec S hS]
    ext x
    simp only [𝒦               , 𝒳              , true_and, 𝒢               , hall]
    constructor
    · rintro ⟨i, rfl⟩; omega
    · intro hx; exact ⟨⟨n - 1 - x, by omega⟩, by dsimp; omega⟩
  · rintro rfl; simp

lemma sum_insert_erase_sub {S : Finset ℕ} {a k : ℕ} (ha : a ∈ S) (hka : k ≤ a) (hnm : a - k ∉ S) :
    (insert (a - k) (S.erase a)).sum id + k = S.sum id := by
  have hnm' : a - k ∉ S.erase a := fun h => hnm (𝒻                       h)
  rw [𝓊                 hnm']
  change a - k + (S.erase a).sum id + k = S.sum id
  have hsum := 𝔩                    S id ha
  change a + (S.erase a).sum id = S.sum id at hsum
  omega

lemma card_insert_erase_sub {S : Finset ℕ} {a k : ℕ} (ha : a ∈ S) (_hk : 0 < k) (hnm : a - k ∉ S) :
    (insert (a - k) (S.erase a)).card = S.card := by
  have hnm' : a - k ∉ S.erase a := fun h => hnm (𝒻                       h)
  rw [𝒬                            hnm', 𝓣                        ha]
  have : 0 < S.card := 𝔘.mpr               ⟨a, ha⟩
  omega

lemma excess_insert_erase_sub {n : ℕ} {S : Finset ℕ} (hS : S.card = n) {a k : ℕ}
    (ha : a ∈ S) (hk : 0 < k) (hka : k ≤ a) (hnm : a - k ∉ S) :
    excess n (insert (a - k) (S.erase a)) + k = excess n S := by
  have hS' : (insert (a - k) (S.erase a)).card = n := (card_insert_erase_sub ha hk hnm).trans hS
  have hle1 := sum_range_le_sum S hS
  have hle2 := sum_range_le_sum _ hS'
  have hsum := sum_insert_erase_sub ha hka hnm
  unfold excess
  omega

lemma mem_le_excess_add {n : ℕ} {S : Finset ℕ} (hS : S.card = n) {x : ℕ} (hx : x ∈ S) :
    x ≤ n - 1 + excess n S := by
  rw [← image_descVec S hS] at hx
  obtain ⟨i, _, rfl⟩ := 𝒦.mp                hx
  have hdiff : descVec S hS i - (n - 1 - i.1) ≤ ∑ j : Fin n, (descVec S hS j - (n - 1 - j.1)) :=
    𝓨                    (f := fun j : Fin n => descVec S hS j - (n - 1 - j.1))
      (fun _ _ => 𝒲           _) (𝒳               i)
  have hsum_diff : (∑ j : Fin n, (descVec S hS j - (n - 1 - j.1))) + ∑ j : Fin n, (n - 1 - j.1) =
      ∑ j : Fin n, descVec S hS j := by
    rw [← 𝓹                     ]
    apply 𝒵                rfl
    intro j _
    have := descVec_ge S hS j
    omega
  unfold excess
  rw [sum_id_eq_sum_descVec S hS, sum_range_id_rev n]
  have := descVec_ge S hS i
  omega

/-- Big-parts collapse lemma: peeling parts `> r` from `insert L B_rest` only ever acts on `L`. -/
lemma betaCoeff_big_collapse {n : ℕ} {B_rest : Finset ℕ} (hBcard : B_rest.card = n - 1)
    (hn : 1 ≤ n) {μ₀ ℓ r : ℕ} (hμℓ : μ₀ + ℓ ≤ r + 1)
    (hmax : ∀ x ∈ B_rest, x ≤ μ₀ + n - 2)
    (hlow : 𝒜            (n - 1 - ℓ) ⊆ B_rest)
    (big : Multiset ℕ) (hbig : ∀ k ∈ big, r < k)
    (P : MvPolynomial (Fin n) ℤ) (hP : IsSymm P) :
    ∀ L : ℕ, L ∉ B_rest →
      betaCoeff n (insert L B_rest) (P * (big.map (psum n)).prod) =
        if big = 0 then betaCoeff n (insert L B_rest) P
        else if big.sum ≤ L ∧ L - big.sum ∉ B_rest then
          (-1 : ℤ) ^ ((B_rest.filter (fun b => L - big.sum < b ∧ b < L)).card) *
            betaCoeff n (insert (L - big.sum) B_rest) P
        else 0 := by
  induction big using 𝒹                     with
  | empty =>
    intro L _
    simp
  | cons k s ih =>
    intro L hLnm
    have hk : r < k := hbig k (𝓂                      _ _)
    have hk_pos : 0 < k := by omega
    have hs : ∀ j ∈ s, r < j := fun j hj => hbig j (𝓁                        hj)
    have hcard : (insert L B_rest).card = n := by
      rw [𝒬                            hLnm, hBcard]; omega
    have hmul_eq : P * ((k ::ₘ s).map (psum n)).prod =
        (P * (s.map (psum n)).prod) * psum n k := by
      rw [𝒿                , 𝓃                 ]; ring
    rw [hmul_eq, betaCoeff_mul_psum (insert L B_rest) hcard (isSymm_mul hP (isSymm_psum_prod n s)) hk_pos]
    -- No element of B_rest can pass `k ≤ a ∧ a - k ∉ insert L B_rest`
    have hno_rest : ∀ x ∈ B_rest, ¬ (k ≤ x ∧ x - k ∉ insert L B_rest) := by
      intro x hx ⟨hkx, hnm⟩
      apply hnm
      apply 𝓢                       
      apply hlow
      rw [𝒢               ]
      have hxle := hmax x hx
      omega
    have hfilt : (insert L B_rest).filter (fun a => k ≤ a ∧ a - k ∉ insert L B_rest) =
        if k ≤ L ∧ L - k ∉ B_rest then {L} else ∅ := by
      ext a
      by_cases hcond : k ≤ L ∧ L - k ∉ B_rest
      · rw [if_pos hcond, 𝒞                , 𝓅                   , 𝒥                ]
        constructor
        · rintro ⟨rfl | haB, hka, hanm⟩
          · rfl
          · exact absurd ⟨hka, hanm⟩ (hno_rest a haB)
        · rintro rfl
          refine ⟨Or.inl rfl, hcond.1, ?_⟩
          rw [𝒥                ]
          rintro (heq | hmem)
          · omega
          · exact hcond.2 hmem
      · rw [if_neg hcond, 𝒞                , 𝒥                ]
        simp only [𝓩                  , iff_false]
        rintro ⟨rfl | haB, hka, hanm⟩
        · exact hcond ⟨hka, fun h => hanm (𝓢                        h)⟩
        · exact hno_rest a haB ⟨hka, hanm⟩
    rw [hfilt, if_neg 𝕩                    ]
    by_cases hcond : k ≤ L ∧ L - k ∉ B_rest
    · rw [if_pos hcond, 𝓿                   , 𝓒                   hLnm]
      have hmid_L : ((insert L B_rest).filter (fun b => L - k < b ∧ b < L)).card =
          (B_rest.filter (fun b => L - k < b ∧ b < L)).card := by
        congr 1; ext b; simp only [𝒞                , 𝒥                ]
        constructor
        · rintro ⟨rfl | hb, h1, h2⟩
          · omega
          · exact ⟨hb, h1, h2⟩
        · rintro ⟨hb, h1, h2⟩; exact ⟨Or.inr hb, h1, h2⟩
      rw [hmid_L, ih hs (L - k) hcond.2]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [𝒪                , 𝓰                , add_zero, hcond.1, hcond.2,
          not_false_eq_true, and_self, ↓reduceIte]
      · rw [if_neg hs0]
        simp only [𝒪                ]
        have hs_gt : r < s.sum := by
          obtain ⟨j, hj⟩ := 𝓦                              hs0
          have hjr := hs j hj
          have hle := 𝓌                      (fun x _ => 𝒲           x) j hj
          omega
        by_cases hcond2 : s.sum ≤ L - k ∧ L - k - s.sum ∉ B_rest
        · rw [if_pos hcond2]
          have hcond_all : k + s.sum ≤ L ∧ L - (k + s.sum) ∉ B_rest := by
            refine ⟨by omega, ?_⟩
            rw [show L - (k + s.sum) = L - k - s.sum by omega]
            exact hcond2.2
          rw [if_pos hcond_all, show L - k - s.sum = L - (k + s.sum) by omega]
          have hadd_card :
              (B_rest.filter (fun b => L - k < b ∧ b < L)).card +
              (B_rest.filter (fun b => L - (k + s.sum) < b ∧ b < L - k)).card =
              (B_rest.filter (fun b => L - (k + s.sum) < b ∧ b < L)).card := by
            rw [← 𝖖                            ]
            · congr 1; ext b
              simp only [𝓷               , 𝒞                ]
              constructor
              · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩) <;> exact ⟨hb, by omega, by omega⟩
              · rintro ⟨hb, h1, h2⟩
                have hne : b ≠ L - k := fun e => hcond.2 (e ▸ hb)
                by_cases hlt : L - k < b
                · exact Or.inl ⟨hb, hlt, h2⟩
                · exact Or.inr ⟨hb, h1, by omega⟩
            · rw [𝓚                   ]; intro b hb1 hb2
              simp only [𝒞                ] at hb1 hb2; omega
          rw [← mul_assoc, ← pow_add, hadd_card]
        · rw [if_neg hcond2, mul_zero]
          have hnot_all : ¬ (k + s.sum ≤ L ∧ L - (k + s.sum) ∉ B_rest) := by
            rintro ⟨h1, h2⟩
            exact hcond2 ⟨by omega, by rwa [show L - k - s.sum = L - (k + s.sum) by omega]⟩
          rw [if_neg hnot_all]
    · rw [if_neg hcond, 𝓔               ]
      -- Show RHS is also 0
      by_cases hs0 : s = 0
      · subst hs0
        simp only [𝒪                , 𝓰                , add_zero]
        rw [if_neg hcond]
      · have hs_gt : r < s.sum := by
          obtain ⟨j, hj⟩ := 𝓦                              hs0
          have hjr := hs j hj
          have hle := 𝓌                      (fun x _ => 𝒲           x) j hj
          omega
        have hnot_all : ¬ ((k ::ₘ s).sum ≤ L ∧ L - (k ::ₘ s).sum ∉ B_rest) := by
          simp only [𝒪                ]
          rintro ⟨hle, hnm⟩
          have hmem : L - k ∈ B_rest := by
            by_contra hnm2; exact hcond ⟨by omega, hnm2⟩
          have hle_max := hmax (L - k) hmem
          apply hnm
          apply hlow
          rw [𝒢               ]
          omega
        rw [if_neg hnot_all]

/-- Geometric properties of `B_rest = (betaSet shape).erase (beta shape 0)` for small `rowDefect`. -/
lemma betaRest_props {n : ℕ} (hn : 4 ≤ n) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ n / 4) :
    let r := n - shape.parts.sup
    let l₀ := beta shape ⟨0, by omega⟩
    let B_rest := (betaSet shape).erase l₀
    let ℓ := shape.parts.card - 1
    let μ₀ := shapePart shape 1
    l₀ = 2 * n - 1 - r ∧
    l₀ ∉ B_rest ∧
    insert l₀ B_rest = betaSet shape ∧
    B_rest.card = n - 1 ∧
    μ₀ + ℓ ≤ r + 1 ∧
    (∀ x ∈ B_rest, x ≤ μ₀ + n - 2) ∧
    (∀ x ∈ B_rest, x ≤ r + n - 2) ∧
    𝒜            (n - 1 - ℓ) ⊆ B_rest ∧
    excess (n - 1) B_rest = r ∧
    (n - 1 - r ∈ B_rest ∨ n - r ∈ B_rest) := by
  intro r l₀ B_rest ℓ μ₀
  have hsup_le : shape.parts.sup ≤ n := 𝓸.mpr               (fun a ha => by
    have := 𝓌                      (fun x _ => 𝒲           x) a ha
    rw [shape.parts_sum] at this; exact this)
  have hsp0 : shapePart shape 0 = n - r := by
    rw [shapePart_zero_eq_sup]; omega
  have hl₀_eq : l₀ = 2 * n - 1 - r := by
    unfold l₀ beta; dsimp; rw [hsp0]; omega
  have hl₀_mem : l₀ ∈ betaSet shape := 𝖐                       _ (𝒳               _)
  have hl₀_nm : l₀ ∉ B_rest := 𝖎                   _ _
  have hins : insert l₀ B_rest = betaSet shape := 𝔭                   hl₀_mem
  have hBcard : B_rest.card = n - 1 := by
    rw [𝓣                        hl₀_mem, betaSet_card]
  have hsum_tail : ∑ i ∈ 𝒴          1 n, shapePart shape i = r := by
    have hsplit : 𝒜            n = insert 0 (𝒴          1 n) := by
      ext i; simp only [𝒢               , 𝒥                , 𝒸             ]; omega
    have hsum := shapePart_sum shape
    rw [hsplit, 𝓊                 (by simp), hsp0] at hsum
    omega
  have hcard_ge2 : 2 ≤ shape.parts.card := by
    by_contra hlt
    have hzero : ∀ i ∈ 𝒴          1 n, shapePart shape i = 0 := fun i hi => by
      rw [𝒸             ] at hi
      exact shapePart_eq_zero_of_ge_card shape (by omega)
    rw [𝔄                  hzero] at hsum_tail
    omega
  have hℓ_le_r : ℓ ≤ r := by
    have hsub : 𝒴          1 shape.parts.card ⊆ 𝒴          1 n := by
      intro i hi; rw [𝒸             ] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 (shape_card_le shape)⟩
    have h1 : ∑ i ∈ 𝒴          1 shape.parts.card, 1 ≤ ∑ i ∈ 𝒴          1 shape.parts.card, shapePart shape i :=
      𝒶                 (fun i hi => shapePart_pos_of_lt_card shape (𝒸.mp              hi).2)
    have h2 : ∑ i ∈ 𝒴          1 shape.parts.card, shapePart shape i ≤ ∑ i ∈ 𝒴          1 n, shapePart shape i :=
      𝒰                                     hsub (fun _ _ _ => 𝒲           _)
    rw [𝓛               , 𝓯           , smul_eq_mul, mul_one] at h1
    omega
  have hμℓ : μ₀ + ℓ ≤ r + 1 := by
    have hsub : 𝒴          1 shape.parts.card ⊆ 𝒴          1 n := by
      intro i hi; rw [𝒸             ] at hi ⊢; exact ⟨hi.1, lt_of_lt_of_le hi.2 (shape_card_le shape)⟩
    have hsplit : 𝒴          1 shape.parts.card = insert 1 (𝒴          2 shape.parts.card) := by
      ext i; simp only [𝒸             , 𝒥                ]; omega
    have h2 : ∑ i ∈ 𝒴          1 shape.parts.card, shapePart shape i ≤ r :=
      (𝒰                                     hsub (fun _ _ _ => 𝒲           _)).trans_eq hsum_tail
    rw [hsplit, 𝓊                 (by simp)] at h2
    have h3 : ∑ i ∈ 𝒴          2 shape.parts.card, 1 ≤ ∑ i ∈ 𝒴          2 shape.parts.card, shapePart shape i :=
      𝒶                 (fun i hi => shapePart_pos_of_lt_card shape (𝒸.mp              hi).2)
    rw [𝓛               , 𝓯           , smul_eq_mul, mul_one] at h3
    dsimp [μ₀, ℓ]; omega
  have hmax : ∀ x ∈ B_rest, x ≤ μ₀ + n - 2 := by
    intro x hx
    obtain ⟨hne, hxB⟩ := 𝒾.mp                hx
    obtain ⟨i, _, rfl⟩ := 𝒦.mp                hxB
    have hi0 : i.1 ≠ 0 := fun h0 => hne (by congr 1; exact Fin.ext h0)
    have hle := (beta_strictAnti shape).antitone (show (⟨1, by omega⟩ : Fin n) ≤ i from by
      change 1 ≤ i.1; omega)
    have hβ1 : beta shape ⟨1, by omega⟩ = μ₀ + n - 2 := by
      unfold beta; dsimp [μ₀]; omega
    omega
  have hmax_r : ∀ x ∈ B_rest, x ≤ r + n - 2 := fun x hx => by
    have := hmax x hx; dsimp [ℓ] at hμℓ; omega
  have hlow : 𝒜            (n - 1 - ℓ) ⊆ B_rest := by
    intro x hx
    rw [𝒢               ] at hx
    let i : Fin n := ⟨n - 1 - x, by omega⟩
    have hi_ge : shape.parts.card ≤ i.1 := by dsimp [i, ℓ]; omega
    have hβi : beta shape i = x := by
      unfold beta
      rw [shapePart_eq_zero_of_ge_card shape hi_ge]
      dsimp [i]; omega
    rw [𝒾               ]
    refine ⟨?_, 𝒦.mpr                ⟨i, 𝒳               _, hβi⟩⟩
    omega
  have hexcess : excess (n - 1) B_rest = r := by
    have hsum_all : (betaSet shape).sum id = (𝒜            n).sum id + n := by
      rw [betaSet, 𝓧                (fun a _ b _ hab => (beta_strictAnti shape).injective hab)]
      simp only [id_eq, beta]
      rw [𝓹                     , Fin.sum_univ_eq_sum_range (shapePart shape), shapePart_sum,
          ← sum_range_id_rev n, add_comm]
      rfl
    have hsum_B : B_rest.sum id + l₀ = (betaSet shape).sum id := by
      have h1 := 𝔩                    (betaSet shape) id hl₀_mem
      change l₀ + B_rest.sum id = (betaSet shape).sum id at h1
      omega
    have hrange_succ : (𝒜            n).sum id = (𝒜            (n - 1)).sum id + (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, 𝔦                    ]
      simp
    unfold excess
    omega
  have hor : n - 1 - r ∈ B_rest ∨ n - r ∈ B_rest := by
    by_cases h0 : n - 1 - r ∈ B_rest
    · exact Or.inl h0
    · right
      have hℓ_ge : r ≤ ℓ := by
        by_contra hlt
        exact h0 (hlow (𝒢.mpr                (by omega)))
      have hℓ_eq : ℓ = r := by omega
      have hsp_r : shapePart shape r = 1 := by
        have hpos_r : 1 ≤ shapePart shape r := shapePart_pos_of_lt_card shape (by dsimp [ℓ] at hℓ_eq; omega)
        by_contra hne
        have hge2 : 2 ≤ shapePart shape r := by omega
        have hsub : 𝒴          1 (r + 1) ⊆ 𝒴          1 n := by
          intro i hi; rw [𝒸             ] at hi ⊢; omega
        have hsum1 : ∑ i ∈ 𝒴          1 (r + 1), shapePart shape i ≤ r :=
          (𝒰                                     hsub (fun _ _ _ => 𝒲           _)).trans_eq hsum_tail
        have hsplit : 𝒴          1 (r + 1) = insert r (𝒴          1 r) := by
          ext i; simp only [𝒸             , 𝒥                ]; omega
        rw [hsplit, 𝓊                 (by simp)] at hsum1
        have hrest_ge : ∑ i ∈ 𝒴          1 r, 1 ≤ ∑ i ∈ 𝒴          1 r, shapePart shape i :=
          𝒶                 (fun i hi => shapePart_pos_of_lt_card shape (by
            rw [𝒸             ] at hi; dsimp [ℓ] at hℓ_eq; omega))
        rw [𝓛               , 𝓯           , smul_eq_mul, mul_one] at hrest_ge
        omega
      let ir : Fin n := ⟨r, by omega⟩
      have hβr : beta shape ir = n - r := by
        unfold beta; dsimp [ir]; rw [hsp_r]; omega
      rw [𝒾               ]
      exact ⟨by omega, 𝒦.mpr                ⟨ir, 𝒳               _, hβr⟩⟩
  exact ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, hmax_r, hlow, hexcess, hor⟩

/-- Part 2a: `shortLocal` for `0 < rowDefect shape ≤ d`. -/
lemma part2_shortLocal {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ n / 4) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ d)
    (p q : n.Partition) (hagree : ∀ k ≤ d, p.parts.count k = q.parts.count k) :
    myEntry shape p = myEntry shape q := by
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, _, hlow, _, _⟩ :=
    betaRest_props hn shape hr_pos (hr_le.trans hd)
  let r := n - shape.parts.sup
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  have hfilter_eq : p.parts.filter (· ≤ d) = q.parts.filter (· ≤ d) := by
    ext k
    simp only [𝓗                    ]
    by_cases hkd : k ≤ d
    · rw [if_pos hkd, if_pos hkd, hagree k hkd]
    · rw [if_neg hkd, if_neg hkd]
  have hformula : ∀ t : n.Partition,
      let small := t.parts.filter (· ≤ d)
      let big := t.parts.filter (fun k => ¬ k ≤ d)
      myEntry shape t =
        if small.sum = n then betaCoeff n (insert l₀ B_rest) (small.map (psum n)).prod
        else if n - small.sum ≤ l₀ ∧ l₀ - (n - small.sum) ∉ B_rest then
          (-1 : ℤ) ^ ((B_rest.filter (fun b => l₀ - (n - small.sum) < b ∧ b < l₀)).card) *
            betaCoeff n (insert (l₀ - (n - small.sum)) B_rest) (small.map (psum n)).prod
        else 0 := by
    intro t small big
    unfold myEntry
    have hsplit : t.parts = small + big := (𝓶                       (· ≤ d) t.parts).symm
    have hsum_eq : small.sum + big.sum = n := by
      have := congrArg 𝔃            hsplit
      rw [𝔊               , t.parts_sum] at this
      exact this.symm
    have hbig_gt : ∀ k ∈ big, r < k := by
      intro k hk
      have hnot := (𝓋.mp                   hk).2
      omega
    rw [← hins, hsplit, 𝓵               , 𝓱                ,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm]
    have hbig0_iff : big = 0 ↔ small.sum = n := by
      constructor
      · intro h; simp [h] at hsum_eq; exact hsum_eq
      · intro h
        by_contra hne
        obtain ⟨k, hk⟩ := 𝓦                              hne
        have hk_pos : 0 < k := t.parts_pos (𝓋.mp                   hk).1
        have hle := 𝓌                      (fun x _ => 𝒲           x) k hk
        omega
    have hbig_sum : big.sum = n - small.sum := by omega
    by_cases h0 : big = 0
    · rw [if_pos h0, if_pos (hbig0_iff.mp h0)]
    · rw [if_neg h0, if_neg (mt hbig0_iff.mpr h0), hbig_sum]
  rw [hformula p, hformula q, hfilter_eq]

/-- Part 2c: existence of `b ≤ 1` such that `rough d b p → myEntry shape p = 0`. -/
lemma part2_rough {n d : ℕ} (hn : 4 ≤ n) (hd : d ≤ n / 4) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup) (hr_le : n - shape.parts.sup ≤ d) :
    ∃ b ≤ 1, ∀ p : n.Partition,
      (p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0) →
      myEntry shape p = 0 := by
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, _, hlow, _, hor⟩ :=
    betaRest_props hn shape hr_pos (hr_le.trans hd)
  let r := n - shape.parts.sup
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  have hrough_eval : ∀ (b : ℕ) (p : n.Partition), b ≤ 1 →
      (p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0) →
      n - 1 - r + b ∈ B_rest → myEntry shape p = 0 := by
    intro b p hb ⟨hc1, hc2⟩ hmem
    unfold myEntry
    let small := p.parts.filter (· ≤ d)
    let big := p.parts.filter (fun k => ¬ k ≤ d)
    have hsplit : p.parts = small + big := (𝓶                       (· ≤ d) p.parts).symm
    have hsmall_eq : small = 𝓠                  b 1 := by
      ext k
      rw [𝓗                    , 𝔛                       ]
      by_cases hk1 : k = 1
      · subst hk1
        by_cases h1d : 1 ≤ d
        · simp [h1d, hc1]
        · omega
      · rw [if_neg (Ne.symm hk1)]
        by_cases hkd : k ≤ d
        · rw [if_pos hkd]
          by_cases hk0 : k = 0
          · subst hk0; exact 𝔟.mpr                      (fun h => 𝓉             0 (p.parts_pos h))
          · exact hc2 k (by omega) hkd
        · rw [if_neg hkd]
    have hsmall_sum : small.sum = b := by rw [hsmall_eq]; simp
    have hbig_sum : big.sum = n - b := by
      have := congrArg 𝔃            hsplit
      rw [𝔊               , p.parts_sum, hsmall_sum] at this
      omega
    have hbig_ne : big ≠ 0 := by intro h0; simp [h0] at hbig_sum; omega
    have hbig_gt : ∀ k ∈ big, r < k := fun k hk => by
      have := (𝓋.mp                   hk).2; omega
    rw [← hins, hsplit, 𝓵               , 𝓱                ,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm,
        if_neg hbig_ne, hbig_sum]
    have htarget : l₀ - (n - b) = n - 1 - r + b := by omega
    rw [htarget]
    rw [if_neg (fun hc => hc.2 hmem)]
  rcases hor with h0 | h1
  · exact ⟨0, by omega, fun p hp => hrough_eval 0 p (by omega) hp (by rw [add_zero]; exact h0)⟩
  · exact ⟨1, by omega, fun p hp => hrough_eval 1 p (by omega) hp (by
      rw [show n - 1 - r + 1 = n - r by omega]; exact h1)⟩

/-- Number of Standard Young Tableaux of beta-set `S` (size `n`), defined recursively on `excess n S`. -/
def sytCount (n : ℕ) (S : Finset ℕ) : ℕ :=
  if hS : S.card = n then
    if h0 : excess n S = 0 then 1
    else ∑ a ∈ (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S)).attach,
      have : excess n (insert (a.1 - 1) (S.erase a.1)) < excess n S := by
        have hm := 𝒞.mp                 a.2
        have heq := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
        omega
      sytCount n (insert (a.1 - 1) (S.erase a.1))
  else 0
termination_by excess n S

lemma sytCount_eq_one_of_zero {n : ℕ} {S : Finset ℕ} (hS : S.card = n) (h0 : excess n S = 0) :
    sytCount n S = 1 := by
  rw [sytCount, dif_pos hS, dif_pos h0]

lemma sytCount_eq_sum {n : ℕ} {S : Finset ℕ} (hS : S.card = n) (h0 : excess n S ≠ 0) :
    sytCount n S = ∑ a ∈ S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S),
      sytCount n (insert (a - 1) (S.erase a)) := by
  rw [sytCount, dif_pos hS, dif_neg h0]
  rw [𝔴                 (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S))
    (fun a => sytCount n (insert (a - 1) (S.erase a)))]

lemma betaCoeff_pow_psum_one {n : ℕ} (q : ℕ) :
    ∀ S : Finset ℕ, S.card = n → excess n S = q →
      betaCoeff n S ((psum n 1) ^ q) = (sytCount n S : ℤ) := by
  induction q with
  | zero =>
    intro S hS h0
    rw [pow_zero, betaCoeff_one S hS, sytCount_eq_one_of_zero hS h0,
        if_pos ((excess_eq_zero_iff S hS).mp h0)]
    rfl
  | succ q ih =>
    intro S hS hq
    rw [pow_succ, betaCoeff_mul_psum S hS (by
      have : (psum n 1) ^ q = ((𝓠                  q 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _) (by decide : 0 < 1)]
    rw [sytCount_eq_sum hS (by omega), 𝔪           ]
    apply 𝒵                rfl
    intro a ha
    have hm := 𝒞.mp                 ha
    have hmid : (S.filter (fun b => a - 1 < b ∧ b < a)).card = 0 := by
      rw [𝓪                  , 𝓆                         ]
      intro b _; omega
    rw [hmid, pow_zero, one_mul]
    have hS' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hS
    have hex' := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
    exact ih _ hS' (by omega)

lemma sytCount_pos {n : ℕ} (q : ℕ) :
    ∀ S : Finset ℕ, S.card = n → excess n S = q → 0 < sytCount n S := by
  induction q with
  | zero =>
    intro S hS h0
    rw [sytCount_eq_one_of_zero hS h0]; decide
  | succ q ih =>
    intro S hS hq
    rw [sytCount_eq_sum hS (by omega)]
    -- Since S ≠ range n, there is a minimal element in S \ range n (or any a ∈ S with a ≥ 1, a - 1 ∉ S)
    have hne : S ≠ 𝒜            n := fun h => by
      have := (excess_eq_zero_iff S hS).mpr h; omega
    have hne_diff : (𝒜            n \ S).Nonempty := by
      by_contra hempty
      rw [𝔎                               , 𝖆                               ] at hempty
      exact hne (𝓖                              hempty (by rw [𝒷                , hS])).symm
    -- Take the smallest element m ∈ S with m > min(range n \ S)
    let y := (𝒜            n \ S).min' hne_diff
    have hy_mem : y ∈ 𝒜            n \ S := 𝔗               _ _
    have hy_nm : y ∉ S := (𝓜.mp                hy_mem).2
    have hgt_ne : (S.filter (fun x => y < x)).Nonempty := by
      by_contra hempty
      rw [𝔎                               , 𝓆                         ] at hempty
      have hsub : S ⊆ 𝒜            y := by
        intro x hx
        rw [𝒢               ]
        have hnot := hempty hx
        have hne_xy : x ≠ y := fun e => hy_nm (e ▸ hx)
        omega
      have hc := 𝒽                   hsub
      rw [𝒷                , hS] at hc
      have hylt : y < n := 𝒢.mp                (𝓜.mp                hy_mem).1
      omega
    let a := (S.filter (fun x => y < x)).min' hgt_ne
    have ha_f : a ∈ S.filter (fun x => y < x) := 𝔗               _ _
    have haS : a ∈ S := (𝒞.mp                 ha_f).1
    have hay : y < a := (𝒞.mp                 ha_f).2
    have ha_nm : a - 1 ∉ S := by
      intro hmem
      by_cases h1 : a - 1 = y
      · exact hy_nm (h1 ▸ hmem)
      · have hle := 𝔚              (S.filter (fun x => y < x)) (a - 1)
          (𝒞.mpr                 ⟨hmem, by omega⟩)
        omega
    have ha_good : a ∈ S.filter (fun x => 1 ≤ x ∧ x - 1 ∉ S) :=
      𝒞.mpr                 ⟨haS, by omega, ha_nm⟩
    have hS' := (card_insert_erase_sub haS (by decide : 0 < 1) ha_nm).trans hS
    have hex' := excess_insert_erase_sub hS haS (by decide : 0 < 1) (by omega) ha_nm
    have hpos_a := ih _ hS' (by omega)
    exact lt_of_lt_of_le hpos_a
      (𝓨                    (f := fun x => sytCount n (insert (x - 1) (S.erase x)))
        (fun _ _ => 𝒲           _) ha_good)

/-- Valid single-box removal paths of length `k` starting from `S`. -/
def sytPaths (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 =>
    (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S)).biUnion
      (fun a => (sytPaths (insert (a - 1) (S.erase a)) k).image (List.cons a))

/-- Applying a sequence of single-box decrements to `S`. -/
def applyPath (S : Finset ℕ) : List ℕ → Finset ℕ
  | [] => S
  | a :: rest => applyPath (insert (a - 1) (S.erase a)) rest

lemma applyPath_append (S : Finset ℕ) (p q : List ℕ) :
    applyPath S (p ++ q) = applyPath (applyPath S p) q := by
  induction p generalizing S with
  | nil => rfl
  | cons a rest ih => exact ih _

lemma sytPaths_append {S : Finset ℕ} {k₁ k₂ : ℕ} {p q : List ℕ}
    (hp : p ∈ sytPaths S k₁) (hq : q ∈ sytPaths (applyPath S p) k₂) :
    p ++ q ∈ sytPaths S (k₁ + k₂) := by
  induction k₁ generalizing S p with
  | zero =>
    simp only [sytPaths, 𝓅                   ] at hp
    subst hp
    simpa [applyPath] using hq
  | succ k₁ ih =>
    simp only [sytPaths, 𝔅                 , 𝒦               ] at hp
    obtain ⟨a, ha, p', hp', rfl⟩ := hp
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, ď               ]
    simp only [sytPaths, 𝔅                 , 𝒦               ]
    exact ⟨a, ha, p' ++ q, ih hp' hq, rfl⟩

lemma sytCount_eq_sum_paths {n : ℕ} (k : ℕ) :
    ∀ S : Finset ℕ, S.card = n → k ≤ excess n S →
      sytCount n S = ∑ p ∈ sytPaths S k, sytCount n (applyPath S p) := by
  induction k with
  | zero =>
    intro S _ _
    simp [sytPaths, applyPath]
  | succ k ih =>
    intro S hS hk
    rw [sytCount_eq_sum hS (by omega), sytPaths, 𝖅                 ]
    · apply 𝒵                rfl
      intro a ha
      have hm := 𝒞.mp                 ha
      have hS' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hS
      have hex' := excess_insert_erase_sub hS hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
      rw [𝓧                (fun _ _ _ _ h => (List.cons.inj h).2)]
      exact ih _ hS' (by omega)
    · intro a _ b _ hab
      dsimp only [𝕯             ]
      rw [𝓚                   ]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := 𝒦.mp                hp1
      obtain ⟨_, _, heq⟩ := 𝒦.mp                hp2
      exact hab (List.cons.inj heq).1.symm

/-- Decrementing a single element `c` step-by-step down to `b` (`c > b`), when `(b, c) ∩ S = ∅`. -/
def downPath (c : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => c :: downPath (c - 1) d

lemma downPath_spec (d : ℕ) :
    ∀ (S : Finset ℕ) (c : ℕ), c ∈ S → d ≤ c →
      (∀ x, c - d ≤ x → x < c → x ∉ S) →
      downPath c d ∈ sytPaths S d ∧
      applyPath S (downPath c d) = insert (c - d) (S.erase c) := by
  induction d with
  | zero =>
    intro S c hc _ _
    simp [downPath, sytPaths, applyPath, 𝔭                   hc]
  | succ d ih =>
    intro S c hc hle hfree
    have hcm1 : c - 1 ∉ S := hfree (c - 1) (by omega) (by omega)
    set S₁ := insert (c - 1) (S.erase c)
    have hstep : c ∈ S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S) :=
      𝒞.mpr                 ⟨hc, by omega, hcm1⟩
    have hih := ih S₁ (c - 1) (𝓺                      _ _) (by omega) (fun x hx1 hx2 hmem => by
      rcases 𝒥.mp                 hmem with rfl | hmem'
      · omega
      · exact hfree x (by omega) (by omega) (𝒻                       hmem'))
    constructor
    · simp only [downPath, sytPaths, 𝔅                 , 𝒦               ]
      exact ⟨c, hstep, downPath (c - 1) d, hih.1, rfl⟩
    · simp only [downPath, applyPath]
      rw [hih.2]
      have her : S₁.erase (c - 1) = S.erase c :=
        𝓒                   (fun h => hcm1 (𝒻                       h))
      rw [her, show c - 1 - d = c - (d + 1) by omega]

/-- Existence of a valid `k`-step single-box removal path realizing any `k`-rim hook `a ↦ a - k`. -/
lemma exists_hookPath (k : ℕ) :
    ∀ (S : Finset ℕ) (a : ℕ), a ∈ S → k ≤ a → a - k ∉ S →
      ∃ p ∈ sytPaths S k, applyPath S p = insert (a - k) (S.erase a) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S a ha hka hnm
    by_cases hk0 : k = 0
    · subst hk0; exact absurd (by simpa using ha) hnm
    let b := a - k
    have hgt_ne : (S.filter (fun x => b < x)).Nonempty :=
      ⟨a, 𝒞.mpr                 ⟨ha, by dsimp [b]; omega⟩⟩
    let c := (S.filter (fun x => b < x)).min' hgt_ne
    have hc_f : c ∈ S.filter (fun x => b < x) := 𝔗               _ _
    have hcS : c ∈ S := (𝒞.mp                 hc_f).1
    have hcb : b < c := (𝒞.mp                 hc_f).2
    have hca : c ≤ a := 𝔚              _ a (𝒞.mpr                 ⟨ha, by dsimp [b]; omega⟩)
    have hfree : ∀ x, b ≤ x → x < c → x ∉ S := by
      intro x hxb hxc hxS
      by_cases hxeq : x = b
      · rw [hxeq] at hxS; exact hnm hxS
      · have hle := 𝔚              (S.filter (fun y => b < y)) x
          (𝒞.mpr                 ⟨hxS, by omega⟩)
        omega
    have hd1 := downPath_spec (c - b) S c hcS (by omega)
      (fun x hx1 hx2 => hfree x (by omega) hx2)
    have hcb_eq : c - (c - b) = b := by omega
    rw [hcb_eq] at hd1
    by_cases heq : c = a
    · have hlen : c - b = k := by dsimp [b]; omega
      rw [hlen, heq] at hd1
      exact ⟨downPath a k, hd1.1, hd1.2⟩
    · set S₁ := insert b (S.erase c)
      have haS₁ : a ∈ S₁ := 𝓢                        (𝒾.mpr                ⟨Ne.symm heq, ha⟩)
      have hc_nm₁ : c ∉ S₁ := by
        rw [𝒥                ]; rintro (h | h)
        · omega
        · exact (𝒾.mp                h).1 rfl
      have hlt : a - c < k := by omega
      obtain ⟨q, hq_mem, hq_app⟩ := ih (a - c) hlt S₁ a haS₁ (by omega)
        (by rw [show a - (a - c) = c by omega]; exact hc_nm₁)
      refine ⟨downPath c (c - b) ++ q, ?_, ?_⟩
      · have hlen : (c - b) + (a - c) = k := by omega
        rw [← hlen]
        exact sytPaths_append hd1.1 (by rwa [hd1.2])
      · rw [applyPath_append, hd1.2, hq_app, show a - (a - c) = c by omega]
        ext x
        simp only [S₁, 𝒥                , 𝒾               ]
        constructor
        · rintro (rfl | ⟨hxa, rfl | ⟨hxc, hxS⟩⟩)
          · exact Or.inr ⟨heq, hcS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxa, hxS⟩
        · rintro (rfl | ⟨hxa, hxS⟩)
          · exact Or.inr ⟨by omega, Or.inl rfl⟩
          · by_cases hxc : x = c
            · exact Or.inl hxc
            · exact Or.inr ⟨hxa, Or.inr ⟨hxc, hxS⟩⟩

/-- Key hook-path inequality: the sum of `sytCount` over all `k`-rim hook removals from `S`
is bounded above by `sytCount n S`. -/
lemma sytCount_hook_sum_le {n : ℕ} (S : Finset ℕ) (hS : S.card = n) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ S.filter (fun a => k ≤ a ∧ a - k ∉ S),
      sytCount n (insert (a - k) (S.erase a)) ≤ sytCount n S := by
  by_cases hfilt_empty : (S.filter (fun a => k ≤ a ∧ a - k ∉ S)) = ∅
  · rw [hfilt_empty, 𝓔               ]; exact 𝒲           _
  have hne : (S.filter (fun a => k ≤ a ∧ a - k ∉ S)).Nonempty :=
    𝖏.mpr                            hfilt_empty
  obtain ⟨a₀, ha₀⟩ := hne
  have hm₀ := 𝒞.mp                 ha₀
  have hk_le_ex : k ≤ excess n S := by
    have := excess_insert_erase_sub hS hm₀.1 (by omega) hm₀.2.1 hm₀.2.2
    omega
  rw [sytCount_eq_sum_paths k S hS hk_le_ex]
  -- Choose one valid k-step path for each a ∈ filter; distinct a yield distinct paths!
  let F := S.filter (fun a => k ≤ a ∧ a - k ∉ S)
  have hex : ∀ a : {x // x ∈ F}, ∃ p ∈ sytPaths S k, applyPath S p = insert (a.1 - k) (S.erase a.1) := by
    rintro ⟨a, ha⟩
    have hm := 𝒞.mp                 ha
    exact exists_hookPath k S a hm.1 hm.2.1 hm.2.2
  choose φ hφ_mem hφ_app using hex
  have hφ_inj : 𝕱                  φ := by
    intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    have hm₁ := 𝒞.mp                 ha₁
    have hm₂ := 𝒞.mp                 ha₂
    have happ : insert (a₁ - k) (S.erase a₁) = insert (a₂ - k) (S.erase a₂) := by
      rw [← hφ_app ⟨a₁, ha₁⟩, ← hφ_app ⟨a₂, ha₂⟩, heq]
    have hnot : a₁ ∉ insert (a₂ - k) (S.erase a₂) := by
      rw [← happ, 𝒥                , 𝒾               ]
      rintro (h | ⟨hne, _⟩)
      · omega
      · exact hne rfl
    rw [𝒥                , 𝒾               ] at hnot
    push Not at hnot
    have h2 := hnot.2
    by_contra hne
    have hne' : a₁ ≠ a₂ := fun e => hne (Subtype.ext e)
    exact h2 hne' hm₁.1
  calc ∑ a ∈ F, sytCount n (insert (a - k) (S.erase a))
      = ∑ a ∈ F.attach, sytCount n (applyPath S (φ a)) := by
        rw [← 𝔴                 F (fun a => sytCount n (insert (a - k) (S.erase a)))]
        exact 𝒵                rfl (fun a _ => by rw [hφ_app a])
    _ = ∑ p ∈ F.attach.image φ, sytCount n (applyPath S p) := by
        rw [𝓧                (fun a _ b _ h => hφ_inj h)]
    _ ≤ ∑ p ∈ sytPaths S k, sytCount n (applyPath S p) := by
        apply 𝒰                                    
        · intro p hp
          obtain ⟨a, _, rfl⟩ := 𝒦.mp                hp
          exact hφ_mem a
        · intro _ _ _; exact 𝒲           _

/-! ### Module 4B: Pascal bounds on `sytCount`, `small₂` perturbation bounds, `typical` positivity, and `OMA.solution` -/

lemma excess_insert_gt {n : ℕ} {T : Finset ℕ} (hT : T.card = n - 1) (hn : 2 ≤ n)
    {L : ℕ} (hLT : ∀ x ∈ T, x < L) {q : ℕ} (hLu : L + excess (n - 1) T = n - 1 + q) :
    excess n (insert L T) = q := by
  have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
  have hleT := sum_range_le_sum T hT
  have hrange : (𝒜            n).sum id = (𝒜            (n - 1)).sum id + (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, 𝔦                    ]
    simp
  unfold excess at hLu ⊢
  rw [𝓊                 hLnm]
  change L + T.sum id - (𝒜            n).sum id = q
  omega

/-- Pascal upper bound for `sytCount` on `insert L T` when `L > max T`. -/
lemma sytCount_insert_le {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∀ (T : Finset ℕ), T.card = n - 1 → ∀ (L : ℕ), (∀ x ∈ T, x < L) →
      L + excess (n - 1) T = n - 1 + q →
      sytCount n (insert L T) ≤ 𝒯          q (excess (n - 1) T) * sytCount (n - 1) T := by
  induction q with
  | zero =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex0 : excess n (insert L T) = 0 := excess_insert_gt hT hn hLT hLu
    have hEq : insert L T = 𝒜            n := (excess_eq_zero_iff _ hcard).mp hex0
    have hL_ge : n - 1 ≤ L := by
      have hsub : T ⊆ 𝒜            L := fun x hx => 𝒢.mpr                (hLT x hx)
      have hc := 𝒽                   hsub
      rw [hT, 𝒷                ] at hc
      exact hc
    have hu0 : excess (n - 1) T = 0 := by omega
    rw [sytCount_eq_one_of_zero hcard hex0, hu0, 𝔀                    ,
        sytCount_eq_one_of_zero hT hu0, mul_one]
  | succ q ih =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex : excess n (insert L T) = q + 1 := excess_insert_gt hT hn hLT hLu
    rw [sytCount_eq_sum hcard (by omega)]
    set F := (insert L T).filter (fun a => 1 ≤ a ∧ a - 1 ∉ insert L T)
    set FT := T.filter (fun a => 1 ≤ a ∧ a - 1 ∉ T)
    have hF_split : F = (if 1 ≤ L ∧ L - 1 ∉ T then {L} else ∅) ∪ FT := by
      ext a
      simp only [F, FT, 𝓷               , 𝒞                , 𝒥                ]
      by_cases hLgood : 1 ≤ L ∧ L - 1 ∉ T
      · rw [if_pos hLgood, 𝓅                   ]
        constructor
        · rintro ⟨rfl | haT, h1, hnm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨haT, h1, fun h => hnm (Or.inr h)⟩
        · rintro (rfl | ⟨haT, h1, hnm⟩)
          · refine ⟨Or.inl rfl, hLgood.1, ?_⟩
            rintro (heq | hmem)
            · omega
            · exact hLgood.2 hmem
          · refine ⟨Or.inr haT, h1, ?_⟩
            rintro (heq | hmem)
            · have := hLT a haT; omega
            · exact hnm hmem
      · rw [if_neg hLgood]
        simp only [𝓩                  , false_or]
        constructor
        · rintro ⟨rfl | haT, h1, hnm⟩
          · exact absurd ⟨h1, fun h => hnm (Or.inr h)⟩ hLgood
          · exact ⟨haT, h1, fun h => hnm (Or.inr h)⟩
        · rintro ⟨haT, h1, hnm⟩
          refine ⟨Or.inr haT, h1, ?_⟩
          rintro (heq | hmem)
          · have := hLT a haT; omega
          · exact hnm hmem
    have hdisj : Disjoint (if 1 ≤ L ∧ L - 1 ∉ T then ({L} : Finset ℕ) else ∅) FT := by
      rw [𝓚                   ]
      intro a ha1 ha2
      split_ifs at ha1 with hLgood
      · rw [𝓅                   ] at ha1; subst ha1
        exact hLnm (𝒞.mp                 ha2).1
      · exact absurd ha1 (𝓩                   _)
    rw [hF_split, 𝔒                hdisj]
    have hL_bound : (∑ a ∈ (if 1 ≤ L ∧ L - 1 ∉ T then ({L} : Finset ℕ) else ∅),
        sytCount n (insert (a - 1) ((insert L T).erase a))) ≤
        𝒯          q (excess (n - 1) T) * sytCount (n - 1) T := by
      split_ifs with hLgood
      · rw [𝓿                   , 𝓒                   hLnm]
        apply ih T hT (L - 1)
        · intro x hx
          have h1 := hLT x hx
          have hne : x ≠ L - 1 := fun e => hLgood.2 (e ▸ hx)
          omega
        · omega
      · rw [𝓔               ]; exact 𝒲           _
    set u := excess (n - 1) T
    cases hu : u with
    | zero =>
      have hFT_empty : FT = ∅ := by
        have hTeq : T = 𝒜            (n - 1) := (excess_eq_zero_iff T hT).mp hu
        ext a; simp only [FT, hTeq, 𝒞                , 𝒢               , 𝓩                  , iff_false]
        omega
      rw [hFT_empty, 𝓔               , add_zero]
      simpa [hu] using hL_bound
    | succ u' =>
      have hFT_bound : (∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a))) ≤
          𝒯          q u' * sytCount (n - 1) T := by
        have hstep : ∀ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) ≤
            𝒯          q u' * sytCount (n - 1) (insert (a - 1) (T.erase a)) := by
          intro a ha
          have hm := 𝒞.mp                 ha
          have haL : a ≠ L := (hLT a hm.1).ne
          have hset : insert (a - 1) ((insert L T).erase a) =
              insert L (insert (a - 1) (T.erase a)) := by
            ext x; simp only [𝒥                , 𝒾               ]
            constructor
            · rintro (rfl | ⟨hxa, rfl | hxT⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
            · rintro (rfl | rfl | ⟨hxa, hxT⟩)
              · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxa, Or.inr hxT⟩
          rw [hset]
          have hT' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hT
          have hex' := excess_insert_erase_sub hT hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
          have hu' : excess (n - 1) (insert (a - 1) (T.erase a)) = u' := by omega
          rw [← hu']
          apply ih _ hT' L
          · intro x hx
            rcases 𝒥.mp                 hx with rfl | hx'
            · have := hLT a hm.1; omega
            · exact hLT x (𝒻                       hx')
          · omega
        calc ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a))
            ≤ ∑ a ∈ FT, 𝒯          q u' * sytCount (n - 1) (insert (a - 1) (T.erase a)) :=
              𝒶                 hstep
          _ = 𝒯          q u' * ∑ a ∈ FT, sytCount (n - 1) (insert (a - 1) (T.erase a)) :=
              (𝓓              _ _ _).symm
          _ = 𝒯          q u' * sytCount (n - 1) T := by
              rw [sytCount_eq_sum hT (by omega)]
      calc _ ≤ 𝒯          q (u' + 1) * sytCount (n - 1) T + 𝒯          q u' * sytCount (n - 1) T :=
              𝕌              (by simpa [u, hu] using hL_bound) hFT_bound
        _ = (𝒯          q u' + 𝒯          q (u' + 1)) * sytCount (n - 1) T := by ring
        _ = 𝒯          (q + 1) (u' + 1) * sytCount (n - 1) T := by rw [𝔂                   ]

/-- Pascal lower bound for `sytCount` on `insert L T` when `L > max T`. -/
lemma sytCount_insert_ge {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    ∀ (T : Finset ℕ), T.card = n - 1 → ∀ (L : ℕ), (∀ x ∈ T, x < L) →
      L + excess (n - 1) T = n - 1 + q →
      𝒯          (q - excess (n - 1) T - 1) (excess (n - 1) T) * sytCount (n - 1) T ≤
        sytCount n (insert L T) := by
  induction q with
  | zero =>
    intro T hT L hLT hLu
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex0 : excess n (insert L T) = 0 := excess_insert_gt hT hn hLT hLu
    have hEq : insert L T = 𝒜            n := (excess_eq_zero_iff _ hcard).mp hex0
    have hL_ge : n - 1 ≤ L := by
      have hsub : T ⊆ 𝒜            L := fun x hx => 𝒢.mpr                (hLT x hx)
      have hc := 𝒽                   hsub
      rw [hT, 𝒷                ] at hc
      exact hc
    have hu0 : excess (n - 1) T = 0 := by omega
    rw [sytCount_eq_one_of_zero hcard hex0, hu0, 𝔀                    ,
        sytCount_eq_one_of_zero hT hu0, mul_one]
  | succ q ih =>
    intro T hT L hLT hLu
    set u := excess (n - 1) T
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex : excess n (insert L T) = q + 1 := excess_insert_gt hT hn hLT hLu
    by_cases hsmall : q + 1 - u - 1 < u
    · rw [𝔥                        hsmall, zero_mul]; exact 𝒲           _
    cases hu : u with
    | zero =>
      rw [𝔀                    , sytCount_eq_one_of_zero hT hu, mul_one]
      exact sytCount_pos (q + 1) _ hcard hex
    | succ u' =>
      have hq_ge : 2 * (u' + 1) ≤ q := by omega
      have hTmax : ∀ x ∈ T, x ≤ n - 2 + (u' + 1) := fun x hx => by
        have := mem_le_excess_add hT hx
        have : excess (n - 1) T = u' + 1 := hu
        omega
      have hLge : n + (u' + 1) ≤ L := by omega
      have hLm1_gt : ∀ x ∈ T, x < L - 1 := fun x hx => by have := hTmax x hx; omega
      have hLm1_nm : L - 1 ∉ T := fun h => 𝓉             (L - 1) (hLm1_gt (L - 1) h)
      rw [sytCount_eq_sum hcard (by omega)]
      set F := (insert L T).filter (fun a => 1 ≤ a ∧ a - 1 ∉ insert L T)
      set FT := T.filter (fun a => 1 ≤ a ∧ a - 1 ∉ T)
      have hL_in_F : L ∈ F := by
        rw [𝒞                ]
        refine ⟨𝓺                      L T, by omega, ?_⟩
        rw [𝒥                ]; rintro (h | h)
        · omega
        · exact hLm1_nm h
      have hFT_sub : FT ⊆ F := by
        intro a ha
        have hm := 𝒞.mp                 ha
        rw [𝒞                ]
        refine ⟨𝓢                        hm.1, hm.2.1, ?_⟩
        rw [𝒥                ]; rintro (h | h)
        · have := hLT a hm.1; omega
        · exact hm.2.2 h
      have hL_nm_FT : L ∉ FT := fun h => hLnm (𝒞.mp                 h).1
      have hsub_all : insert L FT ⊆ F := 𝖑.mpr                        ⟨hL_in_F, hFT_sub⟩
      have hsum_ge := 𝒰                                    
        (f := fun a => sytCount n (insert (a - 1) ((insert L T).erase a)))
        hsub_all (fun _ _ _ => 𝒲           _)
      rw [𝓊                 hL_nm_FT, 𝓒                   hLnm] at hsum_ge
      have hL_term : 𝒯          (q - (u' + 1) - 1) (u' + 1) * sytCount (n - 1) T ≤
          sytCount n (insert (L - 1) T) := by
        have := ih T hT (L - 1) hLm1_gt (by omega)
        rwa [show excess (n - 1) T = u' + 1 from hu] at this
      have hFT_term : 𝒯          (q - (u' + 1) - 1) u' * sytCount (n - 1) T ≤
          ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) := by
        rw [sytCount_eq_sum hT (by omega), 𝓓             ]
        apply 𝒶                
        intro a ha
        have hm := 𝒞.mp                 ha
        have haL : a ≠ L := (hLT a hm.1).ne
        have hset : insert (a - 1) ((insert L T).erase a) =
            insert L (insert (a - 1) (T.erase a)) := by
          ext x; simp only [𝒥                , 𝒾               ]
          constructor
          · rintro (rfl | ⟨hxa, rfl | hxT⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
          · rintro (rfl | rfl | ⟨hxa, hxT⟩)
            · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxa, Or.inr hxT⟩
        rw [hset]
        have hT' := (card_insert_erase_sub hm.1 (by decide : 0 < 1) hm.2.2).trans hT
        have hex' := excess_insert_erase_sub hT hm.1 (by decide : 0 < 1) hm.2.1 hm.2.2
        have hih := ih _ hT' L (fun x hx => by
          rcases 𝒥.mp                 hx with rfl | hx'
          · have := hLT a hm.1; omega
          · exact hLT x (𝒻                       hx')) (by omega)
        rw [show excess (n - 1) (insert (a - 1) (T.erase a)) = u' by omega] at hih
        exact le_trans (𝔁                    _ (Nat.choose_le_choose u' (by omega))) hih
      have hcomb : 𝒯          (q + 1 - (u' + 1) - 1) (u' + 1) * sytCount (n - 1) T ≤
          sytCount n (insert (L - 1) T) + ∑ a ∈ FT, sytCount n (insert (a - 1) ((insert L T).erase a)) := by
        have hqeq : q + 1 - (u' + 1) - 1 = (q - (u' + 1) - 1) + 1 := by omega
        rw [hqeq, 𝔂                   , add_mul, add_comm]
        exact 𝕌              hL_term hFT_term
      exact le_trans hcomb hsum_ge

/-- Exponential bound `exp (1 / 2) ≤ 2` and `exp (1 / 5) < 5 / 4`. -/
lemma exp_half_le_two : 𝓏        (1 / 2 : ℝ) ≤ 2 := by
  have h1 : 𝓏        1 < 4 := lt_trans 𝔶                  (by norm_num)
  have h2 : (𝓏        (1 / 2 : ℝ)) ^ 2 = 𝓏        1 := by
    rw [← 𝔔               ]; norm_num
  nlinarith [𝕍            (1 / 2 : ℝ)]

lemma exp_fifth_lt : 𝓏        (1 / 5 : ℝ) < 5 / 4 := by
  have h1 : 𝓏        1 < (5 / 4 : ℝ) ^ 5 := lt_trans 𝔶                  (by norm_num)
  have h2 : (𝓏        (1 / 5 : ℝ)) ^ 5 = 𝓏        1 := by
    rw [← 𝔔               ]; norm_num
  rw [← h2] at h1
  by_contra hge
  push Not at hge
  have hpow : (5 / 4 : ℝ) ^ 5 ≤ (𝓏        (1 / 5 : ℝ)) ^ 5 := by
    gcongr
  linarith

/-- Key binomial comparison lemma: `C(m₁, u) ≤ 2 * C(m₁ - r - 1, r) * (2 r / m₁)^(r - u)`. -/
lemma choose_ratio_le {m₁ r u : ℕ} (hr : 1 ≤ r) (hu : u ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁) :
    (𝒯          m₁ u : ℝ) ≤
      2 * (𝒯          (m₁ - r - 1) r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hdesc_add : ∀ a b c : ℕ, a.descFactorial (b + c) = a.descFactorial b * (a - b).descFactorial c := by
    intro a b c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [← add_assoc, 𝓘                     , 𝓘                     , ih]
      have hsub : a - (b + c) = a - b - c := by omega
      rw [hsub]; ring
  have hdesc_eq_nat : ∀ a k : ℕ, 𝒯          a k * k.factorial = a.descFactorial k := by
    intro a
    induction a with
    | zero => intro k; cases k <;> simp
    | succ a ih =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [𝔂                   , add_mul, 𝔏                 ]
        have h1 : 𝒯          a k * ((k + 1) * k.factorial) = (k + 1) * a.descFactorial k := by
          rw [← ih k]; ring
        have h2 : 𝒯          a (k + 1) * ((k + 1) * k.factorial) = a.descFactorial (k + 1) := by
          rw [← 𝔏                 ]; exact ih (k + 1)
        rw [h1, h2, 𝓘                     ]
        have h3 : (a + 1).descFactorial (k + 1) = (a + 1) * a.descFactorial k := by
          have := hdesc_add (a + 1) 1 k
          rw [Nat.descFactorial_one, 𝔐                 , show 1 + k = k + 1 by omega] at this
          exact this
        rw [h3]
        by_cases hka : k ≤ a
        · rw [← add_mul, show k + 1 + (a - k) = a + 1 by omega]
        · have hz : a.descFactorial k = 0 := by
            rw [← ih k, 𝔥                        (by omega), zero_mul]
          rw [hz]; simp
  have hdesc_eq : ∀ a k : ℕ, (𝒯          a k : ℝ) * (k.factorial : ℝ) = (a.descFactorial k : ℝ) := by
    intro a k
    exact_mod_cast hdesc_eq_nat a k
  have hfac_u : (0 : ℝ) < (u.factorial : ℝ) := by exact_mod_cast 𝕂                 u
  have hfac_r : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast 𝕂                 r
  -- Multiply both sides by u! * r! and reduce to descFactorial comparison
  suffices h : (m₁.descFactorial u : ℝ) * (r.factorial : ℝ) ≤
      2 * ((m₁ - r - 1).descFactorial r : ℝ) * (u.factorial : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) by
    have h1 := hdesc_eq m₁ u
    have h2 := hdesc_eq (m₁ - r - 1) r
    have h3 : (𝒯          m₁ u : ℝ) * (u.factorial : ℝ) * (r.factorial : ℝ) ≤
        2 * ((𝒯          (m₁ - r - 1) r : ℝ) * (r.factorial : ℝ)) * (u.factorial : ℝ) *
          ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
      rw [h1, h2]; exact h
    have hpos : (0 : ℝ) < (u.factorial : ℝ) * (r.factorial : ℝ) := mul_pos hfac_u hfac_r
    nlinarith
  -- Bound r! ≤ u! * r ^ (r - u)
  have hfac_ratio : (r.factorial : ℝ) ≤ (u.factorial : ℝ) * (r : ℝ) ^ (r - u) := by
    have hnat : r.factorial ≤ u.factorial * r ^ (r - u) := by
      have haux : ∀ d : ℕ, (u + d).factorial ≤ u.factorial * (u + d) ^ d := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, 𝔏                 , pow_succ]
          have hpow : (u + d) ^ d ≤ (u + d + 1) ^ d := 𝔈                   (by omega) d
          calc (u + d + 1) * (u + d).factorial
              ≤ (u + d + 1) * (u.factorial * (u + d) ^ d) := 𝓭                   _ ih
            _ ≤ (u + d + 1) * (u.factorial * (u + d + 1) ^ d) :=
                𝓭                   _ (𝓭                   _ hpow)
            _ = u.factorial * ((u + d + 1) ^ d * (u + d + 1)) := by ring
      simpa [show u + (r - u) = r by omega] using haux (r - u)
    exact_mod_cast hnat
  -- Split (m₁ - r - 1).descFactorial r = (m₁ - r - 1).descFactorial u * (m₁ - r - 1 - u).descFactorial (r - u)
  have hsplit_desc : (m₁ - r - 1).descFactorial r =
      (m₁ - r - 1).descFactorial u * (m₁ - r - 1 - u).descFactorial (r - u) := by
    have := hdesc_add (m₁ - r - 1) u (r - u)
    rwa [show u + (r - u) = r by omega] at this
  -- Lower bound the tail (m₁ - r - 1 - u).descFactorial (r - u) ≥ (m₁ / 2) ^ (r - u)
  have htail : ((m₁ : ℝ) / 2) ^ (r - u) ≤ ((m₁ - r - 1 - u).descFactorial (r - u) : ℝ) := by
    have haux : ∀ k a : ℕ, m₁ ≤ 2 * (a + 1 - k) → ((m₁ : ℝ) / 2) ^ k ≤ (a.descFactorial k : ℝ) := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha
        rw [𝓘                     , 𝔫           , pow_succ]
        have h1 : (m₁ : ℝ) / 2 ≤ ((a - k : ℕ) : ℝ) := by
          have : m₁ ≤ 2 * (a - k) := by omega
          have hcast : (m₁ : ℝ) ≤ 2 * ((a - k : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h2 := ih a (by omega)
        have hnonneg : (0 : ℝ) ≤ ((m₁ : ℝ) / 2) ^ k := by positivity
        nlinarith
    apply haux (r - u) (m₁ - r - 1 - u)
    omega
  -- Upper bound head ratio: m₁.descFactorial u ≤ 2 * (m₁ - r - 1).descFactorial u
  have hhead : (m₁.descFactorial u : ℝ) ≤ 2 * ((m₁ - r - 1).descFactorial u : ℝ) := by
    have hprod_eq : ∀ a k : ℕ, (a.descFactorial k : ℝ) = ∏ i ∈ 𝒜            k, ((a - i : ℕ) : ℝ) := by
      intro a k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [𝓘                     , 𝔫           , 𝖇                     , ih, mul_comm]
    rw [hprod_eq m₁ u, hprod_eq (m₁ - r - 1) u]
    have hstep : ∀ i ∈ 𝒜            u,
        ((m₁ - i : ℕ) : ℝ) ≤ 𝓏        (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ) := by
      intro i hi
      rw [𝒢               ] at hi
      have hden_pos : (0 : ℝ) < ((m₁ - r - 1 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₁ - r - 1 - i)
      have hden_ge : (m₁ : ℝ) / 2 ≤ ((m₁ - r - 1 - i : ℕ) : ℝ) := by
        have : m₁ ≤ 2 * (m₁ - r - 1 - i) := by omega
        have hcast : (m₁ : ℝ) ≤ 2 * ((m₁ - r - 1 - i : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hnum_eq : ((m₁ - i : ℕ) : ℝ) = ((m₁ - r - 1 - i : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m₁ - i = (m₁ - r - 1 - i) + (r + 1))
      have hexp : 1 + 4 * (r : ℝ) / (m₁ : ℝ) ≤ 𝓏        (4 * (r : ℝ) / (m₁ : ℝ)) := by
        linarith [𝔰                   (4 * (r : ℝ) / (m₁ : ℝ))]
      have hrr : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ 2 * r)
      have hbound : ((r + 1 : ℕ) : ℝ) ≤ (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ) := by
        have hmul : (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ : ℝ) / 2) = 2 * (r : ℝ) := by field_simp; ring
        have hnn : (0 : ℝ) ≤ 4 * (r : ℝ) / (m₁ : ℝ) := by positivity
        nlinarith
      rw [hnum_eq]
      nlinarith
    calc ∏ i ∈ 𝒜            u, ((m₁ - i : ℕ) : ℝ)
        ≤ ∏ i ∈ 𝒜            u, (𝓏        (4 * (r : ℝ) / (m₁ : ℝ)) * ((m₁ - r - 1 - i : ℕ) : ℝ)) :=
          𝖋                   (fun i _ => 𝓐               _) hstep
      _ = (𝓏        (4 * (r : ℝ) / (m₁ : ℝ))) ^ u * ∏ i ∈ 𝒜            u, ((m₁ - r - 1 - i : ℕ) : ℝ) := by
          rw [𝔢                      , 𝖌                , 𝒷                ]
      _ ≤ 2 * ∏ i ∈ 𝒜            u, ((m₁ - r - 1 - i : ℕ) : ℝ) := by
          have hexp_u : (𝓏        (4 * (r : ℝ) / (m₁ : ℝ))) ^ u ≤ 2 := by
            rw [← 𝔔               ]
            refine le_trans (𝕃.mpr               ?_) exp_half_le_two
            have h1 : (u : ℝ) * (4 * (r : ℝ)) ≤ 4 * (r : ℝ) ^ 2 := by
              have hu_le : (u : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu
              nlinarith
            have h2 : 8 * (r : ℝ) ^ 2 ≤ (m₁ : ℝ) := by exact_mod_cast hsq
            rw [mul_div_assoc', div_le_div_iff₀ hm₁_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          exact mul_le_mul_of_nonneg_right hexp_u (𝖉                  (fun _ _ => 𝓐               _))
  -- Combine hhead, htail, hfac_ratio!
  have hcancel : ((m₁ : ℝ) / 2) ^ (r - u) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) = (r : ℝ) ^ (r - u) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hhead_tail :
      (m₁.descFactorial u : ℝ) * (r : ℝ) ^ (r - u) ≤
      2 * ((m₁ - r - 1).descFactorial r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by
    rw [hsplit_desc, 𝔫           , ← hcancel]
    have hnn1 : (0 : ℝ) ≤ ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by positivity
    have hnn2 : (0 : ℝ) ≤ ((m₁ - r - 1).descFactorial u : ℝ) := 𝓐               _
    have hnn3 : (0 : ℝ) ≤ ((m₁ : ℝ) / 2) ^ (r - u) := by positivity
    calc (m₁.descFactorial u : ℝ) * (((m₁ : ℝ) / 2) ^ (r - u) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u))
        ≤ (2 * ((m₁ - r - 1).descFactorial u : ℝ)) *
            (((m₁ - r - 1 - u).descFactorial (r - u) : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u)) := by
          apply mul_le_mul hhead (mul_le_mul_of_nonneg_right htail hnn1) (mul_nonneg hnn3 hnn1)
            (mul_nonneg (by norm_num) hnn2)
      _ = 2 * (((m₁ - r - 1).descFactorial u : ℝ) * ((m₁ - r - 1 - u).descFactorial (r - u) : ℝ)) *
            ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by ring
  calc (m₁.descFactorial u : ℝ) * (r.factorial : ℝ)
      ≤ (m₁.descFactorial u : ℝ) * ((u.factorial : ℝ) * (r : ℝ) ^ (r - u)) :=
        mul_le_mul_of_nonneg_left hfac_ratio (𝓐               _)
    _ = (u.factorial : ℝ) * ((m₁.descFactorial u : ℝ) * (r : ℝ) ^ (r - u)) := by ring
    _ ≤ (u.factorial : ℝ) * (2 * ((m₁ - r - 1).descFactorial r : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u)) :=
        mul_le_mul_of_nonneg_left hhead_tail (𝓐               _)
    _ = 2 * ((m₁ - r - 1).descFactorial r : ℝ) * (u.factorial : ℝ) * ((2 * (r : ℝ)) / (m₁ : ℝ)) ^ (r - u) := by ring

/-- One-step `betaCoeff_mul_psum` split on `insert L T` when `L > max T + k`:
peeling `k` either decrements `L → L - k` (sign `+1`) or peels a `k`-hook from `T` (sign `±1`). -/
lemma betaCoeff_insert_mul_psum {n : ℕ} (hn : 2 ≤ n) {T : Finset ℕ} (hT : T.card = n - 1)
    {L k : ℕ} (hk : 0 < k) (hLgt : ∀ x ∈ T, x + k < L)
    {P : MvPolynomial (Fin n) ℤ} (hP : IsSymm P) :
    betaCoeff n (insert L T) (P * psum n k) =
      betaCoeff n (insert (L - k) T) P +
        ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          (-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) P := by
  have hLnm : L ∉ T := fun h => by have := hLgt L h; omega
  have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
  rw [betaCoeff_mul_psum (insert L T) hcard hP hk]
  have hL_in_f : L ∈ (insert L T).filter (fun a => k ≤ a ∧ a - k ∉ insert L T) := by
    rw [𝒞                ]
    have hL_ge : k ≤ L := by
      have hne : T.Nonempty := 𝔘.mp               (by omega)
      obtain ⟨x₀, hx₀⟩ := hne
      have := hLgt x₀ hx₀; omega
    refine ⟨𝓺                      L T, hL_ge, ?_⟩
    rw [𝒥                ]; rintro (h | h)
    · omega
    · have := hLgt (L - k) h; omega
  have hfilt : (insert L T).filter (fun a => k ≤ a ∧ a - k ∉ insert L T) =
      insert L (T.filter (fun a => k ≤ a ∧ a - k ∉ T)) := by
    ext a
    simp only [𝒞                , 𝒥                ]
    constructor
    · rintro ⟨rfl | haT, hka, hnm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨haT, hka, fun h => hnm (Or.inr h)⟩
    · rintro (rfl | ⟨haT, hka, hnm⟩)
      · simpa only [𝒞                , 𝒥                ] using hL_in_f
      · refine ⟨Or.inr haT, hka, ?_⟩
        rintro (heq | hmem)
        · have := hLgt a haT; omega
        · exact hnm hmem
  have hL_nm_f : L ∉ T.filter (fun a => k ≤ a ∧ a - k ∉ T) := fun h => hLnm (𝒞.mp                 h).1
  rw [hfilt, 𝓊                 hL_nm_f, 𝓒                   hLnm]
  have hmid_L : ((insert L T).filter (fun b => L - k < b ∧ b < L)).card = 0 := by
    rw [𝓪                  , 𝓆                         ]
    intro b hb
    rcases 𝒥.mp                 hb with rfl | hbT
    · omega
    · have := hLgt b hbT; omega
  rw [hmid_L, pow_zero, one_mul]
  congr 1
  apply 𝒵                rfl
  intro a ha
  have hm := 𝒞.mp                 ha
  have haL : a ≠ L := by have := hLgt a hm.1; omega
  have hmid_a : ((insert L T).filter (fun b => a - k < b ∧ b < a)).card =
      (T.filter (fun b => a - k < b ∧ b < a)).card := by
    congr 1; ext b; simp only [𝒞                , 𝒥                ]
    constructor
    · rintro ⟨rfl | hbT, h1, h2⟩
      · have := hLgt a hm.1; omega
      · exact ⟨hbT, h1, h2⟩
    · rintro ⟨hbT, h1, h2⟩; exact ⟨Or.inr hbT, h1, h2⟩
  have hset_a : insert (a - k) ((insert L T).erase a) = insert L (insert (a - k) (T.erase a)) := by
    ext x; simp only [𝒥                , 𝒾               ]
    constructor
    · rintro (rfl | ⟨hxa, rfl | hxT⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hxa, hxT⟩)
    · rintro (rfl | rfl | ⟨hxa, hxT⟩)
      · exact Or.inr ⟨haL.symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxa, Or.inr hxT⟩
  rw [hmid_a, hset_a]

/-- Induction 1 on `ms₂`: total magnitude bound for `betaCoeff` with `p_1^{m_1} * ∏_{k ∈ ms₂} p_k`. -/
lemma betaCoeff_small2_abs_le {n m₁ r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁)
    (ms₂ : Multiset ℕ) (hms₂ : ∀ k ∈ ms₂, 2 ≤ k) :
    ∀ T : Finset ℕ, T.card = n - 1 → excess (n - 1) T ≤ r →
      let u := excess (n - 1) T
      let L := n - 1 + m₁ + ms₂.sum - u
      let α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
      let B₀ : ℝ := 2 * (𝒯          (m₁ - r - 1) r : ℝ)
      |(betaCoeff n (insert L T) ((psum n 1) ^ m₁ * (ms₂.map (psum n)).prod) : ℝ)| ≤
        (ms₂.map (fun k => (1 : ℝ) + α ^ k)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
  induction ms₂ using 𝒹                     with
  | empty =>
    intro T hT hu u L α B₀
    simp only [𝓳                , 𝓫                 , mul_one, one_mul]
    have hLT : ∀ x ∈ T, x < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; omega
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex : excess n (insert L T) = m₁ := excess_insert_gt hT hn hLT (by dsimp [L, u]; omega)
    rw [betaCoeff_pow_psum_one m₁ (insert L T) hcard hex]
    have hcast : (((sytCount n (insert L T) : ℤ) : ℝ)) = (sytCount n (insert L T) : ℝ) := by simp
    rw [hcast, abs_of_nonneg (𝓐               _)]
    have hle1 : (sytCount n (insert L T) : ℝ) ≤ (𝒯          m₁ u : ℝ) * (sytCount (n - 1) T : ℝ) := by
      exact_mod_cast sytCount_insert_le hn m₁ T hT L hLT (by dsimp [L, u]; omega)
    have hle2 : (𝒯          m₁ u : ℝ) ≤ B₀ * α ^ (r - u) := choose_ratio_le hr hu hm₁ hsq
    exact le_trans hle1 (mul_le_mul_of_nonneg_right hle2 (𝓐               _))
  | cons k s ih =>
    intro T hT hu u L α B₀
    have hk2 : 2 ≤ k := hms₂ k (𝓂                      _ _)
    have hs2 : ∀ j ∈ s, 2 ≤ j := fun j hj => hms₂ j (𝓁                        hj)
    have hLgt : ∀ x ∈ T, x + k < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; simp only [𝒪                ]; omega
    have hmul : (psum n 1) ^ m₁ * ((k ::ₘ s).map (psum n)).prod =
        ((psum n 1) ^ m₁ * (s.map (psum n)).prod) * psum n k := by
      rw [𝒿                , 𝓃                 ]; ring
    have hsymm : IsSymm ((psum n 1) ^ m₁ * (s.map (psum n)).prod) := by
      apply isSymm_mul _ (isSymm_psum_prod n s)
      have : (psum n 1) ^ m₁ = ((𝓠                  m₁ 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _
    rw [hmul, betaCoeff_insert_mul_psum hn hT (by omega) hLgt hsymm]
    rw [𝕗           , 𝕒           ]
    have htri := abs_add_le
      (betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)
      (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
        (((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ))
    have hL_term : |(betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| ≤
        (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hLk : L - k = n - 1 + m₁ + s.sum - u := by dsimp [L]; simp only [𝒪                ]; omega
      rw [hLk]
      exact ih hs2 T hT hu
    have hT_term :
        |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)| ≤
        α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hprod_nn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
        apply 𝓻                   
        intro x hx
        obtain ⟨j, _, rfl⟩ := 𝓴.mp                hx
        dsimp [α]; positivity
      have hB₀_nn : (0 : ℝ) ≤ B₀ := by dsimp [B₀]; positivity
      have hα_nn : (0 : ℝ) ≤ α := by dsimp [α]; positivity
      by_cases hku : k ≤ u
      · calc |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
                  betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)|
            ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                |(betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| := by
              refine le_trans (𝔜                         _ _) (𝒶                 fun a _ => ?_)
              rw [𝕖           , abs_mul]
              have hsign : |(((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) : ℤ) : ℝ)| = 1 := by
                rw [𝕓           , 𝕕           , 𝕔           , abs_pow, abs_neg, abs_one, one_pow]
              rw [hsign, one_mul]
          _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) := by
              apply 𝒶                
              intro a ha
              have hm := 𝒞.mp                 ha
              have hT' := (card_insert_erase_sub hm.1 (by omega) hm.2.2).trans hT
              have hex' := excess_insert_erase_sub hT hm.1 (by omega) hm.2.1 hm.2.2
              have hu' : excess (n - 1) (insert (a - k) (T.erase a)) = u - k := by dsimp [u]; omega
              have hL_eq : L = n - 1 + m₁ + s.sum - (u - k) := by
                dsimp [L]; simp only [𝒪                ]; omega
              rw [hL_eq]
              have hih := ih hs2 (insert (a - k) (T.erase a)) hT' (by omega)
              dsimp only at hih
              rwa [hu'] at hih
          _ = (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T), (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ) := by
              rw [← 𝓓             ]
          _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) * (sytCount (n - 1) T : ℝ) := by
              have hhook : (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) ≤ (sytCount (n - 1) T : ℝ) := by
                rw [← 𝔪           ]
                exact_mod_cast sytCount_hook_sum_le T hT (by omega)
              exact mul_le_mul_of_nonneg_left hhook (by positivity)
          _ = α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
              have hexp : r - (u - k) = (r - u) + k := by omega
              rw [hexp, pow_add]
              ring
      · have hempty : T.filter (fun a => k ≤ a ∧ a - k ∉ T) = ∅ := by
          rw [𝓆                         ]
          intro a ha ⟨hka, hnm⟩
          have := excess_insert_erase_sub hT ha (by omega) hka hnm
          dsimp [u] at hku; omega
        rw [hempty, 𝓔               , abs_zero]
        positivity
    rw [𝒿                , 𝓃                 ]
    calc _ ≤ _ := htri
      _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) +
            α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) :=
          add_le_add hL_term hT_term
      _ = ((1 : ℝ) + α ^ k) * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) *
            (sytCount (n - 1) T : ℝ) := by ring

/-- Induction 2 on `ms₂`: error from the main `sytCount` term is bounded by `(∏ (1 + α^k) - 1) * B₀ * α^(r - u) * f_rest T`. -/
lemma betaCoeff_small2_err_le {n m₁ r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hm₁ : 4 * r + 4 ≤ m₁) (hsq : 8 * r ^ 2 ≤ m₁)
    (ms₂ : Multiset ℕ) (hms₂ : ∀ k ∈ ms₂, 2 ≤ k) :
    ∀ T : Finset ℕ, T.card = n - 1 → excess (n - 1) T ≤ r →
      let u := excess (n - 1) T
      let L := n - 1 + m₁ + ms₂.sum - u
      let α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
      let B₀ : ℝ := 2 * (𝒯          (m₁ - r - 1) r : ℝ)
      |(betaCoeff n (insert L T) ((psum n 1) ^ m₁ * (ms₂.map (psum n)).prod) : ℝ) -
        (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)| ≤
        ((ms₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
  induction ms₂ using 𝒹                     with
  | empty =>
    intro T hT hu u L α B₀
    simp only [𝓳                , 𝓫                 , mul_one, sub_self, zero_mul]
    have hLT : ∀ x ∈ T, x < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; omega
    have hLnm : L ∉ T := fun h => 𝓉             L (hLT L h)
    have hcard : (insert L T).card = n := by rw [𝒬                            hLnm, hT]; omega
    have hex : excess n (insert L T) = m₁ := excess_insert_gt hT hn hLT (by dsimp [L, u]; omega)
    rw [betaCoeff_pow_psum_one m₁ (insert L T) hcard hex]
    simp [L, u]
  | cons k s ih =>
    intro T hT hu u L α B₀
    have hk2 : 2 ≤ k := hms₂ k (𝓂                      _ _)
    have hs2 : ∀ j ∈ s, 2 ≤ j := fun j hj => hms₂ j (𝓁                        hj)
    have hLgt : ∀ x ∈ T, x + k < L := fun x hx => by
      have := mem_le_excess_add hT hx
      dsimp [L, u]; simp only [𝒪                ]; omega
    have hmul : (psum n 1) ^ m₁ * ((k ::ₘ s).map (psum n)).prod =
        ((psum n 1) ^ m₁ * (s.map (psum n)).prod) * psum n k := by
      rw [𝒿                , 𝓃                 ]; ring
    have hsymm : IsSymm ((psum n 1) ^ m₁ * (s.map (psum n)).prod) := by
      apply isSymm_mul _ (isSymm_psum_prod n s)
      have : (psum n 1) ^ m₁ = ((𝓠                  m₁ 1).map (psum n)).prod := by simp
      rw [this]; exact isSymm_psum_prod n _
    rw [hmul, betaCoeff_insert_mul_psum hn hT (by omega) hLgt hsymm, 𝕗           , 𝕒           ]
    have hrearr :
        (betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) +
          (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
            ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
              betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ) =
        ((betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)) +
        (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)) := by
      ring
    rw [hrearr]
    have htri := abs_add_le
      ((betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
        (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ))
      (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
        ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
          betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ))
    have hL_err :
        |(betaCoeff n (insert (L - k) T) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ) -
          (sytCount n (insert (n - 1 + m₁ - u) T) : ℝ)| ≤
        ((s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hLk : L - k = n - 1 + m₁ + s.sum - u := by dsimp [L]; simp only [𝒪                ]; omega
      rw [hLk]
      exact ih hs2 T hT hu
    have hT_abs :
        |∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
          ((((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) *
            betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod)) : ℤ) : ℝ)| ≤
        α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
      have hprod_nn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
        apply 𝓻                   
        intro x hx; obtain ⟨j, _, rfl⟩ := 𝓴.mp                hx; dsimp [α]; positivity
      have hB₀_nn : (0 : ℝ) ≤ B₀ := by dsimp [B₀]; positivity
      have hα_nn : (0 : ℝ) ≤ α := by dsimp [α]; positivity
      by_cases hku : k ≤ u
      · calc _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                |(betaCoeff n (insert L (insert (a - k) (T.erase a))) ((psum n 1) ^ m₁ * (s.map (psum n)).prod) : ℝ)| := by
              refine le_trans (𝔜                         _ _) (𝒶                 fun a _ => ?_)
              rw [𝕖           , abs_mul]
              have hsign : |(((-1 : ℤ) ^ ((T.filter (fun b => a - k < b ∧ b < a)).card) : ℤ) : ℝ)| = 1 := by
                rw [𝕓           , 𝕕           , 𝕔           , abs_pow, abs_neg, abs_one, one_pow]
              rw [hsign, one_mul]
          _ ≤ ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                ((s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) := by
              apply 𝒶                
              intro a ha
              have hm := 𝒞.mp                 ha
              have hT' := (card_insert_erase_sub hm.1 (by omega) hm.2.2).trans hT
              have hex' := excess_insert_erase_sub hT hm.1 (by omega) hm.2.1 hm.2.2
              have hu' : excess (n - 1) (insert (a - k) (T.erase a)) = u - k := by dsimp [u]; omega
              have hL_eq : L = n - 1 + m₁ + s.sum - (u - k) := by
                dsimp [L]; simp only [𝒪                ]; omega
              rw [hL_eq]
              have habs := betaCoeff_small2_abs_le hn hr hm₁ hsq s hs2 (insert (a - k) (T.erase a)) hT' (by omega)
              dsimp only at habs
              rwa [hu'] at habs
          _ = (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) *
                ∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T), (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ) := by
              rw [← 𝓓             ]
          _ ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - (u - k)) * (sytCount (n - 1) T : ℝ) := by
              have hhook : (∑ a ∈ T.filter (fun a => k ≤ a ∧ a - k ∉ T),
                  (sytCount (n - 1) (insert (a - k) (T.erase a)) : ℝ)) ≤ (sytCount (n - 1) T : ℝ) := by
                rw [← 𝔪           ]
                exact_mod_cast sytCount_hook_sum_le T hT (by omega)
              exact mul_le_mul_of_nonneg_left hhook (by positivity)
          _ = α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) := by
              have hexp : r - (u - k) = (r - u) + k := by omega
              rw [hexp, pow_add]; ring
      · have hempty : T.filter (fun a => k ≤ a ∧ a - k ∉ T) = ∅ := by
          rw [𝓆                         ]
          intro a ha ⟨hka, hnm⟩
          have := excess_insert_erase_sub hT ha (by omega) hka hnm
          dsimp [u] at hku; omega
        rw [hempty, 𝓔               , abs_zero]
        positivity
    rw [𝒿                , 𝓃                 ]
    calc _ ≤ _ := htri
      _ ≤ ((s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) +
            α ^ k * (s.map (fun j => (1 : ℝ) + α ^ j)).prod * B₀ * α ^ (r - u) * (sytCount (n - 1) T : ℝ) :=
          add_le_add hL_err hT_abs
      _ = (((1 : ℝ) + α ^ k) * (s.map (fun j => (1 : ℝ) + α ^ j)).prod - 1) * B₀ * α ^ (r - u) *
            (sytCount (n - 1) T : ℝ) := by ring

lemma multiset_prod_one_add_le_exp (s : Multiset ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (s.map (fun k => (1 : ℝ) + α ^ k)).prod ≤ 𝓏        ((s.map (fun k => α ^ k)).sum) := by
  induction s using 𝒹                     with
  | empty => simp
  | cons k s ih =>
    rw [𝒿                , 𝓃                 , 𝒿                , 𝒪                , 𝖜           ]
    have h1 : (1 : ℝ) + α ^ k ≤ 𝓏        (α ^ k) := by linarith [𝔰                   (α ^ k)]
    have hnn : (0 : ℝ) ≤ (s.map (fun j => (1 : ℝ) + α ^ j)).prod := by
      apply 𝓻                   
      intro x hx; obtain ⟨j, _, rfl⟩ := 𝓴.mp                hx; positivity
    exact mul_le_mul h1 ih hnn (le_of_lt (𝕍            _))

lemma multiset_sum_pow_le (s : Multiset ℕ) (d M : ℕ) (α : ℝ)
    (hs : ∀ k ∈ s, 2 ≤ k ∧ k ≤ d) (hcnt : ∀ k, 2 ≤ k → s.count k ≤ M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (s.map (fun k => α ^ k)).sum ≤ 2 * (M : ℝ) * α ^ 2 := by
  have hsum_eq : (s.map (fun k => α ^ k)).sum = ∑ k ∈ 𝓍          2 d, (s.count k : ℝ) * α ^ k := by
    have haux : ∀ t : Multiset ℕ, (∀ k ∈ t, 2 ≤ k ∧ k ≤ d) →
        (t.map (fun k => α ^ k)).sum = ∑ k ∈ 𝓍          2 d, (t.count k : ℝ) * α ^ k := by
      intro t ht
      induction t using 𝒹                     with
      | empty => simp
      | cons a t ih =>
        have ha := ht a (𝓂                      _ _)
        have ht' : ∀ k ∈ t, 2 ≤ k ∧ k ≤ d := fun k hk => ht k (𝓁                        hk)
        rw [𝒿                , 𝒪                , ih ht']
        have hstep : ∑ k ∈ 𝓍          2 d, ((a ::ₘ t).count k : ℝ) * α ^ k =
            ∑ k ∈ 𝓍          2 d, ((if k = a then (1 : ℝ) else 0) * α ^ k + (t.count k : ℝ) * α ^ k) := by
          apply 𝒵                rfl
          intro k _
          rw [𝕥                  ]
          by_cases hka : k = a
          · subst hka; simp; ring
          · simp [hka]
        have h1 : ∑ k ∈ 𝓍          2 d, (if k = a then (1 : ℝ) else 0) * α ^ k = α ^ a := by
          have hcongr : ∑ k ∈ 𝓍          2 d, (if k = a then (1 : ℝ) else 0) * α ^ k =
              ∑ k ∈ 𝓍          2 d, (if k = a then α ^ k else 0) :=
            𝒵                rfl (fun k _ => by split_ifs <;> simp)
          rw [hcongr, 𝖀                 , if_pos (𝓥.mpr              ha)]
        rw [hstep, 𝓹                     , h1]
    exact haux s hs
  rw [hsum_eq]
  calc ∑ k ∈ 𝓍          2 d, (s.count k : ℝ) * α ^ k
      ≤ ∑ k ∈ 𝓍          2 d, (M : ℝ) * α ^ k := by
        apply 𝒶                
        intro k hk
        have h2 := (𝓥.mp              hk).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt k h2) (by positivity)
    _ = (M : ℝ) * ∑ k ∈ 𝓍          2 d, α ^ k := (𝓓              _ _ _).symm
    _ ≤ (M : ℝ) * (2 * α ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (𝓐               _)
        have hgeom : ∀ m : ℕ, ∑ k ∈ 𝓍          2 m, α ^ k ≤ 2 * α ^ 2 := by
          intro m
          have hsub : ∑ k ∈ 𝓍          2 m, α ^ k =
              ∑ j ∈ 𝒜            (m - 1), α ^ (j + 2) := by
            by_cases hm : 2 ≤ m
            · refine 𝔸                (fun k => k - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
              · intro k hk; simp only [𝓥             , 𝒢               ] at hk ⊢; omega
              · intro j hj; simp only [𝓥             , 𝒢               ] at hj ⊢; omega
              · intro k hk; simp only [𝓥             ] at hk; omega
              · intro j _; omega
              · intro k hk; simp only [𝓥             ] at hk; rw [show k - 2 + 2 = k by omega]
            · have h1 : 𝓍          2 m = ∅ := 𝖛                   (by omega)
              have h2 : m - 1 = 0 ∨ m - 1 = 1 := by omega
              rw [h1, 𝓔               ]
              rcases h2 with h0 | h1'
              · rw [h0, 𝕽                    ]
              · -- Wait: for m = 1, m - 1 = 0! For m = 0, m - 1 = 0!
                omega
          rw [hsub]
          have hpull : ∑ j ∈ 𝒜            (m - 1), α ^ (j + 2) = α ^ 2 * ∑ j ∈ 𝒜            (m - 1), α ^ j := by
            rw [𝓓             ]
            apply 𝒵                rfl
            intro j _; rw [pow_add, mul_comm]
          rw [hpull]
          have hsum_le : ∑ j ∈ 𝒜            (m - 1), α ^ j ≤ 2 := by
            have hhalf : ∑ j ∈ 𝒜            (m - 1), α ^ j ≤ ∑ j ∈ 𝒜            (m - 1), (1 / 2 : ℝ) ^ j :=
              𝒶                 (fun j _ => pow_le_pow_left₀ hα0 hα1 j)
            have hgeom2 : ∀ t : ℕ, ∑ j ∈ 𝒜            t, (1 / 2 : ℝ) ^ j ≤ 2 := by
              intro t
              have hcl : (∑ j ∈ 𝒜            t, (1 / 2 : ℝ) ^ j) * (1 - 1 / 2) = 1 - (1 / 2 : ℝ) ^ t := by
                have := geom_sum_mul_neg (1 / 2 : ℝ) t
                linarith
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
              linarith
            exact le_trans hhalf (hgeom2 (m - 1))
          have hnn2 : (0 : ℝ) ≤ α ^ 2 := by positivity
          nlinarith
        exact hgeom d
    _ = 2 * (M : ℝ) * α ^ 2 := by ring

/-- Part 2b: positivity of `myEntry shape p` for `typical p` when `n ≥ 2 ^ 200000` and `0 < r ≤ cutoff n`. -/
lemma part2_typical {n : ℕ} (hn : 2 ^ 200000 ≤ n) (shape : n.Partition)
    (hr_pos : 0 < n - shape.parts.sup)
    (hr_le : n - shape.parts.sup ≤ 𝒩        (𝒩        n) / (𝔓        (n + 1) + 1))
    (p : n.Partition)
    (hm1_ge : 𝒩        n / 10 ≤ p.parts.count 1)
    (hmk_le : ∀ k ≥ 2, p.parts.count k ≤ 10 * 𝒩        n * (𝔓        (n + 1) + 1)) :
    0 < myEntry shape p := by
  set L_log := 𝔓        (n + 1) + 1
  set d := 𝒩        (𝒩        n) / L_log
  set r := n - shape.parts.sup
  set m₁ := p.parts.count 1
  set M := 10 * 𝒩        n * L_log
  have hL_ge : 200001 ≤ L_log := by
    have hlog : 200000 ≤ 𝔓        (n + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    dsimp [L_log]; omega
  have hsqrt_ge : 2 ^ 100000 ≤ 𝒩        n := by
    rw [𝕘          ]
    calc 2 ^ 100000 * 2 ^ 100000 = 2 ^ 200000 := by rw [← pow_add]
      _ ≤ n := hn
  have hsqrt_big : 1000000 ≤ 𝒩        n := by
    have hpow : 1000000 ≤ 2 ^ 100000 :=
      le_trans (by decide : 1000000 ≤ 2 ^ 20) (𝓑                    𝕆               (by decide : 20 ≤ 100000))
    exact hpow.trans hsqrt_ge
  have hn_ge4 : 4 ≤ n := by
    have : 4 ≤ 2 ^ 200000 := le_trans (by decide : 4 ≤ 2 ^ 2) (𝓑                    𝕆               (by decide : 2 ≤ 200000))
    exact this.trans hn
  -- Bounds relating d, r, √n, n, m₁
  have hd_mul_L : d * L_log ≤ 𝒩        (𝒩        n) := Nat.div_mul_le_self _ _
  have hssq : 𝒩        (𝒩        n) ^ 2 ≤ 𝒩        n := by
    simpa [sq] using 𝔙           (𝒩        n)
  have hsqn : 𝒩        n ^ 2 ≤ n := by
    simpa [sq] using 𝔙           n
  have hd_sq_L : d ^ 2 * L_log ^ 2 ≤ 𝒩        n := by
    calc d ^ 2 * L_log ^ 2 = (d * L_log) ^ 2 := by ring
      _ ≤ 𝒩        (𝒩        n) ^ 2 := 𝔈                   hd_mul_L 2
      _ ≤ 𝒩        n := hssq
  have hr_sq_L : r ^ 2 * L_log ^ 2 ≤ 𝒩        n :=
    le_trans (𝔁                    _ (𝔈                   hr_le 2)) hd_sq_L
  have hd_le_n4 : d ≤ n / 4 := by
    have h1 : d ≤ 𝒩        n := by
      have : d ≤ 𝒩        (𝒩        n) := 𝕊               _ _
      exact this.trans (𝕄                _)
    have h2 : 4 * 𝒩        n ≤ n :=
      (𝔁                    _ (by omega : 4 ≤ 𝒩        n)).trans (𝔙           n)
    omega
  have hm1_sq : 8 * r ^ 2 ≤ m₁ := by
    have h1 : 80 * r ^ 2 ≤ 𝒩        n := by
      have : 80 ≤ L_log ^ 2 := by nlinarith
      calc 80 * r ^ 2 = r ^ 2 * 80 := by ring
        _ ≤ r ^ 2 * L_log ^ 2 := 𝓭                   _ this
        _ ≤ 𝒩        n := hr_sq_L
    omega
  have hm1_lin : 4 * r + 4 ≤ m₁ := by
    have h1 : 4 * r + 4 ≤ 8 * r ^ 2 := by nlinarith
    omega
  have ⟨hl₀_eq, hl₀_nm, hins, hBcard, hμℓ, hmax, hmax_r, hlow, hexcess, _⟩ :=
    betaRest_props hn_ge4 shape hr_pos (hr_le.trans hd_le_n4)
  let l₀ := beta shape ⟨0, by omega⟩
  let B_rest := (betaSet shape).erase l₀
  -- Split p.parts into small (≤ d) and big (> d), then small = replicate m₁ 1 + small₂
  let small := p.parts.filter (· ≤ d)
  let big := p.parts.filter (fun k => ¬ k ≤ d)
  have hsplit : p.parts = small + big := (𝓶                       (· ≤ d) p.parts).symm
  have hsum_sb : small.sum + big.sum = n := by
    have := congrArg 𝔃            hsplit
    rw [𝔊               , p.parts_sum] at this
    exact this.symm
  have hd_ge1 : 1 ≤ d := by omega
  let small₂ := small.filter (2 ≤ ·)
  have hsmall_decomp : small = 𝓠                  m₁ 1 + small₂ := by
    ext k
    rw [𝕦                 , 𝔛                       , 𝓗                    , 𝓗                    ]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, show ¬ (2 ≤ (1 : ℕ)) by decide, add_zero, hd_ge1]
      rfl
    · rw [if_neg (Ne.symm hk1), zero_add]
      by_cases hk2 : 2 ≤ k
      · rw [if_pos hk2, 𝓗                    ]
      · rw [if_neg hk2]
        have hk0 : k = 0 := by omega
        subst hk0
        rw [if_pos (𝒲           _)]
        exact 𝔟.mpr                      (fun h => 𝓉             0 (p.parts_pos h))
  have hsmall_sum : small.sum = m₁ + small₂.sum := by
    have := congrArg 𝔃            hsmall_decomp
    simpa using this
  have hbig_gt : ∀ k ∈ big, r < k := fun k hk => by
    have := (𝓋.mp                   hk).2; omega
  -- Collapse big parts
  have hentry_small : myEntry shape p =
      betaCoeff n (insert (n - 1 + m₁ + small₂.sum - r) B_rest)
        ((psum n 1) ^ m₁ * (small₂.map (psum n)).prod) := by
    unfold myEntry
    rw [← hins, hsplit, 𝓵               , 𝓱                ,
        betaCoeff_big_collapse hBcard (by omega) hμℓ hmax hlow big hbig_gt _ (isSymm_psum_prod n small) l₀ hl₀_nm]
    have hprod_small : (small.map (psum n)).prod = (psum n 1) ^ m₁ * (small₂.map (psum n)).prod := by
      rw [hsmall_decomp, 𝓵               , 𝓱                , 𝕟                     , 𝕞                      ]
    rw [hprod_small]
    by_cases hbig0 : big = 0
    · rw [if_pos hbig0]
      have hss : m₁ + small₂.sum = n := by simp [hbig0] at hsum_sb; omega
      rw [show l₀ = n - 1 + m₁ + small₂.sum - r by omega]
    · rw [if_neg hbig0]
      have hLnew : l₀ - big.sum = n - 1 + m₁ + small₂.sum - r := by omega
      have hLnew_gt : ∀ x ∈ B_rest, x < l₀ - big.sum := fun x hx => by
        have := hmax_r x hx; omega
      have hLnew_nm : l₀ - big.sum ∉ B_rest := fun h => 𝓉             _ (hLnew_gt _ h)
      have hcond : big.sum ≤ l₀ ∧ l₀ - big.sum ∉ B_rest := ⟨by omega, hLnew_nm⟩
      rw [if_pos hcond]
      have hmid0 : (B_rest.filter (fun b => l₀ - big.sum < b ∧ b < l₀)).card = 0 := by
        rw [𝓪                  , 𝓆                         ]
        intro b hb; have := hLnew_gt b hb; omega
      rw [hmid0, pow_zero, one_mul, hLnew]
  -- Apply betaCoeff_small2_err_le to B_rest!
  have hsmall2_mem : ∀ k ∈ small₂, 2 ≤ k ∧ k ≤ d := by
    intro k hk
    have h1 := 𝓋.mp                   hk
    have h2 := 𝓋.mp                   h1.1
    exact ⟨h1.2, h2.2⟩
  have herr := betaCoeff_small2_err_le (n := n) (m₁ := m₁) (r := r)
    (by omega) hr_pos hm1_lin hm1_sq small₂ (fun k hk => (hsmall2_mem k hk).1) B_rest hBcard (by rw [hexcess])
  dsimp only at herr
  have hrr : r - (n - shape.parts.sup) = 0 := by omega
  rw [hexcess, hrr, pow_zero, mul_one, ← hentry_small] at herr
  -- Bound the product ∏_{k ∈ small₂} (1 + α ^ k) < 5 / 4
  set α : ℝ := (2 * (r : ℝ)) / (m₁ : ℝ)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_half : α ≤ 1 / 2 := by
    dsimp [α]
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
    rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (by omega : 2 * r * 2 ≤ 1 * m₁)
  have hcount_small2 : ∀ k, 2 ≤ k → small₂.count k ≤ M := by
    intro k hk2
    have hle1 : small₂.count k ≤ p.parts.count k := by
      have hsub1 : small₂ ≤ small := 𝔧                  _ _
      have hsub2 : small ≤ p.parts := 𝔧                  _ _
      exact 𝕤                       k (hsub1.trans hsub2)
    exact hle1.trans (hmk_le k hk2)
  have hsum_pow : (small₂.map (fun k => α ^ k)).sum ≤ 2 * (M : ℝ) * α ^ 2 :=
    multiset_sum_pow_le small₂ d M α hsmall2_mem hcount_small2 hα_nn hα_half
  have h2Mα2 : 2 * (M : ℝ) * α ^ 2 ≤ 1 / 5 := by
    have hm1_ge_real : (𝒩        n : ℝ) / 20 ≤ (m₁ : ℝ) := by
      have h1 : 𝒩        n ≤ 20 * m₁ := by omega
      have h2 : (𝒩        n : ℝ) ≤ 20 * (m₁ : ℝ) := by exact_mod_cast h1
      linarith
    have hsqrt_pos : (0 : ℝ) < (𝒩        n : ℝ) := by exact_mod_cast (by omega : 0 < 𝒩        n)
    have hL_pos : (0 : ℝ) < (L_log : ℝ) := by exact_mod_cast (by omega : 0 < L_log)
    have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
    have hα_bound : α ≤ 40 * (r : ℝ) / (𝒩        n : ℝ) := by
      dsimp [α]
      rw [div_le_div_iff₀ hm1_pos hsqrt_pos]
      have h1 : 𝒩        n ≤ 20 * m₁ := by omega
      have h2 : (𝒩        n : ℝ) ≤ 20 * (m₁ : ℝ) := by exact_mod_cast h1
      calc 2 * (r : ℝ) * (𝒩        n : ℝ)
          ≤ 2 * (r : ℝ) * (20 * (m₁ : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 40 * (r : ℝ) * (m₁ : ℝ) := by ring
    have hr_sq_real : (r : ℝ) ^ 2 * (L_log : ℝ) ^ 2 ≤ (𝒩        n : ℝ) := by
      exact_mod_cast hr_sq_L
    have hα_sq : α ^ 2 ≤ 1600 * (r : ℝ) ^ 2 / (𝒩        n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hα_nn hα_bound 2
      have h2 : (40 * (r : ℝ) / (𝒩        n : ℝ)) ^ 2 = 1600 * (r : ℝ) ^ 2 / (𝒩        n : ℝ) ^ 2 := by ring
      rwa [h2] at h1
    have hM_cast : (M : ℝ) = 10 * (𝒩        n : ℝ) * (L_log : ℝ) := by
      dsimp [M]; push_cast; ring
    have hL_ge_real : (200001 : ℝ) ≤ (L_log : ℝ) := by exact_mod_cast hL_ge
    calc 2 * (M : ℝ) * α ^ 2
        ≤ 2 * (10 * (𝒩        n : ℝ) * (L_log : ℝ)) * (1600 * (r : ℝ) ^ 2 / (𝒩        n : ℝ) ^ 2) := by
          rw [hM_cast]
          exact mul_le_mul_of_nonneg_left hα_sq (by positivity)
      _ = 32000 * ((r : ℝ) ^ 2 * (L_log : ℝ) ^ 2) / ((𝒩        n : ℝ) * (L_log : ℝ)) := by
          field_simp; ring
      _ ≤ 32000 * (𝒩        n : ℝ) / ((𝒩        n : ℝ) * (L_log : ℝ)) := by
          gcongr
      _ = 32000 / (L_log : ℝ) := by field_simp
      _ ≤ 1 / 5 := by
          rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 5)]
          linarith
  have hprod_lt : (small₂.map (fun k => (1 : ℝ) + α ^ k)).prod < 5 / 4 :=
    lt_of_le_of_lt (le_trans (multiset_prod_one_add_le_exp small₂ α hα_nn)
      (𝕃.mpr               (le_trans hsum_pow h2Mα2))) exp_fifth_lt
  -- Main term lower bound: main ≥ C(m₁ - r - 1, r) * sytCount (n - 1) B_rest > 0
  have hmain_ge : (𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) ≤
      (sytCount n (insert (n - 1 + m₁ - r) B_rest) : ℝ) := by
    have hLT : ∀ x ∈ B_rest, x < n - 1 + m₁ - r := fun x hx => by
      have := hmax_r x hx; omega
    have hnat := sytCount_insert_ge (by omega) m₁ B_rest hBcard (n - 1 + m₁ - r) hLT (by rw [hexcess]; omega)
    rw [hexcess] at hnat
    exact_mod_cast hnat
  have hchoose_pos : (0 : ℝ) < (𝒯          (m₁ - r - 1) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ m₁ - r - 1)
  have hf_pos : (0 : ℝ) < (sytCount (n - 1) B_rest : ℝ) := by
    exact_mod_cast sytCount_pos r B_rest hBcard hexcess
  have hprod_pos : (0 : ℝ) < (𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) :=
    mul_pos hchoose_pos hf_pos
  have herr_strict :
      ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * (2 * (𝒯          (m₁ - r - 1) r : ℝ)) *
        (sytCount (n - 1) B_rest : ℝ) <
      (𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) := by
    have hfactor : ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * 2 < 1 := by
      linarith only [hprod_lt]
    calc ((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * (2 * (𝒯          (m₁ - r - 1) r : ℝ)) *
          (sytCount (n - 1) B_rest : ℝ)
        = (((small₂.map (fun k => (1 : ℝ) + α ^ k)).prod - 1) * 2) *
          ((𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ)) := by ring
      _ < 1 * ((𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ)) :=
          mul_lt_mul_of_pos_right hfactor hprod_pos
      _ = (𝒯          (m₁ - r - 1) r : ℝ) * (sytCount (n - 1) B_rest : ℝ) := one_mul _
  have hentry_real_pos : (0 : ℝ) < (myEntry shape p : ℝ) := by
    have habs_sub := (abs_sub_le_iff.mp herr).2
    linarith only [habs_sub, hmain_ge, herr_strict]
  exact_mod_cast hentry_real_pos

end OMA.P_mo_420865_R1_H2

theorem OMA.solution : OMA.R_mo_420865_R1.H2 := by
  refine ⟨2 ^ 200000, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2 ^ 1) (le_trans (𝓑                    (by decide) (by decide)) hn)
  have hn4 : 4 ≤ n := le_trans (by decide : 4 ≤ 2 ^ 2) (le_trans (𝓑                    (by decide) (by decide)) hn)
  have hn12 : 12 ≤ n := le_trans (by decide : 12 ≤ 2 ^ 4) (le_trans (𝓑                    (by omega) (by omega)) hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: rowDefect shape = 0 → entry shape p = 1
    intro shape hdef p
    rw [OMA.R_mo_420865_R1.rowDefect_eq] at hdef
    rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
    exact OMA.P_mo_420865_R1_H2.part1_rowDefect_zero hn1 shape hdef p
  · -- Part 2: 0 < rowDefect shape ≤ cutoff n → shortLocal, typical > 0, rough = 0
    intro shape hpos hle
    rw [OMA.R_mo_420865_R1.rowDefect_eq] at hpos hle
    rw [OMA.R_mo_420865_R1.cutoff_eq] at hle
    have hsqrt_le : 𝒩        (𝒩        n) / (𝔓        (n + 1) + 1) ≤ n / 4 := by
      have h1 : 𝒩        (𝒩        n) / (𝔓        (n + 1) + 1) ≤ 𝒩        n :=
        (𝕊               _ _).trans (𝕄                _)
      have hsq : 𝒩        n ^ 2 ≤ n := by simpa [sq] using 𝔙           n
      have hbig : 4 ≤ 𝒩        n := by
        rw [𝕘          ]
        exact le_trans (by decide : 16 ≤ 2 ^ 4) (le_trans (𝓑                    (by decide) (by decide)) hn)
      have h2 : 4 * 𝒩        n ≤ n := by nlinarith
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.R_mo_420865_R1.shortLocal_iff, OMA.R_mo_420865_R1.cutoff_eq]
      intro p q hagree
      rw [OMA.R_mo_420865_R1.entry_formula, OMA.R_mo_420865_R1.entry_formula,
          ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact OMA.P_mo_420865_R1_H2.part2_shortLocal hn4 hsqrt_le shape hpos hle p q hagree
    · intro p htyp
      rw [OMA.R_mo_420865_R1.typical_iff] at htyp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact OMA.P_mo_420865_R1_H2.part2_typical hn shape hpos hle p htyp.1 htyp.2
    · obtain ⟨b, hb, hrough⟩ := OMA.P_mo_420865_R1_H2.part2_rough hn4 hsqrt_le shape hpos hle
      refine ⟨b, hb, fun p hp => ?_⟩
      rw [OMA.R_mo_420865_R1.rough_iff, OMA.R_mo_420865_R1.cutoff_eq] at hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hrough p hp
  · -- Part 3: transpose identity
    intro shape
    obtain ⟨ν, hdef, htr⟩ := OMA.P_mo_420865_R1_H2.part3_transpose shape
    refine ⟨ν, ?_, ?_⟩
    · rw [OMA.R_mo_420865_R1.rowDefect_eq, OMA.R_mo_420865_R1.colDefect_eq]
      exact hdef
    · intro p
      rw [OMA.R_mo_420865_R1.entry_formula, OMA.R_mo_420865_R1.entry_formula,
          ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      have h := htr p
      by_cases h2 : (n + p.parts.card) % 2 = 1
      · rw [if_pos h2] at h
        split_ifs with h1
        · exact h
        · rw [OMA.R_mo_420865_R1.oddPart_iff] at h1; exact absurd h2 h1
      · rw [if_neg h2] at h
        split_ifs with h1
        · rw [OMA.R_mo_420865_R1.oddPart_iff] at h1; exact absurd h1 h2
        · exact h
  · -- Part 4: self-transpose
    intro shape hself
    rw [OMA.R_mo_420865_R1.selfTranspose_iff] at hself
    obtain ⟨hodd, k, hlong, hzero⟩ := OMA.P_mo_420865_R1_H2.part4_selfTranspose hn12 shape hself
    refine ⟨?_, k, ?_, ?_⟩
    · intro p hp
      rw [OMA.R_mo_420865_R1.oddPart_iff] at hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hodd p hp
    · rw [OMA.R_mo_420865_R1.longOdd_iff]; exact hlong
    · intro p hp
      rw [OMA.R_mo_420865_R1.entry_formula, ← OMA.P_mo_420865_R1_H2.myEntry_eq_formula]
      exact hzero p hp
