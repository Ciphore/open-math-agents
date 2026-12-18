import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1
import Mathlib
open Bool renaming false_eq_true → ĺ
open Complex renaming reCLM → 𝓘,mul_re → 𝔀,re → 𝔄,abs_re_le_norm → 𝔓,ofReal_re → 𝔘,log → 𝔙,sub_re → 𝔚,mul_im → 𝔫,real_smul → 𝔬,norm_natCast → 𝔴,normSq_apply → 𝔵,sub_im → 𝕆,add_re → 𝕊,intCast_re → 𝕌,ofReal_im → 𝕒,norm_real → 𝕓,mul_conj → 𝕗,ofReal_natCast → 𝕜,sq_norm → 𝕞,ofReal_cpow → 𝕬,ofReal_neg → 𝕷,norm_exp → 𝖄,neg_re → 𝖐,normSq_eq_norm_sq → 𝖙,isPrimitiveRoot_I → 𝖚,ofReal_ratCast → Ĉ,ofReal_intCast → ĉ,inv_eq_conj → Ĝ,im → ğ,natCast_re → Ĥ,star_def → ĵ,exp_log → Ĺ,one_re → Ľ,one_im → ľ,log_re → Ŀ,exp → ŏ
open Finite renaming of_injective → ģ
open Finset renaming sum_congr → 𝒪,sum_le_sum → 𝒰,mem_filter → 𝒱,mem_erase → 𝒴,univ → 𝒶,mul_sum → 𝒸,sum_le_sum_of_subset_of_nonneg → 𝓂,sum_add_distrib → 𝓅,prod_pos → 𝓋,range → 𝓍,sum_erase_add → 𝓏,dvd_prod_of_mem → 𝓐,induction_on → 𝓔,prod_mul_distrib → 𝓖,prod_congr → 𝓙,prod_const → 𝓣,sum_const → 𝓩,prod_le_prod → 𝓰,sum_filter → 𝓹,mem_univ → 𝓺,card_univ → 𝓾,sum_comm → 𝔃,Ico → 𝔔,prod_nonneg → 𝔖,prod_insert → 𝔗,sum_mul → 𝔜,sum_sub_distrib → 𝔮,single_le_sum → 𝔷,filter_subset → 𝔸,disjoint_left → 𝔹,prod_pow → 𝕀,sum_div → 𝕍,sum_insert → 𝕔,mem_union → 𝕙,prod_ne_zero_iff → 𝕚,mem_image_of_mem → 𝕛,sum_fiberwise' → 𝕢,prod_filter_mul_prod_filter_not → 𝕪,erase_subset → 𝕭,card_le_card → 𝕮,mem_product → 𝕹,eq_empty_iff_forall_notMem → 𝕼,sum_attach → 𝕿,sum_subtype_eq_sum_filter → 𝖀,sum_fiberwise_of_maps_to → 𝖅,mem_image → 𝖊,prod_dvd_prod_of_subset → 𝖋,sum_map → 𝖕,mem_map → 𝖖,mem_Icc → 𝖗,filter_true_of_mem → 𝖝,card_erase_of_mem → Ą,sum_range_add → ę,sum_eq_single → Ě,card_image_le → ě,notMem_empty → Ģ,sum_eq_zero → Ĩ,sum_biUnion → ĩ,prod_subset → Ī,prod_eq_one → ī,mem_subtype → Ĭ,sum_subset → Ĵ,mem_range → ĸ,dvd_sum → ń,ext → ő,Icc → Œ
open Finset.Subset renaming refl → 𝖞
open Fintype renaming card → 𝒢,card_subtype → 𝓌,card_fin → 𝓶,sum_equiv → 𝓸,card_units → 𝔩,card_pos → 𝔳,prod_sum → 𝕖,prod_equiv → 𝕶,ofEquiv → 𝖎,card_of_isEmpty → ă,sum_prod_type' → ć,card_ne_zero → Ē,card_congr → ġ,ofFinite → Ĳ,card_coe → ĳ,card_pi → ķ
open Function renaming Periodic → 𝒾,Injective → 𝓧,Bijective → 𝔨,comp_apply → 𝕨
open Int renaming cast_natCast → 𝒳,natCast_natAbs → 𝓷,cast_neg → 𝔧,cast_one → 𝕏,cast_prod → 𝕾,natAbs_natCast → 𝖃,castRingHom → 𝖛,natAbs_mul → Ć,cast_zero → Đ,gcd_natCast_natCast → Ę,cast_add → Ğ,modEq_iff_dvd → Ń,natCast_sub → Ō,natCast_one → ō,cast_sum → Ś
open Nat renaming Primes → 𝒥,card_eq_fintype_card → 𝒦,pos_of_ne_zero → 𝒩,prime_two → 𝒬,cast_mul → 𝒷,cast_add → 𝒹,cast_pow → 𝒻,factorization_mul → 𝒽,cast_one → 𝓀,card → 𝓃,mem_primeFactors → 𝓆,prime_dvd_prime_iff_eq → 𝓇,prime_of_mem_primeFactors → 𝓈,card_le_card_of_injective → 𝓉,sq_mul_squarefree_of_pos → 𝓑,card_congr → 𝓓,odd_iff → 𝓚,factorization_pow → 𝓜,odd_mod_four_iff → 𝓡,cast_zero → 𝓢,mod_lt → 𝓪,mod_mod_of_dvd → 𝓫,prod_pow_factorization_eq_self → 𝓬,Prime → 𝓮,one_le_iff_ne_zero → 𝓳,eq_zero_of_le_zero → 𝓴,div_add_mod → 𝓻,factorization_eq_zero_of_not_dvd → 𝓼,coprime_primes → 𝔁,support_factorization → 𝔇,cast_prod → 𝔉,not_dvd_of_pos_of_lt → 𝔍,mul_le_mul_left → 𝔎,mul_div_cancel' → 𝔏,cast_ofNat → 𝔑,le_mul_of_pos_right → 𝔒,prod_primeFactors_pow_factorization → 𝔞,dvd_add → 𝔢,chineseRemainder → 𝔣,factorization_eq_one_of_squarefree → 𝔤,odd_mul → 𝔭,cast_sum → 𝔲,factorization_inj → 𝔶,mod_eq_of_lt → 𝔾,le_succ → 𝕁,dvd_add_iff_left → 𝕂,mul_ne_zero → 𝕄,two_dvd_ne_zero → 𝕎,factorization_factorial → 𝕐,eq_of_factorization_eq → 𝕕,dvd_iff_mod_eq_zero → 𝕟,le_sqrt' → 𝕣,cast_sub → 𝕤,factorial_ne_zero → 𝕫,mul_pos → 𝕯,mul_mod → 𝕰,card_sigma → 𝕲,factorial_le_pow → 𝕵,ModEq → 𝕸,add_le_add_left → 𝕻,cast_succ → 𝕽,sub_add_cancel → 𝖂,factorial_pos → 𝖌,add_sub_of_le → 𝖍,zero_le → 𝖑,pow_pos → 𝖒,mul_one → 𝖓,dvd_gcd → 𝖔,dvd_of_mem_primeFactors → ā,coprime_div_gcd_div_gcd → Ă,prod_primeFactors_dvd → č,le_of_dvd → Ď,card_prod → ď,lt_pow_succ_log_self → đ,gcd_pos_of_pos_left → ė,card_pos → ĝ,squarefree_mul_iff → Ġ,eq_one_of_dvd_one → ħ,mod_mod → ĭ,div_pos → Į,le_log_of_pow_le → İ,add_lt_add_right → ı,pow_log_le_self → Ķ,gcd_dvd_right → ł,gcd_mul_left → ņ,gcd_eq_right → Ň,gcd_dvd_left → ň,dvd_antisymm → ŉ,mod_add_div → Ŋ,card_unique → ŋ,zero_mul → œ,sqrt_le' → Ŕ,mul_succ → ŕ,mul_comm → Ŗ,cast_ite → ŗ,card_fun → Ř,card_fin → ř,pow_mod → ś,mul_add → Ŝ,add_mod → ŝ,sub_le → Ş
open Nat.Coprime renaming prod_right → 𝓊,mul_right → 𝖘,pow_left → 𝖜
open Nat.ModEq renaming rfl → 𝕦
open Nat.Prime renaming pow_dvd_iff_le_factorization → 𝕠,mod_two_eq_one_iff_ne_two → 𝕩
open Rat renaming isSquare_natCast_iff → 𝔊
open Real renaming log → 𝒞,exp → 𝒯,norm_eq_abs → 𝒵,rpow_le_rpow_of_exponent_le → 𝒿,log_nonneg → 𝓎,summable_nat_rpow → 𝓒,sqrt → 𝓗,log_le_log → 𝓠,add_one_le_exp → 𝓥,log_pow → 𝓨,rpow_def_of_pos → 𝓭,rpow_add → 𝓯,rpow_neg_one → 𝓲,rpow_mul_natCast → 𝔂,exp_le_exp → 𝔅,sqrt_pos_of_pos → 𝔈,rpow_le_rpow_of_nonpos → 𝔛,zero_rpow → 𝔟,rpow_pos_of_pos → 𝔡,log_pos → 𝔥,exp_nonneg → 𝔪,rpow_lt_one_of_one_lt_of_neg → 𝔯,log_nat_eq_sum_factorization → 𝔰,sq_sqrt → 𝔱,rpow_one → 𝕘,exp_pos → 𝕡,rpow_natCast_mul → 𝕧,rpow_le_one_of_one_le_of_nonpos → 𝕺,log_mul → 𝖆,log_exp → 𝖇,exp_add → 𝖈,sqrt_le_sqrt → 𝖉,exp_ne_zero → 𝖏,log_le_sub_one_of_pos → 𝖟,continuous_const_rpow → Ā,rpow_neg → ċ,mul_rpow → Č,sqrt_sq → Ĕ,exp_sum → ĕ,finsetProd_rpow → Ħ,exp_lt_one_iff → į,rpow_le_rpow → ļ,rpow_nonneg → ŀ,exp_nat_mul → Ł
open Set renaming finite_Iic → 𝕱,indicator_of_mem → 𝕳,indicator_nonneg → 𝕴,ncard_le_ncard → 𝖁,finite_Iio → ą,range → ē,ncard_union_le → Ļ,ncard_def → Ő
open ZMod renaming natCast_eq_zero_iff → 𝒜,natCast_zmod_val → 𝒲,natCast_eq_natCast_iff → 𝓁,chineseRemainder → 𝓛,card → 𝓦,natCast_self → 𝓱,castHom → 𝓽,isPrimitive_stdAddChar → 𝓿,isUnit_iff_coprime → 𝔐,val_natCast → 𝔦,val_intCast → 𝕝,stdAddChar → 𝕥,finEquiv → Ċ,val_natCast_of_lt → Ė,val_lt → ĥ


namespace z508

open Finset ZMod Polynomial

private def z658 {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) :=
  {x : Fin 4 → R // (∑ i, a i * (x i)^4) = u}

private noncomputable def count {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) : ℕ :=
  𝓃        (z658 a u)

private noncomputable def z546 {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (s : F) : ℂ := ∑ x : F, ψ (s*x^4)

theorem z404 {F : Type} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a : Fin 4 → F) :
    (𝒢            F : ℂ) * (count a 0 : ℂ) =
      ∑ t : F, ∏ i, z546 ψ (t*a i) := by
  classical
  let f (v : Fin 4 → F) : F := ∑ i, a i * (v i)^4
  have hOrth (v : Fin 4 → F) : (∑ t : F, ψ (t * f v)) =
      if f v = 0 then (𝒢            F : ℂ) else 0 := by
    simpa only [ŗ           , 𝓢            ] using AddChar.sum_mulShift (f v) hψ
  have hZero : (univ.filter (fun v : Fin 4 → F => f v = 0)).card = count a 0 := by
    simp only [count, z658, 𝒦                       , 𝓌                   , f]
  have hFactor (t : F) (v : Fin 4 → F) (S : Finset (Fin 4)) :
      ψ (∑ i ∈ S, (t*a i) * (v i)^4) = ∏ i ∈ S, ψ ((t*a i) * (v i)^4) := by
    induction S using 𝓔                   with
    | empty => simp
    | insert j S hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
  calc
    _ = ∑ v : Fin 4 → F, (if f v = 0 then (𝒢            F : ℂ) else 0) := by
      rw [← 𝓹                , sum_const, nsmul_eq_mul, hZero, mul_comm]
    _ = ∑ v : Fin 4 → F, ∑ t : F, ψ (t * f v) := by simp [hOrth]
    _ = ∑ t : F, ∑ v : Fin 4 → F, ψ (t * f v) := 𝔃              
    _ = _ := by
      apply 𝒪                rfl
      intro t _
      simp only [f, mul_sum, ← mul_assoc, hFactor]
      exact (𝕖                (fun i : Fin 4 => fun x : F => ψ (t*a i*x^4))).symm

private theorem z142 {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {x : ZMod p} (hx : x^4 = 1) : x^2 = 1 := by
  have hn : x ≠ 0 := fun h => by simp [h] at hx
  have hF : x^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one hn
  have he : p - 1 = 4 * (p / 4) + 2 := by omega
  rwa [he, pow_add, pow_mul, hx, one_pow, one_mul] at hF

private theorem z254 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {y : ZMod p} (hy : IsSquare y) : ∃ x : ZMod p, x^4 = y := by
  obtain ⟨v, hv⟩ := hy
  have he : ((p+1)/4)*4 = p+1 := by omega
  refine ⟨v^((p+1)/4), ?_⟩
  rw [← pow_mul, he, pow_succ, ZMod.pow_card, hv]

private theorem z99 {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) (u : ZMod p) :
    𝓃        {v : ZMod p // v^4 = u} = 𝓃        {v : ZMod p // v^2 = u} := by
  classical
  by_cases hu : u = 0
  · subst u
    simp only [pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0),
      pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)]
  by_cases hs : IsSquare u
  · obtain ⟨x, hx⟩ := z254 hp hs
    have hx0 : x ≠ 0 := fun h => hu (by simpa [h] using hx.symm)
    let E : ZMod p ≃ ZMod p :=
      { toFun := fun v => x*v
        invFun := fun v => v/x
        left_inv := fun v => by
          change (x*v)/x = v
          rw [mul_comm, mul_div_cancel_right₀ _ hx0]
        right_inv := fun v => by
          change x*(v/x) = v
          rw [mul_comm, div_mul_cancel₀ _ hx0] }
    apply 𝓓              (E.subtypeEquiv ?_)
    intro v
    change v^4 = u ↔ (x*v)^2 = u
    constructor
    · intro h
      have hv : (v/x)^4 = 1 := by rw [div_pow, h, hx, div_self hu]
      have he := z142 hp hv
      rw [div_pow, div_eq_iff (pow_ne_zero _ hx0), one_mul] at he
      rw [mul_pow, he, ← pow_add, hx]
    · intro h
      have hv : (x*v)^2 * (x*v)^2 = u*u := congrArg (fun z => z*z) h
      have hv' : x^4 * v^4 = u*u := by
        calc
          _ = (x*v)^2*(x*v)^2 := by ring
          _ = _ := hv
      rw [hx] at hv'
      exact mul_left_cancel₀ hu hv'
  · have h4 : IsEmpty {v : ZMod p // v^4 = u} :=
      ⟨fun v => hs ⟨v.val^2, by rw [← pow_add]; exact v.property.symm⟩⟩
    have h2 : IsEmpty {v : ZMod p // v^2 = u} := ⟨fun v => hs ⟨v.val, by rw [← pow_two]; exact v.property.symm⟩⟩
    simp

private noncomputable def z475 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (𝖛               ℂ)

private theorem z515 {F : Type} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    z475 F t = (quadraticChar F t : ℂ) := rfl

private theorem z477 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {t : F} (ht : t ≠ 0) : z475 F t ^ 2 = 1 := by
  rw [z515]
  exact_mod_cast quadraticChar_sq_one ht

private theorem z458 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : z475 F ≠ 1 := by
  intro h
  apply quadraticChar_ne_one hF
  apply MulChar.ext
  intro x
  have hEq := congrArg (fun χ : MulChar F ℂ => χ (x : F)) h
  rw [z515, MulChar.one_apply_coe] at hEq
  rw [MulChar.one_apply_coe]
  exact_mod_cast hEq

private theorem z214 {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    z475 F ^ 2 = 1 := by
  apply MulChar.ext
  intro x
  rw [(z475 F).pow_apply' (by decide : (2 : ℕ) ≠ 0), z477 x.ne_zero,
    MulChar.one_apply_coe]

private theorem z244 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (z475 F) ψ ^ 4 = (𝒢            F : ℂ)^2 := by
  let χ := z475 F
  have hχ : orderOf χ = 2 := orderOf_eq_prime z214 (z458 hF)
  have h := gaussSum_mul_gaussSum_pow_orderOf_sub_one (z458 hF) hψ
  change gaussSum χ ψ * gaussSum (χ^(orderOf χ - 1)) ψ = _ at h
  rw [hχ, show (2 : ℕ) - 1 = 1 by decide, pow_one, ← pow_two] at h
  change gaussSum χ ψ ^ 2 = χ (-1) * (𝒢            F : ℂ) at h
  change gaussSum χ ψ ^ 4 = _
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, h, mul_pow, z477 (neg_ne_zero.mpr one_ne_zero), one_mul]

private theorem z420 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) {s : ZMod p} (hs : s ≠ 0) :
    z546 ψ s = z475 (ZMod p) s * gaussSum (z475 (ZMod p)) ψ := by
  classical
  let χ := z475 (ZMod p)
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; omega
  have hFiber (u : ZMod p) :
      (𝓃        {v : ZMod p // v^4 = u} : ℂ) = 1 + χ u := by
    rw [z99 hp, 𝒦                       , 𝓌                   ]
    have h := quadraticChar_card_sqrts hp2 u
    have h' : ((𝒶.filter           fun v : ZMod p => v^2 = u).card : ℤ) =
        quadraticChar (ZMod p) u + 1 := by
      simpa only [Set.toFinset_ofPred] using h
    have hC := congrArg (Int.cast : ℤ → ℂ) h'
    simpa only [χ, z515, Ğ           , 𝒳               , 𝕏           , add_comm] using hC
  have he : z546 ψ s = ∑ y : ZMod p, (1 + χ y) * ψ (s*y) := by
    unfold z546
    rw [← 𝕢                     univ (fun v : ZMod p => v^4) (fun y => ψ (s*y))]
    apply 𝒪                rfl
    intro y _
    rw [𝓩               , nsmul_eq_mul, ← 𝓌                   , ← 𝒦                       , hFiber]
  have hz : (∑ y : ZMod p, ψ (s*y)) = 0 := by
    simpa only [mul_comm s, if_neg hs, 𝓢            ] using AddChar.sum_mulShift s hψ
  have hInv : χ⁻¹ = χ := by
    apply inv_eq_of_mul_eq_one_right
    exact (pow_two χ).symm.trans z214
  have hG := gaussSum_mulShift_eq χ ψ (Units.mk0 s hs)
  rw [hInv] at hG
  rw [he]
  simp only [add_mul, one_mul, 𝓅                     , hz, zero_add]
  simpa only [gaussSum, AddChar.mulShift_apply, Units.val_mk0, mul_comm s] using hG

theorem z468 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (a : Fin 4 → ZMod p) (ha : ∀ i, a i ≠ 0) :
    (count a 0 : ℂ) = (p : ℂ)^3 +
      z475 (ZMod p) (∏ i, a i) * (p : ℂ) * ((p : ℂ)-1) := by
  classical
  let χ := z475 (ZMod p)
  let ψ : AddChar (ZMod p) ℂ := 𝕥              
  have hψ : ψ.IsPrimitive := 𝓿                           p
  let G := gaussSum χ ψ
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; omega
  have hG : G^4 = (p : ℂ)^2 := by simpa only [G, χ, 𝓦        ] using z244 hp2 hψ
  have hnonzero (t : ZMod p) (ht : t ≠ 0) :
      (∏ i, z546 ψ (t*a i)) = χ (∏ i, a i) * (p : ℂ)^2 := by
    calc
      _ = ∏ i, χ t * (χ (a i) * G) := by
        apply 𝓙                 rfl
        intro i _
        rw [z420 hp hψ (mul_ne_zero ht (ha i)), ← mul_assoc, map_mul]
      _ = χ t^4 * (χ (∏ i, a i) * G^4) := by
        simp only [𝓖                      , 𝓣                , card_univ, 𝓶               , map_prod]
      _ = _ := by
        have h4 : χ t^4 = 1 := by
          rw [show (4 : ℕ) = 2*2 by decide, pow_mul, z477 ht, one_pow]
        rw [hG, h4, one_mul]
  have hzero : (∏ i : Fin 4, z546 ψ ((0 : ZMod p)*a i)) = (p : ℂ)^4 := by
    simp [z546, 𝓦        ]
  have hS := z404 hψ a
  rw [𝓦        , ← 𝓏                    _ _ (mem_univ (0 : ZMod p)), hzero] at hS
  have hconst : (∑ t ∈ (univ : Finset (ZMod p)).erase 0, ∏ i, z546 ψ (t*a i)) =
      ((p : ℂ)-1) * (χ (∏ i, a i) * (p : ℂ)^2) := by
    rw [𝒪                rfl (fun t ht => hnonzero t (mem_erase.mp ht).1),
      sum_const, nsmul_eq_mul, Ą                        (mem_univ (0 : ZMod p)), card_univ,
      𝓦        , 𝕤            (Fact.out : p.Prime).pos, 𝓀           ]
  rw [hconst] at hS
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp0
  rw [hS]
  ring

end z508

namespace z508

open Finset

private def digits (p : ℕ) [NeZero p] : ZMod p × ZMod p ≃ ZMod (p*p) where
  toFun x := ((x.1.val + p*x.2.val : ℕ) : ZMod (p*p))
  invFun x := ((x.val : ZMod p), ((x.val/p : ℕ) : ZMod p))
  left_inv x := by
    have hp : 0 < p := 𝒩                  (NeZero.ne p)
    have h1 := ĥ           x.1
    have h2 := ĥ           x.2
    have hx : x.1.val + p*x.2.val < p*p := by
      calc
        _ < p + p*x.2.val := ı                    h1 _
        _ = p*(x.2.val+1) := by ring
        _ ≤ p*p := 𝔎                   _ h2
    have he : (↑(x.1.val + p*x.2.val) : ZMod (p*p)).val = x.1.val+p*x.2.val :=
      Ė                      hx
    apply Prod.ext
    · change ((↑(x.1.val + p*x.2.val) : ZMod (p*p)).val : ZMod p) = x.1
      rw [he, 𝒹           , 𝒷           , 𝓱                , zero_mul, add_zero, 𝒲                    ]
    · change (((↑(x.1.val + p*x.2.val) : ZMod (p*p)).val / p : ℕ) : ZMod p) = x.2
      rw [he, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h1, zero_add, 𝒲                    ]
  right_inv x := by
    have hp : 0 < p := 𝒩                  (NeZero.ne p)
    have hq : x.val / p < p := (Nat.div_lt_iff_lt_mul hp).2 x.val_lt
    change (((x.val : ZMod p).val + p*((x.val/p : ℕ) : ZMod p).val : ℕ) : ZMod (p*p)) = x
    rw [𝔦               , Ė                      hq, Ŋ              , 𝒲                    ]

private abbrev Vec (R : Type) := Fin 4 → R

private def z650 (p : ℕ) [NeZero p] : Vec (ZMod p) × Vec (ZMod p) ≃ Vec (ZMod (p*p)) where
  toFun x i := digits p (x.1 i, x.2 i)
  invFun x := (fun i => ((digits p).symm (x i)).1, fun i => ((digits p).symm (x i)).2)
  left_inv x := Prod.ext
    (funext fun i => congrArg Prod.fst ((digits p).symm_apply_apply (x.1 i, x.2 i)))
    (funext fun i => congrArg Prod.snd ((digits p).symm_apply_apply (x.1 i, x.2 i)))
  right_inv x := funext fun i => (digits p).apply_symm_apply (x i)

private theorem z277 (p x y : ℕ) :
    (↑(x+p*y) : ZMod (p*p))^4 = (x : ZMod (p*p))^4 +
      (p : ZMod (p*p)) * (4*(x : ZMod (p*p))^3*(y : ZMod (p*p))) := by
  push_cast
  have hp : (p : ZMod (p*p))^2 = 0 := by
    rw [pow_two, ← 𝒷           , 𝓱                ]
  linear_combination ((6*(x : ZMod (p*p))^2*(y : ZMod (p*p))^2) +
    (4*(p : ZMod (p*p))*(x : ZMod (p*p))*(y : ZMod (p*p))^3) +
    (p : ZMod (p*p))^2*(y : ZMod (p*p))^4) * hp

private def z542 {p : ℕ} (a : Vec ℕ) (x : Vec (ZMod p)) : ℕ :=
  ∑ i, a i*(x i).val^4

private def z638 {p : ℕ} (a : Vec ℕ) (x : Vec (ZMod p)) : Vec (ZMod p) :=
  fun i => 4*(a i : ZMod p)*(x i)^3

private def z465 {p : ℕ} (a : Vec ℕ) (x y : Vec (ZMod p)) : ℕ :=
  ∑ i, 4*a i*(x i).val^3*(y i).val

private theorem z628 {p : ℕ} [NeZero p] (a : Vec ℕ) (x : Vec (ZMod p)) :
    (z542 a x : ZMod p) = ∑ i, (a i : ZMod p)*(x i)^4 := by
  simp only [z542, 𝔲           , 𝒷           , 𝒻           , 𝒲                    ]

private theorem z578 {p : ℕ} [NeZero p] (a : Vec ℕ) (x y : Vec (ZMod p)) :
    (z465 a x y : ZMod p) = ∑ i, z638 a x i * y i := by
  simp only [z465, z638, 𝔲           , 𝒷           , 𝒻           ,
    𝔑             , 𝒲                    ]

private theorem z520 {p : ℕ} [NeZero p] (a : Vec ℕ) (x y : Vec (ZMod p)) :
    (∑ i, (a i : ZMod (p*p))*((z650 p (x,y)) i)^4) =
      (↑(z542 a x + p*z465 a x y) : ZMod (p*p)) := by
  rw [𝒹           , 𝒷           ]
  unfold z542 z465
  rw [𝔲           , 𝔲           , 𝒸             , ← 𝓅                     ]
  apply 𝒪                rfl
  intro i _
  change (a i : ZMod (p*p)) * (↑((x i).val+p*(y i).val) : ZMod (p*p))^4 = _
  rw [z277]
  push_cast
  ring

private theorem z549 {p : ℕ} [NeZero p] (a : Vec ℕ) (x y : Vec (ZMod p)) :
    (∑ i, (a i : ZMod (p*p))*((z650 p (x,y)) i)^4) = (p : ZMod (p*p)) ↔
      (∑ i, (a i : ZMod p)*(x i)^4 = 0) ∧
        ((z542 a x / p : ℕ) : ZMod p) + ∑ i, z638 a x i * y i = 1 := by
  let A := z542 a x
  let B := z465 a x y
  rw [z520]
  change (↑(A+p*B) : ZMod (p*p)) = (p : ZMod (p*p)) ↔ _
  rw [𝓁                          , ← z628, ← z578]
  have hD (h : p ∣ A) : A+p*B = p*(A/p+B) := by
    rw [mul_add, 𝔏                   h]
  constructor
  · intro h
    have hsmall := h.of_dvd (dvd_mul_right p p)
    have he := (𝓁                           (A+p*B) p p).2 hsmall
    have hA : (A : ZMod p) = 0 := by
      simpa only [𝒹           , 𝒷           , 𝓱                , zero_mul, add_zero] using he
    have hAd : p ∣ A := (𝒜                        _ _).mp hA
    have h' : p*(A/p+B) ≡ p*1 [MOD p*p] := by simpa only [hD hAd, 𝖓          ] using h
    have hh := 𝕸.mul_left_cancel'         (NeZero.ne p) h'
    exact ⟨hA, by
      rw [← 𝒹           ]
      simpa only [𝓀           ] using (𝓁                           (A/p+B) 1 p).2 hh⟩
  · rintro ⟨hA, hB⟩
    have hAd : p ∣ A := (𝒜                        _ _).mp hA
    have hh := (𝓁                           (A/p+B) 1 p).1
      (by simpa only [𝒹           , 𝓀           ] using hB)
    simpa only [hD hAd, 𝖓          ] using hh.mul_left' p

end z508

namespace z508

open Finset

private abbrev Other (j : Fin 4) := {i : Fin 4 // i ≠ j}

private theorem z636 (j : Fin 4) : 𝓃        (Other j) = 3 := by
  classical
  let T : Finset (Fin 4) := 𝒶.erase           j
  let e : Other j ≃ T :=
    { toFun := fun i => ⟨i.val, 𝒴.mpr                ⟨i.property, 𝓺               _⟩⟩
      invFun := fun i => ⟨i.val, (𝒴.mp                i.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [𝓓              e, 𝒦                       , ĳ               ]
  simp [T]

private def dot {F : Type} [CommRing F] (c x : Vec F) : F := ∑ i, c i*x i

private theorem z540 {F : Type} [Field F] [Fintype F] (c : Vec F) (u : F)
    (j : Fin 4) (hc : c j ≠ 0) :
    𝓃        {x : Vec F // dot c x = u} = 𝒢            F^3 := by
  classical
  let off (x : Other j → F) (i : Fin 4) : F :=
    if h : i ≠ j then x ⟨i,h⟩ else 0
  let total (x : Other j → F) : F := ∑ i ∈ 𝒶.erase           j, c i * off x i
  let fill (x : Other j → F) (i : Fin 4) : F :=
    if h : i ≠ j then x ⟨i,h⟩ else (u-total x)/c j
  have hOther (x : Other j → F) (i : Fin 4) (hi : i ∈ 𝒶.erase           j) :
      fill x i = off x i := by
    have hn := (𝒴.mp                hi).1
    simp [fill, off, hn]
  have hFill (x : Other j → F) : dot c (fill x) = u := by
    unfold dot
    rw [← 𝓏                    𝒶           _ (𝓺               j)]
    have hS : (∑ i ∈ 𝒶.erase           j, c i * fill x i) = total x :=
      𝒪                rfl (fun i hi => by rw [hOther x i hi])
    rw [hS, show fill x j = (u-total x)/c j by simp [fill],
      mul_comm (c j), div_mul_cancel₀ _ hc]
    ring
  let e : {x : Vec F // dot c x = u} ≃ (Other j → F) :=
    { toFun := fun x i => x.val i.val
      invFun := fun x => ⟨fill x, hFill x⟩
      right_inv := by intro x; funext i; simp [fill, i.property]
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        change fill (fun k => x.val k.val) i = x.val i
        by_cases hi : i ≠ j
        · simp [fill, hi]
        · obtain rfl := not_ne_iff.mp hi
          rw [show fill (fun k => x.val k.val) i =
            (u-total (fun k => x.val k.val))/c i by simp [fill]]
          apply (div_eq_iff hc).mpr
          have hx := x.property
          unfold dot at hx
          rw [← 𝓏                    𝒶           _ (𝓺               i)] at hx
          have hh : total (fun k => x.val k.val) =
              ∑ k ∈ 𝒶.erase           i, c k * x.val k := by
            apply 𝒪                rfl
            intro k hk
            simp [off, (𝒴.mp                hk).1]
          rw [hh]
          linear_combination -hx }
  rw [𝓓              e, Ř           , z636, 𝒦                       ]

private theorem z235 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (4 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2*2 := (𝒜                        4 p).mp h
  have hp : p.Prime := Fact.out
  have h2 := (hp.dvd_mul.mp hd).elim id id
  exact hp2 ((𝓇                          hp 𝒬            ).mp h2)

private theorem z449 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Vec ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (x : Vec (ZMod p))
    (hSing : ¬ ∃ i, z638 a x i ≠ 0) :
    IsEmpty {y : Vec (ZMod p) // ((z542 a x / p : ℕ) : ZMod p) +
      dot (z638 a x) y = 1} := by
  have hp : p.Prime := Fact.out
  have hz (i : Fin 4) : z638 a x i = 0 := by
    by_contra hn
    exact hSing ⟨i, hn⟩
  have hD : p*p ∣ z542 a x := by
    unfold z542
    apply ń             
    intro i _
    have hZI := hz i
    unfold z638 at hZI
    rcases mul_eq_zero.mp hZI with hzero | hv
    · have hA := (mul_eq_zero.mp hzero).resolve_left (z235 hp2)
      have hpa : p ∣ a i := (𝒜                        _ _).mp hA
      have hpow : p^4 ∣ a i := by
        by_cases h : a i = 0
        · simp [h]
        exact ha i p (𝓆.mpr                    ⟨hp, hpa, h⟩)
      exact (show p*p ∣ p^4 by simpa only [pow_two] using (pow_dvd_pow p (by decide : 2 ≤ 4))).trans
        (hpow.trans (dvd_mul_right _ _))
    · have hx : x i = 0 := (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hv
      simp [hx]
  have hpD : p ∣ z542 a x / p := by
    obtain ⟨k, hk⟩ := hD
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _
  have hc : ((z542 a x / p : ℕ) : ZMod p) = 0 :=
    (𝒜                        _ _).2 hpD
  refine ⟨fun y => ?_⟩
  have h := y.property
  simp [hc, dot, hz] at h

private abbrev Root (p : ℕ) (a : Vec ℕ) :=
  z658 (fun i => (a i : ZMod p)) (0 : ZMod p)

private abbrev z654 (p : ℕ) (a : Vec ℕ) (x : Root p a) :=
  {y : Vec (ZMod p) // ((z542 a x.val / p : ℕ) : ZMod p) +
      dot (z638 a x.val) y = 1}

private theorem z487 (p : ℕ) [NeZero p] (a : Vec ℕ) :
    count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) =
      𝓃        (Σ x : Root p a, z654 p a x) := by
  classical
  let U := {v : Vec (ZMod p) × Vec (ZMod p) // (∑ i, (a i : ZMod p)*(v.1 i)^4 = 0) ∧
      ((z542 a v.1 / p : ℕ) : ZMod p) + dot (z638 a v.1) v.2 = 1}
  let e : U ≃ z658 (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) :=
    (z650 p).subtypeEquiv (fun v => (z549 a v.1 v.2).symm)
  let f : U ≃ Σ x : Root p a, z654 p a x :=
    { toFun := fun v => ⟨⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩⟩
      invFun := fun v => ⟨(v.1.val,v.2.val), v.1.property,v.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact 𝓓              (e.symm.trans f)

theorem z348 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Vec ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) :
    count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) =
      p^3 * 𝓃        {x : Root p a // ∃ i, z638 a x.val i ≠ 0} := by
  classical
  have hf (x : Root p a) : 𝓃        (z654 p a x) =
      if ∃ i, z638 a x.val i ≠ 0 then p^3 else 0 := by
    by_cases h : ∃ i, z638 a x.val i ≠ 0
    · obtain ⟨j,hj⟩ := h
      rw [if_pos ⟨j,hj⟩]
      let e : z654 p a x ≃
          {y : Vec (ZMod p) // dot (z638 a x.val) y =
            1 - ((z542 a x.val / p : ℕ) : ZMod p)} :=
        (Equiv.refl _).subtypeEquiv (fun y => by
          change ((z542 a x.val / p : ℕ) : ZMod p) + dot (z638 a x.val) y = 1 ↔ _
          simp only [Equiv.refl_apply]
          rw [add_comm, eq_sub_iff_add_eq])
      rw [𝓓              e, z540 _ _ j hj, 𝓦        ]
    · let : IsEmpty (z654 p a x) := z449 hp2 a ha x.val h
      simp [h]
  let : Fintype (Root p a) := by
    change Fintype {x : Vec (ZMod p) // (∑ i, (a i : ZMod p)*(x i)^4)=0}
    infer_instance
  rw [z487, 𝕲             ]
  simp only [hf, 𝒦                       , 𝓌                   , ← 𝓹                ,
    𝓩               , nsmul_eq_mul, Nat.cast_id, mul_comm]

theorem z185 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Vec ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hGood : ∀ i, ¬p ∣ a i) :
    count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) =
      p^3 * (count (fun i => (a i : ZMod p)) 0 - 1) := by
  classical
  rw [z348 hp2 a ha]
  let : Fintype (Root p a) := by
    change Fintype {x : Vec (ZMod p) // (∑ i, (a i : ZMod p)*(x i)^4)=0}
    infer_instance
  let z : Root p a := ⟨fun _ => 0, by simp⟩
  have he (x : Root p a) : (∃ i, z638 a x.val i ≠ 0) ↔ x ≠ z := by
    constructor
    · rintro ⟨i,hi⟩ h
      subst x
      exact hi (by simp [z638, z])
    · intro hx
      by_contra! h
      apply hx
      apply Subtype.ext
      funext i
      have hh := h i
      unfold z638 at hh
      have h4 := z235 hp2
      have hai : (a i : ZMod p) ≠ 0 := fun h => hGood i ((𝒜                        _ _).mp h)
      have hz := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h4 hai)
      exact (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hz
  have hC : 𝓃        {x : Root p a // ∃ i, z638 a x.val i ≠ 0} =
      𝓃        {x : Root p a // x ≠ z} := 𝓓             
      ((Equiv.refl _).subtypeEquiv (fun x => he x))
  rw [hC]
  congr 1
  change 𝓃        {x : Root p a // x ≠ z} = 𝓃        (Root p a) - 1
  simp only [𝒦                       ]
  rw [Fintype.card_subtype_compl (fun x : Root p a => x = z)]
  let e : {x : Root p a // x = z} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨z, rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun _ => rfl }
  have hZ : 𝒢            {x : Root p a // x = z} = 1 := by
    simpa only [Fintype.card_unit] using ġ                  e
  rw [hZ]

theorem z421 {F : Type} [Field F] [Fintype F] (a : Vec F) (u : F)
    (j : Fin 4) (ha : a j ≠ 0) :
    count a u ≤ 4 * 𝒢            F^3 := by
  classical
  let total (x : Other j → F) : F := ∑ i ∈ 𝒶.erase           j,
    a i * (if h : i ≠ j then x ⟨i,h⟩ else 0)^4
  let P (x : Other j → F) : Polynomial F := Polynomial.X^4 - Polynomial.C ((u-total x)/a j)
  have hdeg (x : Other j → F) : (P x).natDegree = 4 := by
    unfold P
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hne (x : Other j → F) : P x ≠ 0 := by
    intro h
    simpa [h] using hdeg x
  let R (x : Other j → F) := {r : F // r ∈ (P x).roots.toFinset}
  let rest (v : z658 a u) (i : Other j) : F := v.val i.val
  have hroot (v : z658 a u) : v.val j ∈ (P (rest v)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne _)]
    change Polynomial.eval (v.val j) (P (rest v)) = 0
    have hEq : a j * (v.val j)^4 = u - total (rest v) := by
      have hsum := v.property
      rw [← 𝓏                    𝒶           _ (𝓺               j)] at hsum
      have ht : total (rest v) = ∑ i ∈ 𝒶.erase           j, a i * (v.val i)^4 := by
        apply 𝒪                rfl
        intro i hi
        simp [rest, (𝒴.mp                hi).1]
      rw [ht]
      linear_combination hsum
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_eq_zero.mpr ((eq_div_iff ha).mpr (by simpa [mul_comm] using hEq))
  let : Finite (z658 a u) := by
    unfold z658
    infer_instance
  let f (v : z658 a u) : Σ x : Other j → F, R x :=
    ⟨rest v, ⟨v.val j, hroot v⟩⟩
  have hInj : 𝓧                  f := by
    intro x y h
    have hRest : rest x = rest y := congrArg Sigma.fst h
    have hAt : x.val j = y.val j := congrArg (fun v => v.2.val) h
    apply Subtype.ext
    funext i
    by_cases hi : i ≠ j
    · exact congrFun hRest ⟨i,hi⟩
    · simpa [(not_ne_iff.mp hi)] using hAt
  have hR (x : Other j → F) : 𝓃        (R x) ≤ 4 := by
    rw [𝒦                       , ĳ               ]
    exact (Multiset.toFinset_card_le _).trans (by simpa [hdeg x] using (P x).card_roots')
  calc
    count a u = 𝓃        (z658 a u) := rfl
    _ ≤ 𝓃        (Σ x : Other j → F, R x) := 𝓉                             f hInj
    _ ≤ ∑ _ : Other j → F, 4 := by
      rw [𝕲             ]
      exact 𝒰                 fun x _ => hR x
    _ = 4 * 𝒢            F^3 := by
      rw [𝓩               , nsmul_eq_mul, 𝓾               ]
      simp only [Fintype.card_fun, ← 𝒦                        (α := Other j),
        z636]
      exact Ŗ            _ _

theorem z236 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Vec ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) :
    count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) ≤ 4*p^6 := by
  classical
  let : Finite (Root p a) := by
    change Finite {x : Vec (ZMod p) // (∑ i, (a i : ZMod p)*(x i)^4)=0}
    infer_instance
  rw [z348 hp2 a ha]
  by_cases h : ∃ j, (a j : ZMod p) ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hEmb := 𝓉                            
      (fun x : {x : Root p a // ∃ i, z638 a x.val i ≠ 0} => x.val) Subtype.val_injective
    have hCard := z421 (fun i => (a i : ZMod p)) 0 j hj
    rw [𝓦        ] at hCard
    have hm := 𝔎                   (p^3) (hEmb.trans hCard)
    exact hm.trans_eq (by ring)
  · push Not at h
    let : IsEmpty {x : Root p a // ∃ i, z638 a x.val i ≠ 0} :=
      ⟨fun x => by obtain ⟨i,hi⟩ := x.property; exact hi (by simp [z638, h i])⟩
    simp
end z508

namespace z508

open Finset

private theorem z577 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = 𝓗         (𝒢            F) := by
  have hStar (x : F) : (starRingEnd ℂ) (ψ x) = ψ⁻¹ x := by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv]
    exact (Ĝ                   (AddChar.norm_apply ψ x)).symm
  have hConj : (starRingEnd ℂ) (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
    simp only [gaussSum, map_sum, map_mul, hStar, ← ĵ               , MulChar.star_apply']
  have hgs := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← hConj, 𝕗               ] at hgs
  have hR := congrArg 𝔄          hgs
  simp only [𝔘                , Ĥ                 , 𝖙                        ] at hR
  rw [← hR, Ĕ            (norm_nonneg _)]

private theorem z221 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ (g : F)) = orderOf χ := by
  apply ŉ               
  · apply orderOf_dvd_of_pow_eq_one
    rw [← χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).2
    rw [χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

private theorem z424 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {y : F} (hy : y ≠ 0) :
    (∃ x : F, x^4 = y) ↔ χ y = 1 := by
  classical
  have hPow : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ≠ 0 := by
      intro h
      simp [h] at hy
    rw [map_pow, ← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), hPow, MulChar.one_apply hx.isUnit]
  · intro he
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
    have hy' : (g : F)^n = y := by
      simpa using congrArg (fun u : Fˣ => (u : F)) hn
    have hD : 4 ∣ n := by
      have he' : χ (g : F)^n = 1 := by rwa [← map_pow, hy']
      simpa only [z221 χ g hg, hχ] using orderOf_dvd_of_pow_eq_one he'
    obtain ⟨m,hm⟩ := hD
    exact ⟨(g : F)^m, by rw [← pow_mul, mul_comm m 4, ← hm, hy']⟩

private theorem z418 {F : Type} [Field F] [Fintype F]
    (hD : 4 ∣ 𝒢            F - 1) {y : F} (hy : y ≠ 0) (h : ∃ x : F, x^4 = y) :
    𝓃        {x : F // x^4 = y} = 4 := by
  classical
  let Y : Fˣ := Units.mk0 y hy
  let f : Fˣ →* Fˣ := powMonoidHom 4
  let e : {x : F // x^4 = y} ≃ {u : Fˣ // f u = Y} :=
    { toFun := fun x => ⟨Units.mk0 x.val (fun hz => hy (by simpa [hz] using x.property.symm)),
        Units.ext (by simpa [f,Y] using x.property)⟩
      invFun := fun u => ⟨u.val, by simpa [f,Y] using congrArg (fun w : Fˣ => (w : F)) u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have hY : Y ∈ ē         f := by
    obtain ⟨x,hx⟩ := h
    refine ⟨Units.mk0 x (fun h => hy (by simpa [h] using hx.symm)), Units.ext ?_⟩
    simpa [f,Y] using hx
  have hOne : (1 : Fˣ) ∈ ē         f := ⟨1,map_one f⟩
  have hc := MonoidHom.card_fiber_eq_of_mem_range f hY hOne
  have hK := IsCyclic.card_powMonoidHom_ker Fˣ 4
  rw [𝒦                        (α := Fˣ), 𝔩                 , Ň                hD] at hK
  rw [𝓓              e, 𝒦                       , 𝓌                   , hc]
  rw [← 𝓌                   , ← 𝒦                       ]
  exact (𝓓              ((Equiv.refl _).subtypeEquiv
    (fun _ => MonoidHom.mem_ker.symm))).trans hK

private theorem z226 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (y : F) :
    (𝓃        {x : F // x^4 = y} : ℂ) = 1 + χ y + (χ^2) y + (χ^3) y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · let e : {x : F // x^4 = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun x => Subtype.ext ((pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp x.property).symm
        right_inv := fun _ => rfl }
    simp only [𝓓              e, ŋ              , 𝓀           , MulChar.map_zero, add_zero]
  have h4 : (χ y)^4 = 1 := by
    rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),
      ← hχ, pow_orderOf_eq_one, MulChar.one_apply hy.isUnit]
  by_cases hs : χ y = 1
  · have hD : 4 ∣ 𝒢            F - 1 := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
    rw [z418 hD hy ((z424 hχ hy).mpr hs),
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hs]
    norm_num
  · let : IsEmpty {x : F // x^4 = y} :=
      ⟨fun x => hs ((z424 hχ hy).mp ⟨x.val,x.property⟩)⟩
    simp only [𝒦                       , ă                      , 𝓢            ,
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination -h4

private def z659 (j : Fin 3) : ℕ := j.val + 1

private theorem z344 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {s : F} (hs : s ≠ 0) :
    z546 ψ s = ∑ j : Fin 3, ((χ^z659 j)⁻¹) s * gaussSum (χ^z659 j) ψ := by
  classical
  have he : z546 ψ s =
      ∑ y : F, (1 + χ y + (χ^2) y + (χ^3) y) * ψ (s*y) := by
    unfold z546
    rw [← 𝕢                     univ (fun v : F => v^4) (fun y => ψ (s*y))]
    apply 𝒪                rfl
    intro y _
    rw [𝓩               , nsmul_eq_mul, ← 𝓌                   , ← 𝒦                       ,
      z226 χ hχ y]
  have hz : (∑ y : F, ψ (s*y)) = 0 := by
    simpa only [mul_comm s, if_neg hs, 𝓢            ] using AddChar.sum_mulShift s hψ
  have hGauss (k : ℕ) : (∑ x : F, (χ^k) x * ψ (s*x)) =
      (χ^k)⁻¹ s * gaussSum (χ^k) ψ := by
    simpa only [gaussSum, AddChar.mulShift_apply, Units.val_mk0, mul_comm s] using
      gaussSum_mulShift_eq (χ^k) ψ (Units.mk0 s hs)
  have hG1 := hGauss 1
  rw [pow_one] at hG1
  rw [he]
  simp only [add_mul, 𝓅                     , one_mul, hz, zero_add, hGauss, hG1,
    Fin.sum_univ_three, z659]
  rw [show (0 : Fin 3).val+1=1 by decide, show (1 : Fin 3).val+1=2 by decide,
    show (2 : Fin 3).val+1=3 by decide, pow_one]

end z508

namespace z508

open Finset

private abbrev Pattern := Fin 4 → Fin 3

private def z568 (k : Pattern) : ℕ := ∑ i, z659 (k i)

private def z551 : Finset Pattern := 𝒶.filter           (fun k => 4 ∣ z568 k)

private theorem z398 : z551.card = 21 := by decide

private noncomputable def z643 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a : Fin 4 → F) (k : Pattern) : ℂ :=
  ∏ i, ((χ^z659 (k i))⁻¹) (a i) * gaussSum (χ^z659 (k i)) ψ

private theorem z41 {F : Type} [Field F]
    (χ : MulChar F ℂ) (k : Pattern) {t : F} (ht : t ≠ 0) :
    (∏ i, ((χ^z659 (k i))⁻¹) t) = (χ^(z568 k))⁻¹ t := by
  classical
  unfold z568
  suffices ∀ S : Finset (Fin 4),
    (∏ i ∈ S, ((χ^z659 (k i))⁻¹) t) = (χ^(∑ i ∈ S, z659 (k i)))⁻¹ t from this _
  intro S
  induction S using 𝓔                   with
  | empty => simp [MulChar.one_apply ht.isUnit]
  | insert i S hi ih =>
    rw [𝔗                  hi, 𝕔                 hi, ih, pow_add, mul_inv_rev, MulChar.mul_apply]
    ring

private theorem z258 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (n : ℕ) :
    (∑ t ∈ (𝒶           : Finset F).erase 0, (χ^n)⁻¹ t) =
      if 4 ∣ n then (𝒢            F : ℂ)-1 else 0 := by
  classical
  have he : ((χ^n)⁻¹ : MulChar F ℂ) = 1 ↔ 4 ∣ n := by
    rw [inv_eq_one, ← orderOf_dvd_iff_pow_eq_one, hχ]
  by_cases hn : 4 ∣ n
  · rw [if_pos hn, he.mpr hn]
    calc
      _ = ∑ _ ∈ (𝒶           : Finset F).erase 0, (1 : ℂ) := by
        apply 𝒪                rfl
        intro t ht
        exact MulChar.one_apply (𝒴.mp                ht).1.isUnit
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
          𝕤            𝔳               , 𝓀           ]
  · rw [if_neg hn]
    have h := MulChar.sum_eq_zero_of_ne_one (fun hr => hn (he.mp hr))
    rw [← 𝓏                    _ _ (mem_univ (0 : F)), MulChar.map_zero, add_zero] at h
    exact h

private theorem z243 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) :
    (𝒢            F : ℂ) * (count a 0 : ℂ) = (𝒢            F : ℂ)^4 +
      ((𝒢            F : ℂ)-1) * ∑ k ∈ z551, z643 χ ψ a k := by
  classical
  have ht (t : F) (ht : t ≠ 0) :
      (∏ i, z546 ψ (t*a i)) =
        ∑ k : Pattern, (χ^z568 k)⁻¹ t * z643 χ ψ a k := by
    calc
      _ = ∏ i : Fin 4, ∑ j : Fin 3,
          ((χ^z659 j)⁻¹) (t*a i) * gaussSum (χ^z659 j) ψ :=
        𝓙                 rfl (fun i _ => z344 hχ hψ (mul_ne_zero ht (ha i)))
      _ = _ := by
        rw [𝕖               ]
        apply 𝒪                rfl
        intro k _
        simp_rw [map_mul, mul_assoc, 𝓖                      , ← mul_assoc,
          z41 χ k ht, z643]
        rw [𝓖                      , mul_assoc]
  have hz : (∏ i : Fin 4, z546 ψ ((0 : F)*a i)) = (𝒢            F : ℂ)^4 := by
    simp [z546]
  have hS := z404 hψ a
  rw [← 𝓏                    _ _ (mem_univ (0 : F)), hz, add_comm] at hS
  rw [hS]
  congr 1
  calc
    _ = ∑ k : Pattern, ∑ t ∈ (𝒶           : Finset F).erase 0,
        (χ^z568 k)⁻¹ t * z643 χ ψ a k := by
      rw [← 𝔃              ]
      exact 𝒪                rfl (fun t ht' => ht t (𝒴.mp                ht').1)
    _ = _ := by
      simp only [← 𝔜             , z258 χ hχ, ite_mul, zero_mul,
        z551, 𝒸             , 𝓹                , mul_ite, mul_zero]

private theorem z456 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) {x : F} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  classical
  have hc : 0 < 𝒢            Fˣ := 𝔳               
  have h : x^𝒢            Fˣ = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg (fun u : Fˣ => (u : F)) (pow_card_eq_one (x := Units.mk0 x hx))
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hc,by rw [← map_pow,h,map_one]⟩ :
    IsOfFinOrder (χ x)).norm_eq_one

private theorem z599 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) :
    ‖∑ k ∈ z551, z643 χ ψ a k‖ ≤ 21 * (𝒢            F : ℝ)^2 := by
  have hG (j : Fin 3) : χ^z659 j ≠ 1 := by
    intro h
    have he := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at he
    have hJ := j.isLt
    unfold z659 at he
    omega
  have hLocal (k : Pattern) : ‖z643 χ ψ a k‖ = (𝒢            F : ℝ)^2 := by
    unfold z643
    rw [norm_prod]
    simp_rw [norm_mul, z456 _ (ha _), one_mul, z577 (hG _) hψ]
    rw [𝓣                , 𝓾               , 𝓶               ,
      show (4 : ℕ) = 2*2 by decide, pow_mul, 𝔱            (by positivity)]
  calc
    _ ≤ ∑ k ∈ z551, ‖z643 χ ψ a k‖ := norm_sum_le _ _
    _ = _ := by simp [hLocal, z398, nsmul_eq_mul]

theorem z261 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (a : Fin 4 → ZMod p) (ha : ∀ i, a i ≠ 0) :
    ‖(count a 0 : ℂ)-(p : ℂ)^3‖ ≤ 21 * (p : ℝ)*((p : ℝ)-1) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 4
  have hD : 4 ∣ 𝒢            (ZMod p) - 1 := by rw [𝓦        ]; omega
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hD hζ
  let ψ : AddChar (ZMod p) ℂ := 𝕥              
  have hψ : ψ.IsPrimitive := 𝓿                           p
  have hId := z243 hχ hψ a ha
  have hBound := z599 hχ hψ a ha
  rw [𝓦        ] at hId hBound
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hSub : (p : ℂ)*((count a 0 : ℂ)-(p : ℂ)^3) =
      ((p : ℂ)-1)*∑ k ∈ z551, z643 χ ψ a k := by
    rw [mul_sub, hId]
    ring
  have hAbs : ‖(p : ℂ)-1‖ = (p : ℝ)-1 := by
    rw [show (p : ℂ)-1 = ((p : ℝ)-1 : ℝ) by push_cast; rfl, 𝕓                ,
      𝒵               , abs_of_nonneg (sub_nonneg.mpr hp1)]
  have hMul := congrArg norm hSub
  simp only [norm_mul, 𝔴                   , hAbs] at hMul
  apply (mul_le_mul_iff_right₀ hpPos).mp
  rw [hMul]
  calc
    _ ≤ ((p : ℝ)-1) * (21 * (p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hBound (sub_nonneg.mpr hp1)
    _ = _ := by ring

end z508

namespace z288

open Filter Set ArithmeticFunction vonMangoldt
open scoped Topology

private theorem z228 {n : ℕ} (hn : 0 < n) {x : ℝ} :
    ((x-1) * 𝒞        (n : ℝ)) / (n : ℝ)^x ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ)^x = n * 𝒯        ((x-1) * 𝒞        (n : ℝ)) := by
    conv_lhs => rw [show x = 1+(x-1) by ring, 𝓯             hnR, 𝕘            ,
      𝓭                    hnR, mul_comm (𝒞        _)]
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hnR (𝕡            _)) hnR).mpr
  set t := (x-1) * 𝒞        (n : ℝ)
  have ht : t ≤ 𝒯        t := by linarith [𝓥                   t]
  calc
    _ = (n : ℝ) * t := by ring
    _ ≤ (n : ℝ) * 𝒯        t := mul_le_mul_of_nonneg_left ht hnR.le
    _ = _ := by simp

theorem z94 {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ (p : ZMod q) = a} => (1 : ℝ) / p.val) := by
  classical
  intro hS
  let P : Set ℕ := {p | p.Prime ∧ (p : ZMod q) = a}
  let W (n : ℕ) : ℝ := P.indicator (fun n => (1 : ℝ)/n) n +
    (if n.Prime then 0 else residueClass a n)/n
  have hw1 : Summable (P.indicator (fun n => (1 : ℝ)/n)) :=
    (summable_subtype_iff_indicator (s := P)).mp hS
  have hW : Summable W := hw1.add (summable_residueClass_non_primes_div a)
  let F (x : ℝ) (n : ℕ) : ℝ := (x-1) * (residueClass a n / (n : ℝ)^x)
  have hOne : Tendsto (fun x : ℝ => x-1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      continuous_id.continuousWithinAt
    simpa only [sub_self] using ht.sub_const (1 : ℝ)
  have hPoint (n : ℕ) : Tendsto (fun x : ℝ => F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, residueClass]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast 𝒩                  hn
    have hDen : Continuous (fun x : ℝ => (n : ℝ)^x) := Ā                          (by positivity)
    have hct : Tendsto (fun x : ℝ => residueClass a n / (n : ℝ)^x) (𝓝[>] (1 : ℝ))
        (𝓝 (residueClass a n / (n : ℝ)^ (1 : ℝ))) :=
      tendsto_const_nhds.div hDen.continuousAt.continuousWithinAt (𝔡                    hnR _).ne'
    simpa only [F, zero_mul] using hOne.mul hct
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ∈ Ioc (1 : ℝ) 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have hMajor : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), ∀ n : ℕ, ‖F x n‖ ≤ W n := by
    filter_upwards [hNear] with x hx n
    have hnon : 0 ≤ F x n := mul_nonneg (sub_nonneg.mpr hx.1.le)
      (div_nonneg (residueClass_nonneg a n) (by positivity))
    rw [𝒵               , abs_of_nonneg hnon]
    by_cases hn : n.Prime
    · by_cases hres : (n : ZMod q) = a
      · have hin : n ∈ P := ⟨hn,hres⟩
        have hr : residueClass a n = 𝒞        n := by
          simp [residueClass, hres, vonMangoldt_apply_prime hn]
        simp only [W, indicator_of_mem hin, if_pos hn, zero_div, add_zero, F, hr, ← mul_div_assoc]
        exact z228 hn.pos
      · have hnot : n ∉ P := fun h => hres h.2
        have hr : residueClass a n = 0 := by
          simp [residueClass, hres]
        simp [W, F, indicator_of_notMem hnot, hn, hr]
    · have hnot : n ∉ P := fun h => hn h.1
      simp only [W, indicator_of_notMem hnot, if_neg hn, zero_add]
      by_cases h0 : n = 0
      · subst n
        simp [residueClass, F]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast 𝒩                  h0
      have hnR : (0 : ℝ) < n := by linarith
      have hPow : (n : ℝ) ≤ (n : ℝ)^x := by
        nth_rewrite 1 [← 𝕘             (n : ℝ)]
        exact 𝒿                                hn1 hx.1.le
      calc
        _ ≤ 1 * (residueClass a n / (n : ℝ)^x) := mul_le_mul_of_nonneg_right
          (by linarith [hx.2]) (div_nonneg (residueClass_nonneg a n) (by positivity))
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (residueClass_nonneg a n) hnR hPow
  have hSum : Tendsto (fun x : ℝ => ∑' n, F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hW hPoint hMajor
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hcompare : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      (q.totient : ℝ)⁻¹ - C*(x-1) ≤ ∑' n, F x n := by
    filter_upwards [hNear] with x hx
    have hx0 : 0 < x-1 := sub_pos.mpr hx.1
    have hm := mul_le_mul_of_nonneg_left (hC hx) hx0.le
    rw [mul_sub, mul_div_cancel₀ _ hx0.ne', ← tsum_mul_left] at hm
    simpa only [F, mul_comm C] using hm
  have hlim : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C*(x-1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hOne.const_mul C)
  have hzero := le_of_tendsto_of_tendsto hlim hSum hcompare
  exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))) hzero

end z288

namespace z288

open Finset ZMod

theorem z297 {ι : Type} (S : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)) :
    ∃ a : ℕ, ∀ i ∈ S, a ≡ r i [MOD m i] := by
  classical
  induction S using 𝓔                   with
  | empty => exact ⟨0, fun i hi => (Ģ                   i hi).elim⟩
  | insert i S hi ih =>
    have hSub : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (m j).Coprime (m k) :=
      fun j hj k hk hne => hm j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne
    obtain ⟨a,ha⟩ := ih hSub
    have hcop : (m i).Coprime (∏ j ∈ S, m j) :=
      𝓊                      fun j hj => hm i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    let A := 𝔣                    hcop (r i) a
    refine ⟨A.val, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact A.property.1
    · exact (A.property.2.of_dvd (𝓐                      m hj)).trans (ha j hj)

private def signInt (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem z352 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ a : ℕ, ¬p ∣ a ∧ quadraticChar (ZMod p) (a : ZMod p) = s := by
  let : Fact p.Prime := ⟨hp⟩
  rcases hs with rfl | rfl
  · exact ⟨1, hp.not_dvd_one, by simp⟩
  · obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ringChar_zmod_n])
    have h0 : a ≠ 0 := fun h => by simp [h] at ha
    refine ⟨a.val, ?_, by simpa only [𝒲                    ] using ha⟩
    intro hd
    apply h0
    rw [← 𝒲                     a]
    exact (𝒜                        _ _).2 hd

private def z581 (P : Finset ℕ) (s : P → ZMod 2) : ℕ :=
  if h : 2 ∈ P then (if s ⟨2,h⟩ = 0 then 7 else 3) else 7

private theorem z401 (P : Finset ℕ) (s : P → ZMod 2) :
    z581 P s = 7 ∨ z581 P s = 3 := by
  unfold z581
  split
  · split <;> simp
  · simp

theorem z200 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ∃ (M : ℕ) (u : ZMod M), 0 < M ∧ IsUnit u ∧
      ∀ (p : ℕ) (hp : p.Prime), (p : ZMod M) = u →
        p % 4 = 3 ∧ ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l) := by
  classical
  let Q := (𝒶           : Finset P).filter (fun p => p.val ≠ 2)
  let m : P → ℕ := Subtype.val
  let sym (l : P) := if l.val % 4 = 1 then signInt (s l) else -signInt (s l)
  have hs (l : P) : sym l = 1 ∨ sym l = -1 := by
    unfold sym signInt
    split <;> split <;> norm_num
  have choose_r (l : P) : ∃ r : ℕ, l ∈ Q →
      (letI : Fact l.val.Prime := ⟨hP l.val l.property⟩
       ¬ l.val ∣ r ∧ quadraticChar (ZMod l.val) (r : ZMod l.val) = sym l) := by
    by_cases hq : l ∈ Q
    · have hn : l.val ≠ 2 := (𝒱.mp                 hq).2
      obtain ⟨r,hr⟩ := z352 (hP l.val l.property) hn (hs l)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨1, fun h => (hq h).elim⟩
  choose r hr using choose_r
  obtain ⟨v,hv⟩ := z297 Q m r (by
    intro i _ j _ hne
    have hi := hP i.val i.property
    have hj := hP j.val j.property
    exact hi.coprime_iff_not_dvd.mpr
      (fun hd => hne (Subtype.ext ((𝓇                          hi hj).mp hd))))
  let L := ∏ l ∈ Q, m l
  have hL : 0 < L := 𝓋               fun l _ => (hP l.val l.property).pos
  have h8 : (8 : ℕ).Coprime L := by
    apply 𝓊                     
    intro l hl
    have hprime := hP l.val l.property
    have hn := (𝒱.mp                 hl).2
    rw [show (8 : ℕ) = 2^3 by decide]
    apply 𝖜                   
    exact (𝒬.coprime_iff_not_dvd.mpr            
      (fun h => hn (((𝓇                          𝒬             hprime).mp h).symm)))
  let r8 := z581 P s
  let A := 𝔣                    h8 r8 v
  let M := 8*L
  have hM : 0 < M := 𝕯           (by decide) hL
  have hmod8 (p : ℕ) (hp : p ≡ A.val [MOD M]) : p % 8 = r8 := by
    have hsmall := (hp.of_dvd (dvd_mul_right 8 L)).trans A.property.1
    have hlt : r8 < 8 := (z401 P s).elim (fun h => by change r8 = _ at h; omega) (fun h => by change r8 = _ at h; omega)
    exact (show p % 8 = r8 % 8 from hsmall).trans (𝔾                hlt)
  have hmodl (p : ℕ) (hp : p ≡ A.val [MOD M]) (l : P) (hl : l ∈ Q) :
      (p : ZMod l.val) = (r l : ZMod l.val) := by
    have hD : l.val ∣ L := 𝓐                      m hl
    have h₁ : p ≡ A.val [MOD l.val] := hp.of_dvd (hD.trans (dvd_mul_left L 8))
    have h₂ : A.val ≡ v [MOD l.val] := A.property.2.of_dvd hD
    exact (𝓁                           p (r l) l.val).mpr (h₁.trans (h₂.trans (hv l hl)))
  have hUnit : IsUnit (A.val : ZMod M) := by
    apply (𝔐                       _ _).mpr
    have ha8 := hmod8 A.val 𝕦            
    have hOdd : ¬ 2 ∣ A.val := by
      rcases z401 P s with h | h <;> change r8 = _ at h <;> omega
    have hc2 : A.val.Coprime 2 := (𝒬.coprime_iff_not_dvd.mpr             hOdd).symm
    have hct : A.val.Coprime L := 𝓊                      fun l hl => by
      have hn : ¬ l.val ∣ A.val := by
        intro hD
        have hz : (A.val : ZMod l.val) = 0 := (𝒜                        _ _).2 hD
        rw [hmodl A.val 𝕦             l hl] at hz
        exact (hr l hl).1 ((𝒜                        _ _).1 hz)
      exact ((hP l.val l.property).coprime_iff_not_dvd.mpr hn).symm
    exact (show A.val.Coprime 8 from by
      exact hc2.pow_right 3).mul_right hct
  refine ⟨M, (A.val : ZMod M), hM, hUnit, ?_⟩
  intro p hp he
  let : Fact p.Prime := ⟨hp⟩
  have hmod := (𝓁                           _ _ _).mp he
  have hp8 := hmod8 p hmod
  have h3 : p % 4 = 3 := by
    rcases z401 P s with h | h <;> change r8 = _ at h <;> omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨h3, fun l => ?_⟩
  by_cases hl2 : l.val = 2
  · have hmem : 2 ∈ P := hl2 ▸ l.property
    have hl : l = ⟨2,hmem⟩ := Subtype.ext hl2
    subst l
    change legendreSym p 2 = signInt (s ⟨2,hmem⟩)
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    have hodd : p%2 ≠ 0 := by omega
    rw [if_neg hodd]
    by_cases he : s ⟨2,hmem⟩ = 0
    · simp [r8, z581, hmem, signInt, he]
    · simp [r8, z581, hmem, signInt, he]
  · have hl : l ∈ Q := mem_filter.mpr ⟨mem_univ _, hl2⟩
    let : Fact l.val.Prime := ⟨hP l.val l.property⟩
    have hLQ : legendreSym l.val (p : ℤ) = sym l := by
      change quadraticChar (ZMod l.val) ((p : ℤ) : ZMod l.val) = _
      rw [𝒳               , hmodl p hmod l hl]
      exact (hr l hl).2
    by_cases hl1 : l.val%4 = 1
    · rw [legendreSym.quadratic_reciprocity_one_mod_four hl1 hp2, hLQ]
      exact if_pos hl1
    · have hlodd := (𝕩                                   Fact.out).mpr hl2
      have hl3 : l.val%4=3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four hl3 h3, hLQ]
      simp [sym, hl1]

theorem z148 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ¬ Summable (fun p : {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
      ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} => (1 : ℝ)/p.val) := by
  intro h
  obtain ⟨M,u,hM,hu,hSymbols⟩ := z200 P hP s
  let : NeZero M := ⟨hM.ne'⟩
  let f (p : {p : ℕ // p.Prime ∧ (p : ZMod M) = u}) :
      {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
        ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} :=
    ⟨p.val, ⟨p.property.1, hSymbols p.val p.property.1 p.property.2⟩⟩
  apply z94 u hu
  exact h.comp_injective (i := f) (fun _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

end z288

namespace z350

open Finset

private def sign (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

private theorem z655 : sign 0 = 1 := by simp [sign]

private theorem z665 : sign 1 = -1 := by simp [sign]

private theorem z649 (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z504 : (1 : ZMod 2) + 1 = 0 := by decide

private theorem z667 (s t : ZMod 2) : sign (s+t) = sign s * sign t := by
  rcases z649 s with rfl | rfl <;> rcases z649 t with rfl | rfl <;>
    simp [z655, z665, z504]

private def z648 {ι : Type} [Fintype ι] (a b : ι → ZMod 2) : ℝ :=
  sign (∑ i, a i * b i)

theorem z567 {ι : Type} [Fintype ι] (a b : ι → ZMod 2) :
    |z648 a b| = 1 := by
  unfold z648 sign
  split <;> norm_num

theorem z390 {ι : Type} [Fintype ι] (a b g : ι → ZMod 2) :
    z648 (a+b) g = z648 a g * z648 b g := by
  simp only [z648, Pi.add_apply, add_mul, 𝓅                     , z667]

theorem z337 {ι : Type} [Fintype ι] (a b g : ι → ZMod 2) :
    z648 a (b+g) = z648 a b * z648 a g := by
  simp only [z648, Pi.add_apply, mul_add, 𝓅                     , z667]

private theorem z566 {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) :
    ∑ g, z648 a g = if a = 0 then (𝒢            (ι → ZMod 2) : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, z648, z655]
  rw [if_neg ha]
  have hOne : ∃ i, a i ≠ 0 := by
    by_contra! hh
    apply ha
    funext i
    exact hh i
  obtain ⟨j,hj⟩ := hOne
  let e : ι → ZMod 2 := fun i => if i = j then 1 else 0
  have hj1 : a j = 1 := (z649 (a j)).resolve_left hj
  have he : z648 a e = -1 := by
    unfold z648
    have hsum : (∑ i, a i * e i) = 1 := by
      rw [Ě                    j]
      · simp [e, hj1]
      · intro i _ hn
        simp [e, hn]
      · simp
    rw [hsum, z665]
  have hshift := 𝓸                 (Equiv.addLeft e)
    (fun g => z648 a (e+g)) (z648 a) (fun _ => rfl)
  have hneg : ∑ g, z648 a (e+g) = -(∑ g, z648 a g) := by
    simp only [z337, he, neg_one_mul, sum_neg_distrib]
  change (∑ g, z648 a (e+g)) = ∑ g, z648 a g at hshift
  rw [hneg] at hshift
  linarith

private theorem z403 {ι : Type} (a b : ι → ZMod 2) :
    a+b=0 ↔ a=b := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun f : ι → ZMod 2 => f i) h
    change a i + b i = 0 at hi
    rcases z649 (a i) with hA | hA <;> rcases z649 (b i) with hB | hB <;>
      simp [hA, hB] at hi ⊢
  · rintro rfl
    funext i
    change a i + a i = 0
    rcases z649 (a i) with h | h <;> simp [h, z504]

theorem z575 {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b : ι → ZMod 2) :
    (∑ g, z648 a g * z648 b g) =
      if a = b then (𝒢            (ι → ZMod 2) : ℝ) else 0 := by
  simp only [← z390, z566, z403]

private noncomputable def bias {ι : Type} [Fintype ι] (S : Finset (ι → ZMod 2))
    (c : (ι → ZMod 2) → ℝ) (g : ι → ZMod 2) : ℝ :=
  1 - ∑ a ∈ S, c a * z648 a g

theorem z432 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (ι → ZMod 2))
    (c : (ι → ZMod 2) → ℝ) (h0 : 0 ∉ S) (hc : ∀ a ∈ S, 0 ≤ c a)
    (hC : ∑ a ∈ S, c a ≤ 1/2) :
    (∀ g, 1/2 ≤ bias S c g) ∧
    (∑ g, bias S c g) = (𝒢            (ι → ZMod 2) : ℝ) ∧
    ∀ a ∈ S, (∑ g, bias S c g * z648 a g) = -(𝒢            (ι → ZMod 2) : ℝ) * c a := by
  classical
  have hN (a : ι → ZMod 2) (ha : a ∈ S) : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hsum (a : ι → ZMod 2) (ha : a ∈ S) : (∑ g, z648 a g) = 0 := by
    rw [z566, if_neg (hN a ha)]
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have hB : (∑ a ∈ S, c a * z648 a g) ≤ ∑ a ∈ S, c a := by
      apply 𝒰                
      intro a ha
      nth_rewrite 2 [← mul_one (c a)]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (z567 a g)) (hc a ha)
    unfold bias
    linarith
  · unfold bias
    rw [𝔮                     , 𝓩               , nsmul_eq_mul, mul_one, 𝔃              ]
    have hZ : (∑ a ∈ S, ∑ g, c a * z648 a g) = 0 := by
      apply Ĩ                 
      intro a ha
      rw [← 𝒸             , hsum a ha, mul_zero]
    rw [hZ, sub_zero, 𝓾               ]
  · intro a ha
    unfold bias
    simp only [sub_mul, one_mul, 𝔮                     , hsum a ha, zero_sub]
    have hinner (b : ι → ZMod 2) :
        (∑ g, (c b * z648 b g) * z648 a g) =
          c b * if b = a then (𝒢            (ι → ZMod 2) : ℝ) else 0 := by
      simp only [mul_assoc, ← 𝒸             , z575]
    rw [show (∑ g : ι → ZMod 2, (∑ b ∈ S, c b * z648 b g) * z648 a g) =
        ∑ b ∈ S, ∑ g, (c b * z648 b g) * z648 a g by
      simp only [𝔜             ]
      exact 𝔃              ]
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', ha, if_true]
    ring

end z350

namespace z133

open Finset

theorem z633 {ι : Type} (w : ι → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    (hns : ¬ Summable w) (T : ℝ) (hT : 0 ≤ T) :
    ∃ S : Finset ι, T ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ T + 1 := by
  classical
  have hSome : ∃ n : ℕ, ∃ S : Finset ι, S.card = n ∧ T ≤ ∑ i ∈ S, w i := by
    by_contra! h
    apply hns
    exact summable_of_sum_le h0 (fun S => (h S.card S rfl).le)
  obtain ⟨S, hn, hlo⟩ := Nat.find_spec hSome
  refine ⟨S, hlo, ?_⟩
  by_cases hs : S = ∅
  · simp [hs]
    linarith
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hsmall : (∑ j ∈ S.erase i, w j) < T := by
      by_contra! hh
      have hmin := Nat.find_min' hSome ⟨S.erase i, rfl, hh⟩
      have hl := Finset.card_erase_lt_of_mem hi
      omega
    have he := 𝓏                    S w hi
    linarith [h1 i]

end z133

namespace z288

open Finset Filter Set z350

private def z671 (P : Finset ℕ) (s : P → ZMod 2) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, p % 4 = 3 ∧
    ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)

theorem z521 {P : Finset ℕ} {s t : P → ZMod 2} {p : ℕ}
    (hs : z671 P s p) (ht : z671 P t p) : s = t := by
  obtain ⟨hp,_,hs⟩ := hs
  obtain ⟨_,_,ht⟩ := ht
  funext l
  have h := (hs l).symm.trans (ht l)
  unfold signInt at h
  rcases z350.z649 (s l) with h₁ | h₁ <;>
    rcases z350.z649 (t l) with h₂ | h₂ <;>
    simp_all

theorem z332 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2)
    (B : ℕ) (hB : 0 < B) (T : ℝ) (hT : 0 ≤ T) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, B < p ∧ z671 P s p) ∧
      T ≤ (∑ p ∈ Q, (1 : ℝ)/p) ∧ (∑ p ∈ Q, (1 : ℝ)/p) ≤ T + 1/(B : ℝ) := by
  classical
  let A := {p : ℕ // z671 P s p}
  let u (p : A) : ℝ := 1/p.val
  let w (p : A) : ℝ := if B < p.val then (B : ℝ)*u p else 0
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hns : ¬ Summable w := by
    intro h
    have he : w =ᶠ[Filter.cofinite] fun p => (B : ℝ)*u p := by
      apply Filter.eventually_cofinite.mpr
      apply (Set.Finite.preimage_embedding (⟨Subtype.val, Subtype.val_injective⟩ : A ↪ ℕ)
        (𝕱              B)).subset
      intro p hp
      change p.val ≤ B
      by_contra! hpc
      exact hp (if_pos hpc)
    apply z148 P hP s
    change Summable u
    have hm := (h.congr_cofinite he).mul_left ((B : ℝ)⁻¹)
    simpa only [← mul_assoc, inv_mul_cancel₀ hBR.ne', one_mul] using hm
  have h0 (p : A) : 0 ≤ w p := by
    unfold w u
    split <;> positivity
  have h1 (p : A) : w p ≤ 1 := by
    unfold w u
    split
    · rename_i hp
      have hpc : (B : ℝ) < p.val := by exact_mod_cast hp
      rw [mul_one_div]
      exact (div_le_one (hBR.trans hpc)).mpr hpc.le
    · norm_num
  obtain ⟨R,hlo,hhi⟩ := z133.z633 w h0 h1 hns ((B : ℝ)*T)
    (mul_nonneg hBR.le hT)
  let emb : A ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let Q := (R.filter fun p => B < p.val).map emb
  have heq : (∑ p ∈ R, w p) = (B : ℝ) * ∑ p ∈ Q, (1 : ℝ)/p := by
    simp only [w, Q, 𝖕             , ← 𝓹                , 𝒸             ]
    rfl
  rw [heq] at hlo hhi
  refine ⟨Q, ?_, (mul_le_mul_iff_right₀ hBR).mp hlo, (mul_le_mul_iff_right₀ hBR).mp ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := 𝖖.mp              hp
    exact ⟨(𝒱.mp                 hq).2, q.property⟩
  · rw [mul_add, mul_one_div, div_self hBR.ne']
    exact hhi

theorem z65 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime)
    (S : Finset (P → ZMod 2)) (c : (P → ZMod 2) → ℝ)
    (h0 : 0 ∉ S) (hc : ∀ a ∈ S, 0 ≤ c a) (hC : ∑ a ∈ S, c a ≤ 1/2)
    (B : ℕ) (hB : 𝒢            (P → ZMod 2) ≤ B) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (Q : Finset ℕ) (pat : ℕ → P → ZMod 2),
      (∀ p ∈ Q, B < p ∧ z671 P (pat p) p) ∧
      (∑ p ∈ Q, (1 : ℝ)/p) ≤ T + 1 ∧
      ∀ a ∈ S, (∑ p ∈ Q, z648 a (pat p) / (p : ℝ)) ≤ -T * c a + 1 := by
  classical
  let G := P → ZMod 2
  let K := (𝒢            G : ℝ)
  have hkNat : 0 < 𝒢            G := 𝔳               
  have hk : 0 < K := by
    dsimp only [K]
    exact_mod_cast hkNat
  have hb : 0 < B := hkNat.trans_le hB
  have hkB : K ≤ (B : ℝ) := by
    dsimp only [K]
    exact_mod_cast hB
  obtain ⟨hpos,hsum,hsigned⟩ := z432 S c h0 hc hC
  let t (g : G) := T * bias S c g / K
  have ht (g : G) : 0 ≤ t g :=
    div_nonneg (mul_nonneg hT (by linarith [hpos g])) hk.le
  have eSmall : (1 : ℝ)/(B : ℝ) ≤ 1/K :=
    one_div_le_one_div_of_le hk hkB
  have hex (g : G) : ∃ Q : Finset ℕ, (∀ p ∈ Q, B < p ∧ z671 P g p) ∧
      t g ≤ (∑ p ∈ Q, (1 : ℝ)/p) ∧ (∑ p ∈ Q, (1 : ℝ)/p) ≤ t g + 1/K := by
    obtain ⟨Q, hQ, hlo, hhi⟩ := z332 P hP g B hb (t g) (ht g)
    exact ⟨Q, hQ, hlo, hhi.trans (add_le_add_right eSmall _)⟩
  choose D hD hLo hHi using hex
  let Q := 𝒶.biUnion           D
  have hin (p : ℕ) (hp : p ∈ Q) : ∃ g : G, p ∈ D g :=
    (mem_biUnion.mp hp).imp fun _ h => h.2
  let pat (p : ℕ) : G := if hp : p ∈ Q then (hin p hp).choose else 0
  have hPat (p : ℕ) (hp : p ∈ Q) : p ∈ D (pat p) := by
    simp only [pat, dif_pos hp]
    exact (hin p hp).choose_spec
  have hPatEq (g : G) (p : ℕ) (hp : p ∈ D g) : pat p = g :=
    z521 ((hD _ p (hPat p (mem_biUnion.mpr ⟨g, mem_univ _, hp⟩))).2) ((hD _ p hp).2)
  have hd : (↑(𝒶           : Finset G) : Set G).PairwiseDisjoint D := by
    intro g _ j _ hne
    apply 𝔹.mpr                   
    intro p hg hj
    exact hne (z521 ((hD _ p hg).2) ((hD _ p hj).2))
  have htSum : (∑ g, t g) = T := by
    have hm : (∑ g : G, bias S c g) = K := hsum
    simp only [t, ← 𝕍             , ← 𝒸             , hm]
    exact mul_div_cancel_right₀ T hk.ne'
  have htWeighted (a : G) (ha : a ∈ S) : ∑ g, t g * z648 a g = -T * c a := by
    calc
      _ = (T / K) * ∑ g, bias S c g * z648 a g := by
        rw [𝒸             ]
        apply 𝒪                rfl
        intro g _
        unfold t
        ring
      _ = _ := by rw [hsigned a ha]; field_simp; ring
  have hOne : (∑ _ : G, (1 : ℝ)/K) = 1 := by
    rw [𝓩               , nsmul_eq_mul, 𝓾               , mul_one_div, div_self hk.ne']
  refine ⟨Q,pat, fun p hp => hD _ p (hPat p hp), ?_, ?_⟩
  · rw [ĩ                  hd]
    calc
      _ ≤ ∑ g, (t g + 1/K) := 𝒰                 fun g _ => hHi g
      _ = T + 1 := by rw [𝓅                     , htSum, hOne]
  · intro a ha
    rw [ĩ                  hd]
    have hbnd (g : G) : (∑ p ∈ D g, z648 a (pat p) / (p : ℝ)) ≤
        t g * z648 a g + 1/K := by
      have he : (∑ p ∈ D g, z648 a (pat p) / (p : ℝ)) =
          (∑ p ∈ D g, (1 : ℝ)/p) * z648 a g := by
        rw [𝔜             ]
        apply 𝒪                rfl
        intro p hp
        rw [hPatEq g p hp]
        ring
      rw [he]
      have hcases : z648 a g = 1 ∨ z648 a g = -1 := by
        have ha := z567 a g
        rcases le_total 0 (z648 a g) with h | h
        · exact Or.inl (by simpa [abs_of_nonneg h] using ha)
        · exact Or.inr (by rw [abs_of_nonpos h] at ha; linarith)
      rcases hcases with h | h
      · simpa only [h, mul_one] using hHi g
      · simp only [h, mul_neg, mul_one]
        have := hLo g
        linarith [show (0 : ℝ) ≤ 1/K by positivity]
    calc
      _ ≤ ∑ g, (t g * z648 a g + 1/K) := 𝒰                 fun g _ => hbnd g
      _ = -T * c a + 1 := by rw [𝓅                     , htWeighted a ha, hOne]

end z288

namespace z288

open Finset z350

private theorem z611 (s t : ZMod 2) : signInt (s + t) = signInt s * signInt t := by
  rcases z350.z649 s with rfl | rfl <;>
    rcases z350.z649 t with rfl | rfl <;>
    simp [signInt, z350.z504]

private theorem z576 (n : ℕ) (s : ZMod 2) :
    signInt ((n : ZMod 2) * s) = (signInt s)^n := by
  induction n with
  | zero => simp [signInt]
  | succ n ih => rw [𝕽            , add_mul, one_mul, z611, ih, pow_succ]

private theorem z615 {ι : Type} (S : Finset ι) (f : ι → ZMod 2) :
    signInt (∑ i ∈ S, f i) = ∏ i ∈ S, signInt (f i) := by
  classical
  induction S using 𝓔                   with
  | empty => simp [signInt]
  | insert i S hi ih => rw [𝕔                 hi, 𝔗                  hi, z611, ih]

private def parity (P : Finset ℕ) (D : ℕ) (l : P) : ZMod 2 := D.factorization l.val

private theorem z389 {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) : D = ∏ l : P, l.val ^ D.factorization l.val := by
  calc
    D = ∏ l ∈ D.primeFactors, l ^ D.factorization l := 𝔞                                       hD
    _ = ∏ l ∈ P, l ^ D.factorization l := by
      apply Ī                  hP
      intro l _ hl
      rw [← 𝔇                        , Finsupp.notMem_support_iff] at hl
      rw [hl, pow_zero]
    _ = _ := by simp

theorem z534 {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) (hn : ¬ IsSquare D) : parity P D ≠ 0 := by
  intro h
  apply hn
  refine ⟨∏ l : P, l.val ^ (D.factorization l.val / 2), ?_⟩
  rw [← pow_two, ← 𝕀              ]
  calc
    D = ∏ l : P, l.val ^ D.factorization l.val := z389 hD hP
    _ = _ := by
      apply 𝓙                 rfl
      intro l _
      have he : (D.factorization l.val : ZMod 2) = 0 := congrFun h l
      obtain ⟨k,hk⟩ := (𝒜                        (D.factorization l.val) 2).mp he
      rw [← pow_mul]
      congr 1
      omega

theorem z110 {P : Finset ℕ} {D p : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) [Fact p.Prime] {s : P → ZMod 2}
    (hs : z671 P s p) :
    (legendreSym p (D : ℤ) : ℝ) = z648 (parity P D) s := by
  obtain ⟨hp,_,hs⟩ := hs
  have hDProd : (D : ℤ) = ∏ l : P, (l.val : ℤ) ^ D.factorization l.val := by
    exact_mod_cast z389 hD hP
  have hInt : legendreSym p (D : ℤ) = signInt (∑ l : P, parity P D l * s l) := by
    rw [hDProd, z615]
    change (legendreSym.hom p) (∏ l : P, (l.val : ℤ)^D.factorization l.val) = _
    rw [map_prod]
    apply 𝓙                 rfl
    intro l _
    rw [map_pow, parity, z576]
    exact congrArg (fun j : ℤ => j ^ D.factorization l.val) (hs l)
  rw [hInt]
  unfold z648 signInt z350.sign
  split <;> norm_num

end z288

namespace z508

open Finset z288 z350

private noncomputable def z386 (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  (count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) : ℝ)/(p : ℝ)^6

theorem z176 (a : Fin 4 → ℕ) (p : ℕ) :
    0 ≤ z386 a p := by unfold z386; positivity

theorem z143 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) :
    z386 a p ≤ 4 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (div_le_iff₀ (pow_pos hp _)).2
  exact_mod_cast z236 hp2 a ha

theorem z186 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hgood : ∀ i, ¬ p ∣ a i) :
    z386 a p =
      1 + ((p : ℝ)-1)/(p : ℝ)^2 * (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℝ) -
        1/(p : ℝ)^3 := by
  classical
  let C := count (fun i => (a i : ZMod p)) 0
  let : Nonempty (z658 (fun i => (a i : ZMod p)) 0) := ⟨⟨fun _ => 0, by simp⟩⟩
  let : Finite (z658 (fun i => (a i : ZMod p)) 0) := by
    unfold z658
    infer_instance
  have hC : 1 ≤ C := ĝ            (α := z658 _ _)
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hzero := z468 hp (fun i => (a i : ZMod p))
    (fun i h => hgood i ((𝒜                        _ _).mp h))
  have hProd : z475 (ZMod p) (∏ i, (a i : ZMod p)) =
      (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℂ) := by
    simp only [z515, legendreSym, 𝒳               , 𝕾            , 𝔉            ]
  rw [hProd] at hzero
  have hReal' : (C : ℝ) = (p : ℝ)^3 +
      (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℝ) * p * ((p : ℝ)-1) := by
    simpa [C, pow_succ, 𝔀             , 𝔫             , 𝕊             ,
      𝔚             , 𝕆             ] using congrArg 𝔄          hzero
  unfold z386
  rw [z185 (by omega : p ≠ 2) a ha hgood]
  change ((p^3 * (C - 1) : ℕ) : ℝ) / (p : ℝ)^6 = _
  rw [𝒷           , 𝒻           , 𝕤            hC, 𝓀           , hReal']
  field_simp

theorem z105 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime)
    (S : Finset (P → ZMod 2)) (c : (P → ZMod 2) → ℝ)
    (h0 : 0 ∉ S) (hc : ∀ a ∈ S, 0 ≤ c a) (hC : ∑ a ∈ S, c a ≤ 1/2)
    (B : ℕ) (hB : 𝒢            (P → ZMod 2) ≤ B) (hPB : ∀ l ∈ P, l ≤ B)
    (T : ℝ) (hT : 0 ≤ T) (hTB : T + 1 ≤ (B : ℝ)) :
    ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p % 4 = 3 ∧ B < p) ∧
      (∑ p ∈ Q, (1 : ℝ)/p) ≤ T + 1 ∧
      ∀ (a : Fin 4 → ℕ), (∀ i, (4 : ℕ).Full (a i)) →
        let D := ∏ i, a i
        D ≠ 0 → D.primeFactors ⊆ P → parity P D ∈ S →
          (∏ p ∈ Q, z386 a p) ≤ 𝒯        (-T * c (parity P D) + 2) := by
  classical
  obtain ⟨Q,pat,hQ,hMass,hS⟩ := z65 P hP S c h0 hc hC B hB T hT
  have hBR : 0 < (B : ℝ) := by linarith
  refine ⟨Q, (fun p hp => ?_), hMass, ?_⟩
  · obtain ⟨hBp,hprime,h3,_⟩ := hQ p hp
    exact ⟨hprime,h3,hBp⟩
  intro a ha D hD hSupport hPar
  let chi (p : ℕ) := z648 (parity P D) (pat p)
  have hR (p : ℕ) (hp : p ∈ Q) : 0 < (p : ℝ) :=
    hBR.trans (by exact_mod_cast (hQ p hp).1)
  have hquad : (∑ p ∈ Q, (1 : ℝ)/(p : ℝ)^2) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ Q, (1/(B : ℝ)) * (1/(p : ℝ)) := by
        apply 𝒰                
        intro p hp
        have hPB' : (B : ℝ) ≤ p := by exact_mod_cast (hQ p hp).1.le
        rw [pow_two, ← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hBR hPB') (div_nonneg zero_le_one (hR p hp).le)
      _ = (1/(B : ℝ)) * ∑ p ∈ Q, (1 : ℝ)/p := (𝒸              _ _ _).symm
      _ ≤ (1/(B : ℝ)) * (B : ℝ) := mul_le_mul_of_nonneg_left (hMass.trans hTB) (by positivity)
      _ = 1 := one_div_mul_cancel hBR.ne'
  have hlocal (p : ℕ) (hp : p ∈ Q) :
      z386 a p ≤ 𝒯        (chi p / (p : ℝ) + 1/(p : ℝ)^2) := by
    obtain ⟨hpB,hpSym⟩ := hQ p hp
    obtain ⟨hpPrime,hp3,_⟩ := hpSym
    let : Fact p.Prime := ⟨hpPrime⟩
    have hgood (i : Fin 4) : ¬p ∣ a i := by
      intro hd
      have hdiv : p ∣ D := hd.trans (𝓐                      a (𝓺               i))
      have hmem : p ∈ D.primeFactors := 𝓆.mpr                    ⟨hpPrime,hdiv,hD⟩
      exact (not_le_of_gt hpB) (hPB p (hSupport hmem))
    have hSign := z110 hD hSupport (hQ p hp).2
    have h1 : -1 ≤ chi p := by
      have he : |chi p| = 1 := z567 _ _
      exact neg_le_of_abs_le he.le
    have hp0 : (p : ℝ) ≠ 0 := (hR p hp).ne'
    have hnon : 0 ≤ (1/(p : ℝ)^3) := by positivity
    rw [z186 hp3 a ha hgood, hSign]
    change 1 + ((p : ℝ)-1)/(p : ℝ)^2 * chi p - 1/(p : ℝ)^3 ≤ _
    calc
      _ = 1 + (chi p / p - chi p / (p : ℝ)^2) - 1/(p : ℝ)^3 := by
        field_simp
      _ ≤ 1 + (chi p / p + 1/(p : ℝ)^2) := by
        have hle := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ (p : ℝ)^2)
        linarith [show -(1/(p : ℝ)^2) ≤ chi p / (p : ℝ)^2 by simpa [neg_div] using hle]
      _ ≤ _ := by
        rw [add_comm 1]
        exact 𝓥                   _
  calc
    _ ≤ ∏ p ∈ Q, 𝒯        (chi p / (p : ℝ) + 1/(p : ℝ)^2) :=
      𝓰                   (fun p _ => z176 a p) hlocal
    _ = 𝒯        ((∑ p ∈ Q, chi p/(p : ℝ)) + (∑ p ∈ Q, (1 : ℝ)/(p : ℝ)^2)) := by
      rw [← ĕ           , 𝓅                     ]
    _ ≤ _ := 𝔅.mpr               (by linarith [hS (parity P D) hPar])

end z508

namespace z104

open Finset Filter
open scoped Topology

private def z552 (B : ℕ) : Finset ℕ := (𝓍            (B+1)).filter 𝓮        

theorem z438 {B p : ℕ} : p ∈ z552 B ↔ p.Prime ∧ p ≤ B := by
  simp [z552, and_comm]

private theorem z264 (B : ℕ) : B.factorial.primeFactors = z552 B := by
  ext p
  rw [𝓆                   , z438]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,𝕫                     _⟩

private theorem z300 {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [𝕐                           hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := 𝔷                   
    (s := 𝔔          1 k) (f := fun i => B/p^i) (fun i _ => 𝖑           _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem z174 {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Į           hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (𝓻               _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := 𝕻                  
        ((𝓪          _ hp).le.trans (𝔒                       p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

theorem z318 {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ z552 B, 𝒞        p / (p : ℝ)) ≤ 2*𝒞        B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ z552 B, (B.factorial.factorization p : ℝ)*𝒞        p) =
      𝒞        (B.factorial : ℝ) := by
    rw [𝔰                                , Finsupp.sum, 𝔇                        ,
      z264]
  have hFact : 𝒞        (B.factorial : ℝ) ≤ (B : ℝ)*𝒞        B := by
    rw [← 𝓨           ]
    apply 𝓠               (by exact_mod_cast 𝖌                 B)
    exact_mod_cast 𝕵                    B
  calc
    _ ≤ ∑ p ∈ z552 B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*𝒞        p) := by
      apply 𝒰                
      intro p hp
      obtain ⟨hPrime,hpB⟩ := z438.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ 𝒞        p := 𝓎               (by exact_mod_cast hPrime.pos)
      have hq := z174 hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast z300 hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*𝒞        p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * 𝒞        p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*𝒞        (B.factorial : ℝ) := by rw [← 𝒸             , hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*𝒞        B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

theorem z294 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B →
      𝒯        (21 * ∑ p ∈ z552 B, (1 : ℝ)/p) ≤ C * (B : ℝ)^η := by
  have ht : Tendsto (fun n : ℕ => 𝒞        (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (42/η))
  let small : ℝ := ∑ p ∈ z552 K, (21 : ℝ)/p
  refine ⟨𝒯        small,𝕡            _,?_⟩
  intro B hB
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hSmall : (∑ p ∈ (z552 B).filter (fun p => p < K), (21 : ℝ)/p) ≤ small := by
    apply 𝓂                                    
    · intro p hp
      obtain ⟨hp,hlt⟩ := 𝒱.mp                 hp
      exact z438.mpr ⟨(z438.mp hp).1,hlt.le⟩
    · intro p _ _
      positivity
  have hLarge : (∑ p ∈ (z552 B).filter (fun p => ¬p < K), (21 : ℝ)/p) ≤
      (η/2) * (∑ p ∈ z552 B, 𝒞        p/(p : ℝ)) := by
    rw [𝒸             ]
    calc
      _ ≤ ∑ p ∈ (z552 B).filter (fun p => ¬p < K), (η/2)*(𝒞        p/(p : ℝ)) := by
        apply 𝒰                
        intro p hp
        obtain ⟨hp,hlt⟩ := 𝒱.mp                 hp
        have hpR : 0 < (p : ℝ) := by exact_mod_cast (z438.mp hp).1.pos
        have h := (div_le_iff₀ hη).mp (hK p (not_lt.mp hlt))
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hpR.le
      _ ≤ _ := by
        apply 𝓂                                     (𝔸                    _ _)
        intro p hp _
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (z438.mp hp).1.pos
        exact mul_nonneg (by positivity) (div_nonneg (𝓎               hp1) (by positivity))
  have hBnd := hLarge.trans (mul_le_mul_of_nonneg_left (z318 hB)
    (by positivity : 0 ≤ η/2))
  have hMass : (21 * ∑ p ∈ z552 B, (1 : ℝ)/p) ≤ small + η*𝒞        B := by
    simp only [𝒸             , mul_one_div]
    rw [← Finset.sum_filter_add_sum_filter_not (s := z552 B) (p := fun p => p < K)]
    linarith
  rw [𝓭                    hBR, ← 𝖈           ]
  exact 𝔅.mpr               (by linarith)

end z104

namespace z508

open Finset

private theorem z506 {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : Fin 4 → R) (u : R) :
    count a u = count (fun i => e (a i)) (e u) := by
  let E : (Fin 4 → R) ≃ (Fin 4 → S) := Equiv.piCongrRight (fun _ => e.toEquiv)
  apply 𝓓              (E.subtypeEquiv ?_)
  intro x
  have he : e (∑ i, a i*(x i)^4) = ∑ i, e (a i)*(e (x i))^4 := by simp
  change (∑ i, a i*(x i)^4) = u ↔ (∑ i, e (a i)*(e (x i))^4) = e u
  rw [← he, e.injective.eq_iff]

private def z445 {R S : Type} [CommRing R] [CommRing S]
    (a : Fin 4 → R × S) (u : R × S) :
    z658 a u ≃ z658 (fun i => (a i).1) u.1 × z658 (fun i => (a i).2) u.2 where
  toFun v := ⟨⟨fun i => (v.val i).1, by
      have h := congrArg (RingHom.fst R S) v.property
      simpa only [map_sum,map_mul,map_pow,RingHom.coe_fst] using h⟩,
    ⟨fun i => (v.val i).2, by
      have h := congrArg (RingHom.snd R S) v.property
      simpa only [map_sum,map_mul,map_pow,RingHom.coe_snd] using h⟩⟩
  invFun v := ⟨fun i => (v.1.val i,v.2.val i), by
    apply Prod.ext
    · change RingHom.fst R S (∑ i, a i * (v.1.val i,v.2.val i)^4) = u.1
      simpa only [map_sum, map_mul, map_pow, RingHom.coe_fst] using v.1.property
    · change RingHom.snd R S (∑ i, a i * (v.1.val i,v.2.val i)^4) = u.2
      simpa only [map_sum, map_mul, map_pow, RingHom.coe_snd] using v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def z604 (M : ℕ) (a : Fin 4 → ℕ) (u : ℕ) : ℝ :=
  (count (fun i => (a i : ZMod M)) (u : ZMod M) : ℝ) / (M : ℝ)^3

theorem z395 (M : ℕ) (a : Fin 4 → ℕ) (u : ℕ) : 0 ≤ z604 M a u := by
  unfold z604
  positivity

theorem z516 {m n : ℕ} (hmn : m.Coprime n) (a : Fin 4 → ℕ) (u : ℕ) :
    z604 (m*n) a u = z604 m a u * z604 n a u := by
  let e := 𝓛                     hmn
  unfold z604
  have h := z506 e (fun i => (a i : ZMod (m*n))) u
  simp only [map_natCast] at h
  rw [h]
  unfold count
  rw [𝓓              (z445 _ _), ď            ]
  simp [mul_pow, div_mul_div_comm, 𝒷           ]

private theorem z496 (a : Fin 4 → ℕ) (u : ℕ) : z604 1 a u = 1 := by
  let S := z658 (fun i => (a i : ZMod 1)) (u : ZMod 1)
  let z : S := ⟨fun _ => 0, Subsingleton.elim _ _⟩
  let : Unique S := ⟨⟨z⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  unfold z604 count
  change (𝓃        S : ℝ) / ((1 : ℕ) : ℝ)^3 = 1
  simp

theorem z451 {ι : Type} (S : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j))
    (a : Fin 4 → ℕ) (u : ℕ) :
    z604 (∏ i ∈ S, m i) a u = ∏ i ∈ S, z604 (m i) a u := by
  classical
  induction S using 𝓔                   with
  | empty => simp [z496]
  | insert i S hi ih =>
    have hp : (m i).Coprime (∏ j ∈ S, m j) :=
      𝓊                      fun j hj => hm i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    have hm' : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (m v).Coprime (m w) :=
      fun v hv w hw h => hm v (mem_insert_of_mem hv) w (mem_insert_of_mem hw) h
    rw [prod_insert hi, prod_insert hi, z516 hp, ih hm']

theorem z208 (M : ℕ) (a : Fin 4 → ℕ) {u v : ℕ} (h : u ≡ v [MOD M]) :
    z604 M a u = z604 M a v := by
  unfold z604
  rw [(𝓁                           u v M).mpr h]

theorem z306 (p : ℕ) (a : Fin 4 → ℕ) :
    z604 (p*p) a p = z386 a p := by
  unfold z604 z386
  congr 1
  push_cast
  ring

theorem z233 (M : ℕ) [NeZero M] (a : Fin 4 → ℕ) (u : ℕ) :
    z604 M a u ≤ M := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  let U := z658 (fun i => (a i : ZMod M)) (u : ZMod M)
  have hcount : 𝓃        U ≤ M^4 := by
    have h := 𝓉                             (fun x : U => x.val) Subtype.val_injective
    rw [Ř           , 𝒦                        (α := Fin 4), 𝓶               ,
      𝒦                        (α := ZMod M), 𝓦        ] at h
    exact h
  apply (div_le_iff₀ (pow_pos hM _)).mpr
  change (𝓃        U : ℝ) ≤ (M : ℝ) * (M : ℝ)^3
  rw [← pow_succ']
  exact_mod_cast hcount

private theorem z511 {p : ℕ} [Fact p.Prime] (a : Fin 4 → ℕ)
    (hgood : ∀ i, ¬ p ∣ a i) :
    (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℝ) ≤ 1 := by
  have hu : (((∏ i, a i : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    simp only [𝒳               , 𝕾            , 𝔉            ]
    exact 𝕚.mpr                       (fun i _ h => hgood i ((𝒜                        _ _).mp h))
  rcases legendreSym.eq_one_or_neg_one p hu with h | h <;> rw [h] <;> norm_num

theorem z113 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hgood : ∀ i, ¬ p ∣ a i) :
    z386 a p ≤ 1+1/(p : ℝ) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : 0 < (p : ℝ) := by linarith
  have hχ := z511 a hgood
  have hq : 0 ≤ ((p : ℝ)-1)/(p : ℝ)^2 := by positivity
  have h1 : ((p : ℝ)-1)/(p : ℝ)^2 ≤ 1/(p : ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hp0 _) hp0).mpr
    nlinarith
  rw [z186 hp a ha hgood]
  have hle := mul_le_mul_of_nonneg_left hχ hq
  linarith [show 0 ≤ (1 : ℝ)/(p : ℝ)^3 by positivity]

theorem z134 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hgood : ∀ i, ¬ p ∣ a i) :
    z386 a p ≤ 1+21/(p : ℝ) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpOdd := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr hp2
  rcases 𝓡.mp                    hpOdd with h1 | h3
  · let N := count (fun i => (a i : ZMod p)) 0
    have hBnd := z261 h1 (fun i => (a i : ZMod p))
      (fun i h => hgood i ((𝒜                        _ _).mp h))
    have hN : (N : ℝ) - (p : ℝ)^3 ≤ 21*(p : ℝ)*((p : ℝ)-1) := by
      have hh : ((N : ℂ)-(p : ℂ)^3).re ≤ ‖(N : ℂ)-(p : ℂ)^3‖ := Complex.re_le_norm _
      exact (by simpa [pow_succ, 𝔚             , 𝔀             , 𝔫             ] using
        hh.trans hBnd)
    have hLift : (count (fun i => (a i : ZMod (p*p))) (p : ZMod (p*p)) : ℝ) ≤
        (p : ℝ)^3 * N := by
      rw [z185 hp2 a ha hgood]
      exact_mod_cast 𝔎                   (p^3) (Ş          N 1)
    unfold z386
    calc
      _ ≤ ((p : ℝ)^3*N)/(p : ℝ)^6 := div_le_div_of_nonneg_right hLift (by positivity)
      _ = (N : ℝ)/(p : ℝ)^3 := by field_simp
      _ ≤ ((p : ℝ)^3+21*(p : ℝ)*((p : ℝ)-1))/(p : ℝ)^3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hp0 _)).mpr
        have hd : (1+21/(p : ℝ))*(p : ℝ)^3 = (p : ℝ)^3+21*(p : ℝ)^2 := by field_simp
        rw [hd]
        nlinarith
  · apply (z113 h3 a ha hgood).trans
    linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 21) hp0.le]

end z508

namespace z508

open Finset z288 z104

private def z446 (B : ℕ) : Finset ℕ := (z552 B).erase 2

private def z620 (Q : Finset ℕ) : Prop := ∀ p ∈ Q, p.Prime ∧ p ≠ 2

private def z408 (Q : Finset ℕ) : ℕ := 16 * ∏ p ∈ Q, p*p

private def z436 (Q : Finset ℕ) (u : ℕ) : Prop :=
  (u ≡ 8 [MOD 16]) ∧ ∀ p ∈ Q, u ≡ p [MOD p*p]

theorem z299 (B : ℕ) : z620 (z446 B) := by
  intro p hp
  obtain ⟨hp2,hp'⟩ := 𝒴.mp                hp
  exact ⟨(z438.mp hp').1,hp2⟩

private theorem z123 {Q : Finset ℕ} (hQ : z620 Q) :
    ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (i*i).Coprime (j*j) := by
  intro i hi j hj hij
  have h := (𝔁                  (hQ i hi).1 (hQ j hj).1).mpr hij
  simpa only [pow_two] using h.pow 2 2

private theorem z253 {Q : Finset ℕ} (hQ : z620 Q) :
    (16 : ℕ).Coprime (∏ p ∈ Q, p*p) := by
  apply 𝓊                     
  intro p hp
  have h := (𝔁                  𝒬             (hQ p hp).1).mpr (hQ p hp).2.symm
  simpa only [pow_two, show (2 : ℕ)^4 = 16 by decide] using h.pow 4 2

theorem z232 {Q : Finset ℕ} (hQ : z620 Q) :
    0 < z408 Q := by
  unfold z408
  exact mul_pos (by decide) (𝓋               fun p hp => mul_pos (hQ p hp).1.pos (hQ p hp).1.pos)

theorem z188 {Q : Finset ℕ} (hQ : z620 Q) :
    ∃ u, z436 Q u := by
  obtain ⟨a,ha⟩ := z297 Q (fun p => p*p) id (z123 hQ)
  let u := 𝔣                    (z253 hQ) 8 a
  refine ⟨u.val, u.property.1, fun p hp => ?_⟩
  exact (u.property.2.of_dvd (𝓐                      (fun p : ℕ => p*p) hp)).trans (ha p hp)

theorem z407 {Q : Finset ℕ} (hQ : z620 Q) {u : ℕ}
    (hu : z436 Q u) (a : Fin 4 → ℕ) :
    z604 (z408 Q) a u =
      z604 16 a 8 * ∏ p ∈ Q, z386 a p := by
  unfold z408
  rw [z516 (z253 hQ),
    z451 Q _ (z123 hQ),
    z208 16 a hu.1]
  congr 1
  apply 𝓙                 rfl
  intro p hp
  rw [z208 _ a (hu.2 p hp), z306]

private theorem z39 {p : ℕ} (a : Fin 4 → ℕ) (h : ¬p ∣ ∏ i, a i) :
    ∀ i, ¬ p ∣ a i := fun i hi => h (hi.trans (𝓐                      a (𝓺               i)))

private theorem z42 {Q : Finset ℕ} (hQ : z620 Q)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (ha0 : ∀ i, 0 < a i)
    (f : ℕ → ℝ) (hf : ∀ p ∈ Q, 0 ≤ f p)
    (hGood : ∀ p ∈ Q, (∀ i, ¬p ∣ a i) → z386 a p ≤ 1+f p) :
    (∏ p ∈ Q, z386 a p) ≤
      (4 : ℝ)^(∏ i, a i : ℕ).primeFactors.card * 𝒯        (∑ p ∈ Q, f p) := by
  classical
  let D := ∏ i, a i
  let bad := Q.filter (fun p => p ∣ D)
  let good := Q.filter (fun p => ¬p ∣ D)
  have hD : D ≠ 0 := (𝓋               fun i _ => ha0 i).ne'
  have hB : bad ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hp,hdiv⟩ := 𝒱.mp                 hp
    exact 𝓆.mpr                    ⟨(hQ p hp).1,hdiv,hD⟩
  have hGoodBnd : (∏ p ∈ good, z386 a p) ≤ 𝒯        (∑ p ∈ Q, f p) := by
    calc
      _ ≤ ∏ p ∈ good, 𝒯        (f p) := by
        apply 𝓰                   (fun p _ => z176 a p)
        intro p hp
        obtain ⟨hp,hpD⟩ := 𝒱.mp                 hp
        exact (hGood p hp (z39 a hpD)).trans (by
          rw [add_comm]
          exact 𝓥                   _)
      _ = 𝒯        (∑ p ∈ good, f p) := (ĕ            _ _).symm
      _ ≤ _ := 𝔅.mpr              
        (𝓂                                     (𝔸                    _ _) fun p hp _ => hf p hp)
  have hBadBnd : (∏ p ∈ bad, z386 a p) ≤ (4 : ℝ)^D.primeFactors.card := by
    calc
      _ ≤ ∏ p ∈ bad, (4 : ℝ) := by
        apply 𝓰                   (fun p _ => z176 a p)
        intro p hp
        have h := hQ p (𝒱.mp                 hp).1
        let : Fact p.Prime := ⟨h.1⟩
        exact z143 h.2 a ha
      _ = (4 : ℝ)^bad.card := 𝓣                 _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (𝕮                   hB)
  rw [← 𝕪                                      (s := Q) (p := fun p => p ∣ D)]
  exact mul_le_mul hBadBnd hGoodBnd (𝔖                  fun p _ => z176 a p)
    (by positivity)

theorem z271 {B : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p%4=3 ∧ B < p)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (ha0 : ∀ i, 0 < a i)
    {u : ℕ} (hu : z436 (z446 B ∪ Q) u) :
    z604 (z408 (z446 B ∪ Q)) a u ≤
      16 * (4 : ℝ)^(∏ i, a i : ℕ).primeFactors.card *
        (𝒯        (21 * ∑ p ∈ z552 B, (1 : ℝ)/p) *
          𝒯        (∑ p ∈ Q, (1 : ℝ)/p)) := by
  classical
  let R := z446 B
  have hDis : Disjoint R Q := by
    apply 𝔹.mpr                   
    intro p hp hq
    exact (not_le_of_gt (hQ p hq).2.2) ((z438.mp (mem_erase.mp hp).2).2)
  have hAll : z620 (R ∪ Q) := by
    intro p hp
    rcases 𝕙.mp                hp with hR | hP
    · exact z299 B p hR
    · exact ⟨(hQ p hP).1,by have := (hQ p hP).2.1; omega⟩
  let f (p : ℕ) : ℝ := if p ∈ R then 21/(p : ℝ) else 1/(p : ℝ)
  have hf (p : ℕ) (_ : p ∈ R ∪ Q) : 0 ≤ f p := by
    unfold f
    split <;> positivity
  have hProduct := z42 hAll a ha ha0 f hf (by
    intro p hp hgood
    let : Fact p.Prime := ⟨(hAll p hp).1⟩
    by_cases hP : p ∈ R
    · simpa only [f, if_pos hP] using z134 (hAll p hp).2 a ha hgood
    · have hq := (𝕙.mp                hp).resolve_left hP
      simpa only [f, if_neg hP] using z113 (hQ p hq).2.1 a ha hgood)
  have hSum : (∑ p ∈ R ∪ Q, f p) ≤
      21 * (∑ p ∈ z552 B, (1 : ℝ)/p) + ∑ p ∈ Q, (1 : ℝ)/p := by
    rw [Finset.sum_union hDis, 𝒸             ]
    have hA : (∑ p ∈ R, f p) = ∑ p ∈ R, (21 : ℝ)/p := by
      exact 𝒪                rfl (fun p hp => if_pos hp)
    have hB : (∑ p ∈ Q, f p) = ∑ p ∈ Q, (1 : ℝ)/p := by
      exact 𝒪                rfl (fun p hp => if_neg (fun hh => 𝔹.mp                    hDis hh hp))
    rw [hA,hB]
    apply add_le_add_left
    simp only [mul_one_div]
    exact 𝓂                                     (𝕭                   _ _) (fun _ _ _ => by positivity)
  rw [z407 hAll hu a]
  calc
    _ ≤ (16 : ℝ) * ((4 : ℝ)^(∏ i, a i : ℕ).primeFactors.card * 𝒯        (∑ p ∈ R ∪ Q, f p)) :=
      mul_le_mul (z233 16 a 8) hProduct
        (𝔖                  fun p _ => z176 a p) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc, ← 𝖈           ]
      gcongr

end z508

namespace z147

private theorem z490 {p n : ℕ} (hp : p.Prime) (h : (4 : ℕ).Full n) (hn : p ∣ n) :
    p^4 ∣ n := by
  by_cases hz : n = 0
  · simp [hz]
  exact h p (𝓆.mpr                    ⟨hp, hn, hz⟩)

private theorem z563 :
    ∀ a b c : Fin 8, a.val % 2 = 1 → b.val % 2 = 1 →
      (a.val * b.val) % 8 = (c.val*c.val) % 8 → (a.val+b.val) % 8 ≠ 0 := by
  decide

theorem z68 {a b : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b)
    (hSq : IsSquare (a*b)) : ¬ 8 ∣ a+b := by
  obtain ⟨c, hc⟩ := hSq
  have ha2 : a%2=1 := by have := 𝓪          a (by decide : 0 < 2); omega
  have hb2 : b%2=1 := by have := 𝓪          b (by decide : 0 < 2); omega
  let A : Fin 8 := ⟨a%8, 𝓪          _ (by decide)⟩
  let B : Fin 8 := ⟨b%8, 𝓪          _ (by decide)⟩
  let C : Fin 8 := ⟨c%8, 𝓪          _ (by decide)⟩
  have hA : A.val%2=1 := by dsimp [A]; rwa [𝓫                  _ (by decide : 2 ∣ 8)]
  have hB : B.val%2=1 := by dsimp [B]; rwa [𝓫                  _ (by decide : 2 ∣ 8)]
  have hC : (A.val*B.val)%8 = (C.val*C.val)%8 := by
    dsimp [A,B,C]
    rw [← 𝕰          , ← 𝕰          , hc]
  intro hn
  apply z563 A B C hA hB hC
  change (a%8+b%8)%8=0
  rw [← ŝ          ]
  exact 𝕟.mp                       hn

theorem z266 {a b c d : ℕ}
    (ha : (4 : ℕ).Full a) (hb : (4 : ℕ).Full b) (hc : (4 : ℕ).Full c) (hd : (4 : ℕ).Full d)
    (hSq : IsSquare (a*b)) (h : (a+b+c+d)%16=8) :
    ¬ 2 ∣ c ∨ ¬ 2 ∣ d := by
  by_contra! hcd
  have h8 : 8 ∣ a+b+c+d := by omega
  have hc16 : 16 ∣ c := z490 𝒬             hc hcd.1
  have hd16 : 16 ∣ d := z490 𝒬             hd hcd.2
  have h8a : 8 ∣ a+b := by omega
  have hab : ¬ 2 ∣ a ∧ ¬ 2 ∣ b := by
    constructor
    · intro hA
      have hB : 2 ∣ b := by omega
      have h16 : 16 ∣ a := z490 𝒬             ha hA
      have h16' : 16 ∣ b := z490 𝒬             hb hB
      omega
    · intro hB
      have hA : 2 ∣ a := by omega
      have h16 : 16 ∣ a := z490 𝒬             ha hA
      have h16' : 16 ∣ b := z490 𝒬             hb hB
      omega
  exact z68 hab.1 hab.2 hSq h8a

theorem z246 {p a b c d : ℕ} (hp : p.Prime)
    (ha : (4 : ℕ).Full a) (hb : (4 : ℕ).Full b)
    (hc : (4 : ℕ).Full c) (hd : (4 : ℕ).Full d)
    (hn : p ∣ a+b+c+d) (hn2 : ¬ p^2 ∣ a+b+c+d) :
    (¬ p ∣ c ∨ ¬ p ∣ d) ∨ (¬ p ∣ a ∧ ¬ p ∣ b) := by
  by_cases hcd : ¬ p ∣ c ∨ ¬ p ∣ d
  · exact Or.inl hcd
  push Not at hcd
  have hAB : p ∣ a+b := (𝕂                    hcd.1).mpr
    ((𝕂                    hcd.2).mpr hn)
  right
  constructor
  · intro hA
    have hB : p ∣ b := (Nat.dvd_add_iff_right hA).mpr hAB
    apply hn2
    have h₄ : p^4 ∣ a+b+c+d := 𝔢           (𝔢          
      (𝔢           (z490 hp ha hA) (z490 hp hb hB))
      (z490 hp hc hcd.1)) (z490 hp hd hcd.2)
    exact (pow_dvd_pow p (by decide : 2 ≤ 4)).trans h₄
  · intro hB
    have hA : p ∣ a := (𝕂                    hB).mpr hAB
    apply hn2
    have h₄ : p^4 ∣ a+b+c+d := 𝔢           (𝔢          
      (𝔢           (z490 hp ha hA) (z490 hp hb hB))
      (z490 hp hc hcd.1)) (z490 hp hd hcd.2)
    exact (pow_dvd_pow p (by decide : 2 ≤ 4)).trans h₄

private theorem z95 {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, 2 ∣ n.factorization p) : IsSquare n := by
  let f := n.factorization.mapRange (fun v => v/2) (by decide)
  have hf (p : ℕ) : f p = n.factorization p/2 := by simp [f]
  have hle : f ≤ n.factorization := fun p => by rw [hf]; exact Nat.div_le_self _ _
  let m := f.prod (· ^ ·)
  have hm : m ≠ 0 := fun hz => hn ((by simpa [m, hz] using Nat.prod_pow_dvd_of_le_factorization hle) : n = 0)
  have hmf : m.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
  refine ⟨m, ?_⟩
  apply 𝕕                          hn (𝕄               hm hm)
  intro p
  rw [𝒽                     hm hm, Finsupp.add_apply, hmf, hf]
  have he := 𝔏                   (h p)
  omega

private theorem z51 {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) (hSq : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨s, hs⟩ := hSq
  have hs0 : s ≠ 0 := fun he => 𝕄               ha hb (by simp [hs, he])
  apply z95 ha
  intro p
  by_cases hp : p.Prime
  · by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := by
        intro hpb
        have hh := 𝖔           hpa hpb
        rw [hc.gcd_eq_one] at hh
        exact hp.not_dvd_one hh
      have hf := congrArg (fun n : ℕ => n.factorization p) hs
      simp only [𝒽                     ha hb, 𝒽                     hs0 hs0, Finsupp.add_apply,
        𝓼                                    hpb, add_zero] at hf
      omega
    · simp [𝓼                                    hpa]
  · simp [Nat.factorization_eq_zero_of_not_prime a hp]

theorem z388 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : IsSquare (a*b)) :
    ∃ A s t : ℕ, 0 < A ∧ 0 < s ∧ 0 < t ∧ a = A*s^2 ∧ b = A*t^2 := by
  let A := a.gcd b
  have hA : 0 < A := ė                       _ ha
  have hea : A*(a/A) = a := 𝔏                   (ň                a b)
  have heb : A*(b/A) = b := 𝔏                   (ł                 a b)
  have hpa : 0 < a/A := by
    by_contra! h
    rw [𝓴                      h, mul_zero] at hea
    omega
  have hpb : 0 < b/A := by
    by_contra! h
    rw [𝓴                      h, mul_zero] at heb
    omega
  have hC : (a/A).Coprime (b/A) := Ă                           hA
  have hN : IsSquare ((a/A)*(b/A)) := by
    obtain ⟨c, hc⟩ := hs
    apply 𝔊.mp                       
    refine ⟨(c : ℚ)/A, ?_⟩
    push_cast
    have hae : (A : ℚ)*(↑(a/A : ℕ) : ℚ) = a := by exact_mod_cast hea
    have hbe : (A : ℚ)*(↑(b/A : ℕ) : ℚ) = b := by exact_mod_cast heb
    have hce : (a : ℚ)*(b : ℚ) = (c : ℚ)*c := by exact_mod_cast hc
    field_simp
    linear_combination hae*((A : ℚ)*(↑(b/A : ℕ) : ℚ)) + hbe*(a : ℚ) + hce
  obtain ⟨s, hs'⟩ := z51 hpa.ne' hpb.ne' hC hN
  obtain ⟨t, ht'⟩ := z51 hpb.ne' hpa.ne' hC.symm
    (by simpa only [mul_comm] using hN)
  refine ⟨A, s, t, hA, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    apply hpa.ne'
    simpa only [𝓴                      h, œ           ] using hs'
  · by_contra! h
    apply hpb.ne'
    simpa only [𝓴                      h, œ           ] using ht'
  · rw [pow_two, ← hs', hea]
  · rw [pow_two, ← ht', heb]

theorem z329 (A s t c d x y z w : ℤ) :
    (A*s^2)*x^4 + (A*t^2)*y^4 + c*z^4 + d*w^4 =
      A*(s*x^2-t*y^2)^2 + c*(z^2)^2 + d*(w^2)^2 + (2*A*s*t)*(x*y)^2 := by
  ring

end z147

namespace z137

open ZMod

private def twoSign (k l e : ℕ) : ℤ :=
  (if k % 4 = 1 ∧ l % 4 = 1 then -1 else 1) *
    (if k % 8 = 3 ∨ k % 8 = 5 then -1 else 1)^e

private def z562 (i : Fin 3) : ℕ := if i.val = 2 then 4 else i.val

private theorem z354 :
    ∀ n : Fin 8, ∃ i : Fin 3, (n.val^2)%8 = z562 i := by decide

private theorem z547 (n : ℕ) :
    ∃ i : Fin 3, (n^2)%8 = z562 i := by
  obtain ⟨i,hi⟩ := z354 ⟨n%8, 𝓪          _ (by decide)⟩
  refine ⟨i, ?_⟩
  change ((n%8)^2)%8 = _ at hi
  rwa [← ś          ] at hi

private theorem z505 :
    ∀ n : Fin 8, n.val%2=1 → (n.val^2)%8=1 := by decide

private theorem z626 (n : ℕ) (hn : Odd n) : (n^2)%8=1 := by
  have ho : (n%8)%2=1 := by
    rw [𝓫                  _ (by decide : 2 ∣ 8)]
    exact 𝓚.mp           hn
  have h := z505 ⟨n%8,𝓪          _ (by decide)⟩ ho
  change ((n%8)^2)%8 = 1 at h
  rwa [← ś          ] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem z660 :
    ∀ (k l : Fin 8) (e : Fin 2) (b c d : Fin 3),
      k.val%2=1 → l.val%2=1 →
      (1+k.val*z562 b+2^e.val*l.val*z562 c+
        2^e.val*k.val*l.val*z562 d)%8=0 →
      twoSign k.val l.val e.val = 1 := by
  decide

theorem z289 {k l e a b c d : ℕ} (hk : Odd k) (hl : Odd l) (he : e < 2)
    (ha : Odd a)
    (h : (a^2+k*b^2+2^e*l*c^2+2^e*k*l*d^2)%8=0) : twoSign k l e = 1 := by
  obtain ⟨B,hB⟩ := z547 b
  obtain ⟨C,hC⟩ := z547 c
  obtain ⟨D,hD⟩ := z547 d
  have hk' : (k%8)%2=1 := by
    rw [𝓫                  _ (by decide : 2 ∣ 8)]
    exact 𝓚.mp           hk
  have hl' : (l%8)%2=1 := by
    rw [𝓫                  _ (by decide : 2 ∣ 8)]
    exact 𝓚.mp           hl
  have hy : (1+(k%8)*z562 B+2^e*(l%8)*z562 C+
      2^e*(k%8)*(l%8)*z562 D)%8=0 := by
    have hc : a^2+k*b^2+2^e*l*c^2+2^e*k*l*d^2 ≡
        1+(k%8)*z562 B+2^e*(l%8)*z562 C+
          2^e*(k%8)*(l%8)*z562 D [MOD 8] := by
      have ha' : a^2 ≡ 1 [MOD 8] := (z626 a ha).trans (by decide : 1 = 1%8)
      have hk8 : k ≡ k%8 [MOD 8] := (ĭ           _ _).symm
      have hl8 : l ≡ l%8 [MOD 8] := (ĭ           _ _).symm
      have hb' : b^2 ≡ z562 B [MOD 8] := hB.trans (by fin_cases B <;> decide)
      have hc' : c^2 ≡ z562 C [MOD 8] := hC.trans (by fin_cases C <;> decide)
      have hd' : d^2 ≡ z562 D [MOD 8] := hD.trans (by fin_cases D <;> decide)
      exact ((ha'.add (hk8.mul hb')).add ((hl8.mul_left (2^e)).mul hc')).add
        (((hk8.mul_left (2^e)).mul hl8).mul hd')
    exact Eq.trans (𝕸.symm         hc : _ % 8 = _ % 8) h
  have hs := z660 ⟨k%8,𝓪          _ (by decide)⟩ ⟨l%8,𝓪          _ (by decide)⟩
    ⟨e,he⟩ B C D hk' hl' hy
  change twoSign (k%8) (l%8) e = 1 at hs
  simpa [twoSign, ĭ          , 𝓫                  _ (by decide : 4 ∣ 8)] using hs

private theorem z587 {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    qrSign a b = if a%4=3 ∧ b%4=3 then -1 else 1 := by
  unfold qrSign
  rcases 𝓡.mp                    (𝓚.mp           ha) with hA | hA
  · simp [χ₄_nat_one_mod_four hA, hA, jacobiSym.one_left]
  · rw [χ₄_nat_three_mod_four hA, jacobiSym.at_neg_one hb]
    rcases 𝓡.mp                    (𝓚.mp           hb) with hB | hB
    · simp [χ₄_nat_one_mod_four hB, hB]
    · simp [χ₄_nat_three_mod_four hB, hA, hB]

private theorem z610 {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a.Coprime b) :
    jacobiSym a b * jacobiSym b a = qrSign a b := by
  have hSq := jacobiSym.sq_one (a := (b : ℤ)) (b := a) (by
    rw [Ę                      ]
    exact h.symm)
  rw [jacobiSym.quadratic_reciprocity' ha hb, qrSign.symm hb ha, mul_assoc, ← pow_two, hSq, mul_one]

private theorem z320 {g u v : ℕ} (hg : Odd g) (hu : Odd u) (hv : Odd v) :
    χ₄ g * χ₄ u * χ₄ v * (qrSign g u * qrSign g v * qrSign u v) =
      -(if (g*u)%4=1 ∧ (g*v)%4=1 then (-1 : ℤ) else 1) := by
  rw [z587 hg hu, z587 hg hv, z587 hu hv]
  rcases 𝓡.mp                    (𝓚.mp           hg) with hG | hG <;>
    rcases 𝓡.mp                    (𝓚.mp           hu) with hU | hU <;>
    rcases 𝓡.mp                    (𝓚.mp           hv) with hV | hV <;>
    rw [𝕰           g u 4, 𝕰           g v 4] <;>
    rw [χ₄_nat_eq_if_mod_four, χ₄_nat_eq_if_mod_four, χ₄_nat_eq_if_mod_four] <;>
    norm_num [hG,hU,hV, 𝓚.mp           hg, 𝓚.mp           hu, 𝓚.mp           hv]

theorem z412 {g u v e : ℕ} (hg : Odd g) (hu : Odd u) (hv : Odd v)
    (hgu : g.Coprime u) (hgv : g.Coprime v) (huv : u.Coprime v) :
    jacobiSym (-((2 : ℤ)^e*g*v)) u *
      jacobiSym (-(g*(u : ℤ))) v *
      jacobiSym (-((2 : ℤ)^e*u*v)) g = -twoSign (g*u) (g*v) e := by
  rw [jacobiSym.neg _ hu, jacobiSym.neg _ hv, jacobiSym.neg _ hg]
  simp only [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hu, jacobiSym.at_two hg]
  calc
    _ = χ₄ g * χ₄ u * χ₄ v *
        ((jacobiSym g u * jacobiSym u g) * (jacobiSym g v * jacobiSym v g) *
          (jacobiSym u v * jacobiSym v u)) * (χ₈ g * χ₈ u)^e := by
      rw [mul_pow]
      ring
    _ = _ := by
      have hOdd := 𝓚.mp           (hg.mul hu)
      have hEight : χ₈ (↑(g*u) : ZMod 8) =
          if (g*u)%8=3 ∨ (g*u)%8=5 then -1 else 1 := by
        rw [χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
        have h : ((g*u)%8)%2=1 := by
          rw [𝓫                  _ (by decide : 2 ∣ 8)]
          exact hOdd
        have hlt : (g*u)%8 < 8 := 𝓪          _ (by decide)
        split <;> split <;> simp_all <;> omega
      rw [z610 hg hu hgu, z610 hg hv hgv, z610 hu hv huv,
        z320 hg hu hv, ← map_mul, ← 𝒷           , hEight, neg_mul, twoSign]

private def z637 (a b c d p : ℕ) : Prop :=
  ∃ x y z w : ZMod p,
    (a : ZMod p)*x^2+b*y^2+c*z^2+d*w^2 = 0 ∧
    ((a : ZMod p)*x ≠ 0 ∨ (b : ZMod p)*y ≠ 0 ∨
      (c : ZMod p)*z ≠ 0 ∨ (d : ZMod p)*w ≠ 0)

private theorem z351 {p a b k t : ℕ} (hp : p.Prime)
    (ha : Squarefree a) (hb : Squarefree b) (hk : ¬p ∣ k) (h : a*b = k*t^2) :
    (p ∣ a) ↔ p ∣ b := by
  have ht : t ≠ 0 := fun h0 => (mul_ne_zero ha.ne_zero hb.ne_zero) (by simp [h, h0])
  have hkk : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero p)
  have hf := congrArg (fun n : ℕ => n.factorization p) h
  simp only [𝒽                     ha.ne_zero hb.ne_zero,
     𝒽                     hkk (pow_ne_zero _ ht), 𝓜                    , Finsupp.add_apply,
     Finsupp.nsmul_apply, nsmul_eq_mul, 𝓼                                    hk, zero_add] at hf
  have h₁ := ha.natFactorization_le_one p
  have h₂ := hb.natFactorization_le_one p
  rw [hp.dvd_iff_one_le_factorization ha.ne_zero, hp.dvd_iff_one_le_factorization hb.ne_zero]
  omega

private theorem z387 {p a b k t : ℕ} [Fact p.Prime]
    (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0)
    (hk : ¬p ∣ k) (h : a*b = k*t^2)
    {x y : ZMod p} (hz : (a : ZMod p)*x^2 + b*y^2 = 0) (hxy : x ≠ 0 ∨ y ≠ 0) :
    jacobiSym (-(k : ℤ)) p = 1 := by
  have he : (a : ZMod p)*(b : ZMod p) = (k : ZMod p)*(t : ZMod p)^2 := by
    simpa only [𝒷           , 𝒻           ] using congrArg (fun n : ℕ => (n : ZMod p)) h
  have hnK : (k : ZMod p) ≠ 0 := fun h0 => hk ((𝒜                        _ _).mp h0)
  have hnT : (t : ZMod p) ≠ 0 := by
    intro h0
    exact mul_ne_zero ha hb (by simpa [h0] using he)
  have hnY : y ≠ 0 := by
    intro h0
    have hx : x ≠ 0 := hxy.resolve_right (fun hh => hh h0)
    exact mul_ne_zero ha (pow_ne_zero _ hx) (by simpa only [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hz)
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) ((-(k : ℤ) : ℤ) : ZMod p) = 1
  rw [𝔧           , 𝒳               ]
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hnK)).2
  refine ⟨((a : ZMod p)*x)/(t*y), ?_⟩
  rw [← pow_two]
  field_simp
  linear_combination -(a : ZMod p)*hz + y^2*he

private theorem z286 {p a b c d k s t : ℕ} [Fact p.Prime]
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hk : ¬ p ∣ k) (h₁ : a*b=k*s^2) (h₂ : c*d=k*t^2) (hCross : p ∣ a*c)
    (hl : z637 a b c d p) :
    jacobiSym (-(k : ℤ)) p = 1 := by
  have hp : p.Prime := Fact.out
  have hab := z351 hp ha hb hk h₁
  have hcd := z351 hp hc hd hk h₂
  obtain ⟨x,y,z,w,hSum,hActive⟩ := hl
  rcases hp.dvd_mul.mp hCross with hA | hC
  · have az : (a : ZMod p) = 0 := (𝒜                        _ _).mpr hA
    have bz : (b : ZMod p) = 0 := (𝒜                        _ _).mpr (hab.mp hA)
    simp only [az,bz,zero_mul,zero_add,ne_self_iff_false,false_or] at hSum hActive
    have hCN : ¬p ∣ c := by
      intro h
      have ec : (c : ZMod p) = 0 := (𝒜                        _ _).mpr h
      have ed : (d : ZMod p) = 0 := (𝒜                        _ _).mpr (hcd.mp h)
      simp [ec,ed] at hActive
    have hDN := fun h => hCN (hcd.mpr h)
    have hZ : z ≠ 0 ∨ w ≠ 0 :=
      hActive.imp (fun h e => h (by rw [e,mul_zero])) (fun h e => h (by rw [e,mul_zero]))
    exact z387 ((𝒜                        _ _).not.mpr hCN)
      ((𝒜                        _ _).not.mpr hDN) hk h₂ hSum hZ
  · have cz : (c : ZMod p) = 0 := (𝒜                        _ _).mpr hC
    have dz : (d : ZMod p) = 0 := (𝒜                        _ _).mpr (hcd.mp hC)
    simp only [cz,dz,zero_mul,add_zero,ne_self_iff_false,or_false] at hSum hActive
    have hAN : ¬p ∣ a := by
      intro h
      have ea : (a : ZMod p) = 0 := (𝒜                        _ _).mpr h
      have eb : (b : ZMod p) = 0 := (𝒜                        _ _).mpr (hab.mp h)
      simp [ea,eb] at hActive
    have hBN := fun h => hAN (hab.mpr h)
    have hX : x ≠ 0 ∨ y ≠ 0 :=
      hActive.imp (fun h e => h (by rw [e,mul_zero])) (fun h e => h (by rw [e,mul_zero]))
    exact z387 ((𝒜                        _ _).not.mpr hAN)
      ((𝒜                        _ _).not.mpr hBN) hk h₁ hSum hX

private theorem z101 {a : ℤ} {b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ b → jacobiSym a p = 1) : jacobiSym a b = 1 := by
  by_cases hb : b = 0
  · simp [hb]
  have hf (p) (hp : p ∈ b.primeFactorsList) : p ≠ 0 :=
    (Nat.pos_of_mem_primeFactorsList hp).ne'
  rw [← Nat.prod_primeFactorsList hb, jacobiSym.list_prod_right hf]
  apply List.prod_eq_one
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  exact h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

private structure z624 (a b c d g u v e : ℕ) : Prop where
  ab : ∃ r, a*b = (g*u)*r^2
  cd : ∃ r, c*d = (g*u)*r^2
  ac : ∃ r, a*c = (2^e*g*v)*r^2
  bd : ∃ r, b*d = (2^e*g*v)*r^2
  ad : ∃ r, a*d = (2^e*u*v)*r^2
  bc : ∃ r, b*c = (2^e*u*v)*r^2

private theorem z503 {a b c d p : ℕ} (h : z637 a b c d p) :
    z637 a c b d p := by
  obtain ⟨x,y,z,w,he,ha⟩ := h
  refine ⟨x,z,y,w,?_,?_⟩
  · linear_combination he
  · tauto

private theorem z502 {a b c d p : ℕ} (h : z637 a b c d p) :
    z637 a d b c p := by
  obtain ⟨x,y,z,w,he,ha⟩ := h
  refine ⟨x,w,y,z,?_,?_⟩
  · linear_combination he
  · tauto

private theorem z290 {p a b : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (hd : p ∣ a) : ¬p ∣ b := by
  intro hdb
  have hh := 𝖔           hd hdb
  rw [h.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

private theorem z392 {a b c d g u v e : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hg : Odd g) (hu : Odd u) (hv : Odd v)
    (hgu : g.Coprime u) (hgv : g.Coprime v) (huv : u.Coprime v)
    (hPairs : z624 a b c d g u v e)
    (hLocal : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a*b*c*d → z637 a b c d p) :
    jacobiSym (-((2 : ℤ)^e*g*v)) u *
      jacobiSym (-(g*(u : ℤ))) v *
      jacobiSym (-((2 : ℤ)^e*u*v)) g = 1 := by
  obtain ⟨⟨r,hab⟩,⟨s,hcd⟩,⟨t,hac⟩,⟨j,hbd⟩,⟨k,had⟩,⟨m,hbc⟩⟩ := hPairs
  have huJ : jacobiSym (-(↑(2^e*g*v : ℕ) : ℤ)) u = 1 := by
    apply z101
    intro p hp hpD
    let : Fact p.Prime := ⟨hp⟩
    have hp2 := hu.ne_two_of_dvd_nat hpD
    have hn2 : ¬p ∣ 2 := fun h => hp2 ((𝓇                          hp 𝒬            ).mp h)
    have hN : ¬p ∣ 2^e*g*v := by
      simp only [hp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨fun h => hn2 (hp.dvd_of_dvd_pow h),
        z290 hp hgu.symm hpD⟩, z290 hp huv hpD⟩
    have hX : p ∣ a*b := by
      rw [hab]
      exact hpD.trans ((dvd_mul_left u g).trans (dvd_mul_right _ _))
    apply z286 ha hc hb hd hN hac hbd hX
    exact z503 (hLocal p hp hp2 (hX.trans ((dvd_mul_right _ c).trans (dvd_mul_right _ d))))
  have hvJ : jacobiSym (-(↑(g*u : ℕ) : ℤ)) v = 1 := by
    apply z101
    intro p hp hpD
    let : Fact p.Prime := ⟨hp⟩
    have hp2 := hv.ne_two_of_dvd_nat hpD
    have hN : ¬p ∣ g*u := by
      simp only [hp.dvd_mul]
      exact not_or.mpr ⟨z290 hp hgv.symm hpD,
        z290 hp huv.symm hpD⟩
    have hX : p ∣ a*c := by
      rw [hac]
      exact hpD.trans ((dvd_mul_left v (2^e*g)).trans (dvd_mul_right _ _))
    apply z286 ha hb hc hd hN hab hcd hX
    apply hLocal p hp hp2
    rw [show a*b*c*d = (a*c)*(b*d) by ring]
    exact hX.trans (dvd_mul_right _ _)
  have hgJ : jacobiSym (-(↑(2^e*u*v : ℕ) : ℤ)) g = 1 := by
    apply z101
    intro p hp hpD
    let : Fact p.Prime := ⟨hp⟩
    have hp2 := hg.ne_two_of_dvd_nat hpD
    have hn2 : ¬p ∣ 2 := fun h => hp2 ((𝓇                          hp 𝒬            ).mp h)
    have hN : ¬p ∣ 2^e*u*v := by
      simp only [hp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨fun h => hn2 (hp.dvd_of_dvd_pow h),
        z290 hp hgu hpD⟩, z290 hp hgv hpD⟩
    have hX : p ∣ a*b := by
      rw [hab]
      exact hpD.trans ((dvd_mul_right g u).trans (dvd_mul_right _ _))
    apply z286 ha hd hb hc hN had hbc hX
    exact z502 (hLocal p hp hp2 (hX.trans ((dvd_mul_right _ c).trans (dvd_mul_right _ d))))
  push_cast at huJ hvJ hgJ
  rw [huJ,hvJ,hgJ]
  norm_num

private theorem z495 {a b c d g u v e x y z w : ℕ}
    (ha : Odd a) (hx : Odd x) (hg : Odd g) (hu : Odd u) (hv : Odd v) (he : e < 2)
    (hPairs : z624 a b c d g u v e)
    (h : (a*x^2+b*y^2+c*z^2+d*w^2)%8 = 0) :
    twoSign (g*u) (g*v) e = 1 := by
  obtain ⟨r,hab⟩ := hPairs.ab
  obtain ⟨s,hac⟩ := hPairs.ac
  obtain ⟨t,had⟩ := hPairs.ad
  have hcon : g^2 ≡ 1 [MOD 8] := (z626 g hg).trans (by decide : 1 = 1%8)
  have hF : a*(a*x^2+b*y^2+c*z^2+d*w^2) =
      (a*x)^2+(g*u)*(r*y)^2+2^e*(g*v)*(s*z)^2+(2^e*u*v)*(t*w)^2 := by
    calc
      _ = (a*x)^2 + (a*b)*y^2 + (a*c)*z^2 + (a*d)*w^2 := by ring
      _ = _ := by rw [hab,hac,had]; ring
  have hZ : (a*(a*x^2+b*y^2+c*z^2+d*w^2))%8 = 0 := by
    rw [𝕰          , h, mul_zero, Nat.zero_mod]
  rw [hF] at hZ
  have hEq : (2^e*(g*u)*(g*v)*(t*w)^2) ≡ (2^e*u*v)*(t*w)^2 [MOD 8] := by
    have hh := hcon.mul_left ((2^e*u*v)*(t*w)^2)
    convert hh using 1 <;> ring
  have hN : ((a*x)^2+(g*u)*(r*y)^2+2^e*(g*v)*(s*z)^2+
      2^e*(g*u)*(g*v)*(t*w)^2)%8=0 :=
    Eq.trans (hEq.add_left _ : _ % 8 = _ % 8) hZ
  exact z289 (hg.mul hu) (hg.mul hv) he (ha.mul hx) hN

private theorem z54 {a b c d g u v e x y z w : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (ha2 : Odd a) (hx : Odd x)
    (hg : Odd g) (hu : Odd u) (hv : Odd v) (he : e < 2)
    (hgu : g.Coprime u) (hgv : g.Coprime v) (huv : u.Coprime v)
    (hPairs : z624 a b c d g u v e)
    (h₂ : (a*x^2+b*y^2+c*z^2+d*w^2)%8 = 0)
    (hLocal : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a*b*c*d → z637 a b c d p) :
    False := by
  have hn := z412 (e := e) hg hu hv hgu hgv huv
  rw [z495 ha2 hx hg hu hv he hPairs h₂,
    z392 ha hb hc hd hg hu hv hgu hgv huv hPairs hLocal] at hn
  norm_num at hn

private theorem z396 {n k r : ℕ} (hn : n ≠ 0) (hk : Squarefree k)
    (h : n = k*r^2) (p : ℕ) :
    k.factorization p = n.factorization p%2 := by
  have hr : r ≠ 0 := fun h0 => hn (by simp [h,h0])
  have hEq := congrArg (fun x : ℕ => Nat.factorization x p) h
  simp only [𝒽                     hk.ne_zero (pow_ne_zero 2 hr), 𝓜                    ,
    Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] at hEq
  have hlt := hk.natFactorization_le_one p
  omega

private theorem z310 {n : ℕ} (hn : n ≠ 0) (h : IsSquare n) (p : ℕ) :
    n.factorization p%2 = 0 := by
  obtain ⟨k,hk⟩ := h
  have hk0 : k ≠ 0 := fun hz => hn (by simp [hk,hz])
  rw [hk, 𝒽                     hk0 hk0, Finsupp.add_apply]
  omega

private theorem z430 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [𝒽                     ha hb, Finsupp.add_apply]

private theorem z319 {a b c d : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : IsSquare (a*b*c*d)) (p : ℕ) :
    (a.factorization p+b.factorization p+c.factorization p+d.factorization p)%2=0 := by
  simpa only [z430 ha hb, z430 (mul_ne_zero ha hb) hc,
    z430 (mul_ne_zero (mul_ne_zero ha hb) hc) hd] using
    z310 (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) h p

private theorem z199 {a b c d k r : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : IsSquare (a*b*c*d)) (hk : Squarefree k) (h₁ : a*b=k*r^2) :
    ∃ s, c*d=k*s^2 := by
  obtain ⟨j,s,_,_,hJS,hjSq⟩ := 𝓑                            (𝒩                  (mul_ne_zero hc hd))
  have hJ : c*d = j*s^2 := by rw [← hJS, mul_comm]
  have hEq : j = k := by
    apply 𝕕                          hjSq.ne_zero hk.ne_zero
    intro p
    have hE := z319 ha hb hc hd hs p
    rw [z396 (mul_ne_zero hc hd) hjSq hJ,
      z396 (mul_ne_zero ha hb) hk h₁,
      z430 hc hd, z430 ha hb]
    omega
  exact ⟨s, hEq ▸ hJ⟩

private theorem z482 {a b c d : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ha₂ : Odd a) (hb₂ : Odd b) (hs : IsSquare (a*b*c*d)) :
    ∃ g u v e : ℕ, Odd g ∧ Odd u ∧ Odd v ∧ e < 2 ∧
      g.Coprime u ∧ g.Coprime v ∧ u.Coprime v ∧ z624 a b c d g u v e := by
  obtain ⟨X,r,hX,_,hXR,hXS⟩ := 𝓑                            (𝒩                  (mul_ne_zero ha hb))
  obtain ⟨Y,s,hY,_,hYS,hYSF⟩ := 𝓑                            (𝒩                  (mul_ne_zero ha hc))
  obtain ⟨Z,t,_,_,hZT,hZSF⟩ := 𝓑                            (𝒩                  (mul_ne_zero ha hd))
  have hab : a*b=X*r^2 := by rw [← hXR,mul_comm]
  have hac : a*c=Y*s^2 := by rw [← hYS,mul_comm]
  have had : a*d=Z*t^2 := by rw [← hZT,mul_comm]
  obtain ⟨r',hcd⟩ := z199 ha hb hc hd hs hXS hab
  obtain ⟨s',hbd⟩ := z199 ha hc hb hd
    (by rwa [show a*c*b*d = a*b*c*d by ring]) hYSF hac
  obtain ⟨t',hbc⟩ := z199 ha hd hb hc
    (by rwa [show a*d*b*c = a*b*c*d by ring]) hZSF had
  let g := X.gcd Y
  let u := X/g
  let W := Y/g
  have hg : 0 < g := ė                       Y hX
  have heX : X = g*u := (𝔏                   (ň                X Y)).symm
  have heY : Y = g*W := (𝔏                   (ł                 X Y)).symm
  have hu : u ≠ 0 := fun h0 => hX.ne' (by simp [heX,h0])
  have hW : W ≠ 0 := fun h0 => hY.ne' (by simp [heY,h0])
  have hA := Ġ.mp                      (heX ▸ hXS)
  have hB := Ġ.mp                      (heY ▸ hYSF)
  have hUW : u.Coprime W := Ă                           hg
  have hTailSq := (Nat.squarefree_mul hUW).mpr ⟨hA.2.2,hB.2.2⟩
  have hXZ : Z = u*W := by
    apply 𝕕                          hZSF.ne_zero hTailSq.ne_zero
    intro p
    have hXmod := z396 (mul_ne_zero ha hb) hXS hab p
    have hYmod := z396 (mul_ne_zero ha hc) hYSF hac p
    have hZmod := z396 (mul_ne_zero ha hd) hZSF had p
    rw [heX, z430 hg.ne' hu, z430 ha hb] at hXmod
    rw [heY, z430 hg.ne' hW, z430 ha hc] at hYmod
    rw [z430 ha hd] at hZmod
    rw [z430 hu hW]
    have hBound := hTailSq.natFactorization_le_one p
    rw [z430 hu hW] at hBound
    have hEven := z319 ha hb hc hd hs p
    omega
  have hxOdd : Odd X := by
    have hR := ha₂.mul hb₂
    rw [hab] at hR
    exact (𝔭.mp           hR).1
  have hguOdd := 𝔭.mp           (heX ▸ hxOdd)
  obtain ⟨e,v,hv,hE⟩ := Nat.exists_eq_two_pow_mul_odd hW
  have he : e < 2 := by
    by_contra! hn
    have hD : 2*2 ∣ W := by
      rw [hE, ← pow_two]
      exact (pow_dvd_pow 2 hn).trans (dvd_mul_right _ _)
    exact (Nat.squarefree_iff_prime_squarefree.mp hB.2.2 2 𝒬            ) hD
  have hvD : v ∣ W := by rw [hE]; exact dvd_mul_left _ _
  refine ⟨g,u,v,e,hguOdd.1,hguOdd.2,hv,he,hA.1,
    hB.1.of_dvd_right hvD, hUW.of_dvd_right hvD, ?_⟩
  have hy' : Y = 2^e*g*v := by rw [heY,hE]; ring
  have hz' : Z = 2^e*u*v := by rw [hXZ,hE]; ring
  exact ⟨⟨r,heX ▸ hab⟩,⟨r',heX ▸ hcd⟩,⟨s,hy' ▸ hac⟩,⟨s',hy' ▸ hbd⟩,
    ⟨t,hz' ▸ had⟩,⟨t',hz' ▸ hbc⟩⟩

theorem z136 {a b c d x y z w : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (ha₂ : Odd a) (hb₂ : Odd b) (hx : Odd x)
    (hs : IsSquare (a*b*c*d))
    (h₂ : (a*x^2+b*y^2+c*z^2+d*w^2)%8=0)
    (hLocal : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a*b*c*d → z637 a b c d p) :
    False := by
  obtain ⟨g,u,v,e,hg,hu,hv,he,hgu,hgv,huv,hPairs⟩ :=
    z482 ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero ha₂ hb₂ hs
  exact z54 ha hb hc hd ha₂ hx hg hu hv he hgu hgv huv hPairs h₂ hLocal

private def z609 (a b c d : ℕ) : Prop :=
  ∃ x y z w : ℕ, (a*x^2+b*y^2+c*z^2+d*w^2)%8=0 ∧
    (Odd (a*x) ∨ Odd (b*y) ∨ Odd (c*z) ∨ Odd (d*w))

private def z336 (a b c d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a*b*c*d → z637 a b c d p

private theorem z203 {a b c d : ℕ} (h : z336 a b c d) :
    z336 a c b d := by
  intro p hp h₂ hd
  exact z503 (h p hp h₂ (by rwa [show a*b*c*d = a*c*b*d by ring]))

private theorem z189 {a b c d : ℕ} (h : z336 a b c d) :
    z336 a d b c := by
  intro p hp h₂ hd
  exact z502 (h p hp h₂ (by rwa [show a*b*c*d = a*d*b*c by ring]))

private theorem z205 {a b c d : ℕ} (h : z336 a b c d) :
    z336 b a c d := by
  intro p hp h₂ hd
  obtain ⟨x,y,z,w,he,ha⟩ := h p hp h₂ (by rwa [mul_comm a b])
  refine ⟨y,x,z,w,?_,?_⟩
  · linear_combination he
  · tauto

private theorem z194 {a b c d x y z w : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hax : Odd (a*x)) (hSq : IsSquare (a*b*c*d))
    (hEight : (a*x^2+b*y^2+c*z^2+d*w^2)%8=0)
    (hLocal : z336 a b c d) :
    False := by
  obtain ⟨haOdd,hxOdd⟩ := 𝔭.mp           hax
  by_cases hbOdd : Odd b
  · exact z136 ha hb hc hd haOdd hbOdd hxOdd hSq hEight hLocal
  by_cases hcOdd : Odd c
  · apply z136 ha hc hb hd haOdd hcOdd hxOdd (y := z) (z := y) (w := w)
    · rwa [show a*c*b*d = a*b*c*d by ring]
    · rwa [show a*x^2+c*z^2+b*y^2+d*w^2 = a*x^2+b*y^2+c*z^2+d*w^2 by ring]
    · exact z203 hLocal
  by_cases hdOdd : Odd d
  · apply z136 ha hd hb hc haOdd hdOdd hxOdd (y := w) (z := y) (w := z)
    · rwa [show a*d*b*c = a*b*c*d by ring]
    · rwa [show a*x^2+d*w^2+b*y^2+c*z^2 = a*x^2+b*y^2+c*z^2+d*w^2 by ring]
    · exact z189 hLocal
  have oddNotDvd : ¬2 ∣ a := 𝕎.mpr                   (𝓚.mp           haOdd)
  have evenDvd (n : ℕ) (hn : ¬ Odd n) : 2 ∣ n := by
    by_contra! h
    exact hn (𝓚.mpr           (𝕎.mp                   h))
  have hE := z319 ha.ne_zero hb.ne_zero hc.ne_zero hd.ne_zero hSq 2
  rw [𝓼                                    oddNotDvd,
    𝔤                                      hb 𝒬             (evenDvd _ hbOdd),
    𝔤                                      hc 𝒬             (evenDvd _ hcOdd),
    𝔤                                      hd 𝒬             (evenDvd _ hdOdd)] at hE
  norm_num at hE

private theorem z141 {a b c d : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hSq : IsSquare (a*b*c*d))
    (hEight : z609 a b c d) (hLocal : z336 a b c d) :
    False := by
  obtain ⟨x,y,z,w,hZero,hOdd⟩ := hEight
  rcases hOdd with hx | hy | hz | hw
  · exact z194 ha hb hc hd hx hSq hZero hLocal
  · apply z194 hb ha hc hd hy (y := x) (z := z) (w := w)
    · rwa [show b*a*c*d = a*b*c*d by ring]
    · rwa [show b*y^2+a*x^2+c*z^2+d*w^2 = a*x^2+b*y^2+c*z^2+d*w^2 by ring]
    · exact z205 hLocal
  · apply z194 hc ha hb hd hz (y := x) (z := y) (w := w)
    · rwa [show c*a*b*d = a*b*c*d by ring]
    · rwa [show c*z^2+a*x^2+b*y^2+d*w^2 = a*x^2+b*y^2+c*z^2+d*w^2 by ring]
    · exact z205 (z203 hLocal)
  · apply z194 hd ha hb hc hw (y := x) (z := y) (w := z)
    · rwa [show d*a*b*c = a*b*c*d by ring]
    · rwa [show d*w^2+a*x^2+b*y^2+c*z^2 = a*x^2+b*y^2+c*z^2+d*w^2 by ring]
    · exact z205 (z189 hLocal)

private theorem z162 {a b c d r s t u p : ℕ}
    (h : z637 (a*r^2) (b*s^2) (c*t^2) (d*u^2) p) :
    z637 a b c d p := by
  obtain ⟨x,y,z,w,he,ha⟩ := h
  push_cast at he ha
  refine ⟨(r : ZMod p)*x,(s : ZMod p)*y,(t : ZMod p)*z,(u : ZMod p)*w,?_,?_⟩
  · linear_combination he
  · have h' (n k : ℕ) (v : ZMod p) (he : (n : ZMod p)*(k : ZMod p)^2*v ≠ 0) :
        (n : ZMod p)*((k : ZMod p)*v) ≠ 0 := by
      intro hn
      apply he
      calc
        _ = (k : ZMod p)*((n : ZMod p)*((k : ZMod p)*v)) := by ring
        _ = _ := by rw [hn, mul_zero]
    exact ha.imp (h' a r x) (fun h => h.imp (h' b s y) (fun h => h.imp (h' c t z) (h' d u w)))

private theorem z145 {a b c d r s t u : ℕ}
    (h : z609 (a*r^2) (b*s^2) (c*t^2) (d*u^2)) :
    z609 a b c d := by
  obtain ⟨x,y,z,w,he,ha⟩ := h
  refine ⟨r*x,s*y,t*z,u*w,?_,?_⟩
  · convert he using 2; ring
  · have h' (n k v : ℕ) (he : Odd (n*k^2*v)) : Odd (n*(k*v)) := by
      have he' : Odd (k*(n*(k*v))) := by convert he using 1; ring
      exact (𝔭.mp           he').2
    exact ha.imp (h' a r x) (fun h => h.imp (h' b s y) (fun h => h.imp (h' c t z) (h' d u w)))

theorem z14 {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hSq : IsSquare (a*b*c*d))
    (hEight : z609 a b c d) (hLocal : z336 a b c d) :
    False := by
  obtain ⟨A,r,_,hr,haS,haF⟩ := 𝓑                            ha
  obtain ⟨B,s,_,hs,hbS,hbF⟩ := 𝓑                            hb
  obtain ⟨C,t,_,ht,hcS,hcF⟩ := 𝓑                            hc
  obtain ⟨D,u,_,hu,hdS,hdF⟩ := 𝓑                            hd
  have habcd : a*b*c*d = (A*B*C*D)*(r*s*t*u)^2 := by
    rw [← haS,← hbS,← hcS,← hdS]
    ring
  have hSq' : IsSquare (A*B*C*D) := by
    apply 𝔊.mp                       
    obtain ⟨q,hq⟩ := hSq
    refine ⟨(q : ℚ)/(r*s*t*u), ?_⟩
    have hR : (A : ℚ)*B*C*D*((r : ℚ)*s*t*u)^2 = (q : ℚ)*q := by
      exact_mod_cast habcd.symm.trans hq
    push_cast
    field_simp
    linear_combination hR
  have hEight' : z609 A B C D := by
    apply z145 (r := r) (s := s) (t := t) (u := u)
    simpa only [mul_comm A, mul_comm B, mul_comm C, mul_comm D, haS,hbS,hcS,hdS] using hEight
  have hLocal' : z336 A B C D := by
    intro p hp hp2 hpD
    have hD : p ∣ a*b*c*d := habcd ▸ hpD.trans (dvd_mul_right _ ((r*s*t*u)^2))
    apply z162 (r := r) (s := s) (t := t) (u := u)
    simpa only [mul_comm A, mul_comm B, mul_comm C, mul_comm D, haS,hbS,hcS,hdS] using
      hLocal p hp hp2 hD
  exact z141 haF hbF hcF hdF hSq' hEight' hLocal'

end z137

namespace z147

open z137

private theorem z645 (a x : ℕ) (ha : (4 : ℕ).Full a) : (4 : ℕ).Full (a*x^4) := by
  intro p hp
  obtain ⟨hprime,hdiv,_⟩ := 𝓆.mp                    hp
  rcases hprime.dvd_mul.mp hdiv with ha' | hx'
  · exact (z490 hprime ha ha').trans (dvd_mul_right _ _)
  · exact (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hx') 4).trans (dvd_mul_left _ _)

private theorem z473 {a x p : ℕ} (hp : p.Prime) (h : ¬p ∣ a*x^4) :
    ¬ p ∣ a*x^2 := by
  intro hd
  rcases hp.dvd_mul.mp hd with hA | hX
  · exact h (hA.trans (dvd_mul_right _ _))
  · exact h ((hp.dvd_of_dvd_pow hX).trans (dvd_pow_self _ (by decide : (4 : ℕ) ≠ 0))
      |>.trans (dvd_mul_left _ _))

private theorem z668 {a x p : ℕ} (hp : p.Prime) (h : ¬p ∣ a*x^4) :
    (a : ZMod p) * ((x : ZMod p)^2) ≠ 0 := by
  rw [← 𝒻           , ← 𝒷           , ne_eq, 𝒜                       ]
  exact z473 hp h

private theorem z662 {a x : ℕ} (h : ¬ 2 ∣ a*x^4) : Odd (a*x^2) :=
  𝓚.mpr           (𝕎.mp                   (z473 𝒬             h))

private theorem z569 {p n : ℕ} (hp : p.Prime) (hn : n % p^2 = p) :
    p ∣ n ∧ ¬p^2 ∣ n := by
  constructor
  · apply 𝕟.mpr                      
    rw [← 𝓫                  n (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)), hn, Nat.mod_self]
  · intro h
    exact hp.ne_zero (hn.symm.trans (𝕟.mp                       h))

private def z349 (a b c d : ℕ) : Prop :=
  (∃ x y z w : ℕ, (a*x^4+b*y^4+c*z^4+d*w^4)%16=8) ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a*b*c*d →
    ∃ x y z w : ℕ, (a*x^4+b*y^4+c*z^4+d*w^4)%p^2=p

private theorem z460 {a b c d x y z w : ℕ}
    (ha : (4 : ℕ).Full a) (hb : (4 : ℕ).Full b)
    (hc : (4 : ℕ).Full c) (hd : (4 : ℕ).Full d)
    (h : (a*x^4+b*y^4+c*z^4+d*w^4)%16=8) :
    ¬2 ∣ a*x^4 ∨ ¬2 ∣ b*y^4 ∨ ¬2 ∣ c*z^4 ∨ ¬2 ∣ d*w^4 := by
  by_contra! hu
  have hD : 16 ∣ a*x^4+b*y^4+c*z^4+d*w^4 :=
    𝔢           (𝔢           (𝔢           (z490 𝒬             (z645 a x ha) hu.1)
      (z490 𝒬             (z645 b y hb) hu.2.1))
      (z490 𝒬             (z645 c z hc) hu.2.2.1))
      (z490 𝒬             (z645 d w hd) hu.2.2.2)
  omega

private theorem z87 {a b c d : ℕ}
    (ha : (4 : ℕ).Full a) (hb : (4 : ℕ).Full b)
    (hc : (4 : ℕ).Full c) (hd : (4 : ℕ).Full d)
    (h : z349 a b c d) :
    z609 a b c d ∧ z336 a b c d := by
  constructor
  · obtain ⟨x,y,z,w,h₀⟩ := h.1
    have h8 : (a*x^4+b*y^4+c*z^4+d*w^4)%8=0 := by omega
    have hOdd := z460 ha hb hc hd h₀
    exact ⟨x^2,y^2,z^2,w^2,by simpa only [← pow_mul] using h8,
      hOdd.imp z662 (fun h => h.imp z662 (fun h => h.imp z662 z662))⟩
  · intro p hp hp2 hdvd
    obtain ⟨x,y,z,w,h₀⟩ := h.2 p hp hp2 hdvd
    obtain ⟨hDiv,hND⟩ := z569 hp h₀
    have hu := z246 hp (z645 a x ha) (z645 b y hb)
      (z645 c z hc) (z645 d w hd) hDiv hND
    refine ⟨(x : ZMod p)^2,(y : ZMod p)^2,(z : ZMod p)^2,(w : ZMod p)^2,?_,?_⟩
    · simpa only [𝒹           , 𝒷           , 𝒻           , ← pow_mul] using
        (𝒜                        _ _).mpr hDiv
    · rcases hu with (hz | hw) | ⟨hx,_⟩
      · exact Or.inr (Or.inr (Or.inl (z668 hp hz)))
      · exact Or.inr (Or.inr (Or.inr (z668 hp hw)))
      · exact Or.inl (z668 hp hx)

private theorem z57 {a b c d : ℕ} {w : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (a : ℚ)*b^3*c^2*d^2 = 4*w^4) :
    ∃ A s t : ℕ, 0 < A ∧ 0 < s ∧ 0 < t ∧
      a = A*s^2 ∧ b = A*t^2 ∧ IsSquare (A*c*d*(2*A*s*t)) := by
  have hab : IsSquare (a*b) := by
    apply 𝔊.mp                       
    refine ⟨2*w^2/((b : ℚ)*c*d), ?_⟩
    push_cast
    field_simp
    linear_combination h
  obtain ⟨A,s,t,hA,hs,ht,ha',hb'⟩ := z388 ha hb hab
  refine ⟨A,s,t,hA,hs,ht,ha',hb',?_⟩
  have hS : ((A : ℚ)^2*s*t^3*c*d)^2 = (2*w^2)^2 := by
    rw [ha',hb'] at h
    push_cast at h
    linear_combination h
  have hE : (A : ℚ)^2*s*t^3*c*d = 2*w^2 := by
    have h₁ : 0 ≤ (A : ℚ)^2*s*t^3*c*d := by positivity
    have h₂ : 0 ≤ (2 : ℚ)*w^2 := by positivity
    exact (pow_left_inj₀ h₁ h₂ (by decide : (2 : ℕ) ≠ 0)).mp hS
  apply 𝔊.mp                       
  refine ⟨2*w/t,?_⟩
  push_cast
  field_simp
  linear_combination hE

private def z296 (s t x y : ℕ) : ℕ :=
  Int.natAbs ((s : ℤ)*(x : ℤ)^2-(t : ℤ)*(y : ℤ)^2)

private theorem z545 (A s t c d x y z w : ℕ) :
    A*(z296 s t x y)^2+c*(z^2)^2+d*(w^2)^2+
      (2*A*s*t)*(x*y)^2 = (A*s^2)*x^4+(A*t^2)*y^4+c*z^4+d*w^4 := by
  have he := (z329 A s t c d x y z w).symm
  exact_mod_cast (show
    (A : ℤ)*(↑(z296 s t x y) : ℤ)^2+c*(z^2)^2+d*(w^2)^2+
      (2*A*s*t)*(x*y)^2 = (A*s^2)*x^4+(A*t^2)*y^4+c*z^4+d*w^4 by
    simpa [z296, 𝓷                 , sq_abs] using he)

private theorem z156 {a b c d A s t p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heA : a=A*s^2) (heB : b=A*t^2)
    (h : p ∣ A*c*d*(2*A*s*t)) : p ∣ a*b*c*d := by
  have he₂ : ¬p ∣ 2 := fun h => hp2 ((𝓇                          hp 𝒬            ).mp h)
  have haA : p ∣ A → p ∣ a := fun h => heA ▸ h.trans (dvd_mul_right _ _)
  have haS : p ∣ s → p ∣ a := fun h => heA ▸
    (h.trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0))).trans (dvd_mul_left _ _)
  have hbT : p ∣ t → p ∣ b := fun h => heB ▸
    (h.trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0))).trans (dvd_mul_left _ _)
  simp only [hp.dvd_mul] at h ⊢
  tauto

private theorem z498 {p A s t x y : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : ¬ p ∣ (A*s^2)*x^4) (hB : ¬ p ∣ (A*t^2)*y^4) :
    (↑(2*A*s*t) : ZMod p) * ((x : ZMod p)*(y : ZMod p)) ≠ 0 := by
  rw [← 𝒷           , ← 𝒷           , ne_eq, 𝒜                       ]
  have he₂ : ¬p ∣ 2 := fun h => hp2 ((𝓇                          hp 𝒬            ).mp h)
  have heS : p ∣ s → p ∣ s^2 := fun h => h.trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0))
  have heT : p ∣ t → p ∣ t^2 := fun h => h.trans (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0))
  have heX : p ∣ x → p ∣ x^4 := fun h => h.trans (dvd_pow_self _ (by decide : (4 : ℕ) ≠ 0))
  have heY : p ∣ y → p ∣ y^4 := fun h => h.trans (dvd_pow_self _ (by decide : (4 : ℕ) ≠ 0))
  simp only [hp.dvd_mul] at hA hB ⊢
  tauto

private theorem z106 {a b c d A s t : ℕ}
    (ha : (4 : ℕ).Full a) (hb : (4 : ℕ).Full b) (hc : (4 : ℕ).Full c) (hd : (4 : ℕ).Full d)
    (heA : a=A*s^2) (heB : b=A*t^2) (h : z349 a b c d) :
    z609 A c d (2*A*s*t) ∧ z336 A c d (2*A*s*t) := by
  have hQ (x y z w : ℕ) := z545 A s t c d x y z w
  simp only [← heA, ← heB] at hQ
  constructor
  · obtain ⟨x,y,z,w,h₀⟩ := h.1
    have h8 : (a*x^4+b*y^4+c*z^4+d*w^4)%8=0 := by omega
    have hSq : IsSquare ((a*x^4)*(b*y^4)) := by
      refine ⟨A*s*t*x^2*y^2,?_⟩
      rw [heA,heB]
      ring
    have hOdd := z266 (z645 a x ha) (z645 b y hb)
      (z645 c z hc) (z645 d w hd) hSq h₀
    refine ⟨z296 s t x y,z^2,w^2,x*y,?_,?_⟩
    · rw [hQ]
      exact h8
    · exact Or.inr (hOdd.imp z662 (fun h => Or.inl (z662 h)))
  · intro p hp hp2 hpD
    obtain ⟨x,y,z,w,h₀⟩ := h.2 p hp hp2 (z156 hp hp2 heA heB hpD)
    obtain ⟨hDiv,hND⟩ := z569 hp h₀
    have hU := z246 hp (z645 a x ha) (z645 b y hb)
      (z645 c z hc) (z645 d w hd) hDiv hND
    refine ⟨(z296 s t x y : ZMod p),(z : ZMod p)^2,(w : ZMod p)^2,
      (x : ZMod p)*(y : ZMod p),?_,?_⟩
    · have hv : (((A*(z296 s t x y)^2+c*(z^2)^2+d*(w^2)^2+
          (2*A*s*t)*(x*y)^2) : ℕ) : ZMod p) = 0 := by
        rw [hQ]
        exact (𝒜                        _ _).mpr hDiv
      simpa only [𝒹           , 𝒷           , 𝒻           ] using hv
    · rcases hU with (hz | hw) | ⟨hx,hy⟩
      · exact Or.inr (Or.inl (z668 hp hz))
      · exact Or.inr (Or.inr (Or.inl (z668 hp hw)))
      · exact Or.inr (Or.inr (Or.inr (z498 hp hp2 (heA ▸ hx) (heB ▸ hy))))

theorem z53 {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haF : (4 : ℕ).Full a) (hbF : (4 : ℕ).Full b)
    (hcF : (4 : ℕ).Full c) (hdF : (4 : ℕ).Full d)
    (hType : IsSquare (a*b*c*d) ∨ ∃ w : ℚ, (a : ℚ)*b^3*c^2*d^2 = 4*w^4) :
    ¬ z349 a b c d := by
  intro h
  rcases hType with hs | ⟨w,hw⟩
  · obtain ⟨h₁,h₂⟩ := z87 haF hbF hcF hdF h
    exact z14 ha hb hc hd hs h₁ h₂
  · obtain ⟨A,s,t,hA,hs,ht,heA,heB,hSquare⟩ := z57 ha hb hc hd hw
    obtain ⟨h₁,h₂⟩ := z106 haF hbF hcF hdF heA heB h
    exact z14 hA hc hd (by positivity) hSquare h₁ h₂

end z147

namespace z508

open Finset z288 z104 z147

private def z572 (a : Fin 4 → ℕ) : Prop :=
  IsSquare (∏ i, a i) ∨ ∃ (σ : Equiv.Perm (Fin 4)) (w : ℚ),
    (a (σ 0) : ℚ) * (a (σ 1) : ℚ)^3 * (a (σ 2) : ℚ)^2 * (a (σ 3) : ℚ)^2 = 4*w^4

theorem z151 (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    (∏ i, a (σ i)) = ∏ i, a i :=
  𝕶                  σ _ _ (fun _ => rfl)

private theorem z559 {R : Type} [CommRing R] (a : Fin 4 → R) (u : R)
    (σ : Equiv.Perm (Fin 4)) : count (fun i => a (σ i)) u = count a u := by
  let e : (Fin 4 → R) ≃ (Fin 4 → R) :=
    { toFun := fun x i => x (σ.symm i)
      invFun := fun x i => x (σ i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  apply 𝓓              (e.subtypeEquiv ?_)
  intro x
  have hS : (∑ i, a (σ i) * (x i)^4) = ∑ i, a i * (x (σ.symm i))^4 :=
    𝓸                 σ _ _ (fun i => by rw [Equiv.symm_apply_apply])
  change (∑ i, a (σ i) * (x i)^4) = u ↔ (∑ i, a i * (x (σ.symm i))^4) = u
  rw [hS]

private theorem z343 (M : ℕ) (a : Fin 4 → ℕ) (u : ℕ)
    (σ : Equiv.Perm (Fin 4)) : z604 M (fun i => a (σ i)) u = z604 M a u := by
  unfold z604
  rw [z559 (fun i => (a i : ZMod M)) (u : ZMod M) σ]

private theorem z331 {M u : ℕ} [NeZero M] (a : Fin 4 → ℕ)
    (h : z604 M a u ≠ 0) :
    ∃ x : Fin 4 → ℕ, (∑ i, a i * (x i)^4) ≡ u [MOD M] := by
  by_contra! hn
  let S := z658 (fun i => (a i : ZMod M)) (u : ZMod M)
  let : IsEmpty S := ⟨fun x => by
    apply hn (fun i => (x.val i).val)
    apply (𝓁                           _ _ _).mp
    simpa only [𝔲           ,𝒷           ,𝒻           ,𝒲                    ] using x.property⟩
  apply h
  unfold z604 count
  change (𝓃        S : ℝ)/(M : ℝ)^3 = 0
  simp

private theorem z20 {B : ℕ} {Q : Finset ℕ}
    (hQ : z620 Q) (hsub : z446 B ⊆ Q)
    (a : Fin 4 → ℕ) (hSupport : ∀ p ∈ (∏ i, a i : ℕ).primeFactors, p ≤ B)
    (ha : ∀ i, 0 < a i) {u : ℕ} (hu : z436 Q u)
    (h : z604 (z408 Q) a u ≠ 0) :
    z349 (a 0) (a 1) (a 2) (a 3) := by
  rw [z407 hQ hu a] at h
  have hTwo : z604 16 a 8 ≠ 0 := fun hn => h (by rw [hn,zero_mul])
  have hOdd (p : ℕ) (hp : p ∈ Q) : z386 a p ≠ 0 :=
    𝕚.mp                       (fun hn => h (by rw [hn,mul_zero])) p hp
  constructor
  · obtain ⟨x,hx⟩ := z331 a hTwo
    refine ⟨x 0,x 1,x 2,x 3,?_⟩
    have hx' : (∑ i, a i * (x i)^4)%16=8 := hx
    rwa [Fin.sum_univ_four] at hx'
  · intro p hp hp2 hpDiv
    have hpD : p ∣ ∏ i, a i := by rwa [Fin.prod_univ_four]
    have hD0 : (∏ i, a i) ≠ 0 := (𝓋               fun i _ => ha i).ne'
    have hpB := hSupport p (𝓆.mpr                    ⟨hp,hpD,hD0⟩)
    have hpQ : p ∈ Q := hsub (mem_erase.mpr ⟨hp2,z438.mpr ⟨hp,hpB⟩⟩)
    have hv : z604 (p*p) a p ≠ 0 := by
      rw [z306]
      exact hOdd p hpQ
    let : NeZero (p*p) := ⟨𝕄               hp.ne_zero hp.ne_zero⟩
    obtain ⟨x,hx⟩ := z331 a hv
    refine ⟨x 0,x 1,x 2,x 3,?_⟩
    have hpLt : p < p*p := by nlinarith [hp.two_le]
    have hx' : (∑ i, a i * (x i)^4)%(p*p)=p :=
      Eq.trans (show (∑ i, a i * (x i)^4)%(p*p) = p%(p*p) from hx) (𝔾                hpLt)
    simpa only [Fin.sum_univ_four, pow_two] using hx'

theorem z67 {B : ℕ} {Q : Finset ℕ}
    (hQ : z620 Q) (hsub : z446 B ⊆ Q)
    (a : Fin 4 → ℕ) (hSupport : ∀ p ∈ (∏ i, a i : ℕ).primeFactors, p ≤ B)
    (ha : ∀ i, 0 < a i) (hFull : ∀ i, (4 : ℕ).Full (a i))
    (hType : z572 a) {u : ℕ} (hu : z436 Q u) :
    z604 (z408 Q) a u = 0 := by
  by_contra h
  rcases hType with hSq | ⟨σ,w,hw⟩
  · have hSq' : IsSquare (a 0*a 1*a 2*a 3) := by rwa [Fin.prod_univ_four] at hSq
    exact z53 (ha 0) (ha 1) (ha 2) (ha 3)
      (hFull 0) (hFull 1) (hFull 2) (hFull 3) (Or.inl hSq')
      (z20 hQ hsub a hSupport ha hu h)
  · let b (i : Fin 4) := a (σ i)
    have hB : (∏ i, b i) = ∏ i, a i := z151 a σ
    have h' : z604 (z408 Q) b u ≠ 0 := by
      dsimp [b]
      rwa [z343 _ a u σ]
    apply z53 (ha (σ 0)) (ha (σ 1)) (ha (σ 2)) (ha (σ 3))
      (hFull (σ 0)) (hFull (σ 1)) (hFull (σ 2)) (hFull (σ 3)) (Or.inr ⟨w,hw⟩)
    apply z20 hQ hsub b _ (fun i => ha (σ i)) hu h'
    rw [hB]
    exact hSupport

private noncomputable def z361 (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∏ p ∈ (z446 B).filter (fun p => ¬p ∣ ∏ i, a i), z386 a p

theorem z138 {B : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p%4=3 ∧ B < p)
    (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i) (hFull : ∀ i, (4 : ℕ).Full (a i))
    {u : ℕ} (hu : z436 (z446 B ∪ Q) u) :
    z604 (z408 (z446 B ∪ Q)) a u ≤
      16 * (4 : ℝ)^(∏ i, a i : ℕ).primeFactors.card *
        z361 B a * (∏ p ∈ Q, z386 a p) := by
  classical
  let R := z446 B
  have hDis : Disjoint R Q := by
    apply 𝔹.mpr                   
    intro p hp hq
    exact (not_le_of_gt (hQ p hq).2.2) ((z438.mp (mem_erase.mp hp).2).2)
  have hAll : z620 (R ∪ Q) := by
    intro p hp
    rcases 𝕙.mp                hp with hR | hP
    · exact z299 B p hR
    · exact ⟨(hQ p hP).1,by have := (hQ p hP).2.1; omega⟩
  let D := ∏ i, a i
  let Qb := R.filter (fun p => p ∣ D)
  have hb : Qb ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hpR,hpD⟩ := 𝒱.mp                 hp
    exact 𝓆.mpr                    ⟨(z299 B p hpR).1,hpD,
      (𝓋               fun i _ => ha i).ne'⟩
  have hCard := 𝕮                   hb
  have hBad : (∏ p ∈ Qb, z386 a p) ≤ (4 : ℝ)^D.primeFactors.card := by
    calc
      _ ≤ ∏ p ∈ Qb, (4 : ℝ) := 𝓰                   (fun p _ => z176 a p) (by
        intro p hp
        have ht := z299 B p (𝒱.mp                 hp).1
        let : Fact p.Prime := ⟨ht.1⟩
        exact z143 ht.2 a hFull)
      _ ≤ _ := by rw [𝓣                ]; exact pow_le_pow_right₀ (by norm_num) hCard
  have hGood0 : 0 ≤ z361 B a :=
    𝔖                  fun p _ => z176 a p
  have hQ0 : 0 ≤ ∏ p ∈ Q, z386 a p :=
    𝔖                  fun p _ => z176 a p
  rw [z407 hAll hu a, Finset.prod_union hDis,
    ← 𝕪                                      (s := R) (p := fun p => p ∣ D)]
  change z604 16 a 8 * ((∏ p ∈ Qb, z386 a p) *
    z361 B a * (∏ p ∈ Q, z386 a p)) ≤ _
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (z233 16 a 8) hBad
      (𝔖                  fun p _ => z176 a p) (by norm_num)) hGood0) hQ0

end z508

namespace z69

open Nat

private def z672 (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨
    r < d.factorization p ∧ d.factorization p < 2 * r

private def z548 (r e : ℕ) : ℕ :=
  if e % r = 0 then 0 else r + e % r

private def z595 (r e : ℕ) : ℕ :=
  e / r - if e % r = 0 then 0 else 1

private lemma z302 {r e : ℕ} (hr : 0 < r) :
    z548 r e = 0 ∨ r < z548 r e ∧ z548 r e < 2 * r := by
  unfold z548
  split
  · exact Or.inl rfl
  · have h := 𝓪          e hr
    omega

private lemma z537 {r e : ℕ} (hr : 0 < r) (he : e = 0 ∨ r ≤ e) :
    r * z595 r e + z548 r e = e := by
  have hDiv := 𝓻               e r
  by_cases h : e % r = 0
  · simpa [z595, z548, h] using hDiv
  · have hrle : r ≤ e := by rcases he with rfl | he <;> simp_all
    have hc : 1 ≤ e / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hrle)
    have hstep : r * (e / r - 1) + r = r * (e / r) := by
      calc
        r * (e / r - 1) + r = r * (e / r - 1) + r * 1 := by rw [𝖓          ]
        _ = r * ((e / r - 1) + 1) := (Ŝ           ..).symm
        _ = _ := by rw [𝖂                  hc]
    simp only [z595, z548, h, if_false, ← Nat.add_assoc, hstep]
    exact hDiv

private lemma z211 {r e : ℕ} (_hr : 0 < r)
    (he : e = 0 ∨ r < e ∧ e < 2 * r) : z548 r e = e := by
  rcases he with rfl | ⟨h₁, h₂⟩
  · simp [z548]
  have hx : 0 < e - r := by omega
  have hy : e - r < r := by omega
  have hm : e % r = e - r := by
    calc
      e % r = ((e - r) + r) % r := by congr 1; omega
      _ = (e - r) % r := Nat.add_mod_right _ _
      _ = _ := 𝔾                hy
  simp [z548, hm, hx.ne', 𝖍                 h₁.le]

private lemma z241 {r a d : ℕ} (hr : 0 < r)
    (hd : d = 0 ∨ r < d ∧ d < 2 * r) : z548 r (r * a + d) = d := by
  unfold z548
  have hm : (r * a + d) % r = d % r := by simp [ŝ          ]
  rw [hm]
  exact z211 hr hd

private lemma z543 {r n p : ℕ} (h : r.Full n) :
    n.factorization p = 0 ∨ r ≤ n.factorization p := by
  by_cases hp : p ∈ n.primeFactors
  · exact Or.inr ((𝕠                                     
      (𝓈                             hp) ((𝓆.mp                    hp).2.2)).mp (h p hp))
  · exact Or.inl (Finsupp.notMem_support_iff.mp hp)

private lemma z483 (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) :
    0 < f.prod (· ^ ·) := by
  apply 𝓋              
  exact fun p hp => 𝖒           (hf p hp).pos

theorem z298 {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (hfull : r.Full n) :
    ∃! ad : ℕ × ℕ, 0 < ad.1 ∧ z672 r ad.2 ∧ n = ad.1 ^ r * ad.2 := by
  let f := n.factorization.mapRange (z595 r) (by simp [z595])
  let g := n.factorization.mapRange (z548 r) (by simp [z548])
  let a := f.prod (· ^ ·)
  let d := g.prod (· ^ ·)
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    𝓈                             (Finsupp.support_mapRange hp)
  have hg : ∀ p ∈ g.support, p.Prime := fun p hp =>
    𝓈                             (Finsupp.support_mapRange hp)
  have hfa : a.factorization = f := 𝓬                                  hf
  have hgd : d.factorization = g := 𝓬                                  hg
  have ha : 0 < a := z483 _ hf
  have hd : 0 < d := z483 _ hg
  have hdk : z672 r d := by
    refine ⟨hd, fun p => ?_⟩
    rw [hgd]
    exact z302 hr
  have he : n = a ^ r * d := by
    apply 𝔶                     hn.ne' (𝕄               (pow_ne_zero _ ha.ne') hd.ne')
    rw [𝒽                     (pow_ne_zero _ ha.ne') hd.ne', 𝓜                    , hfa, hgd]
    ext p
    exact (z537 hr (z543 hfull)).symm
  refine ⟨(a, d), ⟨ha, hdk, he⟩, ?_⟩
  rintro ⟨a', d'⟩ ⟨ha', hd', he'⟩
  have hexp (p : ℕ) :
      r * a'.factorization p + d'.factorization p = r * a.factorization p + d.factorization p := by
    have hh := congrArg (fun n : ℕ => n.factorization p) (he'.symm.trans he)
    rw [𝒽                     (pow_ne_zero _ ha'.ne') hd'.1.ne',
      𝒽                     (pow_ne_zero _ ha.ne') hd.ne', 𝓜                    ,
      𝓜                    ] at hh
    exact hh
  have hde : d' = d := by
    apply 𝔶                     hd'.1.ne' hd.ne'
    ext p
    have hd₁ := z241 (a := a'.factorization p) hr (hd'.2 p)
    have hd₂ := z241 (a := a.factorization p) hr (hdk.2 p)
    rw [hexp] at hd₁
    exact hd₁.symm.trans hd₂
  refine Prod.ext ?_ hde
  apply 𝔶                     ha'.ne' ha.ne'
  ext p
  have hp := hexp p
  rw [hde] at hp
  exact mul_left_cancel₀ hr.ne' (Nat.add_right_cancel hp)

theorem z532 {r a d : ℕ} (_hr : 0 < r) (ha : 0 < a) (hd : z672 r d) :
    r.Full (a ^ r * d) := by
  intro p hp
  let n := a ^ r * d
  have hn : n ≠ 0 := 𝕄               (pow_ne_zero _ ha.ne') hd.1.ne'
  apply (𝕠                                      (𝓈                             hp) hn).2
  have hpos : 0 < n.factorization p := 𝒩                  (Finsupp.mem_support_iff.mp hp)
  rw [show n = a ^ r * d from rfl, 𝒽                     (pow_ne_zero _ ha.ne') hd.1.ne',
    𝓜                    ] at hpos ⊢
  change 0 < r * a.factorization p + d.factorization p at hpos
  change r ≤ r * a.factorization p + d.factorization p
  rcases hd.2 p with hz | ⟨hp, _⟩
  · have ha' : 0 < a.factorization p := by
      by_contra! hh
      simp [𝓴                      hh, hz] at hpos
    simpa [hz] using 𝔒                       r ha'
  · omega

open Finset Filter
open scoped Topology

theorem z52 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (4 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (4 : ℝ))
  refine ⟨(4 : ℝ)^K, by positivity, ?_⟩
  intro n hn
  let P := n.primeFactors
  let A := P.filter (fun p => p < K)
  let B := P.filter (fun p => ¬ p < K)
  have hcard : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not (s := P) (fun p => p < K)
  have hA : A.card ≤ K := by
    have hh : A ⊆ range K := fun x hx => mem_range.mpr (mem_filter.mp hx).2
    simpa using card_le_card hh
  have hSmall : (4 : ℝ)^A.card ≤ 4^K := pow_le_pow_right₀ (by norm_num) hA
  have hBig : (4 : ℝ)^B.card ≤ ∏ p ∈ B, (p : ℝ)^ε := by
    rw [← 𝓣                ]
    apply 𝓰                   (fun _ _ => by norm_num)
    intro p hp
    exact hK p (le_of_not_gt (mem_filter.mp hp).2)
  have hProd : (∏ p ∈ B, p) ≤ n := by
    have hP : ∏ p ∈ P, p ∣ n := č                         n
    have hsub : B ⊆ P := 𝔸                    _ _
    have hD : (∏ p ∈ B, p) ∣ ∏ p ∈ P, p :=
      𝖋                              _ _ _ hsub
    exact Ď             hn (hD.trans hP)
  have hBig' : (4 : ℝ)^B.card ≤ (n : ℝ)^ε := by
    refine hBig.trans ?_
    rw [Ħ                    _ _ (fun _ _ => by positivity), ← 𝔉            ]
    exact ļ                 (by positivity) (by exact_mod_cast hProd) hε.le
  change (4 : ℝ)^P.card ≤ (4 : ℝ)^K * (n : ℝ)^ε
  rw [← hcard, pow_add]
  exact mul_le_mul hSmall hBig' (by positivity) (by positivity)

private theorem z238 {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (4 : ℝ) ^ n.primeFactors.card * (n : ℝ) ^ (-s)) := by
  let ε := (s - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC, hL⟩ := z52 ε hε
  have hSum : Summable (fun n : ℕ => C * (n : ℝ) ^ (ε - s)) :=
    (𝓒.mpr                      (by dsimp [ε]; linarith)).mul_left C
  apply hSum.of_nonneg_of_le (fun _ => by positivity)
  intro n
  by_cases hn : n = 0
  · subst n
    have h1 : -s ≠ 0 := by linarith
    have h2 : ε - s ≠ 0 := by dsimp [ε]; linarith
    simp [𝔟              h1, 𝔟              h2]
  · have hR : 0 < (n : ℝ) := by exact_mod_cast (𝒩                  hn)
    have hB := mul_le_mul_of_nonneg_right (hL n (𝒩                  hn))
      (show 0 ≤ (n : ℝ)^(-s) by positivity)
    rwa [mul_assoc, ← 𝓯             hR, ← sub_eq_add_neg] at hB

end z69

namespace z240

open z69 Finset Filter

private abbrev Kernel := {d : ℕ // z672 4 d}
private abbrev Tuple := Fin 4 → Kernel

private theorem z600 {d : ℕ} (hd : z672 4 d) (p : ℕ) :
    d.factorization p = 0 ∨ d.factorization p = 5 ∨
      d.factorization p = 6 ∨ d.factorization p = 7 := by
  rcases hd.2 p with h | h <;> omega

private theorem split {d : ℕ} (hd : z672 4 d) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ d = a^5*b^6*c^7 := by
  let ff (e : ℕ) (he : e ≠ 0) :=
    d.factorization.mapRange (fun k => if k=e then 1 else 0) (by simp [Ne.symm he])
  let d₁ := ff 5 (by decide)
  let d₂ := ff 6 (by decide)
  let d₃ := ff 7 (by decide)
  let a := d₁.prod (· ^ ·)
  let b := d₂.prod (· ^ ·)
  let c := d₃.prod (· ^ ·)
  have primeSupport (e : ℕ) (he : e ≠ 0) : ∀ p ∈ (ff e he).support, p.Prime :=
    fun p hp => 𝓈                             (Finsupp.support_mapRange hp)
  have ha : 0 < a := 𝓋               (fun p hp => 𝖒           ((primeSupport 5 (by decide) p hp).pos))
  have hb : 0 < b := 𝓋               (fun p hp => 𝖒           ((primeSupport 6 (by decide) p hp).pos))
  have hc : 0 < c := 𝓋               (fun p hp => 𝖒           ((primeSupport 7 (by decide) p hp).pos))
  have hfa : a.factorization = d₁ := 𝓬                                  (primeSupport 5 (by decide))
  have hfb : b.factorization = d₂ := 𝓬                                  (primeSupport 6 (by decide))
  have hfc : c.factorization = d₃ := 𝓬                                  (primeSupport 7 (by decide))
  have hAB : a^5*b^6 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  apply 𝔶                     hd.1.ne' (mul_ne_zero hAB (pow_ne_zero _ hc.ne'))
  rw [𝒽                     hAB (pow_ne_zero _ hc.ne'),
    𝒽                     (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    𝓜                    , 𝓜                    , 𝓜                    , hfa,hfb,hfc]
  ext p
  change d.factorization p = (5 * (if d.factorization p=5 then 1 else 0) +
    6 * (if d.factorization p=6 then 1 else 0)) + 7 * (if d.factorization p=7 then 1 else 0)
  rcases z600 hd p with h | h | h | h <;> simp [h]

private noncomputable def z598 (s : ℝ) (n : ℕ) : ℝ :=
  (4 : ℝ)^n.primeFactors.card * (n : ℝ)^(-s)

private theorem z363 (s : ℝ) (n : ℕ) : 0 ≤ z598 s n := by
  unfold z598
  positivity

private theorem z358 {s : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    z598 s (a*b) ≤ z598 s a * z598 s b := by
  have hC : (a*b).primeFactors.card ≤ a.primeFactors.card + b.primeFactors.card := by
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    exact Finset.card_union_le _ _
  have hP : (4 : ℝ)^(a*b).primeFactors.card ≤
      (4 : ℝ)^a.primeFactors.card * (4 : ℝ)^b.primeFactors.card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hC
  unfold z598
  rw [𝒷           , Č             (by positivity) (by positivity)]
  calc
    _ ≤ _ * _ := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by ring

private theorem z470 {s : ℝ} {a k : ℕ} (hk : k ≠ 0) :
    z598 s (a^k) = z598 ((k : ℝ)*s) a := by
  unfold z598
  rw [Nat.primeFactors_pow _ hk, 𝒻           , ← 𝕧                     (by positivity)]
  congr 2
  ring

theorem z259 {s : ℝ} (hs : 1/5 < s) :
    Summable (fun d : Kernel => z598 s d.val) := by
  classical
  let w₁ := z598 (5*s)
  let w₂ := z598 (6*s)
  let w₃ := z598 (7*s)
  have h₁ : Summable w₁ := z238 (by linarith)
  have h₂ : Summable w₂ := z238 (by linarith)
  have h₃ : Summable w₃ := z238 (by linarith)
  have h₂₃ : Summable (fun x : ℕ × ℕ => w₂ x.1 * w₃ x.2) :=
    summable_mul_of_summable_norm h₂.norm h₃.norm
  have hProd : Summable (fun x : ℕ × ℕ × ℕ => w₁ x.1 * (w₂ x.2.1 * w₃ x.2.2)) :=
    summable_mul_of_summable_norm h₁.norm h₂₃.norm
  choose a b c ha hb hc he using fun d : Kernel => split d.property
  let e (d : Kernel) := (a d,b d,c d)
  have heInj : 𝓧                  e := by
    intro x y h
    apply Subtype.ext
    have ha' : a x = a y := congrArg Prod.fst h
    have hb' : b x = b y := congrArg (fun z => z.2.1) h
    have hc' : c x = c y := congrArg (fun z => z.2.2) h
    rw [he x,he y,ha',hb',hc']
  apply (hProd.comp_injective heInj).of_nonneg_of_le (fun _ => z363 _ _)
  intro d
  dsimp [e,w₁,w₂,w₃]
  rw [he d]
  calc
    _ ≤ z598 s (a d^5*b d^6) * z598 s (c d^7) :=
      z358 (mul_pos (pow_pos (ha d) _) (pow_pos (hb d) _)) (pow_pos (hc d) _)
    _ ≤ (z598 s (a d^5)*z598 s (b d^6))*z598 s (c d^7) :=
      mul_le_mul_of_nonneg_right (z358 (pow_pos (ha d) _) (pow_pos (hb d) _))
        (z363 _ _)
    _ = _ := by
      rw [z470 (by decide),z470 (by decide),z470 (by decide)]
      push_cast
      ring

private def z375 (d : Tuple) : ℕ := ∏ i, (d i).val

theorem z239 (d : Tuple) : 0 < z375 d :=
  𝓋               (fun i _ => (d i).property.1)

private noncomputable def z614 (s : ℝ) (d : Tuple) : ℝ :=
  z598 s (z375 d)

theorem z410 (s : ℝ) (d : Tuple) : 0 ≤ z614 s d := z363 _ _

set_option maxHeartbeats 1000000 in

theorem z279 {s : ℝ} (hs : 1/5 < s) : Summable (z614 s) := by
  let f (d : Kernel) := z598 s d.val
  have h := z259 hs
  have h₂ : Summable (fun x : Kernel × Kernel => f x.1*f x.2) :=
    summable_mul_of_summable_norm h.norm h.norm
  have h₃ : Summable (fun x : Kernel × Kernel × Kernel => f x.1*(f x.2.1*f x.2.2)) :=
    summable_mul_of_summable_norm h.norm h₂.norm
  have h₄ : Summable (fun x : Kernel × Kernel × Kernel × Kernel =>
      f x.1 * (f x.2.1 * (f x.2.2.1 * f x.2.2.2))) :=
    summable_mul_of_summable_norm h.norm h₃.norm
  let e (d : Tuple) := (d 0,d 1,d 2,d 3)
  have hInj : 𝓧                  e := by
    intro d d' hEq
    funext i
    fin_cases i
    · exact congrArg Prod.fst hEq
    · exact congrArg (fun z => z.2.1) hEq
    · exact congrArg (fun z => z.2.2.1) hEq
    · exact congrArg (fun z => z.2.2.2) hEq
  apply (h₄.comp_injective hInj).of_nonneg_of_le (z410 s)
  intro d
  let x := (d 0).val
  let y := (d 1).val
  let z := (d 2).val
  let w := (d 3).val
  have hx : 0 < x := (d 0).property.1
  have hy : 0 < y := (d 1).property.1
  have hz : 0 < z := (d 2).property.1
  have hw : 0 < w := (d 3).property.1
  have hEq : z375 d = x*(y*(z*w)) := by
    unfold z375
    rw [Fin.prod_univ_four]
    change x*y*z*w = _
    ring
  change z598 s (z375 d) ≤
    z598 s x * (z598 s y * (z598 s z * z598 s w))
  rw [hEq]
  calc
    _ ≤ z598 s x * z598 s (y*(z*w)) := z358 hx (by positivity)
    _ ≤ z598 s x * (z598 s y * z598 s (z*w)) :=
      mul_le_mul_of_nonneg_left (z358 hy (by positivity)) (z363 _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (z358 hz hw) (z363 _ _))
      (z363 _ _)

theorem z383 {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1/20) (B : ℕ) (hB : 0 < B) :
    (∑' d : {d : Tuple // B < z375 d}, z614 (1/4) d.val) ≤
      (B : ℝ)^(-η) * (∑' d : Tuple, z614 (1/4-η) d) := by
  let U := {d : Tuple // B < z375 d}
  let W := z614 (1/4-η)
  have hW : Summable W := z279 (by linarith)
  have hSummable : Summable (z614 (1/4)) := z279 (by norm_num)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have h₀ : 0 ≤ (B : ℝ)^(-η) := by positivity
  calc
    _ ≤ ∑' d : U, (B : ℝ)^(-η) * W d.val := by
      apply hSummable.subtype _ |>.tsum_le_tsum _ ((hW.mul_left _).subtype _)
      intro d
      have hpos : 0 < (z375 d.val : ℝ) := by
        exact_mod_cast z239 d.val
      have hle : (B : ℝ) ≤ z375 d.val := by exact_mod_cast d.property.le
      have hPower := 𝔛                           hB' hle (neg_nonpos.mpr hη)
      have hEq : z614 (1/4) d.val =
          (z375 d.val : ℝ)^(-η) * W d.val := by
        unfold W z614 z598
        rw [mul_left_comm, ← 𝓯             hpos]
        congr 2
        ring
      change z614 (1/4) d.val ≤ (B : ℝ)^(-η) * W d.val
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hPower (z410 _ d.val)
    _ = (B : ℝ)^(-η) * ∑' d : U, W d.val := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hW.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun d _ => z410 _ d) (fun _ => le_rfl) hW) h₀

end z240

namespace z508

open Finset Filter z240 z288
open z104 z69
open scoped Topology

private abbrev coeffs (d : Tuple) (i : Fin 4) : ℕ := (d i).val

private theorem z608 (d : Tuple) (i : Fin 4) : (4 : ℕ).Full (coeffs d i) := by
  simpa using z532 (r := 4) (a := 1) (by decide) (by decide) (d i).property

private noncomputable def z602 (d : Tuple) : ℝ :=
  (z375 d : ℝ)^(-(1/4) : ℝ)

private def z440 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∀ d : Tuple, ¬ z572 (coeffs d) →
    z361 B (coeffs d) ≤ C * (z375 d : ℝ)^(1/100 : ℝ)

private theorem z641 {ι : Type} {f : ι → ℝ} (hF : Summable f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : Finset ι, (∑' d : {d // d ∉ D}, f d.val) < δ := by
  let W := ∑' d, f d
  have hW : Tendsto (fun D : Finset ι => ∑ d ∈ D, f d) atTop (𝓝 W) := hF.hasSum
  obtain ⟨D,hD⟩ := (hW.eventually (lt_mem_nhds (show W-δ < W by linarith))).exists
  have hE := hF.sum_add_tsum_subtype_compl D
  change (∑ d ∈ D, f d) + (∑' d : {d // d ∉ D}, f d.val) = W at hE
  exact ⟨D,by linarith⟩

private theorem z216 (T : ℝ) (hT : 0 ≤ T) (B : ℕ)
    (E₀ E : Finset Tuple) :
    let rate := (1 : ℝ)/(2*((E₀.card : ℝ)+1))
    ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p%4=3 ∧ B < p) ∧
      (∑ p ∈ Q, (1 : ℝ)/p) ≤ T+1 ∧
      ∀ d ∈ E, ¬z572 (coeffs d) →
        (∏ p ∈ Q, z386 (coeffs d) p) ≤
          𝒯        (-(T * (if d ∈ E₀ then rate else 0)) + 2) := by
  classical
  let rate := (1 : ℝ)/(2*((E₀.card : ℝ)+1))
  let P := E.biUnion (fun d => (z375 d).primeFactors)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨_,_,hp⟩ := Finset.mem_biUnion.mp hp
    exact 𝓈                             hp
  let G := P → ZMod 2
  let S := (𝒶           : Finset G).erase 0
  let pat (d : Tuple) := parity P (z375 d)
  let I := E₀.image pat
  let c (g : G) := if g ∈ I then rate else 0
  have hr : 0 ≤ rate := by positivity
  have hC : (∑ g ∈ S, c g) ≤ 1/2 := by
    simp only [c, ← 𝓹                , 𝓩               , nsmul_eq_mul]
    have hCard : (S.filter fun g => g ∈ I).card ≤ E₀.card := by
      have hSub : S.filter (fun g => g ∈ I) ⊆ I :=
        fun _ hg => (𝒱.mp                 hg).2
      exact (𝕮                   hSub).trans ě                   
    calc
      _ ≤ (E₀.card : ℝ)*rate := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hr
      _ ≤ _ := by
        unfold rate
        have hp : (0 : ℝ) < 2*((E₀.card : ℝ)+1) := by positivity
        rw [mul_one_div]
        exact (div_le_iff₀ hp).mpr (by ring_nf; linarith)
  let K := max (max B ⌈T+1⌉₊) (max (𝒢            G) (P.sup id))
  have hKB : B ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKC : 𝒢            G ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKS (p : ℕ) (hp : p ∈ P) : p ≤ K :=
    (Finset.le_sup (f := id) hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKT : T+1 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast
      (show ⌈T+1⌉₊ ≤ K from (le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨Q,hQ,hBudget,hCtl⟩ :=
    z105 P hP S c (by simp [S])
      (fun g _ => by unfold c; split <;> positivity) hC K hKC hKS T hT hKT
  refine ⟨Q,fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1,hKB.trans_lt (hQ p hp).2.2⟩,hBudget,?_⟩
  intro d hd hReg
  have hD : z375 d ≠ 0 := (z239 d).ne'
  have hSupp : (z375 d).primeFactors ⊆ P :=
    Finset.subset_biUnion_of_mem (fun d => (z375 d).primeFactors) hd
  have hN : ¬IsSquare (z375 d) := fun h => hReg (Or.inl h)
  have hPat : parity P (z375 d) ∈ S :=
    𝒴.mpr                ⟨z534 hD hSupp hN,𝓺               _⟩
  apply (hCtl (coeffs d) (z608 d) hD hSupp hPat).trans
  apply 𝔅.mpr              
  change -T*c (parity P (z375 d))+2 ≤ -(T*(if d ∈ E₀ then rate else 0))+2
  by_cases he : d ∈ E₀
  · have hh : pat d ∈ I := 𝕛                       _ he
    have hh' : parity P (z375 d) ∈ I := hh
    rw [if_pos he, show c (parity P (z375 d)) = rate from if_pos hh', neg_mul]
  · rw [if_neg he]
    have hC0 : 0 ≤ c (parity P (z375 d)) := by
      unfold c
      split <;> positivity
    linarith [mul_nonneg hT hC0]

set_option maxHeartbeats 2500000 in

theorem z63 (hBaseline : z440)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : Finset ℕ) (u : ℕ), z620 Q ∧ z436 Q u ∧
      (∑' d : Tuple, z602 d * z604 (z408 Q) (coeffs d) u) < ε := by
  classical
  obtain ⟨C,hC,hAnalytic⟩ := hBaseline
  obtain ⟨C₀,hC₀,hUniversal⟩ := z294 (1/100) (by norm_num)
  let W := z614 (1/4)
  let V := z614 (6/25)
  let W₁ := z614 (23/100)
  have hW : Summable W := z279 (by norm_num)
  have hV : Summable V := z279 (by norm_num)
  have hW₁ : Summable W₁ := z279 (by norm_num)
  let A := 16*C
  have hA : 0 < A := by positivity
  let A₀ := A * 𝒯        2
  have hA₀ : 0 < A₀ := mul_pos hA (𝕡            _)
  obtain ⟨E₀,hE₀⟩ := z641 hV (ε/(8*A₀)) (by positivity)
  let rate := (1 : ℝ)/(2*((E₀.card : ℝ)+1))
  have hRate : 0 < rate := by positivity
  have hTend : Tendsto (fun T : ℝ => (A₀*𝒯        (-(T*rate)))*(∑' d, V d)) atTop (𝓝 0) := by
    have hExp : Tendsto (fun T : ℝ => 𝒯        (-(T*rate))) atTop (𝓝 0) := by
      apply Real.tendsto_exp_atBot.comp
      have hh : Tendsto (fun T : ℝ => (-rate)*T) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hRate)).mpr tendsto_id
      simpa [mul_comm, Function.comp_def] using hh
    simpa only [mul_zero,zero_mul] using (hExp.const_mul A₀).mul_const (∑' d,V d)
  obtain ⟨T,hT,hTsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hTend.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))).exists
  let U := 16*C₀*𝒯        (T+1)
  have hU : 0 < U := by positivity
  have hPow : Tendsto (fun B : ℕ => (U*(∑' d, W₁ d))*(B : ℝ)^(-(1/100) : ℝ)) atTop (𝓝 0) := by
    simpa only [𝕨                  , mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/100)).comp
        tendsto_natCast_atTop_atTop).const_mul (U*(∑' d,W₁ d))
  obtain ⟨B,hB,hBsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hPow.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))).exists
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  let UB := U*(B : ℝ)^(1/100 : ℝ)
  have hUB : 0 < UB := mul_pos hU (𝔡                    hBR _)
  have hTailB : UB * (∑' d : {d : Tuple // B < z375 d}, W d.val) < ε/8 := by
    calc
      _ ≤ UB * ((B : ℝ)^(-(1/50) : ℝ) * (∑' d,W₁ d)) := by
        apply mul_le_mul_of_nonneg_left _ hUB.le
        have hh := z383 (η := (1/50 : ℝ)) (by norm_num) (by norm_num) B hB
        norm_num at hh
        exact hh
      _ = (U*(∑' d,W₁ d))*(B : ℝ)^(-(1/100) : ℝ) := by
        unfold UB
        rw [← mul_assoc, mul_assoc U, ← 𝓯             hBR]
        norm_num
        ring
      _ < _ := hBsmall
  obtain ⟨E,hE⟩ := z641 hW (ε/(8*UB)) (by positivity)
  obtain ⟨P,hP,hBudget,hControlled⟩ := z216 T hT B E₀ E
  let Q := z446 B ∪ P
  have hQ : z620 Q := by
    intro p hp
    rcases 𝕙.mp                hp with hB' | hP'
    · exact z299 B p hB'
    · exact ⟨(hP p hP').1, by have := (hP p hP').2.1; omega⟩
  obtain ⟨u,hu⟩ := z188 hQ
  refine ⟨Q,u,hQ,hu,?_⟩
  let F (d : Tuple) := z602 d * z604 (z408 Q) (coeffs d) u
  have hF0 (d : Tuple) : 0 ≤ F d :=
    mul_nonneg (by unfold z602; positivity) (z395 _ _ _)
  have hFUniversal (d : Tuple) : F d ≤ UB*W d := by
    have hLoc := z271 hP (coeffs d) (z608 d)
      (fun i => (d i).property.1) hu
    have hAux := 𝔅.mpr               hBudget
    have hTerm := mul_le_mul_of_nonneg_right (hUniversal B hB)
      (𝔪               (∑ p ∈ P, (1 : ℝ)/p))
    have hAll := hTerm.trans (mul_le_mul_of_nonneg_left hAux (by positivity))
    have hscale : 0 ≤ z602 d := by unfold z602; positivity
    have hLead : 0 ≤ (16 : ℝ) * (4 : ℝ)^(∏ i, coeffs d i : ℕ).primeFactors.card := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hLoc.trans (mul_le_mul_of_nonneg_left hAll hLead)) hscale
    calc
      _ ≤ _ := hmul
      _ = _ := by
        unfold UB U W z614 z240.z598 z602
        rw [show (∏ i, coeffs d i) = z375 d from rfl]
        ring
  have hReg (d : Tuple) (hd : d ∈ E) (hR : ¬z572 (coeffs d)) :
      F d ≤ (A₀*𝒯        (-(T*(if d ∈ E₀ then rate else 0))))*V d := by
    have hL := z138 hP (coeffs d) (fun i => (d i).property.1) (z608 d) hu
    have hA' := hAnalytic B d hR
    have hS : (∏ p ∈ P, z386 (coeffs d) p) ≤
        𝒯        (-(T*(if d ∈ E₀ then rate else 0))+2) := hControlled d hd hR
    have hV0 : 0 ≤ z602 d := by unfold z602; positivity
    have hD : 0 < (z375 d : ℝ) := by exact_mod_cast z239 d
    have hp0 : 0 ≤ ∏ p ∈ P, z386 (coeffs d) p :=
      𝔖                  fun p _ => z176 _ _
    have hLead0 : 0 ≤ (16 : ℝ) * (4 : ℝ)^(∏ i, coeffs d i : ℕ).primeFactors.card := by positivity
    have hml := mul_le_mul (mul_le_mul_of_nonneg_left hA' hLead0) hS hp0 (by positivity)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hml) hV0
      _ = _ := by
        rw [𝖈           ]
        unfold V z614 z240.z598 z602 A₀ A
        have hExp : (z375 d : ℝ)^(-(1/4) : ℝ) *
            (z375 d : ℝ)^(1/100 : ℝ) =
            (z375 d : ℝ)^(-(6/25) : ℝ) := by
          rw [← 𝓯             hD]
          norm_num
        rw [show (∏ i, coeffs d i) = z375 d from rfl]
        linear_combination 16*C*(4:ℝ)^(z375 d).primeFactors.card *
          𝒯        (-(T*(if d ∈ E₀ then rate else 0))) * 𝒯        2 * hExp
  have hException (d : Tuple) (hd : z572 (coeffs d))
      (hD : z375 d ≤ B) : F d = 0 := by
    have hS (p : ℕ) (hp : p ∈ (∏ i, coeffs d i : ℕ).primeFactors) : p ≤ B :=
      (Ď             (z239 d) (ā                           hp)).trans hD
    unfold F
    rw [z67 hQ Finset.subset_union_left (coeffs d) hS
      (fun i => (d i).property.1) (z608 d) hd hu,mul_zero]
  let f₁ (d : Tuple) := (A₀*𝒯        (-(T*rate)))*V d
  let f₂ (d : Tuple) := ({d : Tuple | d ∉ E₀} : Set Tuple).indicator (fun d => A₀*V d) d
  let f₃ (d : Tuple) := ({d : Tuple | B < z375 d} : Set Tuple).indicator (fun d => UB*W d) d
  let f₄ (d : Tuple) := ({d : Tuple | d ∉ E} : Set Tuple).indicator (fun d => UB*W d) d
  have h₁ : Summable f₁ := hV.mul_left _
  have h₂ : Summable f₂ := (hV.mul_left _).indicator _
  have h₃ : Summable f₃ := (hW.mul_left _).indicator _
  have h₄ : Summable f₄ := (hW.mul_left _).indicator _
  have hn₁ (d : Tuple) : 0 ≤ f₁ d :=
    mul_nonneg (mul_nonneg hA₀.le (𝔪               _)) (z410 _ _)
  have hn₂ (d : Tuple) : 0 ≤ f₂ d :=
    𝕴                    (fun d _ => mul_nonneg hA₀.le (z410 _ _)) _
  have hn₃ (d : Tuple) : 0 ≤ f₃ d :=
    𝕴                    (fun d _ => mul_nonneg hUB.le (z410 _ _)) _
  have hn₄ (d : Tuple) : 0 ≤ f₄ d :=
    𝕴                    (fun d _ => mul_nonneg hUB.le (z410 _ _)) _
  have hMajor (d : Tuple) : F d ≤ f₁ d + f₂ d + f₃ d + f₄ d := by
    by_cases hd : d ∈ E
    · by_cases hR : z572 (coeffs d)
      · by_cases hD : z375 d ≤ B
        · rw [hException d hR hD]
          linarith [hn₁ d,hn₂ d,hn₃ d,hn₄ d]
        · have h₃' : f₃ d = UB*W d := 𝕳                    (s := {d : Tuple | B < z375 d}) (not_le.mp hD) _
          linarith [hFUniversal d, h₃', hn₁ d,hn₂ d,hn₄ d]
      · have hb := hReg d hd hR
        by_cases hD : d ∈ E₀
        · rw [if_pos hD] at hb
          change F d ≤ f₁ d at hb
          linarith [hn₂ d,hn₃ d,hn₄ d]
        · rw [if_neg hD,mul_zero,neg_zero,Real.exp_zero,mul_one] at hb
          have h₂' : f₂ d = A₀*V d := 𝕳                    hD _
          linarith [hn₁ d,hn₃ d,hn₄ d]
    · have h₄' : f₄ d = UB*W d := 𝕳                    hd _
      linarith [hFUniversal d, h₄', hn₁ d,hn₂ d,hn₃ d]
  have hFG : Summable (fun d => f₁ d + f₂ d + f₃ d + f₄ d) := ((h₁.add h₂).add h₃).add h₄
  have hF : Summable F := hFG.of_nonneg_of_le hF0 hMajor
  have h₁' : (∑' d, f₁ d) < ε/8 := by
    simpa only [f₁,tsum_mul_left] using hTsmall
  have h₂' : (∑' d, f₂ d) < ε/8 := by
    unfold f₂
    rw [← _root_.tsum_subtype,tsum_mul_left]
    have hh := mul_lt_mul_of_pos_left hE₀ hA₀
    have hEq : A₀*(ε/(8*A₀)) = ε/8 := by field_simp
    exact hEq ▸ hh
  have h₃' : (∑' d, f₃ d) < ε/8 := by
    unfold f₃
    rw [← _root_.tsum_subtype,tsum_mul_left]
    exact hTailB
  have h₄' : (∑' d, f₄ d) < ε/8 := by
    unfold f₄
    rw [← _root_.tsum_subtype,tsum_mul_left]
    have hh := mul_lt_mul_of_pos_left hE hUB
    have hEq : UB*(ε/(8*UB)) = ε/8 := by field_simp
    exact hEq ▸ hh
  change (∑' d, F d) < ε
  apply (hF.tsum_le_tsum hMajor hFG).trans_lt
  rw [((h₁.add h₂).add h₃).tsum_add h₄, (h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂]
  linarith

end z508

namespace z85

open Filter
open scoped Topology

theorem z380 {α ι : Type} {l : Filter α}
    (f : α → ι → ℝ) (bound limit : ι → ℝ)
    (hbound : Summable bound) (hlimit : Summable limit)
    (hlim_nonneg : ∀ i, 0 ≤ limit i)
    (hmajor : ∀ x i, 0 ≤ f x i ∧ f x i ≤ bound i)
    (hpoint : ∀ i ε, 0 < ε → ∀ᶠ x in l, f x i ≤ limit i + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, (∑' i, f x i) ≤ (∑' i, limit i) + ε := by
  let E (x : α) (i : ι) := max (f x i - limit i) 0
  have hEn (x : α) (i : ι) : 0 ≤ E x i := le_max_right _ _
  have hEb (x : α) (i : ι) : E x i ≤ bound i := by
    apply max_le
    · linarith [(hmajor x i).2, hlim_nonneg i]
    · exact (hmajor x i).1.trans (hmajor x i).2
  have hEt (i : ι) : Tendsto (fun x => E x i) l (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun x => ha.trans_le (hEn x i)
    · intro a ha
      filter_upwards [hpoint i (a / 2) (by linarith)] with x hx
      apply max_lt
      · linarith
      · exact ha
  have hT : Tendsto (fun x => ∑' i, E x i) l (𝓝 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound hEt
        (Eventually.of_forall fun x i => by
          rw [𝒵               , abs_of_nonneg (hEn x i)]
          exact hEb x i)
  filter_upwards [hT.eventually (gt_mem_nhds hε)] with x hx
  have hS : Summable (E x) := hbound.of_nonneg_of_le (hEn x) (hEb x)
  have hf : Summable (f x) := hbound.of_nonneg_of_le (fun i => (hmajor x i).1)
    (fun i => (hmajor x i).2)
  have hle (i : ι) : f x i ≤ limit i + E x i := by
    have hh := le_max_left (f x i - limit i) 0
    change f x i - limit i ≤ E x i at hh
    linarith
  calc
    _ ≤ ∑' i, (limit i + E x i) := hf.tsum_le_tsum hle (hlimit.add hS)
    _ = (∑' i, limit i) + ∑' i, E x i := hlimit.tsum_add hS
    _ ≤ _ := add_le_add le_rfl hx.le

end z85

namespace z508

open Finset Filter z240
open scoped Topology

private noncomputable def root4 (X : ℕ) : ℝ := (X : ℝ)^(1/4 : ℝ)
private noncomputable def z612 (a : ℕ) : ℝ := (a : ℝ)^(-(1/4) : ℝ)
private noncomputable def cap (X a : ℕ) : ℕ := ⌊root4 X * z612 a⌋₊

private theorem z647 (X : ℕ) : root4 X^4 = (X : ℝ) := by
  unfold root4
  rw [← 𝔂                     (by positivity)]
  norm_num

private theorem cap_le {X a : ℕ} : (cap X a : ℝ) ≤ root4 X * z612 a :=
  Nat.floor_le (by unfold root4 z612; positivity)

private theorem z444 {X a x : ℕ} (ha : 0 < a) (h : a*x^4 ≤ X) :
    x ≤ cap X a := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hR : (a : ℝ)*(x : ℝ)^4 ≤ (X : ℝ) := by exact_mod_cast h
  have hp := ļ                 (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [Č             (by positivity) (by positivity),
    ← 𝕧                     (by positivity : (0 : ℝ) ≤ x)] at hp
  norm_num at hp
  have ha' : 0 < (a : ℝ)^(1/4 : ℝ) := 𝔡                    haR _
  apply (Nat.le_floor_iff (by unfold root4 z612; positivity)).mpr
  unfold root4 z612
  rw [ċ             haR.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ ha').mpr
  simpa only [mul_comm (x : ℝ)] using hp

private theorem z603 (d : Tuple) :
    (∏ i, z612 (coeffs d i)) = z602 d := by
  unfold z602 z375
  simp only [z612, 𝔉            ]
  exact Ħ                    𝒶           (fun i : Fin 4 => (coeffs d i : ℝ))
    (fun _ _ => by positivity) _

private def z666 (a : Fin 4 → ℕ) (x : Fin 4 → ℕ) : ℕ := ∑ i, a i*(x i)^4

private def Box (M u X : ℕ) (d : Tuple) :=
  {x : Fin 4 → ℕ // (∀ i, 0 < x i) ∧ z666 (coeffs d) x ≤ X ∧
    (z666 (coeffs d) x : ZMod M) = u}

private theorem z527 {M u X : ℕ} {d : Tuple} (x : Box M u X d) (i : Fin 4) :
    x.val i ≤ cap X (coeffs d i) := by
  apply z444 (d i).property.1
  have hs : coeffs d i * (x.val i)^4 ≤ z666 (coeffs d) x.val :=
    𝔷                    (f := fun j => coeffs d j * (x.val j)^4) (fun _ _ => 𝖑           _)
      (𝓺               i)
  exact hs.trans x.property.2.1

private def z629 {M u X : ℕ} {d : Tuple} (x : Box M u X d) (i : Fin 4) :
    Fin (cap X (coeffs d i)) :=
  ⟨x.val i-1, by have hp := x.property.1 i; have hb := z527 x i; omega⟩

private theorem z317 {M u X : ℕ} {d : Tuple} :
    𝓧                  (z629 (M := M) (u := u) (X := X) (d := d)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrArg (fun v => (v i).val) h
  change x.val i-1 = y.val i-1 at he
  have hx := x.property.1 i
  have hy := y.property.1 i
  omega

private theorem z634 (M u X : ℕ) (d : Tuple) : Finite (Box M u X d) :=
  ģ                   _ z317

private noncomputable def z664 (M u X : ℕ) (d : Tuple) : ℝ :=
  (𝓃        (Box M u X d) : ℝ)/X

private theorem z589 (M u X : ℕ) (d : Tuple) : z664 M u X d ≤ z602 d := by
  classical
  by_cases hX : X = 0
  · simp only [z664, hX, 𝓢            , div_zero]
    unfold z602
    positivity
  have hXR : 0 < (X : ℝ) := by exact_mod_cast 𝒩                  hX
  have hNat := 𝓉                            
    (z629 (M := M) (u := u) (X := X) (d := d)) z317
  rw [𝒦                        (α := ∀ i : Fin 4, Fin (cap X (coeffs d i))), ķ              ] at hNat
  simp only [𝓶               ] at hNat
  unfold z664
  apply (div_le_iff₀ hXR).mpr
  calc
    _ ≤ ∏ i, (cap X (coeffs d i) : ℝ) := by exact_mod_cast hNat
    _ ≤ ∏ i, root4 X * z612 (coeffs d i) :=
      𝓰                   (by intro i _; positivity) (fun _ _ => cap_le)
    _ = _ := by
      rw [𝓖                      ,𝓣                ,𝓾               ,𝓶               ,
        z647,z603,mul_comm]

private theorem z153 {M x y : ℕ} [NeZero M]
    (hmod : (x : ZMod M) = (y : ZMod M)) (hdiv : x/M = y/M) : x = y := by
  have he := congrArg ZMod.val hmod
  rw [𝔦               , 𝔦               ] at he
  calc
    x = M*(x/M)+x%M := (𝓻               x M).symm
    _ = M*(y/M)+y%M := by rw [he,hdiv]
    _ = y := 𝓻               y M

private theorem z443 {M : ℕ} [NeZero M] (u X : ℕ) (d : Tuple) :
    (𝓃        (Box M u X d) : ℝ) ≤
      (count (fun i => (coeffs d i : ZMod M)) (u : ZMod M) : ℝ) *
        ∏ i, (root4 X * z612 (coeffs d i) / M + 1) := by
  classical
  let L := z658 (fun i => (coeffs d i : ZMod M)) (u : ZMod M)
  let H (i : Fin 4) := cap X (coeffs d i) / M + 1
  let f (x : Box M u X d) : L × (∀ i : Fin 4, Fin (H i)) :=
    ⟨⟨fun i => x.val i, by
      simpa only [z666, 𝔲           , 𝒷           , 𝒻           ] using x.property.2.2⟩,
      fun i => ⟨x.val i / M, (Nat.div_le_div_right (z527 x i)).trans_lt (Nat.lt_succ_self _)⟩⟩
  have hInj : 𝓧                  f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact z153 (congrArg (fun v => v.1.val i) h)
      (congrArg (fun v => (v.2 i).val) h)
  let : Fintype L := by
    unfold L z658
    infer_instance
  have hNat := 𝓉                             f hInj
  rw [ď            , 𝒦                        (α := ∀ i : Fin 4, Fin (H i)), ķ              ] at hNat
  simp only [𝓶               ] at hNat
  have hR : (𝓃        (Box M u X d) : ℝ) ≤ (𝓃        L : ℝ)*∏ i, (H i : ℝ) := by
    exact_mod_cast hNat
  have hH (i : Fin 4) : (H i : ℝ) ≤ root4 X * z612 (coeffs d i)/M+1 := by
    change ((cap X (coeffs d i)/M + 1 : ℕ) : ℝ) ≤ _
    push_cast
    exact add_le_add_left
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_right cap_le (by positivity))) 1
  exact hR.trans (mul_le_mul_of_nonneg_left
    (𝓰                   (by intro i _; positivity) (fun i _ => hH i)) (by positivity))

private theorem z268 {M : ℕ} [NeZero M] (u : ℕ) (d : Tuple)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, z664 M u X d ≤
      (z602 d * z604 M (coeffs d) u)/M + ε := by
  let N : ℝ := count (fun i => (coeffs d i : ZMod M)) (u : ZMod M)
  let h (i : Fin 4) (X : ℕ) := z612 (coeffs d i) / M + (X : ℝ)^(-(1/4) : ℝ)
  have h₀ : Tendsto (fun X : ℕ => (X : ℝ)^(-(1/4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have h₁ (i : Fin 4) : Tendsto (h i) atTop (𝓝 (z612 (coeffs d i)/M)) := by
    simpa only [add_zero] using h₀.const_add (z612 (coeffs d i)/M)
  have hProd : Tendsto (fun X : ℕ => N * ∏ i, h i X) atTop
      (𝓝 (N * ∏ i, z612 (coeffs d i)/M)) :=
    (tendsto_finsetProd _ (fun i _ => h₁ i)).const_mul N
  have hEq : (N * ∏ i, z612 (coeffs d i)/M) =
      (z602 d * z604 M (coeffs d) u)/M := by
    unfold z604
    rw [Finset.prod_div_distrib,𝓣                ,𝓾               ,𝓶               ,z603]
    change N*(z602 d/(M : ℝ)^4) = (z602 d*(N/(M : ℝ)^3))/M
    ring
  rw [hEq] at hProd
  have hev := hProd.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℕ),hev] with X hX hlim
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hR : 0 < root4 X := 𝔡                    hXR _
  have he (i : Fin 4) :
      root4 X * z612 (coeffs d i)/M+1 = root4 X * h i X := by
    unfold h
    rw [ċ             hXR.le]
    change root4 X*z612 (coeffs d i)/M+1 =
      root4 X*(z612 (coeffs d i)/M+(root4 X)⁻¹)
    field_simp
  have hBound := z443 (M := M) u X d
  have hNat : (𝓃        (Box M u X d) : ℝ) ≤ (N * ∏ i, h i X)*X := by
    calc
      _ ≤ N * ∏ i, (root4 X * z612 (coeffs d i)/M+1) := hBound
      _ = _ := by
        simp_rw [he]
        rw [𝓖                      ,𝓣                ,𝓾               ,𝓶               ,z647]
        ring
  exact ((div_le_iff₀ hXR).mpr hNat).trans hlim.le

end z508

namespace z508

open Finset Filter z240 z69
open scoped Topology

private theorem z397 (d : Tuple) : 0 ≤ z602 d := by
  unfold z602
  positivity

private theorem z312 : Summable z602 :=
  (z279 (s := 1/4) (by norm_num)).of_nonneg_of_le z397 fun d => by
    unfold z614 z240.z598 z602
    nth_rewrite 1 [← one_mul ((z375 d : ℝ)^(-(1/4) : ℝ))]
    exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

private theorem z304 : Summable (fun d : Kernel => z612 d.val) :=
  (z259 (s := 1/4) (by norm_num)).of_nonneg_of_le
    (fun d => by unfold z612; positivity) fun d => by
      unfold z240.z598 z612
      nth_rewrite 1 [← one_mul ((d.val : ℝ)^(-(1/4) : ℝ))]
      exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

private noncomputable def z639 (M u : ℕ) (d : Tuple) : ℝ :=
  (z602 d * z604 M (coeffs d) u)/M

private theorem z492 (M u X : ℕ) (d : Tuple) : 0 ≤ z664 M u X d := by
  unfold z664
  positivity

private theorem z434 (M u X : ℕ) : Summable (z664 M u X) :=
  z312.of_nonneg_of_le (z492 M u X) (z589 M u X)

private theorem z414 (M u : ℕ) (d : Tuple) : 0 ≤ z639 M u d :=
  div_nonneg (mul_nonneg (z397 d) (z395 _ _ _)) (by positivity)

private theorem z564 {M : ℕ} [NeZero M] (u : ℕ) (d : Tuple) :
    z639 M u d ≤ z602 d := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  apply (div_le_iff₀ hM).mpr
  exact mul_le_mul_of_nonneg_left (z233 M (coeffs d) u) (z397 d)

private theorem z355 {M : ℕ} [NeZero M] (u : ℕ) : Summable (z639 M u) :=
  z312.of_nonneg_of_le (z414 M u) (z564 u)

private theorem z454 {M : ℕ} [NeZero M] (u : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑' d, z664 M u X d) ≤ (∑' d, z639 M u d)+ε :=
  z85.z380 (fun X => z664 M u X) z602 (z639 M u)
    z312 (z355 u) (z414 M u)
    (fun X d => ⟨z492 M u X d,z589 M u X d⟩)
    (fun d _ h => z268 u d h) hε

private def z597 : Set ℕ := {n | ∃ a : Fin 4 → ℕ,
  (∀ i, 0 < a i ∧ (4 : ℕ).Full (a i)) ∧ n = ∑ i, a i}

private def z673 (M u X : ℕ) : Set ℕ :=
  {n | n ∈ z597 ∧ n ≤ X ∧ (n : ZMod M) = u}

private theorem z524 (M u X : ℕ) : (z673 M u X).Finite :=
  (𝕱              X).subset fun _ h => h.2.1

private theorem z335 {M u X n : ℕ} (hn : n ∈ z673 M u X) :
    ∃ (d : Tuple) (v : Box M u X d), z666 (coeffs d) v.val = n := by
  rcases hn with ⟨⟨a,ha,hsum⟩,hX,hmod⟩
  have h (i : Fin 4) : ∃ x k : ℕ, 0 < x ∧ z672 4 k ∧ a i = x^4*k := by
    obtain ⟨⟨x,k⟩,hxk,_⟩ := z298 (r := 4) (by decide) (ha i).1 (ha i).2
    exact ⟨x,k,hxk⟩
  choose x k hx hk he using h
  let d (i : Fin 4) : Kernel := ⟨k i,hk i⟩
  have hS : z666 (coeffs d) x = n := by
    unfold z666
    rw [hsum]
    apply 𝒪                rfl
    intro i _
    exact (mul_comm _ _).trans (he i).symm
  exact ⟨d,⟨x,hx,hS.trans_le hX,(congrArg (fun n : ℕ => (n : ZMod M)) hS).trans hmod⟩,hS⟩

private theorem z260 (M u X : ℕ) :
    ((z673 M u X).ncard : ℝ)/X ≤ ∑' d, z664 M u X d := by
  classical
  let V := z673 M u X
  let : Fintype V := (z524 M u X).fintype
  choose d v hv using fun n : V => z335 n.property
  let S : Finset Tuple := 𝒶.image           d
  let F (p : S) := Box M u X p.val
  let hfin (p : S) : Finite (F p) := z634 M u X p.val
  let input (n : V) : Sigma F := ⟨⟨d n,mem_image.mpr ⟨n,mem_univ _,rfl⟩⟩, v n⟩
  let output (p : Sigma F) : ℕ := z666 (coeffs p.1.val) p.2.val
  have hinj : 𝓧                  input := by
    intro x y h
    apply Subtype.ext
    exact (hv x).symm.trans ((congrArg output h).trans (hv y))
  have hcard := 𝓉                             input hinj
  rw [𝕲             ] at hcard
  have hNat : V.ncard ≤ ∑ p ∈ S, 𝓃        (Box M u X p) := by
    rw [Ő            ]
    exact hcard.trans_eq (𝕿                 S (fun d => 𝓃        (Box M u X d)))
  calc
    _ ≤ (↑(∑ p ∈ S, 𝓃        (Box M u X p)) : ℝ)/X :=
      div_le_div_of_nonneg_right (by exact_mod_cast hNat) (by positivity)
    _ = ∑ p ∈ S, z664 M u X p := by rw [𝔲           ,𝕍             ]; rfl
    _ ≤ _ := (z434 M u X).sum_le_tsum S fun d _ => z492 M u X d

private theorem z326 {M : ℕ} [NeZero M] (u : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((z673 M u X).ncard : ℝ)/X ≤ (∑' d, z639 M u d)+ε := by
  filter_upwards [z454 (M := M) u hε] with X hX
  exact (z260 M u X).trans hX

private def z656 (X : ℕ) : Set ℕ := {n | n ≤ X ∧ (4 : ℕ).Full n}
private def z592 (X : ℕ) : Set ℕ := {n | 0 < n ∧ n ≤ X ∧ (4 : ℕ).Full n}

private theorem z479 (X : ℕ) : (z656 X).Finite :=
  (𝕱              X).subset (fun _ h => h.1)

private theorem z364 (X : ℕ) : (z592 X).Finite :=
  (𝕱              X).subset (fun _ h => h.2.1)

private theorem z372 (X : ℕ) :
    ((z592 X).ncard : ℝ) ≤ root4 X * (∑' d : Kernel, z612 d.val) := by
  classical
  let V := z592 X
  let : Fintype V := (z364 X).fintype
  have hDec (n : V) : ∃ x : ℕ, ∃ d : Kernel, 0 < x ∧ n.val = x^4*d.val := by
    obtain ⟨⟨x,d⟩,⟨hx,hd,he⟩,_⟩ := z298 (r := 4) (by decide) n.property.1 n.property.2.2
    exact ⟨x,⟨d,hd⟩,hx,he⟩
  choose x d hx he using hDec
  let S : Finset Kernel := 𝒶.image           d
  let F (k : S) := Fin (cap X k.val.val)
  let input (n : V) : Sigma F :=
    ⟨⟨d n,mem_image.mpr ⟨n,mem_univ _,rfl⟩⟩, ⟨x n-1,by
      have h := z444 (d n).property.1 (x := x n) (X := X)
        (by rw [mul_comm,← he n]; exact n.property.2.1)
      have hp := hx n
      change x n-1 < cap X (d n).val
      omega⟩⟩
  let output (p : Sigma F) := (p.2.val+1)^4*p.1.val.val
  have he' (n : V) : output (input n) = n.val := by
    change (x n-1+1)^4*(d n).val = n.val
    rw [𝖂                  (hx n)]
    exact (he n).symm
  have hInj : 𝓧                  input := by
    intro x y h
    apply Subtype.ext
    exact (he' x).symm.trans ((congrArg output h).trans (he' y))
  have hh := 𝓉                             input hInj
  rw [𝕲             ] at hh
  simp only [F,ř           ] at hh
  have hh' : (z592 X).ncard ≤ ∑ k ∈ S, cap X k.val := by
    rw [Ő            ]
    exact hh.trans_eq (𝕿                 S (fun k => cap X k.val))
  calc
    _ ≤ ∑ k ∈ S, (cap X k.val : ℝ) := by exact_mod_cast hh'
    _ ≤ ∑ k ∈ S, root4 X*z612 k.val := 𝒰                 fun _ _ => cap_le
    _ ≤ _ := by
      rw [← 𝒸             ]
      exact mul_le_mul_of_nonneg_left (z304.sum_le_tsum S (fun _ _ => by
        unfold z612; positivity)) (by unfold root4; positivity)

private theorem z513 (X : ℕ) (hX : 0 < X) :
    ((z656 X).ncard : ℝ) ≤ ((∑' d : Kernel, z612 d.val)+1)*root4 X := by
  have hSub : z656 X ⊆ insert 0 (z592 X) := by
    intro n hn
    by_cases h : n=0
    · simp [h]
    · exact Or.inr ⟨𝒩                  h,hn⟩
  have hD := (𝖁                  hSub ((z364 X).insert _)).trans
    (Set.ncard_insert_le _ _)
  have hD' : ((z656 X).ncard : ℝ) ≤ ((z592 X).ncard : ℝ)+1 := by exact_mod_cast hD
  have hR : 1 ≤ root4 X := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  linarith [z372 X]

end z508

namespace z508

open Finset Filter z240
open scoped Topology

private def z653 : Set ℕ := {n | ∃ a b c : ℕ,
  (4 : ℕ).Full a ∧ (4 : ℕ).Full b ∧ (4 : ℕ).Full c ∧ n=a+b+c}

private theorem z287 (X : ℕ) (hX : 0 < X) :
    ((z653 ∩ Set.Iio X).ncard : ℝ) ≤
      (((∑' d : Kernel, z612 d.val)+1)*root4 X)^3 := by
  classical
  let B := (z479 X).toFinset
  let A := (B ×ˢ B ×ˢ B).image (fun a : ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2)
  have hS : z653 ∩ Set.Iio X ⊆ (A : Set ℕ) := by
    intro n hn
    obtain ⟨⟨a,b,c,ha,hb,hc,he⟩,hn⟩ := hn
    have hX : n<X := hn
    apply 𝖊.mpr               
    refine ⟨(a,b,c),𝕹.mpr                  ⟨?_, 𝕹.mpr                  ⟨?_,?_⟩⟩,he.symm⟩
    · exact (z479 X).mem_toFinset.mpr (show a ∈ z656 X from ⟨by omega,ha⟩)
    · exact (z479 X).mem_toFinset.mpr (show b ∈ z656 X from ⟨by omega,hb⟩)
    · exact (z479 X).mem_toFinset.mpr (show c ∈ z656 X from ⟨by omega,hc⟩)
  have hCard : A.card ≤ B.card^3 := by
    calc
      _ ≤ (B ×ˢ B ×ˢ B).card := ě                   
      _ = _ := by simp [Finset.card_product,pow_succ]; ring
  have hW : ((z653 ∩ Set.Iio X).ncard : ℝ) ≤ (B.card : ℝ)^3 := by
    have h := (𝖁                  hS A.finite_toSet)
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h.trans hCard
  have hB : (B.card : ℝ) ≤ ((∑' d : Kernel, z612 d.val)+1)*root4 X := by
    simpa only [B, Set.ncard_eq_toFinset_card (z656 X) (z479 X)] using z513 X hX
  exact hW.trans (pow_le_pow_left₀ (by positivity) hB _)

private theorem z154 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((z653 ∩ Set.Iio X).ncard : ℝ)/X < ε := by
  let C := ((∑' d : Kernel, z612 d.val)+1)^3
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  have ht : Tendsto (fun X : ℕ => C*(X : ℝ)^(-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa only [𝕨                  ,mul_zero] using h
  filter_upwards [eventually_gt_atTop (0 : ℕ),ht.eventually (gt_mem_nhds hε)] with X hX hSmall
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  apply lt_of_le_of_lt _ hSmall
  apply (div_le_iff₀ hXR).mpr
  have hP : root4 X^3 = (X : ℝ)^(3/4 : ℝ) := by
    unfold root4
    rw [← 𝔂                     hXR.le]
    norm_num
  have hR : (X : ℝ)^(-(1/4) : ℝ)*X = (X : ℝ)^(3/4 : ℝ) := by
    nth_rewrite 2 [← 𝕘             (X : ℝ)]
    rw [← 𝓯             hXR]
    norm_num
  have h := z287 X hX
  rw [mul_pow,hP] at h
  rwa [mul_assoc,hR]

private theorem z291 {n : ℕ} {S : Multiset ℕ} (hS : S.card≤3)
    (hFull : ∀ x ∈ S, (4 : ℕ).Full x) (hEq : n=S.sum) : n ∈ z653 := by
  have h : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 := by omega
  rcases h with h | h | h | h
  · rw [Multiset.card_eq_zero.mp h] at hEq
    exact ⟨0,0,0,Nat.Full.zero_right _,Nat.Full.zero_right _,Nat.Full.zero_right _,by simpa using hEq⟩
  · obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp h
    exact ⟨a,0,0,hFull a (by simp),Nat.Full.zero_right _,Nat.Full.zero_right _,by simpa using hEq⟩
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp h
    exact ⟨a,b,0,hFull a (by simp),hFull b (by simp),Nat.Full.zero_right _,by simpa using hEq⟩
  · obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp h
    exact ⟨a,b,c,hFull a (by simp),hFull b (by simp),hFull c (by simp),by simpa [add_assoc] using hEq⟩

private theorem z447 {n : ℕ} (h : ∃ S : Multiset ℕ, S.card≤4 ∧
    (∀ x ∈ S, (4 : ℕ).Full x) ∧ n=S.sum) : n ∈ z653 ∨ n ∈ z597 := by
  obtain ⟨S,hS,hFull,hSum⟩ := h
  by_cases h3 : S.card≤3
  · exact Or.inl (z291 h3 hFull hSum)
  have h4 : S.card=4 := by omega
  obtain ⟨a,b,c,d,rfl⟩ := Multiset.card_eq_four.mp h4
  have ha := hFull a (by simp)
  have hb := hFull b (by simp)
  have hc := hFull c (by simp)
  have hd := hFull d (by simp)
  have hSum' : n=a+b+c+d := by simpa [add_assoc] using hSum
  by_cases ha0 : a=0
  · exact Or.inl ⟨b,c,d,hb,hc,hd,by simpa [ha0] using hSum'⟩
  by_cases hb0 : b=0
  · exact Or.inl ⟨a,c,d,ha,hc,hd,by simpa [hb0] using hSum'⟩
  by_cases hc0 : c=0
  · exact Or.inl ⟨a,b,d,ha,hb,hd,by simpa [hc0] using hSum'⟩
  by_cases hd0 : d=0
  · exact Or.inl ⟨a,b,c,ha,hb,hc,by simpa [hd0] using hSum'⟩
  apply Or.inr
  refine ⟨![a,b,c,d],?_ ,?_⟩
  · intro i
    fin_cases i
    · exact ⟨𝒩                  ha0,ha⟩
    · exact ⟨𝒩                  hb0,hb⟩
    · exact ⟨𝒩                  hc0,hc⟩
    · exact ⟨𝒩                  hd0,hd⟩
  · rw [Fin.sum_univ_four]
    exact hSum'

private def z617 (M u X : ℕ) : Set ℕ := {n | n < X ∧ (n : ZMod M) = u}

private theorem z257 {M : ℕ} [NeZero M] (u X : ℕ) :
    X / M ≤ (z617 M u X).ncard := by
  have hfin : (z617 M u X).Finite := (ą              X).subset fun _ h => h.1
  let := hfin.to_subtype
  let v := (u : ZMod M).val
  have hv : v < M := ĥ           _
  let f (k : Fin (X / M)) : z617 M u X :=
    ⟨v + M * k.val, by
      constructor
      · calc
          _ < M + M * k.val := ı                    hv _
          _ = M * (k.val + 1) := by ring
          _ ≤ M * (X / M) := 𝔎                   M k.isLt
          _ ≤ X := by simpa only [Ŗ           ] using Nat.div_mul_le_self X M
      · simp only [𝒹           , 𝒷           , 𝓱                , zero_mul, add_zero]
        exact 𝒲                     _⟩
  have hf : 𝓧                  f := by
    intro a b h
    have he : v + M * a.val = v + M * b.val := congrArg Subtype.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (𝒩                  (NeZero.ne M))
      (Nat.add_left_cancel he))
  simpa only [ř           , Nat.card_coe_set_eq] using 𝓉                             f hf

private theorem z165 {M u X : ℕ} [NeZero M] (hX : 2 * M ≤ X) :
    1 / (2 * (M : ℝ)) ≤ ((z617 M u X).ncard : ℝ) / X := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast 𝒩                  (NeZero.ne M)
  have hXR : 2 * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  have hrem : ((X % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast 𝓪          X (𝒩                  (NeZero.ne M))
  have hdiv : (M : ℝ) * ((X / M : ℕ) : ℝ) + ((X % M : ℕ) : ℝ) = X := by
    exact_mod_cast 𝓻               X M
  have hCount : ((X / M : ℕ) : ℝ) ≤ (z617 M u X).ncard := by
    exact_mod_cast z257 (M := M) u X
  apply (le_div_iff₀ hXpos).mpr
  have h : (X : ℝ) ≤ (2 * (M : ℝ)) * (z617 M u X).ncard := by
    nlinarith [mul_le_mul_of_nonneg_left hCount hM.le]
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity : 0 < 2 * (M : ℝ))).mpr
    (by simpa only [mul_comm] using h)

private theorem z7 {K : ℕ}
    (hK : ∀ n ≥ K, ∃ S : Multiset ℕ, S.card≤4 ∧
      (∀ x ∈ S, (4 : ℕ).Full x) ∧ n=S.sum) (M u X : ℕ) :
    (z617 M u X).ncard ≤
      (z673 M u X).ncard + (z653 ∩ Set.Iio X).ncard + K := by
  let V := z673 M u X
  let W := z653 ∩ Set.Iio X
  have hSub : z617 M u X ⊆ (V ∪ W) ∪ Set.Iio K := by
    intro n hn
    have hX : n<X := hn.1
    by_cases hk : K≤n
    · rcases z447 (hK n hk) with h₁ | h₂
      · exact Or.inl (Or.inr ⟨h₁,hX⟩)
      · exact Or.inl (Or.inl ⟨h₂,hX.le,hn.2⟩)
    · exact Or.inr (lt_of_not_ge hk)
  have hV : V.Finite := z524 M u X
  have hW : W.Finite := (ą              X).inter_of_right _
  have hFin := (hV.union hW).union (ą              K)
  have hC := (𝖁                  hSub hFin).trans (Ļ                  _ _)
  have hA := Ļ                  V W
  simp at hC
  exact hC.trans (Nat.add_le_add_right hA _)

theorem z5 (hBaseline : z440) :
    ¬ ∀ᶠ n : ℕ in atTop, ∃ S : Multiset ℕ, S.card≤4 ∧
      (∀ x ∈ S, (4 : ℕ).Full x) ∧ n=S.sum := by
  intro h
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  obtain ⟨Q,u,hQ,_,hSum⟩ := z63 hBaseline (1/8) (by norm_num)
  let M := z408 Q
  have hMp : 0 < M := z232 hQ
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hMp
  let : NeZero M := ⟨hMp.ne'⟩
  let ε := 1/(8*(M : ℝ))
  have hε : 0 < ε := by positivity
  have hLoc : (∑' d, z639 M u d) < ε := by
    unfold z639
    rw [tsum_div_const]
    apply (div_lt_iff₀ hMr).mpr
    have hEq : ε*(M : ℝ) = 1/8 := by unfold ε; field_simp
    rw [hEq]
    exact hSum
  have hV := z326 (M := M) u hε
  have hThree := z154 ε hε
  have hKlim : Tendsto (fun X : ℕ => (K : ℝ)/(X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)
  have hFinal : ∀ᶠ X : ℕ in atTop, False := by
    filter_upwards [eventually_ge_atTop (2*M),hV,hThree,hKlim.eventually (gt_mem_nhds hε)] with
      X hX hV' hThree' hFinite
    have hProg := z165 (M := M) (u := u) hX
    have hC := z7 hK M u X
    have hC' : ((z617 M u X).ncard : ℝ)/X ≤
        ((z673 M u X).ncard : ℝ)/X +
          ((z653 ∩ Set.Iio X).ncard : ℝ)/X + (K : ℝ)/X := by
      rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity)
    have h4 : 4*ε = 1/(2*(M : ℝ)) := by unfold ε; field_simp; norm_num
    linarith
  obtain ⟨_,hf⟩ := hFinal.exists
  exact hf

end z508

namespace z508

open Finset z240

private noncomputable def z631 (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  ((count (fun i => (a i : ZMod p)) 0 : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1))

theorem z117 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hg : ∀ i, ¬p ∣ a i) :
    z386 a p =
      1 + z631 a p * ((p : ℝ)-1)/(p : ℝ)^2 - 1/(p : ℝ)^3 := by
  classical
  let S := z658 (fun i => (a i : ZMod p)) (0 : ZMod p)
  let N : ℕ := 𝓃        S
  let : Nonempty S := ⟨⟨fun _ => 0,by simp⟩⟩
  let : Finite S := by
    unfold S z658
    infer_instance
  have hN : 1 ≤ N := ĝ           
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpPos : (0 : ℝ) < p := by linarith
  have hpOne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold z386
  rw [z185 hp2 a ha hg]
  change ((p^3*(N-1) : ℕ) : ℝ)/(p : ℝ)^6 = _
  rw [𝒷           , 𝒻           , 𝕤            hN, 𝓀           ]
  change (p : ℝ)^3*((N : ℝ)-1)/(p : ℝ)^6 =
    1+(((N : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1)))*((p : ℝ)-1)/(p : ℝ)^2-1/(p : ℝ)^3
  field_simp
  ring

theorem z580 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Fin 4 → ℕ) (hg : ∀ i, ¬p ∣ a i) : |z631 a p| ≤ 21 := by
  let N := count (fun i => (a i : ZMod p)) 0
  let u : ℂ := (N : ℂ)-(p : ℂ)^3
  have hRe : u.re = (N : ℝ)-(p : ℝ)^3 := by
    simp [u, pow_succ, 𝔚             , 𝔀             , 𝔫             ]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpPos : (0 : ℝ) < p := by linarith
  have hpOne : 0 < (p : ℝ)-1 := by linarith
  have hpOdd := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr hp2
  have hgood : ∀ i, (a i : ZMod p) ≠ 0 :=
    fun i h => hg i ((𝒜                        _ _).mp h)
  have hNorm : ‖u‖ ≤ 21*(p : ℝ)*((p : ℝ)-1) := by
    rcases 𝓡.mp                    hpOdd with h1 | h3
    · exact z261 h1 _ hgood
    · have he : u = z475 (ZMod p) (∏ i, (a i : ZMod p)) *(p : ℂ)*((p : ℂ)-1) := by
        dsimp [u,N]
        rw [z468 h3 _ hgood]
        ring
      have hgProd : (∏ i, (a i : ZMod p)) ≠ 0 :=
        𝕚.mpr                       (fun i _ => hgood i)
      have hChi := z456 (z475 (ZMod p)) hgProd
      rw [he, norm_mul,norm_mul,hChi,one_mul,𝔴                   ]
      have hAbs : ‖(p : ℂ)-1‖ = (p : ℝ)-1 := by
        rw [show (p : ℂ)-1 = ((p : ℝ)-1 : ℝ) by push_cast; rfl, 𝕓                ,
          𝒵               ,abs_of_pos hpOne]
      rw [hAbs]
      nlinarith
  have hOne : |(N : ℝ)-(p : ℝ)^3| ≤ 21*(p : ℝ)*((p : ℝ)-1) :=
    hRe ▸ (𝔓                      u).trans hNorm
  unfold z631
  rw [abs_div, abs_of_pos (mul_pos hpPos hpOne)]
  apply (div_le_iff₀ (mul_pos hpPos hpOne)).mpr
  simpa only [mul_assoc] using hOne

private theorem z382 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : Fin 4 → ℕ) (ha : ∀ i, (4 : ℕ).Full (a i)) (hg : ∀ i, ¬p ∣ a i) :
    z386 a p ≤ 𝒯        (z631 a p/(p : ℝ)+21/(p : ℝ)^2) := by
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hNeg : -21 ≤ z631 a p := neg_le_of_abs_le (z580 hp2 a hg)
  have hDiv := div_le_div_of_nonneg_right hNeg (by positivity : (0 : ℝ) ≤ (p : ℝ)^2)
  rw [z117 hp2 a ha hg]
  calc
    _ = 1+z631 a p/(p : ℝ)-z631 a p/(p : ℝ)^2-1/(p : ℝ)^3 := by field_simp; ring
    _ ≤ 1+(z631 a p/(p : ℝ)+21/(p : ℝ)^2) := by
      rw [neg_div] at hDiv
      linarith [show 0 ≤ (1 : ℝ)/(p : ℝ)^3 by positivity]
    _ ≤ _ := by rw [add_comm 1]; exact 𝓥                   _

private noncomputable def z437 (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∑ p ∈ (z446 B).filter (fun p => ¬p ∣ ∏ i, a i), z631 a p/(p : ℝ)

private def z247 : Prop :=
  ∃ C : ℝ, ∀ B : ℕ, ∀ d : Tuple, ¬z572 (coeffs d) →
    z437 B (coeffs d) ≤ C + (1/100)*𝒞        (z375 d)

theorem z23 (h : z247) : z440 := by
  obtain ⟨C,hC⟩ := h
  have hSumInvSq : Summable (fun n : ℕ => (n : ℝ)^(-(2 : ℝ))) :=
    𝓒.mpr                      (by norm_num)
  let S := ∑' n : ℕ, (n : ℝ)^(-(2 : ℝ))
  refine ⟨𝒯        (C+21*S),𝕡            _,?_⟩
  intro B d hReg
  classical
  let Q := (z446 B).filter (fun p => ¬p ∣ ∏ i, coeffs d i)
  have hE : (∏ p ∈ Q, z386 (coeffs d) p) ≤
      𝒯        (∑ p ∈ Q, (z631 (coeffs d) p/(p : ℝ)+21/(p : ℝ)^2)) := by
    rw [ĕ           ]
    apply 𝓰                   (fun p _ => z176 _ p)
    intro p hp
    obtain ⟨hB,hBad⟩ := 𝒱.mp                 hp
    obtain ⟨hPrime,h₂⟩ := z299 B p hB
    let : Fact p.Prime := ⟨hPrime⟩
    exact z382 h₂ _ (z608 d) (z39 _ hBad)
  have hSq : (∑ p ∈ Q, 21/(p : ℝ)^2) ≤ 21*S := by
    have hF (p : ℕ) : 21/(p : ℝ)^2 = 21*(p : ℝ)^(-(2 : ℝ)) := by
      rw [ċ             (by positivity),div_eq_mul_inv,Real.rpow_two]
    simp_rw [hF,← 𝒸             ]
    exact mul_le_mul_of_nonneg_left (hSumInvSq.sum_le_tsum Q
      (fun p _ => ŀ                (by positivity) _)) (by norm_num)
  change (∏ p ∈ Q, z386 (coeffs d) p) ≤ _
  apply hE.trans
  have hD : 0 < (z375 d : ℝ) := by exact_mod_cast z239 d
  rw [𝓭                    hD,← 𝖈           ]
  apply 𝔅.mpr              
  rw [𝓅                     ]
  have he : (∑ p ∈ Q, z631 (coeffs d) p/(p : ℝ)) ≤
      C+(1/100)*𝒞        (z375 d) := hC B d hReg
  linarith

theorem z2 (h : z247) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, ∃ S : Multiset ℕ, S.card≤4 ∧
      (∀ x ∈ S, (4 : ℕ).Full x) ∧ n=S.sum :=
  z5 (z23 h)

end z508

namespace z508

open Finset z240

private noncomputable def z394 (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  (jacobiSym ((∏ i, a i : ℕ) : ℤ) p : ℝ)

private theorem z122 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (a : Fin 4 → ℕ) (hg : ∀ i, ¬p ∣ a i) :
    z631 a p = z394 a p := by
  let N := count (fun i => (a i : ZMod p)) 0
  have hD : 0 < (p : ℝ)*((p : ℝ)-1) := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    exact mul_pos (by linarith) (by linarith)
  have hgood : ∀ i, (a i : ZMod p) ≠ 0 := fun i h => hg i ((𝒜                        _ _).mp h)
  have hC := z468 hp (fun i => (a i : ZMod p)) hgood
  have hχ : z475 (ZMod p) (∏ i, (a i : ZMod p)) =
      (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℂ) := by
    simp only [z515,legendreSym,𝒳               ,𝕾            ,𝔉            ]
  rw [hχ] at hC
  have hRe : (N : ℝ) = (p : ℝ)^3 +
      (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℝ)*(p : ℝ)*((p : ℝ)-1) := by
    simpa [N,pow_succ,𝔀             ,𝔫             ,𝕊             ,
      𝔚             ,𝕆             ] using congrArg 𝔄          hC
  unfold z631 z394
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change ((N : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1)) = _
  apply (div_eq_iff hD.ne').mpr
  rw [hRe]
  ring

private noncomputable def z467 (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∑ p ∈ (z446 B).filter (fun p => ¬p ∣ ∏ i, a i),
    z394 a p/(p : ℝ)

private noncomputable def z341 (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∑ p ∈ (z446 B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1),
    (z631 a p-z394 a p)/(p : ℝ)

private theorem z212 (B : ℕ) (a : Fin 4 → ℕ) :
    z437 B a = z467 B a + z341 B a := by
  classical
  let Q := (z446 B).filter (fun p => ¬p ∣ ∏ i, a i)
  have hSet : (z446 B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1) =
      Q.filter (fun p => p%4=1) := by
    ext p
    simp only [Q,𝒱                ]
    tauto
  unfold z437 z467 z341
  rw [hSet]
  have hEq : (∑ p ∈ Q.filter (fun p => p%4=1),
        (z631 a p-z394 a p)/(p : ℝ)) =
      ∑ p ∈ Q, if p%4=1 then (z631 a p-z394 a p)/(p : ℝ) else 0 := by
    rw [𝓹                ]
  change (∑ p ∈ Q, z631 a p/(p : ℝ)) =
    (∑ p ∈ Q, z394 a p/(p : ℝ)) +
      ∑ p ∈ Q.filter (fun p => p%4=1), (z631 a p-z394 a p)/(p : ℝ)
  rw [hEq,← 𝓅                     ]
  apply 𝒪                rfl
  intro p hp
  obtain ⟨hpq,hpD⟩ := 𝒱.mp                 hp
  obtain ⟨hpPrime,hp2⟩ := z299 B p hpq
  let : Fact p.Prime := ⟨hpPrime⟩
  by_cases hp1 : p%4=1
  · rw [if_pos hp1]
    ring
  · rw [if_neg hp1,add_zero]
    have hOdd := (hpPrime.mod_two_eq_one_iff_ne_two).mpr hp2
    have hp3 := (𝓡.mp                    hOdd).resolve_left hp1
    rw [z122 hp3 a (z39 a hpD)]

private def z276 : Prop :=
  ∃ C : ℝ, ∀ B : ℕ, ∀ d : Tuple, ¬IsSquare (z375 d) →
    z467 B (coeffs d) ≤ C+(1/200)*𝒞        (z375 d)

private def z129 : Prop :=
  ∃ C : ℝ, ∀ B : ℕ, ∀ d : Tuple, ¬z572 (coeffs d) →
    z341 B (coeffs d) ≤ C+(1/200)*𝒞        (z375 d)

theorem z17 (hQ : z276)
    (hS : z129) : z247 := by
  obtain ⟨C,hC⟩ := hQ
  obtain ⟨D,hD⟩ := hS
  refine ⟨C+D,?_⟩
  intro B d hd
  have hn : ¬IsSquare (z375 d) := fun h => hd (Or.inl h)
  have hc := hC B d hn
  have hs := hD B d hd
  rw [z212]
  linarith

theorem z4
    (hQ : z276) (hS : z129) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, ∃ S : Multiset ℕ, S.card≤4 ∧
      (∀ x ∈ S, (4 : ℕ).Full x) ∧ n=S.sum :=
  z2 (z17 hQ hS)

end z508

namespace z0

open Finset

def H1 : Prop :=
  ∃ C : ℝ, ∀ (B : ℕ) (a : Fin 4 → ℕ),
    (∀ i, 0 < a i ∧ ∀ p, (a i).factorization p = 0 ∨
      4 < (a i).factorization p ∧ (a i).factorization p < 8) →
    let D := ∏ i, a i
    ¬IsSquare D →
      (∑ p ∈ (((𝓍            (B+1)).filter 𝓮        ).erase 2).filter (fun p => ¬p ∣ D),
        (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) ≤ C+(1/200)*𝒞        D

def H2 : Prop :=
  ∃ C : ℝ, ∀ (B : ℕ) (a : Fin 4 → ℕ),
    (∀ i, 0 < a i ∧ ∀ p, (a i).factorization p = 0 ∨
      4 < (a i).factorization p ∧ (a i).factorization p < 8) →
    let D := ∏ i, a i
    ¬(IsSquare D ∨ ∃ (σ : Equiv.Perm (Fin 4)) (w : ℚ),
      (a (σ 0) : ℚ)*(a (σ 1) : ℚ)^3*(a (σ 2) : ℚ)^2*(a (σ 3) : ℚ)^2 = 4*w^4) →
      (∑ p ∈ (((𝓍            (B+1)).filter 𝓮        ).erase 2).filter
        (fun p => ¬p ∣ D ∧ p%4=1),
        let N := 𝓃        {x : Fin 4 → ZMod p // (∑ i, (a i : ZMod p)*(x i)^4)=0}
        (((N : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1))-
          (jacobiSym (D : ℤ) p : ℝ))/(p : ℝ)) ≤ C+(1/200)*𝒞        D

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_large_integers_R1.H2 := by
  intro h₁ h₂
  apply z508.z4
  · obtain ⟨C,hC⟩ := h₁
    refine ⟨C,fun B d hd => ?_⟩
    exact hC B (fun i => (d i).val) (fun i => (d i).property) hd
  · obtain ⟨C,hC⟩ := h₂
    refine ⟨C,fun B d hd => ?_⟩
    exact hC B (fun i => (d i).val) (fun i => (d i).property) hd

end z0

namespace z249

open Filter Set ArithmeticFunction vonMangoldt
open scoped Topology

private theorem z228 {n : ℕ} (hn : 0 < n) {x : ℝ} :
    ((x-1) * 𝒞        (n : ℝ)) / (n : ℝ)^x ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ)^x = n * 𝒯        ((x-1) * 𝒞        (n : ℝ)) := by
    conv_lhs => rw [show x = 1+(x-1) by ring, 𝓯             hnR, 𝕘            ,
      𝓭                    hnR, mul_comm (𝒞        _)]
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hnR (𝕡            _)) hnR).mpr
  set t := (x-1) * 𝒞        (n : ℝ)
  have ht : t ≤ 𝒯        t := by linarith [𝓥                   t]
  calc
    _ = (n : ℝ) * t := by ring
    _ ≤ (n : ℝ) * 𝒯        t := mul_le_mul_of_nonneg_left ht hnR.le
    _ = _ := by simp

theorem z94 {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ (p : ZMod q) = a} => (1 : ℝ) / p.val) := by
  classical
  intro hS
  let P : Set ℕ := {p | p.Prime ∧ (p : ZMod q) = a}
  let W (n : ℕ) : ℝ := P.indicator (fun n => (1 : ℝ)/n) n +
    (if n.Prime then 0 else residueClass a n)/n
  have hw1 : Summable (P.indicator (fun n => (1 : ℝ)/n)) :=
    (summable_subtype_iff_indicator (s := P)).mp hS
  have hW : Summable W := hw1.add (summable_residueClass_non_primes_div a)
  let F (x : ℝ) (n : ℕ) : ℝ := (x-1) * (residueClass a n / (n : ℝ)^x)
  have hOne : Tendsto (fun x : ℝ => x-1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      continuous_id.continuousWithinAt
    simpa only [sub_self] using ht.sub_const (1 : ℝ)
  have hPoint (n : ℕ) : Tendsto (fun x : ℝ => F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, residueClass]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast 𝒩                  hn
    have hDen : Continuous (fun x : ℝ => (n : ℝ)^x) := Ā                          (by positivity)
    have hct : Tendsto (fun x : ℝ => residueClass a n / (n : ℝ)^x) (𝓝[>] (1 : ℝ))
        (𝓝 (residueClass a n / (n : ℝ)^ (1 : ℝ))) :=
      tendsto_const_nhds.div hDen.continuousAt.continuousWithinAt (𝔡                    hnR _).ne'
    simpa only [F, zero_mul] using hOne.mul hct
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ∈ Ioc (1 : ℝ) 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have hMajor : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), ∀ n : ℕ, ‖F x n‖ ≤ W n := by
    filter_upwards [hNear] with x hx n
    have hnon : 0 ≤ F x n := mul_nonneg (sub_nonneg.mpr hx.1.le)
      (div_nonneg (residueClass_nonneg a n) (by positivity))
    rw [𝒵               , abs_of_nonneg hnon]
    by_cases hn : n.Prime
    · by_cases hres : (n : ZMod q) = a
      · have hin : n ∈ P := ⟨hn,hres⟩
        have hr : residueClass a n = 𝒞        n := by
          simp [residueClass, hres, vonMangoldt_apply_prime hn]
        simp only [W, indicator_of_mem hin, if_pos hn, zero_div, add_zero, F, hr, ← mul_div_assoc]
        exact z228 hn.pos
      · have hnot : n ∉ P := fun h => hres h.2
        have hr : residueClass a n = 0 := by
          simp [residueClass, hres]
        simp [W, F, indicator_of_notMem hnot, hn, hr]
    · have hnot : n ∉ P := fun h => hn h.1
      simp only [W, indicator_of_notMem hnot, if_neg hn, zero_add]
      by_cases h0 : n = 0
      · subst n
        simp [residueClass, F]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast 𝒩                  h0
      have hnR : (0 : ℝ) < n := by linarith
      have hPow : (n : ℝ) ≤ (n : ℝ)^x := by
        nth_rewrite 1 [← 𝕘             (n : ℝ)]
        exact 𝒿                                hn1 hx.1.le
      calc
        _ ≤ 1 * (residueClass a n / (n : ℝ)^x) := mul_le_mul_of_nonneg_right
          (by linarith [hx.2]) (div_nonneg (residueClass_nonneg a n) (by positivity))
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (residueClass_nonneg a n) hnR hPow
  have hSum : Tendsto (fun x : ℝ => ∑' n, F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hW hPoint hMajor
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hcompare : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      (q.totient : ℝ)⁻¹ - C*(x-1) ≤ ∑' n, F x n := by
    filter_upwards [hNear] with x hx
    have hx0 : 0 < x-1 := sub_pos.mpr hx.1
    have hm := mul_le_mul_of_nonneg_left (hC hx) hx0.le
    rw [mul_sub, mul_div_cancel₀ _ hx0.ne', ← tsum_mul_left] at hm
    simpa only [F, mul_comm C] using hm
  have hlim : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C*(x-1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hOne.const_mul C)
  have hzero := le_of_tendsto_of_tendsto hlim hSum hcompare
  exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))) hzero

end z249

namespace z249

open Finset ZMod

theorem z297 {ι : Type} (S : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)) :
    ∃ a : ℕ, ∀ i ∈ S, a ≡ r i [MOD m i] := by
  classical
  induction S using 𝓔                   with
  | empty => exact ⟨0, fun i hi => (Ģ                   i hi).elim⟩
  | insert i S hi ih =>
    have hSub : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (m j).Coprime (m k) :=
      fun j hj k hk hne => hm j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne
    obtain ⟨a,ha⟩ := ih hSub
    have hcop : (m i).Coprime (∏ j ∈ S, m j) :=
      𝓊                      fun j hj => hm i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    let A := 𝔣                    hcop (r i) a
    refine ⟨A.val, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact A.property.1
    · exact (A.property.2.of_dvd (𝓐                      m hj)).trans (ha j hj)

def signInt (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem z352 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ a : ℕ, ¬p ∣ a ∧ quadraticChar (ZMod p) (a : ZMod p) = s := by
  let : Fact p.Prime := ⟨hp⟩
  rcases hs with rfl | rfl
  · exact ⟨1, hp.not_dvd_one, by simp⟩
  · obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ringChar_zmod_n])
    have h0 : a ≠ 0 := fun h => by simp [h] at ha
    refine ⟨a.val, ?_, by simpa only [𝒲                    ] using ha⟩
    intro hd
    apply h0
    rw [← 𝒲                     a]
    exact (𝒜                        _ _).2 hd

private def z581 (P : Finset ℕ) (s : P → ZMod 2) : ℕ :=
  if h : 2 ∈ P then (if s ⟨2,h⟩ = 0 then 7 else 3) else 7

private theorem z401 (P : Finset ℕ) (s : P → ZMod 2) :
    z581 P s = 7 ∨ z581 P s = 3 := by
  unfold z581
  split
  · split <;> simp
  · simp

theorem z200 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ∃ (M : ℕ) (u : ZMod M), 0 < M ∧ IsUnit u ∧
      ∀ (p : ℕ) (hp : p.Prime), (p : ZMod M) = u →
        p % 4 = 3 ∧ ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l) := by
  classical
  let Q := (𝒶           : Finset P).filter (fun p => p.val ≠ 2)
  let m : P → ℕ := Subtype.val
  let sym (l : P) := if l.val % 4 = 1 then signInt (s l) else -signInt (s l)
  have hs (l : P) : sym l = 1 ∨ sym l = -1 := by
    unfold sym signInt
    split <;> split <;> norm_num
  have choose_r (l : P) : ∃ r : ℕ, l ∈ Q →
      (letI : Fact l.val.Prime := ⟨hP l.val l.property⟩
       ¬ l.val ∣ r ∧ quadraticChar (ZMod l.val) (r : ZMod l.val) = sym l) := by
    by_cases hq : l ∈ Q
    · have hn : l.val ≠ 2 := (𝒱.mp                 hq).2
      obtain ⟨r,hr⟩ := z352 (hP l.val l.property) hn (hs l)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨1, fun h => (hq h).elim⟩
  choose r hr using choose_r
  obtain ⟨v,hv⟩ := z297 Q m r (by
    intro i _ j _ hne
    have hi := hP i.val i.property
    have hj := hP j.val j.property
    exact hi.coprime_iff_not_dvd.mpr
      (fun hd => hne (Subtype.ext ((𝓇                          hi hj).mp hd))))
  let L := ∏ l ∈ Q, m l
  have hL : 0 < L := 𝓋               fun l _ => (hP l.val l.property).pos
  have h8 : (8 : ℕ).Coprime L := by
    apply 𝓊                     
    intro l hl
    have hprime := hP l.val l.property
    have hn := (𝒱.mp                 hl).2
    rw [show (8 : ℕ) = 2^3 by decide]
    apply 𝖜                   
    exact (𝒬.coprime_iff_not_dvd.mpr            
      (fun h => hn (((𝓇                          𝒬             hprime).mp h).symm)))
  let r8 := z581 P s
  let A := 𝔣                    h8 r8 v
  let M := 8*L
  have hM : 0 < M := 𝕯           (by decide) hL
  have hmod8 (p : ℕ) (hp : p ≡ A.val [MOD M]) : p % 8 = r8 := by
    have hsmall := (hp.of_dvd (dvd_mul_right 8 L)).trans A.property.1
    have hlt : r8 < 8 := (z401 P s).elim (fun h => by change r8 = _ at h; omega) (fun h => by change r8 = _ at h; omega)
    exact (show p % 8 = r8 % 8 from hsmall).trans (𝔾                hlt)
  have hmodl (p : ℕ) (hp : p ≡ A.val [MOD M]) (l : P) (hl : l ∈ Q) :
      (p : ZMod l.val) = (r l : ZMod l.val) := by
    have hD : l.val ∣ L := 𝓐                      m hl
    have h₁ : p ≡ A.val [MOD l.val] := hp.of_dvd (hD.trans (dvd_mul_left L 8))
    have h₂ : A.val ≡ v [MOD l.val] := A.property.2.of_dvd hD
    exact (𝓁                           p (r l) l.val).mpr (h₁.trans (h₂.trans (hv l hl)))
  have hUnit : IsUnit (A.val : ZMod M) := by
    apply (𝔐                       _ _).mpr
    have ha8 := hmod8 A.val 𝕦            
    have hOdd : ¬ 2 ∣ A.val := by
      rcases z401 P s with h | h <;> change r8 = _ at h <;> omega
    have hc2 : A.val.Coprime 2 := (𝒬.coprime_iff_not_dvd.mpr             hOdd).symm
    have hct : A.val.Coprime L := 𝓊                      fun l hl => by
      have hn : ¬ l.val ∣ A.val := by
        intro hD
        have hz : (A.val : ZMod l.val) = 0 := (𝒜                        _ _).2 hD
        rw [hmodl A.val 𝕦             l hl] at hz
        exact (hr l hl).1 ((𝒜                        _ _).1 hz)
      exact ((hP l.val l.property).coprime_iff_not_dvd.mpr hn).symm
    exact (show A.val.Coprime 8 from by
      exact hc2.pow_right 3).mul_right hct
  refine ⟨M, (A.val : ZMod M), hM, hUnit, ?_⟩
  intro p hp he
  let : Fact p.Prime := ⟨hp⟩
  have hmod := (𝓁                           _ _ _).mp he
  have hp8 := hmod8 p hmod
  have h3 : p % 4 = 3 := by
    rcases z401 P s with h | h <;> change r8 = _ at h <;> omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨h3, fun l => ?_⟩
  by_cases hl2 : l.val = 2
  · have hmem : 2 ∈ P := hl2 ▸ l.property
    have hl : l = ⟨2,hmem⟩ := Subtype.ext hl2
    subst l
    change legendreSym p 2 = signInt (s ⟨2,hmem⟩)
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    have hodd : p%2 ≠ 0 := by omega
    rw [if_neg hodd]
    by_cases he : s ⟨2,hmem⟩ = 0
    · simp [r8, z581, hmem, signInt, he]
    · simp [r8, z581, hmem, signInt, he]
  · have hl : l ∈ Q := mem_filter.mpr ⟨mem_univ _, hl2⟩
    let : Fact l.val.Prime := ⟨hP l.val l.property⟩
    have hLQ : legendreSym l.val (p : ℤ) = sym l := by
      change quadraticChar (ZMod l.val) ((p : ℤ) : ZMod l.val) = _
      rw [𝒳               , hmodl p hmod l hl]
      exact (hr l hl).2
    by_cases hl1 : l.val%4 = 1
    · rw [legendreSym.quadratic_reciprocity_one_mod_four hl1 hp2, hLQ]
      exact if_pos hl1
    · have hlodd := (𝕩                                   Fact.out).mpr hl2
      have hl3 : l.val%4=3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four hl3 h3, hLQ]
      simp [sym, hl1]

theorem z148 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ¬ Summable (fun p : {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
      ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} => (1 : ℝ)/p.val) := by
  intro h
  obtain ⟨M,u,hM,hu,hSymbols⟩ := z200 P hP s
  let : NeZero M := ⟨hM.ne'⟩
  let f (p : {p : ℕ // p.Prime ∧ (p : ZMod M) = u}) :
      {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
        ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} :=
    ⟨p.val, ⟨p.property.1, hSymbols p.val p.property.1 p.property.2⟩⟩
  apply z94 u hu
  exact h.comp_injective (i := f) (fun _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

end z249

namespace z314

open Finset

private def sign (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

private theorem z665 : sign 1 = -1 := by simp [sign]

private theorem z649 (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z504 : (1 : ZMod 2) + 1 = 0 := by decide

def z648 {ι : Type} [Fintype ι] (a b : ι → ZMod 2) : ℝ :=
  sign (∑ i, a i * b i)

end z314

namespace z249

open Finset Filter Set z314

def z671 (P : Finset ℕ) (s : P → ZMod 2) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, p % 4 = 3 ∧
    ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)

end z249

namespace z249

open Finset z314

private theorem z611 (s t : ZMod 2) : signInt (s + t) = signInt s * signInt t := by
  rcases z314.z649 s with rfl | rfl <;>
    rcases z314.z649 t with rfl | rfl <;>
    simp [signInt, z314.z504]

private theorem z576 (n : ℕ) (s : ZMod 2) :
    signInt ((n : ZMod 2) * s) = (signInt s)^n := by
  induction n with
  | zero => simp [signInt]
  | succ n ih => rw [𝕽            , add_mul, one_mul, z611, ih, pow_succ]

private theorem z615 {ι : Type} (S : Finset ι) (f : ι → ZMod 2) :
    signInt (∑ i ∈ S, f i) = ∏ i ∈ S, signInt (f i) := by
  classical
  induction S using 𝓔                   with
  | empty => simp [signInt]
  | insert i S hi ih => rw [𝕔                 hi, 𝔗                  hi, z611, ih]

def parity (P : Finset ℕ) (D : ℕ) (l : P) : ZMod 2 := D.factorization l.val

private theorem z389 {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) : D = ∏ l : P, l.val ^ D.factorization l.val := by
  calc
    D = ∏ l ∈ D.primeFactors, l ^ D.factorization l := 𝔞                                       hD
    _ = ∏ l ∈ P, l ^ D.factorization l := by
      apply Ī                  hP
      intro l _ hl
      rw [← 𝔇                        , Finsupp.notMem_support_iff] at hl
      rw [hl, pow_zero]
    _ = _ := by simp

theorem z534 {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) (hn : ¬ IsSquare D) : parity P D ≠ 0 := by
  intro h
  apply hn
  refine ⟨∏ l : P, l.val ^ (D.factorization l.val / 2), ?_⟩
  rw [← pow_two, ← 𝕀              ]
  calc
    D = ∏ l : P, l.val ^ D.factorization l.val := z389 hD hP
    _ = _ := by
      apply 𝓙                 rfl
      intro l _
      have he : (D.factorization l.val : ZMod 2) = 0 := congrFun h l
      obtain ⟨k,hk⟩ := (𝒜                        (D.factorization l.val) 2).mp he
      rw [← pow_mul]
      congr 1
      omega

theorem z110 {P : Finset ℕ} {D p : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) [Fact p.Prime] {s : P → ZMod 2}
    (hs : z671 P s p) :
    (legendreSym p (D : ℤ) : ℝ) = z648 (parity P D) s := by
  obtain ⟨hp,_,hs⟩ := hs
  have hDProd : (D : ℤ) = ∏ l : P, (l.val : ℤ) ^ D.factorization l.val := by
    exact_mod_cast z389 hD hP
  have hInt : legendreSym p (D : ℤ) = signInt (∑ l : P, parity P D l * s l) := by
    rw [hDProd, z615]
    change (legendreSym.hom p) (∏ l : P, (l.val : ℤ)^D.factorization l.val) = _
    rw [map_prod]
    apply 𝓙                 rfl
    intro l _
    rw [map_pow, parity, z576]
    exact congrArg (fun j : ℤ => j ^ D.factorization l.val) (hs l)
  rw [hInt]
  unfold z648 signInt z314.sign
  split <;> norm_num

end z249

namespace z161

open Finset z249 z314

private def z625 (D n : ℕ) : ℤ :=
  if Odd n then jacobiSym (D : ℤ) n else 0

private theorem z519 (D n : ℕ) : z625 D (n % (4*D)) = z625 D n := by
  have h2 : 2 ∣ 4*D := ⟨2*D,by ring⟩
  have hOdd : Odd (n % (4*D)) ↔ Odd n := by
    simp only [𝓚          , 𝓫                  _ h2]
  unfold z625
  by_cases hn : Odd n
  · rw [if_pos (hOdd.mpr hn),if_pos hn]
    exact (jacobiSym.mod_right' D hn).symm
  · rw [if_neg (fun h => hn (hOdd.mp h)),if_neg hn]

private theorem z518 (D a b : ℕ) :
    z625 D (a*b) = z625 D a * z625 D b := by
  unfold z625
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · simp only [𝔭          ,ha,hb,and_self,if_true]
    exact jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne'
  · simp [𝔭          ,ha,hb]
  · simp [𝔭          ,ha,hb]
  · simp [𝔭          ,ha,hb]

private theorem z38 {D n : ℕ} (h : ¬n.Coprime (4*D)) :
    z625 D n = 0 := by
  by_cases hn : Odd n
  · have hn4 : n.Coprime 4 := by
      have hn2 : n.Coprime 2 := (𝒬.coprime_iff_not_dvd.mpr            
        (𝕎.mpr                   (𝓚.mp           hn))).symm
      exact (show n.Coprime (2^2) from hn2.pow_right 2)
    have hD' : ¬ n.Coprime D := fun hc => h (hn4.mul_right hc)
    let : NeZero n := ⟨hn.pos.ne'⟩
    unfold z625
    rw [if_pos hn,jacobiSym.eq_zero_iff_not_coprime,Ę                      ,Nat.gcd_comm]
    exact hD'
  · simp [z625,hn]

def z399 (D : ℕ) (hD : 0 < D) : MulChar (ZMod (4*D)) ℤ where
  toFun x := z625 D x.val
  map_one' := by
    have hlt : 1 < 4*D := by omega
    have hEq : (1 : ZMod (4*D)).val = 1 := by
      rw [← 𝓀           ,𝔦               ,𝔾                hlt]
    simp [hEq,z625]
  map_mul' a b := by
    have hM : NeZero (4*D) := ⟨by omega⟩
    have hEq : (a*b).val = (a.val*b.val)%(4*D) := by
      calc
        _ = (((a.val*b.val : ℕ) : ZMod (4*D))).val := by
          rw [𝒷           ,𝒲                    ,𝒲                    ]
        _ = _ := 𝔦                _ _
    rw [hEq,z519,z518]
  map_nonunit' a h := by
    have hM : NeZero (4*D) := ⟨by omega⟩
    apply z38
    intro hc
    apply h
    rw [← 𝒲                     a]
    exact (𝔐                       _ _).mpr hc

theorem z98 (D : ℕ) (hD : 0 < D) (n : ℕ) :
    z399 D hD (n : ZMod (4*D)) = z625 D n := by
  change z625 D (n : ZMod (4*D)).val = z625 D n
  rw [𝔦               ,z519]

theorem z175 {D : ℕ} (hD : 0 < D) (hSq : ¬IsSquare D) :
    z399 D hD ≠ 1 := by
  classical
  let P := D.primeFactors
  let a := parity P D
  have ha : a ≠ 0 := z534 hD.ne' (𝖞                  _) hSq
  have hExists : ∃ j : P, a j ≠ 0 := by
    by_contra! h
    apply ha
    funext j
    exact h j
  obtain ⟨j,hj⟩ := hExists
  have hj' : a j = 1 := (z314.z649 (a j)).resolve_left hj
  let s (k : P) : ZMod 2 := if k=j then 1 else 0
  have hSign : z648 a s = -1 := by
    unfold z648
    have he : (∑ k, a k*s k) = 1 := by
      rw [Ě                    j]
      · simp [s,hj']
      · intro k _ hk
        simp [s,hk]
      · simp
    rw [he,z314.z665]
  have hNs := z148 P (fun _ hp => 𝓈                             hp) s
  have hEx : ∃ p : ℕ, z671 P s p := by
    by_contra! h
    let : IsEmpty {p : ℕ // z671 P s p} := ⟨fun p => h p.val p.property⟩
    apply hNs
    change Summable (fun p : {p : ℕ // z671 P s p} => (1 : ℝ)/p.val)
    convert summable_zero using 1
  obtain ⟨p,hp⟩ := hEx
  have hp' := hp
  obtain ⟨hPrime,h3,_⟩ := hp'
  let : Fact p.Prime := ⟨hPrime⟩
  have hLeg : (legendreSym p (D : ℤ) : ℝ) = -1 := by
    rw [z110 hD.ne' (𝖞                  _) hp]
    exact hSign
  have hJ : jacobiSym (D : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast hLeg
  have hpOdd : Odd p := 𝓚.mpr           (by omega)
  have hE : z399 D hD (p : ZMod (4*D)) = -1 := by
    rw [z98]
    simp [z625,hpOdd,hJ]
  have hU : IsUnit (p : ZMod (4*D)) := by
    by_contra hn
    have hz := (z399 D hD).map_nonunit hn
    linarith
  intro h
  rw [h,MulChar.one_apply hU] at hE
  norm_num at hE

end z161

namespace z89

open Finset Filter
open scoped Topology

def z552 (B : ℕ) : Finset ℕ := (𝓍            (B+1)).filter 𝓮        

theorem z438 {B p : ℕ} : p ∈ z552 B ↔ p.Prime ∧ p ≤ B := by
  simp [z552, and_comm]

private theorem z264 (B : ℕ) : B.factorial.primeFactors = z552 B := by
  ext p
  rw [𝓆                   , z438]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,𝕫                     _⟩

private theorem z300 {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [𝕐                           hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := 𝔷                   
    (s := 𝔔          1 k) (f := fun i => B/p^i) (fun i _ => 𝖑           _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem z174 {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Į           hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (𝓻               _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := 𝕻                  
        ((𝓪          _ hp).le.trans (𝔒                       p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

theorem z318 {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ z552 B, 𝒞        p / (p : ℝ)) ≤ 2*𝒞        B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ z552 B, (B.factorial.factorization p : ℝ)*𝒞        p) =
      𝒞        (B.factorial : ℝ) := by
    rw [𝔰                                , Finsupp.sum, 𝔇                        ,
      z264]
  have hFact : 𝒞        (B.factorial : ℝ) ≤ (B : ℝ)*𝒞        B := by
    rw [← 𝓨           ]
    apply 𝓠               (by exact_mod_cast 𝖌                 B)
    exact_mod_cast 𝕵                    B
  calc
    _ ≤ ∑ p ∈ z552 B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*𝒞        p) := by
      apply 𝒰                
      intro p hp
      obtain ⟨hPrime,hpB⟩ := z438.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ 𝒞        p := 𝓎               (by exact_mod_cast hPrime.pos)
      have hq := z174 hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast z300 hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*𝒞        p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * 𝒞        p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*𝒞        (B.factorial : ℝ) := by rw [← 𝒸             , hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*𝒞        B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

end z89

namespace z89

open Finset

private noncomputable def z441 (B : ℕ) : ℝ := 1 / 𝒞        B

private theorem z274 {B : ℕ} (hB : 1 < B) : 0 < z441 B :=
  one_div_pos.mpr (𝔥            (by exact_mod_cast hB))

private theorem z362 {B k : ℕ} (hB : 1 < B) (hk : 1 ≤ k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B^k ≤ p ∧ p < B^(k+1)) :
    (∑ p ∈ S, (1 : ℝ)/p) ≤ 4 := by
  have hlog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ)*𝒞        B := mul_pos hk0 hlog
  have hS' : S ⊆ z552 (B^(k+1)) :=
    fun p hp => z438.mpr ⟨(hS p hp).1,(hS p hp).2.2.le⟩
  have hB' : 0 < B^(k+1) := pow_pos (by omega) _
  have hC (p : ℕ) (hp : p ∈ S) : (k : ℝ)*𝒞        B ≤ 𝒞        p := by
    rw [← 𝓨           ,← 𝒻           ]
    exact 𝓠               (by exact_mod_cast (show 0 < B^k by positivity))
      (by exact_mod_cast (hS p hp).2.1)
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    _ = ∑ p ∈ S, ((k : ℝ)*𝒞        B) / (p : ℝ) := by simp only [𝒸             ,div_eq_mul_inv,one_mul]
    _ ≤ ∑ p ∈ S, 𝒞        p/(p : ℝ) :=
      𝒰                 fun p hp => div_le_div_of_nonneg_right (hC p hp) (by positivity)
    _ ≤ ∑ p ∈ z552 (B^(k+1)), 𝒞        p/(p : ℝ) := by
      apply 𝓂                                     hS'
      intro p hp _
      exact div_nonneg (𝓎               (by exact_mod_cast (z438.mp hp).1.pos)) (by positivity)
    _ ≤ 2*𝒞        (↑(B^(k+1)) : ℝ) := z318 hB'
    _ = 2*((k : ℝ)+1)*𝒞        B := by rw [𝒻           ,𝓨           ,𝒹           ,𝓀           ]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hlog.le]

theorem z77 {B : ℕ} (hB : 1 < B) :
    (∑' p : {p : ℕ // p.Prime ∧ B < p},
      (p.val : ℝ)^(-(1+z441 B))) ≤
      ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
  classical
  let I := {p : ℕ // p.Prime ∧ B < p}
  let f (p : I) : ℝ := (p.val : ℝ)^(-(1+z441 B))
  let g (k : ℕ) : ℝ := 4*𝒯        (-(k : ℝ))
  have hG : Summable g := by
    have hq : 𝒯        (-1) < 1 := į.mpr                   (by norm_num)
    have hs := (summable_geometric_of_lt_one (𝔪               (-1)) hq).mul_left (4 : ℝ)
    simpa only [g,← Ł               ,mul_neg,mul_one] using hs
  have hF : Summable f := by
    have hq : -(1+z441 B) < -1 := by linarith [z274 hB]
    exact ((𝓒.mpr                      hq)).comp_injective Subtype.val_injective
  apply hF.tsum_le_of_sum_le
  intro S
  let k (p : I) := Nat.log B p.val
  let K := S.image k
  have hMap (p : I) (hp : p ∈ S) : k p ∈ K := 𝕛                       _ hp
  have hGroup (j : ℕ) (hj : j ∈ K) : (∑ p ∈ S.filter (fun p => k p=j), f p) ≤ g j := by
    obtain ⟨p,hp,rfl⟩ := 𝖊.mp                hj
    let j := k p
    have hj : 1 ≤ j := İ                    hB (by simpa using p.property.2.le)
    let R := S.filter (fun q => k q=j)
    let R' := R.map (⟨Subtype.val,Subtype.val_injective⟩ : I ↪ ℕ)
    have hBounds (q : I) (hq : q ∈ R) : B^j ≤ q.val ∧ q.val < B^(j+1) := by
      have he := (𝒱.mp                 hq).2
      rw [← he]
      exact ⟨Ķ                   _ q.property.1.ne_zero,đ                        hB _⟩
    have hRec : (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ)) ≤ 4 := by
      have hr := z362 hB hj R' (by
        intro q hq
        obtain ⟨v,hv,rfl⟩ := 𝖖.mp              hq
        exact ⟨v.property.1,hBounds v hv⟩)
      dsimp only [R'] at hr
      rw [𝖕             ] at hr
      exact hr
    have hf (q : I) (hq : q ∈ R) :
        f q ≤ (1/(q.val : ℝ))*𝒯        (-(j : ℝ)) := by
      have hqR : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1.pos
      have hB' : 0 < B^j := pow_pos (by omega) _
      have hD : (j : ℝ)*𝒞        B ≤ 𝒞        q.val := by
        rw [← 𝓨           ,← 𝒻           ]
        exact 𝓠               (by exact_mod_cast hB') (by exact_mod_cast (hBounds q hq).1)
      have hLog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
      have hE : (q.val : ℝ)^(-z441 B) ≤ 𝒯        (-(j : ℝ)) := by
        rw [𝓭                    hqR]
        apply 𝔅.mpr              
        unfold z441
        have hh := (le_div_iff₀ hLog).mpr hD
        rw [mul_neg,mul_one_div]
        exact neg_le_neg hh
      unfold f
      rw [neg_add,𝓯             hqR,𝓲                ,← one_div]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    calc
      _ ≤ ∑ q ∈ R, (1/(q.val : ℝ))*𝒯        (-(j : ℝ)) := 𝒰                 hf
      _ = (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ))*𝒯        (-(j : ℝ)) := (𝔜              _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hRec (𝔪               _)
  change (∑ p ∈ S, f p) ≤ _
  rw [← 𝖅                               hMap f]
  exact (𝒰                 hGroup).trans (hG.sum_le_tsum K (fun _ _ => by unfold g; positivity))

theorem z245 {B : ℕ} (hB : 1 < B) :
    (∑ p ∈ z552 B, ((1 : ℝ)/p - (p : ℝ)^(-(1+z441 B)))) ≤ 2 := by
  have hlog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
  let δ := z441 B
  have hδ : 0 < δ := z274 hB
  calc
    _ ≤ ∑ p ∈ z552 B, δ*(𝒞        p/(p : ℝ)) := by
      apply 𝒰                
      intro p hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast (z438.mp hp).1.pos
      have hE := 𝓥                   (𝒞        p * (-δ))
      have he : 1 - 𝒯        (𝒞        p*(-δ)) ≤ δ*𝒞        p := by linarith
      have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (1 : ℝ)/p by positivity)
      change (1 : ℝ)/p - (p : ℝ)^(-(1+δ)) ≤ _
      rw [neg_add,𝓯             hpR,𝓲                ,𝓭                    hpR]
      calc
        _ = (1/(p : ℝ))*(1-𝒯        (𝒞        p*(-δ))) := by ring
        _ ≤ (1/(p : ℝ))*(δ*𝒞        p) := hx
        _ = _ := by ring
    _ = δ*(∑ p ∈ z552 B, 𝒞        p/(p : ℝ)) := (𝒸              _ _ _).symm
    _ ≤ δ*(2*𝒞        B) := mul_le_mul_of_nonneg_left (z318 (by omega)) hδ.le
    _ = _ := by unfold δ z441; field_simp

end z89

namespace z89

open Finset

theorem z166 {B : ℕ} (hB : 1 < B) (w : ℕ → ℝ)
    (hw : ∀ p, p.Prime → |w p| ≤ 1) :
    (∑ p ∈ z552 B, w p/(p : ℝ)) ≤
      (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-(1+z441 B))) +
         2 + ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
  classical
  let e := -(1+z441 B)
  let P := (z552 B).subtype 𝓮        
  let f (p : {p : ℕ // p.Prime}) := w p.val*(p.val : ℝ)^e
  have he : e < -1 := by dsimp [e]; linarith [z274 hB]
  have heS : Summable (fun n : ℕ => (n : ℝ)^e) := 𝓒.mpr                      he
  have hSf : Summable f := by
    apply (heS.comp_injective (i := @Subtype.val ℕ 𝓮        ) Subtype.val_injective).of_norm_bounded
    intro p
    rw [𝒵               ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ)^e)]
    exact mul_le_of_le_one_left (by positivity) (hw _ p.property)
  have hEq : (∑ p ∈ P, f p) = ∑ p ∈ z552 B, w p*(p : ℝ)^e := by
    have hMem (p : ℕ) (hp : p ∈ z552 B) : p.Prime := (z438.mp hp).1
    have hSum := 𝖀                                (s := z552 B)
      (fun p : ℕ => w p*(p : ℝ)^e) (p := 𝓮        )
    rw [𝖝                         hMem] at hSum
    exact hSum
  have hBelow : (∑ p ∈ z552 B, w p/(p : ℝ)) ≤ (∑ p ∈ P, f p)+2 := by
    rw [hEq]
    apply sub_le_iff_le_add'.mp
    rw [← 𝔮                     ]
    refine le_trans (𝒰                 ?_) (z245 hB)
    intro p hp
    obtain ⟨hpPrime,_⟩ := z438.mp hp
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.pos
    have hR : (p : ℝ)^e ≤ 1/(p : ℝ) := by
      rw [one_div,← 𝓲                ]
      exact 𝒿                                hpR he.le
    have hW : w p ≤ 1 := (le_abs_self _).trans (hw _ hpPrime)
    calc
      _ = w p*(1/(p : ℝ)-(p : ℝ)^e) := by ring
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hR) hW
  let T := {p : {p : ℕ // p.Prime} // p ∉ P}
  let U := {p : ℕ // p.Prime ∧ B < p}
  have hP (p : {p : ℕ // p.Prime}) : p ∈ P ↔ p.val ≤ B := by
    unfold P
    rw [Ĭ                 ,z438]
    exact ⟨And.right,fun h => ⟨p.property,h⟩⟩
  let E : T ≃ U :=
    { toFun := fun p => ⟨p.val.val,p.val.property,not_le.mp (fun h => p.property ((hP _).mpr h))⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,fun h => (not_le_of_gt p.property.2) ((hP _).mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTailS : Summable (fun p : T => (p.val.val : ℝ)^e) :=
    heS.comp_injective (Subtype.val_injective.comp Subtype.val_injective)
  have hTail : -(∑' p : T, f p.val) ≤ ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
    rw [← tsum_neg]
    calc
      _ ≤ ∑' p : T, (p.val.val : ℝ)^e := by
        apply ((hSf.subtype _).neg).tsum_le_tsum _ hTailS
        intro p
        change -(w p.val.val*(p.val.val : ℝ)^e) ≤ _
        rw [← neg_mul]
        have hw' : -w p.val.val ≤ 1 := (neg_le_abs _).trans (hw _ p.val.property)
        exact mul_le_of_le_one_left (by positivity) hw'
      _ = ∑' p : U, (p.val : ℝ)^e := E.tsum_eq (fun p : U => (p.val : ℝ)^e)
      _ ≤ _ := z77 hB
  have hs := hSf.sum_add_tsum_subtype_compl P
  change (∑ p ∈ P, f p)+(∑' p : T, f p.val) = ∑' p : {p : ℕ // p.Prime}, f p at hs
  change (∑ p ∈ z552 B, w p/(p : ℝ)) ≤
    (∑' p : {p : ℕ // p.Prime}, f p)+2+∑' k : ℕ, 4*𝒯        (-(k : ℝ))
  linarith

end z89

namespace z164

open Finset Filter
open scoped Topology

private theorem z480 {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) :
    (∑ n ∈ 𝓍            M, χ (n : ZMod M)) = 0 := by
  let e := (Ċ             M).toEquiv
  have hVal (i : Fin M) : (e i).val = i.val := by
    cases M with
    | zero => exact Fin.elim0 i
    | succ M => rfl
  have hE (i : Fin M) : e i = (i.val : ZMod M) := by
    rw [← hVal i,𝒲                    ]
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n : ZMod M)) M]
  have hc := 𝓸                 e (fun i => χ (i.val : ZMod M)) χ (fun i => by rw [hE])
  rw [hc]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private theorem z469 {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ 𝓍            N, χ (n : ZMod M)‖ ≤ (M : ℝ) := by
  let g (n : ℕ) := χ (n : ZMod M)
  have hp (k n : ℕ) : g (M*k+n) = g n := by
    unfold g
    simp only [𝒹           ,𝒷           ,𝓱                ,zero_mul,zero_add]
  have h0 (k : ℕ) : (∑ n ∈ 𝓍            (M*k), g n) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ŕ           ,ę                   ,ih]
      simp_rw [hp]
      simpa only [zero_add,g] using z480 hχ
  have hEq : (∑ n ∈ 𝓍            N, g n) = ∑ n ∈ 𝓍            (N%M), g n := by
    conv_lhs => rw [← 𝓻               N M,ę                   ,h0,zero_add]
    simp_rw [hp]
  change ‖∑ n ∈ 𝓍            N, g n‖ ≤ (M : ℝ)
  rw [hEq]
  calc
    _ ≤ ∑ n ∈ 𝓍            (N%M), ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ 𝓍            (N%M), (1 : ℝ) := 𝒰                 fun n _ => χ.norm_le_one _
    _ ≤ _ := by
      simp only [𝓩               ,Finset.card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (𝓪          N (NeZero.pos M)).le

private noncomputable def z584 (s : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-s)

private theorem z550 {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    LSeries.term (fun i : ℕ => χ (i : ZMod M)) (s : ℂ) n =
      z584 s n • χ (n : ZMod M) := by
  rw [LSeries.term_def]
  by_cases hn : n = 0
  · simp [hn,z584,𝔟              (by linarith : -s ≠ 0)]
  rw [if_neg hn,𝔬                ,z584,𝕬                   (by positivity),
    𝕜                     ,𝕷                 ,Complex.cpow_neg,div_eq_mul_inv,mul_comm]

private theorem z269 {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {s : ℝ} (hs : 1 < s) :
    ‖∑ n ∈ 𝓍            M, z584 s n • χ (n : ZMod M)‖ ≤ 1+𝒞        M := by
  have hW (n : ℕ) : ‖z584 s n • χ (n : ZMod M)‖ ≤ (n : ℝ)⁻¹ := by
    by_cases hn : n = 0
    · simp [hn,z584,𝔟              (by linarith : -s ≠ 0)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast 𝓳.mpr                      hn
    rw [norm_smul,𝒵               ,abs_of_nonneg (by unfold z584; positivity)]
    calc
      _ ≤ z584 s n * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one _) (by unfold z584; positivity)
      _ ≤ _ := by
        rw [mul_one,z584,← 𝓲                ]
        exact 𝒿                                hn1 (by linarith)
  calc
    _ ≤ ∑ n ∈ 𝓍            M, ‖z584 s n • χ (n : ZMod M)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ 𝓍            M, (n : ℝ)⁻¹ := 𝒰                 fun n _ => hW n
    _ ≤ (harmonic M : ℝ) := by
      have h0 : 0 ∈ 𝓍            M := ĸ.mpr                (NeZero.pos M)
      rw [← 𝓏                    _ _ h0,𝓢            ,inv_zero,add_zero,harmonic_eq_sum_Icc]
      push_cast
      apply 𝓂                                    
      · intro n hn
        obtain ⟨hn0,hnM⟩ := 𝒴.mp                hn
        exact 𝖗.mpr              ⟨𝓳.mpr                      hn0,(ĸ.mp                hnM).le⟩
      · intro _ _ _
        positivity
    _ ≤ _ := harmonic_le_one_add_log M

private theorem z378 {M N : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) (hNM : M < N) :
    ‖∑ n ∈ 𝔔          M N, z584 s n • χ (n : ZMod M)‖ ≤ 1 := by
  let f := z584 s
  let g (n : ℕ) := χ (n : ZMod M)
  let A (n : ℕ) := ∑ i ∈ 𝓍            n, g i
  have hA (n : ℕ) : ‖A n‖ ≤ M := z469 hχ n
  have hZero : A M=0 := z480 hχ
  have hNonneg (n : ℕ) : 0 ≤ f n := by unfold f z584; positivity
  have hDec (n : ℕ) (hn : M ≤ n) : f (n+1) ≤ f n := by
    have hPos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos M).trans_le hn
    exact 𝔛                           hPos (by exact_mod_cast 𝕁           n) (by linarith)
  have hAbl := Finset.sum_Ico_by_parts f g hNM
  change (∑ i ∈ 𝔔          M N, f i • g i) =
    f (N-1) • A N-f M • A M-
      ∑ i ∈ 𝔔          M (N-1), (f (i+1)-f i) • A (i+1) at hAbl
  change ‖∑ i ∈ 𝔔          M N, f i • g i‖ ≤ 1
  rw [hAbl,hZero,smul_zero,sub_zero]
  calc
    _ ≤ ‖f (N-1) • A N‖ + ‖∑ i ∈ 𝔔          M (N-1), (f (i+1)-f i) • A (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ f (N-1)*(M : ℝ) + ∑ i ∈ 𝔔          M (N-1), (f i-f (i+1))*(M : ℝ) := by
      apply add_le_add
      · rw [norm_smul,𝒵               ,abs_of_nonneg (hNonneg _)]
        exact mul_le_mul_of_nonneg_left (hA N) (hNonneg _)
      · refine (norm_sum_le _ _).trans (𝒰                 ?_)
        intro i hi
        have hD := hDec i (Finset.mem_Ico.mp hi).1
        rw [norm_smul,𝒵               ,abs_of_nonpos (sub_nonpos.mpr hD),neg_sub]
        exact mul_le_mul_of_nonneg_left (hA _) (sub_nonneg.mpr hD)
    _ = f M*(M : ℝ) := by
      rw [← 𝔜             ]
      have hTel := Finset.sum_Ico_sub f (m := M) (n := N-1) (by omega)
      have hEq : (∑ i ∈ 𝔔          M (N-1), (f i-f (i+1))) = f M-f (N-1) := by
        calc
          _ = ∑ i ∈ 𝔔          M (N-1), -(f (i+1)-f i) := by
            apply 𝒪                rfl
            intro i _
            ring
          _ = _ := by rw [Finset.sum_neg_distrib,hTel,neg_sub]
      rw [hEq]
      ring
    _ ≤ 1 := by
      have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
      have he : f M ≤ (M : ℝ)⁻¹ := by
        unfold f z584
        rw [← 𝓲                ]
        exact 𝒿                                hM1 (by linarith)
      exact (mul_le_mul_of_nonneg_right he hM.le).trans_eq (inv_mul_cancel₀ hM.ne')

theorem z342 {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1)
    {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => χ (n : ZMod M)) (s : ℂ)‖ ≤ 2+𝒞        M := by
  have hS := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := (s : ℂ)) (by simpa using hs)).LSeriesHasSum
  apply le_of_tendsto hS.tendsto_sum_nat.norm
  filter_upwards [eventually_gt_atTop M] with N hN
  simp_rw [z550 χ hs]
  rw [← Finset.sum_range_add_sum_Ico _ hN.le]
  have h := (norm_add_le _ _).trans (add_le_add (z269 χ hs) (z378 hχ hs hN))
  linarith

end z164

namespace z164

open Finset

private theorem z178 (z : ℂ) (hz : ‖z‖ < 1) :
    z.re-‖z‖^2/2 ≤ (-𝔙           (1-z)).re := by
  have hz1 : (1 : ℂ)-z ≠ 0 := by
    intro h
    have he : z=1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hPos := norm_pos_iff.mpr hz1
  have hId : ‖(1 : ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
    rw [𝕞              ,𝕞              ,𝔵                   ,𝔵                   ]
    simp only [𝔚             ,𝕆             ,Ľ             ,ľ             ]
    ring
  have h := 𝖟                          (pow_pos hPos 2)
  rw [𝓨           ] at h
  norm_num at h
  rw [hId] at h
  rw [𝖐             ,Ŀ             ]
  linarith

private theorem z224 {M : ℕ} (χ : DirichletCharacter ℂ M)
    (s : ℝ) (p : 𝒥         ) :
    (χ (p.val : ZMod M) * (p.val : ℂ)^(-(s : ℂ))).re =
      (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s) := by
  have hPow : (p.val : ℂ)^(-(s : ℂ)) = ↑((p.val : ℝ)^(-s)) := by
    rw [𝕬                   (by positivity),𝕜                     ,𝕷                 ]
  rw [hPow,𝔀             ,𝔘                ,𝕒                ,mul_zero,sub_zero]

theorem z198 {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    (∑' p : 𝒥         , (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s)) ≤
      𝒞        (2+𝒞        M) + (∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)))/2 := by
  let z (p : 𝒥         ) := χ (p.val : ZMod M) * (p.val : ℂ)^(-(s : ℂ))
  let f (p : 𝒥         ) := (-𝔙           (1-z p)).re
  let g (p : 𝒥         ) := (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s)
  let L := LSeries (fun n : ℕ => χ (n : ZMod M)) (s : ℂ)
  have hsR : 1 < (s : ℂ).re := by simpa using hs
  have hzB (p : 𝒥         ) : ‖z p‖ ≤ (p.val : ℝ)^(-s) := by
    unfold z
    have hPow : (p.val : ℂ)^(-(s : ℂ)) = ↑((p.val : ℝ)^(-s)) := by
      rw [𝕬                   (by positivity),𝕜                     ,𝕷                 ]
    rw [hPow,norm_mul,𝕓                ,𝒵               ,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hzLt (p : 𝒥         ) : ‖z p‖ < 1 := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact (hzB p).trans_lt (𝔯                                 hp (by linarith))
  have hzS : Summable z := by
    have hh : Summable (fun n : ℕ => (n : ℝ)^(-s)) := 𝓒.mpr                      (by linarith)
    exact ((hh.comp_injective Subtype.val_injective : Summable
      (fun p : 𝒥          => (p.val : ℝ)^(-s)))).of_norm_bounded hzB
  have hLogS : Summable (fun p : 𝒥          => -𝔙           (1-z p)) := hzS.clog_one_sub.neg
  have hfS : Summable f := hLogS.map 𝓘             𝓘.continuous            
  have hgS : Summable g := by
    have hh : (fun p : 𝒥          => (z p).re) = g := funext (z224 χ s)
    rw [← hh]
    exact hzS.map 𝓘             𝓘.continuous            
  have hSqS' : Summable (fun n : ℕ => (n : ℝ)^(-(2 : ℝ))) := 𝓒.mpr                      (by norm_num)
  have hSqS : Summable (fun p : 𝒥          => (p.val : ℝ)^(-(2 : ℝ))) :=
    hSqS'.comp_injective Subtype.val_injective
  have hzSq (p : 𝒥         ) : ‖z p‖^2 ≤ (p.val : ℝ)^(-(2 : ℝ)) := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    calc
      _ ≤ ((p.val : ℝ)^(-s))^2 := pow_le_pow_left₀ (norm_nonneg _) (hzB p) _
      _ = (p.val : ℝ)^(-s*2) := (𝔂                     (by positivity) _ 2).symm
      _ ≤ _ := 𝒿                                hp (by linarith)
  have hcompare (p : 𝒥         ) : g p ≤ f p + (p.val : ℝ)^(-(2 : ℝ))/2 := by
    have he : (z p).re = g p := z224 χ s p
    have hl := z178 (z p) (hzLt p)
    rw [he] at hl
    change g p-‖z p‖^2/2 ≤ f p at hl
    linarith [hzSq p]
  have hF : (∑' p : 𝒥         , f p) = 𝒞        ‖L‖ := by
    have hL : ŏ           (∑' p : 𝒥         , -𝔙           (1-z p)) = L :=
      DirichletCharacter.LSeries_eulerProduct_exp_log χ hsR
    rw [← hL,𝖄               ,𝖇           ]
    exact (𝓘.map_tsum             hLogS).symm
  have hL0 : 0 < ‖L‖ := by
    unfold L
    rw [← DirichletCharacter.LSeries_eulerProduct_exp_log χ hsR]
    exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hLbd : 𝒞        ‖L‖ ≤ 𝒞        (2+𝒞        M) :=
    𝓠               hL0 (z342 hχ hs)
  have hSqBd : (∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ))) ≤
      ∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)) :=
    hSqS.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => by positivity)
      (fun _ => le_rfl) hSqS'
  calc
    _ ≤ ∑' p : 𝒥         , (f p+(p.val : ℝ)^(-(2 : ℝ))/2) :=
      hgS.tsum_le_tsum hcompare (hfS.add (hSqS.div_const _))
    _ = 𝒞        ‖L‖ +(∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ)))/2 := by
      rw [hfS.tsum_add (hSqS.div_const _),tsum_div_const,hF]
    _ ≤ _ := add_le_add hLbd (div_le_div_of_nonneg_right hSqBd (by norm_num))

end z164

namespace z161

open Finset z89 z164

private def z463 (D : ℕ) (hD : 0 < D) : DirichletCharacter ℂ (4*D) :=
  (z399 D hD).ringHomComp (𝖛               ℂ)

private theorem z223 {D : ℕ} (hD : 0 < D) (hSq : ¬IsSquare D) :
    z463 D hD ≠ 1 := by
  intro h
  apply z175 hD hSq
  apply MulChar.ext
  intro x
  have he := congrArg (fun t : DirichletCharacter ℂ (4*D) => t (x : ZMod (4*D))) h
  simp only [z463,MulChar.ringHomComp_apply,MulChar.one_apply_coe] at he
  change ((z399 D hD (x : ZMod (4*D)) : ℤ) : ℂ) = 1 at he
  rw [MulChar.one_apply_coe]
  exact_mod_cast he

private theorem z225 {D : ℕ} (hD : 0 < D) (p : ℕ) :
    (z463 D hD (p : ZMod (4*D))).re = (z625 D p : ℝ) := by
  change ((z399 D hD (p : ZMod (4*D)) : ℤ) : ℂ).re =
    (z625 D p : ℝ)
  rw [𝕌                 ,z98]

private theorem z457 {D : ℕ} (hD : 0 < D) (B : ℕ) :
    (∑ p ∈ (z552 B).erase 2 with ¬p ∣ D, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) =
      ∑ p ∈ z552 B, (z463 D hD (p : ZMod (4*D))).re/(p : ℝ) := by
  classical
  let R := ((z552 B).erase 2).filter (fun p => ¬p ∣ D)
  have hSub : R ⊆ z552 B :=
    (𝔸                    _ _).trans (𝕭                   _ _)
  have hEq (p : ℕ) (hp : p ∈ R) : (jacobiSym (D : ℤ) p : ℝ) =
      (z463 D hD (p : ZMod (4*D))).re := by
    have hp' := (𝒱.mp                 hp).1
    have hp2 := (𝒴.mp                hp').1
    have hpPrime := (z438.mp (𝒴.mp                hp').2).1
    have hpOdd := hpPrime.eq_two_or_odd'.resolve_left hp2
    simp [z225,hpOdd,z625]
  change (∑ p ∈ R, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) = _
  calc
    _ = ∑ p ∈ R, (z463 D hD (p : ZMod (4*D))).re/(p : ℝ) := by
      apply 𝒪                rfl
      intro p hp
      rw [hEq p hp]
    _ = _ := by
      apply Ĵ                 hSub
      intro p hp hR
      have hpPrime := (z438.mp hp).1
      by_cases h₂ : p=2
      · subst p
        have he := z225 hD 2
        change ((z463 D hD) ((2 : ℕ) : ZMod (4*D))).re/(2 : ℝ)=0
        rw [he]
        norm_num [z625,𝓚          ]
      · have hpD : p ∣ D := by
          by_contra! hn
          exact hR (𝒱.mpr                 ⟨𝒴.mpr                ⟨h₂,hp⟩,hn⟩)
        have hn : ¬p.Coprime (4*D) := fun hc =>
          (hpPrime.coprime_iff_not_dvd.mp hc) (hpD.trans (dvd_mul_left _ _))
        rw [z225,z38 hn,Đ            ,zero_div]

private theorem z561 (M : ℕ) (hM : 0 < M) :
    𝒞        (2+𝒞        M) ≤ 𝒞        202+(1/200)*𝒞        M := by
  let t := 𝒞        (M : ℝ)/200
  have hLog : 0 ≤ 𝒞        (M : ℝ) := 𝓎               (by exact_mod_cast hM)
  have ht : 0 ≤ t := by unfold t; positivity
  have hExp := 𝓥                   t
  have hPos : 0 < 2+𝒞        (M : ℝ) := by linarith
  have hb : 2+𝒞        (M : ℝ) ≤ 202*𝒯        t := by
    dsimp [t] at *
    linarith
  refine (𝓠               hPos hb).trans_eq ?_
  rw [𝖆            (by norm_num) (𝖏                _),𝖇           ]
  unfold t
  ring

theorem z13 :
    ∃ C : ℝ, ∀ (D : ℕ), 0 < D → ¬IsSquare D → ∀ B : ℕ,
      (∑ p ∈ (z552 B).erase 2 with ¬p ∣ D, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) ≤
        C+(1/200)*𝒞        D := by
  let K := (∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)))/2+2+(∑' n : ℕ, 4*𝒯        (-(n : ℝ)))
  let C := K+𝒞        202+(1/200)*𝒞        4
  refine ⟨C,?_⟩
  intro D hD hSq B
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := add_nonneg (add_nonneg hK (𝓎               (by norm_num)))
    (mul_nonneg (by norm_num) (𝓎               (by norm_num)))
  have hDlog : 0 ≤ 𝒞        (D : ℝ) := 𝓎               (by exact_mod_cast hD)
  by_cases hB : 1 < B
  · let M := 4*D
    have hM : 0 < M := by dsimp [M]; omega
    let : NeZero M := ⟨hM.ne'⟩
    let χ := z463 D hD
    let w (p : ℕ) := (χ (p : ZMod M)).re
    have hw (p : ℕ) (_ : p.Prime) : |w p| ≤ 1 :=
      (𝔓                      _).trans (χ.norm_le_one _)
    let s := 1+z441 B
    have hs : 1 < s := by dsimp [s]; linarith [z274 hB]
    have hf := z166 hB w hw
    have ht := z198 (M := M) (z223 hD hSq) hs
    have hE := z561 M hM
    rw [z457 hD B]
    change (∑ p ∈ z552 B, w p/(p : ℝ)) ≤ _
    have hLog : 𝒞        (M : ℝ) = 𝒞        4+𝒞        D := by
      unfold M
      rw [𝒷           , 𝔑             ,𝖆            (by norm_num)]
      exact_mod_cast hD.ne'
    change (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-s)) ≤ _ at ht
    change (∑ p ∈ z552 B, w p/(p : ℝ)) ≤
      (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-s))+2+∑' n : ℕ, 4*𝒯        (-(n : ℝ)) at hf
    unfold C K
    linarith [hLog]
  · have hEmpty : z552 B = ∅ := by
      apply 𝕼.mpr                                
      intro p hp
      obtain ⟨hp,hpB⟩ := z438.mp hp
      have hTwo := hp.two_le
      omega
    rw [hEmpty]
    simp only [Finset.erase_empty,Finset.filter_empty,Finset.sum_empty]
    exact add_nonneg hC (mul_nonneg (by norm_num) hDlog)

end z161

theorem Child1.result : z0.H1 := by
  obtain ⟨C,hC⟩ := z161.z13
  refine ⟨C,?_⟩
  intro B a ha
  dsimp
  intro hSq
  exact hC (∏ i, a i) (𝓋               fun i _ => (ha i).1) hSq B

namespace z374

open Finset ZMod Polynomial

def z658 {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) :=
  {x : Fin 4 → R // (∑ i, a i * (x i)^4) = u}

noncomputable def count {R : Type} [CommRing R] (a : Fin 4 → R) (u : R) : ℕ :=
  𝓃        (z658 a u)

private noncomputable def z546 {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (s : F) : ℂ := ∑ x : F, ψ (s*x^4)

theorem z404 {F : Type} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a : Fin 4 → F) :
    (𝒢            F : ℂ) * (count a 0 : ℂ) =
      ∑ t : F, ∏ i, z546 ψ (t*a i) := by
  classical
  let f (v : Fin 4 → F) : F := ∑ i, a i * (v i)^4
  have hOrth (v : Fin 4 → F) : (∑ t : F, ψ (t * f v)) =
      if f v = 0 then (𝒢            F : ℂ) else 0 := by
    simpa only [ŗ           , 𝓢            ] using AddChar.sum_mulShift (f v) hψ
  have hZero : (univ.filter (fun v : Fin 4 → F => f v = 0)).card = count a 0 := by
    simp only [count, z658, 𝒦                       , 𝓌                   , f]
  have hFactor (t : F) (v : Fin 4 → F) (S : Finset (Fin 4)) :
      ψ (∑ i ∈ S, (t*a i) * (v i)^4) = ∏ i ∈ S, ψ ((t*a i) * (v i)^4) := by
    induction S using 𝓔                   with
    | empty => simp
    | insert j S hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
  calc
    _ = ∑ v : Fin 4 → F, (if f v = 0 then (𝒢            F : ℂ) else 0) := by
      rw [← 𝓹                , sum_const, nsmul_eq_mul, hZero, mul_comm]
    _ = ∑ v : Fin 4 → F, ∑ t : F, ψ (t * f v) := by simp [hOrth]
    _ = ∑ t : F, ∑ v : Fin 4 → F, ψ (t * f v) := 𝔃              
    _ = _ := by
      apply 𝒪                rfl
      intro t _
      simp only [f, mul_sum, ← mul_assoc, hFactor]
      exact (𝕖                (fun i : Fin 4 => fun x : F => ψ (t*a i*x^4))).symm

private noncomputable def z475 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (𝖛               ℂ)

private theorem z515 {F : Type} [Field F] [Fintype F] [DecidableEq F] (t : F) :
    z475 F t = (quadraticChar F t : ℂ) := rfl

private theorem z477 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {t : F} (ht : t ≠ 0) : z475 F t ^ 2 = 1 := by
  rw [z515]
  exact_mod_cast quadraticChar_sq_one ht

private theorem z458 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : z475 F ≠ 1 := by
  intro h
  apply quadraticChar_ne_one hF
  apply MulChar.ext
  intro x
  have hEq := congrArg (fun χ : MulChar F ℂ => χ (x : F)) h
  rw [z515, MulChar.one_apply_coe] at hEq
  rw [MulChar.one_apply_coe]
  exact_mod_cast hEq

end z374

namespace z374

open Finset

private theorem z577 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = 𝓗         (𝒢            F) := by
  have hStar (x : F) : (starRingEnd ℂ) (ψ x) = ψ⁻¹ x := by
    rw [AddChar.inv_apply, AddChar.map_neg_eq_inv]
    exact (Ĝ                   (AddChar.norm_apply ψ x)).symm
  have hConj : (starRingEnd ℂ) (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
    simp only [gaussSum, map_sum, map_mul, hStar, ← ĵ               , MulChar.star_apply']
  have hgs := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← hConj, 𝕗               ] at hgs
  have hR := congrArg 𝔄          hgs
  simp only [𝔘                , Ĥ                 , 𝖙                        ] at hR
  rw [← hR, Ĕ            (norm_nonneg _)]

private theorem z221 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    orderOf (χ (g : F)) = orderOf χ := by
  apply ŉ               
  · apply orderOf_dvd_of_pow_eq_one
    rw [← χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · apply orderOf_dvd_of_pow_eq_one
    apply (MulChar.eq_iff hg _ _).2
    rw [χ.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]

private theorem z424 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {y : F} (hy : y ≠ 0) :
    (∃ x : F, x^4 = y) ↔ χ y = 1 := by
  classical
  have hPow : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ≠ 0 := by
      intro h
      simp [h] at hy
    rw [map_pow, ← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), hPow, MulChar.one_apply hx.isUnit]
  · intro he
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
    have hy' : (g : F)^n = y := by
      simpa using congrArg (fun u : Fˣ => (u : F)) hn
    have hD : 4 ∣ n := by
      have he' : χ (g : F)^n = 1 := by rwa [← map_pow, hy']
      simpa only [z221 χ g hg, hχ] using orderOf_dvd_of_pow_eq_one he'
    obtain ⟨m,hm⟩ := hD
    exact ⟨(g : F)^m, by rw [← pow_mul, mul_comm m 4, ← hm, hy']⟩

private theorem z418 {F : Type} [Field F] [Fintype F]
    (hD : 4 ∣ 𝒢            F - 1) {y : F} (hy : y ≠ 0) (h : ∃ x : F, x^4 = y) :
    𝓃        {x : F // x^4 = y} = 4 := by
  classical
  let Y : Fˣ := Units.mk0 y hy
  let f : Fˣ →* Fˣ := powMonoidHom 4
  let e : {x : F // x^4 = y} ≃ {u : Fˣ // f u = Y} :=
    { toFun := fun x => ⟨Units.mk0 x.val (fun hz => hy (by simpa [hz] using x.property.symm)),
        Units.ext (by simpa [f,Y] using x.property)⟩
      invFun := fun u => ⟨u.val, by simpa [f,Y] using congrArg (fun w : Fˣ => (w : F)) u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have hY : Y ∈ ē         f := by
    obtain ⟨x,hx⟩ := h
    refine ⟨Units.mk0 x (fun h => hy (by simpa [h] using hx.symm)), Units.ext ?_⟩
    simpa [f,Y] using hx
  have hOne : (1 : Fˣ) ∈ ē         f := ⟨1,map_one f⟩
  have hc := MonoidHom.card_fiber_eq_of_mem_range f hY hOne
  have hK := IsCyclic.card_powMonoidHom_ker Fˣ 4
  rw [𝒦                        (α := Fˣ), 𝔩                 , Ň                hD] at hK
  rw [𝓓              e, 𝒦                       , 𝓌                   , hc]
  rw [← 𝓌                   , ← 𝒦                       ]
  exact (𝓓              ((Equiv.refl _).subtypeEquiv
    (fun _ => MonoidHom.mem_ker.symm))).trans hK

private theorem z226 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (y : F) :
    (𝓃        {x : F // x^4 = y} : ℂ) = 1 + χ y + (χ^2) y + (χ^3) y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · let e : {x : F // x^4 = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun x => Subtype.ext ((pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp x.property).symm
        right_inv := fun _ => rfl }
    simp only [𝓓              e, ŋ              , 𝓀           , MulChar.map_zero, add_zero]
  have h4 : (χ y)^4 = 1 := by
    rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),
      ← hχ, pow_orderOf_eq_one, MulChar.one_apply hy.isUnit]
  by_cases hs : χ y = 1
  · have hD : 4 ∣ 𝒢            F - 1 := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
    rw [z418 hD hy ((z424 hχ hy).mpr hs),
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hs]
    norm_num
  · let : IsEmpty {x : F // x^4 = y} :=
      ⟨fun x => hs ((z424 hχ hy).mp ⟨x.val,x.property⟩)⟩
    simp only [𝒦                       , ă                      , 𝓢            ,
      χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), χ.pow_apply' (by decide : (3 : ℕ) ≠ 0)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination -h4

def z659 (j : Fin 3) : ℕ := j.val + 1

private theorem z344 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {s : F} (hs : s ≠ 0) :
    z546 ψ s = ∑ j : Fin 3, ((χ^z659 j)⁻¹) s * gaussSum (χ^z659 j) ψ := by
  classical
  have he : z546 ψ s =
      ∑ y : F, (1 + χ y + (χ^2) y + (χ^3) y) * ψ (s*y) := by
    unfold z546
    rw [← 𝕢                     univ (fun v : F => v^4) (fun y => ψ (s*y))]
    apply 𝒪                rfl
    intro y _
    rw [𝓩               , nsmul_eq_mul, ← 𝓌                   , ← 𝒦                       ,
      z226 χ hχ y]
  have hz : (∑ y : F, ψ (s*y)) = 0 := by
    simpa only [mul_comm s, if_neg hs, 𝓢            ] using AddChar.sum_mulShift s hψ
  have hGauss (k : ℕ) : (∑ x : F, (χ^k) x * ψ (s*x)) =
      (χ^k)⁻¹ s * gaussSum (χ^k) ψ := by
    simpa only [gaussSum, AddChar.mulShift_apply, Units.val_mk0, mul_comm s] using
      gaussSum_mulShift_eq (χ^k) ψ (Units.mk0 s hs)
  have hG1 := hGauss 1
  rw [pow_one] at hG1
  rw [he]
  simp only [add_mul, 𝓅                     , one_mul, hz, zero_add, hGauss, hG1,
    Fin.sum_univ_three, z659]
  rw [show (0 : Fin 3).val+1=1 by decide, show (1 : Fin 3).val+1=2 by decide,
    show (2 : Fin 3).val+1=3 by decide, pow_one]

end z374

namespace z374

open Finset

abbrev Pattern := Fin 4 → Fin 3

private def z568 (k : Pattern) : ℕ := ∑ i, z659 (k i)

def z551 : Finset Pattern := 𝒶.filter           (fun k => 4 ∣ z568 k)

theorem z398 : z551.card = 21 := by decide

noncomputable def z643 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (a : Fin 4 → F) (k : Pattern) : ℂ :=
  ∏ i, ((χ^z659 (k i))⁻¹) (a i) * gaussSum (χ^z659 (k i)) ψ

private theorem z41 {F : Type} [Field F]
    (χ : MulChar F ℂ) (k : Pattern) {t : F} (ht : t ≠ 0) :
    (∏ i, ((χ^z659 (k i))⁻¹) t) = (χ^(z568 k))⁻¹ t := by
  classical
  unfold z568
  suffices ∀ S : Finset (Fin 4),
    (∏ i ∈ S, ((χ^z659 (k i))⁻¹) t) = (χ^(∑ i ∈ S, z659 (k i)))⁻¹ t from this _
  intro S
  induction S using 𝓔                   with
  | empty => simp [MulChar.one_apply ht.isUnit]
  | insert i S hi ih =>
    rw [𝔗                  hi, 𝕔                 hi, ih, pow_add, mul_inv_rev, MulChar.mul_apply]
    ring

private theorem z258 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) (n : ℕ) :
    (∑ t ∈ (𝒶           : Finset F).erase 0, (χ^n)⁻¹ t) =
      if 4 ∣ n then (𝒢            F : ℂ)-1 else 0 := by
  classical
  have he : ((χ^n)⁻¹ : MulChar F ℂ) = 1 ↔ 4 ∣ n := by
    rw [inv_eq_one, ← orderOf_dvd_iff_pow_eq_one, hχ]
  by_cases hn : 4 ∣ n
  · rw [if_pos hn, he.mpr hn]
    calc
      _ = ∑ _ ∈ (𝒶           : Finset F).erase 0, (1 : ℂ) := by
        apply 𝒪                rfl
        intro t ht
        exact MulChar.one_apply (𝒴.mp                ht).1.isUnit
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
          𝕤            𝔳               , 𝓀           ]
  · rw [if_neg hn]
    have h := MulChar.sum_eq_zero_of_ne_one (fun hr => hn (he.mp hr))
    rw [← 𝓏                    _ _ (mem_univ (0 : F)), MulChar.map_zero, add_zero] at h
    exact h

private theorem z243 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) :
    (𝒢            F : ℂ) * (count a 0 : ℂ) = (𝒢            F : ℂ)^4 +
      ((𝒢            F : ℂ)-1) * ∑ k ∈ z551, z643 χ ψ a k := by
  classical
  have ht (t : F) (ht : t ≠ 0) :
      (∏ i, z546 ψ (t*a i)) =
        ∑ k : Pattern, (χ^z568 k)⁻¹ t * z643 χ ψ a k := by
    calc
      _ = ∏ i : Fin 4, ∑ j : Fin 3,
          ((χ^z659 j)⁻¹) (t*a i) * gaussSum (χ^z659 j) ψ :=
        𝓙                 rfl (fun i _ => z344 hχ hψ (mul_ne_zero ht (ha i)))
      _ = _ := by
        rw [𝕖               ]
        apply 𝒪                rfl
        intro k _
        simp_rw [map_mul, mul_assoc, 𝓖                      , ← mul_assoc,
          z41 χ k ht, z643]
        rw [𝓖                      , mul_assoc]
  have hz : (∏ i : Fin 4, z546 ψ ((0 : F)*a i)) = (𝒢            F : ℂ)^4 := by
    simp [z546]
  have hS := z404 hψ a
  rw [← 𝓏                    _ _ (mem_univ (0 : F)), hz, add_comm] at hS
  rw [hS]
  congr 1
  calc
    _ = ∑ k : Pattern, ∑ t ∈ (𝒶           : Finset F).erase 0,
        (χ^z568 k)⁻¹ t * z643 χ ψ a k := by
      rw [← 𝔃              ]
      exact 𝒪                rfl (fun t ht' => ht t (𝒴.mp                ht').1)
    _ = _ := by
      simp only [← 𝔜             , z258 χ hχ, ite_mul, zero_mul,
        z551, 𝒸             , 𝓹                , mul_ite, mul_zero]

end z374

namespace z255

open Finset

end z255

namespace z202

open Finset z255

end z202

namespace z59

open Finset Filter
open scoped Topology

def z552 (B : ℕ) : Finset ℕ := (𝓍            (B+1)).filter 𝓮        

theorem z438 {B p : ℕ} : p ∈ z552 B ↔ p.Prime ∧ p ≤ B := by
  simp [z552, and_comm]

end z59

namespace z374

open Finset z202 z59

def z446 (B : ℕ) : Finset ℕ := (z552 B).erase 2

def z620 (Q : Finset ℕ) : Prop := ∀ p ∈ Q, p.Prime ∧ p ≠ 2

theorem z299 (B : ℕ) : z620 (z446 B) := by
  intro p hp
  obtain ⟨hp2,hp'⟩ := 𝒴.mp                hp
  exact ⟨(z438.mp hp').1,hp2⟩

theorem z39 {p : ℕ} (a : Fin 4 → ℕ) (h : ¬p ∣ ∏ i, a i) :
    ∀ i, ¬ p ∣ a i := fun i hi => h (hi.trans (𝓐                      a (𝓺               i)))

end z374

namespace z79

open ZMod

end z79

namespace z374

open Finset z202 z59

def z572 (a : Fin 4 → ℕ) : Prop :=
  IsSquare (∏ i, a i) ∨ ∃ (σ : Equiv.Perm (Fin 4)) (w : ℚ),
    (a (σ 0) : ℚ) * (a (σ 1) : ℚ)^3 * (a (σ 2) : ℚ)^2 * (a (σ 3) : ℚ)^2 = 4*w^4

theorem z151 (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    (∏ i, a (σ i)) = ∏ i, a i :=
  𝕶                  σ _ _ (fun _ => rfl)

end z374

namespace z196

open Nat

open Finset Filter
open scoped Topology

end z196

namespace z167

open z196 Finset Filter

end z167

namespace z374

open Finset

def z531 (k : Pattern) (j : Fin 3) : ℕ :=
  (𝒶.filter           (fun i => k i = j)).card

def shape (k : Pattern) : ℕ × ℕ × ℕ :=
  (z531 k 0,z531 k 1,z531 k 2)

theorem z439 (k : Pattern) :
    k ∈ z551 ↔
      shape k = (0,4,0) ∨ shape k = (2,0,2) ∨
      shape k = (1,2,1) ∨ shape k = (4,0,0) ∨ shape k = (0,0,4) := by
  revert k
  decide

theorem z377 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (χ^2) ψ ^ 2 = (𝒢            F : ℂ) ∧
    gaussSum χ ψ * gaussSum (χ^3) ψ = χ (-1) * (𝒢            F : ℂ) ∧
    gaussSum χ ψ ^ 4 = (𝒢            F : ℂ)*jacobiSum χ χ^2 := by
  have h₂ : χ^2 ≠ 1 := by
    intro h
    have hh := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hh
    omega
  have h1 : χ ≠ 1 := by
    intro h
    simp [h] at hχ
  have hQuad : (χ^2).IsQuadratic := by
    apply MulChar.isQuadratic_iff_sq_eq_one.mpr
    rw [← pow_mul, show (2 : ℕ)*2=4 by decide, ← hχ, pow_orderOf_eq_one]
  have hAtNeg : (χ^2) (-1) = 1 := by
    rw [χ.pow_apply' (by decide : (2 : ℕ) ≠ 0), ← map_pow, neg_one_sq, map_one]
  have hG₂ := gaussSum_sq h₂ hQuad hψ
  rw [hAtNeg,one_mul] at hG₂
  have hG₁₃ := gaussSum_mul_gaussSum_pow_orderOf_sub_one h1 hψ
  rw [hχ, show (4 : ℕ)-1=3 by decide] at hG₁₃
  have hJ := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by simpa only [pow_two] using h₂) ψ
  rw [← pow_two, ← pow_two] at hJ
  refine ⟨hG₂,hG₁₃,?_⟩
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,← hJ,mul_pow,hG₂]

private theorem z484 (x y : ℚ) :
    (((x : ℂ)+(y : ℂ)*Complex.I)^4).re = ((x^4-6*x^2*y^2+y^4 : ℚ) : ℝ) ∧
    (((x : ℂ)+(y : ℂ)*Complex.I)^4).im = ((4*x*y*(x^2-y^2) : ℚ) : ℝ) := by
  constructor <;>
    push_cast <;>
    simp [pow_succ, 𝔀             , 𝔫             , 𝕊             , Complex.add_im] <;>
    ring

private theorem z571 {x y : ℚ} (h : 4*x*y*(x^2-y^2) = 0) :
    x = 0 ∨ y = 0 ∨ x^2=y^2 := by
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

theorem z100 {R : ℚ} (hR : 0 < R) :
    (∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = (R : ℂ)) ↔
    ∃ z : ℚ, R=z^4 := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hRe,hIm⟩ := z484 x y
    have he : x^4-6*x^2*y^2+y^4=R := by
      have h' := hRe.symm.trans (congrArg 𝔄          h)
      exact_mod_cast h'
    have h0 : 4*x*y*(x^2-y^2)=0 := by
      have h' := hIm.symm.trans (congrArg ğ          h)
      exact_mod_cast h'
    rcases z571 h0 with hx | hy | hs
    · exact ⟨y,by simpa [hx] using he.symm⟩
    · exact ⟨x,by simpa [hy] using he.symm⟩
    · have hh : x^4-6*x^2*y^2+y^4 = -4*x^4 := by
        rw [show y^4 = (y^2)^2 by ring, ← hs]
        ring
      rw [hh] at he
      nlinarith [show 0 ≤ x^4 by positivity]
  · rintro ⟨z,rfl⟩
    exact ⟨z,0,by push_cast; simp⟩

theorem z96 {R : ℚ} (hR : 0 < R) :
    (∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -(R : ℂ)) ↔
    ∃ z : ℚ, R=4*z^4 := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨hRe,hIm⟩ := z484 x y
    have he : x^4-6*x^2*y^2+y^4= -R := by
      have h' := hRe.symm.trans (congrArg 𝔄          h)
      exact_mod_cast h'
    have h0 : 4*x*y*(x^2-y^2)=0 := by
      have h' := hIm.symm.trans (congrArg ğ          h)
      exact_mod_cast h'
    rcases z571 h0 with hx | hy | hs
    · rw [hx] at he
      nlinarith [show 0 ≤ y^4 by positivity]
    · rw [hy] at he
      nlinarith [show 0 ≤ x^4 by positivity]
    · refine ⟨x,?_⟩
      rw [show y^4 = (y^2)^2 by ring, ← hs] at he
      linear_combination he
  · rintro ⟨z,hz⟩
    refine ⟨z,z,?_⟩
    obtain ⟨hRe,hIm⟩ := z484 z z
    apply Complex.ext
    · rw [hRe, 𝖐             , ← Ĉ                     , 𝔘                , hz]
      push_cast
      ring
    · rw [hIm, Complex.neg_im, ← Ĉ                     , 𝕒                ]
      simp

end z374

namespace z374

open Finset z167

noncomputable def z631 (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  ((count (fun i => (a i : ZMod p)) 0 : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1))

end z374

namespace z374

open Finset z167

noncomputable def z394 (a : Fin 4 → ℕ) (p : ℕ) : ℝ :=
  (jacobiSym ((∏ i, a i : ℕ) : ℤ) p : ℝ)

noncomputable def z341 (B : ℕ) (a : Fin 4 → ℕ) : ℝ :=
  ∑ p ∈ (z446 B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1),
    (z631 a p-z394 a p)/(p : ℝ)

end z374

namespace z374

open Finset Complex

private theorem z237 {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ = 4) (a : F) : ∃ z : GaussianInt, (z : ℂ) = χ a := by
  by_cases ha : a = 0
  · refine ⟨0,?_⟩
    rw [ha,GaussianInt.toComplex_zero,χ.map_nonunit not_isUnit_zero]
  have hUnit : IsUnit a := isUnit_iff_ne_zero.mpr ha
  have hFour : (χ a)^4 = 1 := by
    rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,
      MulChar.one_apply hUnit]
  have hTwo : ((χ a)^2)^2=1 := by simpa only [← pow_mul, show (2 : ℕ)*2=4 by decide] using hFour
  rcases sq_eq_one_iff.mp hTwo with hz | hz
  · rcases sq_eq_one_iff.mp hz with hp | hm
    · exact ⟨1, by rw [GaussianInt.toComplex_one,hp]⟩
    · refine ⟨-1,?_⟩
      rw [GaussianInt.toComplex_neg,GaussianInt.toComplex_one,hm]
  · have he : (χ a-I)*(χ a+I)=0 := by
      calc
        _ = (χ a)^2-I^2 := by ring
        _ = _ := by rw [hz,I_sq,sub_self]
    rcases mul_eq_zero.mp he with hP | hM
    · refine ⟨⟨0,1⟩,?_⟩
      simpa [GaussianInt.toComplex_def'] using (sub_eq_zero.mp hP).symm
    · refine ⟨⟨0,-1⟩,?_⟩
      have h := eq_neg_of_add_eq_zero_left hM
      simpa [GaussianInt.toComplex_def'] using h.symm

theorem z131 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∃ j : GaussianInt, (j : ℂ) = jacobiSum χ χ ∧ j.norm = 𝒢            F := by
  classical
  choose z hz using z237 hχ
  let j : GaussianInt := ∑ x : F, z x*z (1-x)
  have hj : (j : ℂ) = jacobiSum χ χ := by
    simp only [j,map_sum,map_mul,hz,jacobiSum]
  have hNon : χ ≠ 1 := by
    intro h
    simp [h] at hχ
  let q : ℝ := 𝒢            F
  have hq : 0 < q := by dsimp [q]; exact_mod_cast 𝔳               
  have hG := congrArg norm (z377 hχ hψ).2.2
  simp only [norm_pow,norm_mul,𝔴                   ,z577 hNon hψ] at hG
  change (𝓗         q)^4 = q*‖jacobiSum χ χ‖^2 at hG
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,𝔱            hq.le,pow_two q] at hG
  have hJ : ‖jacobiSum χ χ‖^2 = q := mul_left_cancel₀ hq.ne' hG.symm
  refine ⟨j,hj,?_⟩
  have hNorm : (j.norm : ℝ) = (𝒢            F : ℝ) := by
    rw [GaussianInt.intCast_real_norm,hj,normSq_eq_norm_sq,hJ]
  exact_mod_cast hNorm

end z374

namespace z374

open Complex
open scoped ComplexConjugate

theorem z103 {j : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hj : j.norm = (p : ℤ)) : Prime j := by
  have hjN : j.norm.natAbs = p := by rw [hj,𝖃                 ]
  apply irreducible_iff_prime.mp
  refine irreducible_iff.mpr ⟨?_,?_⟩
  · intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hjN] at h1
    exact hp.ne_one h1
  · intro a b hab
    have hEq : a.norm.natAbs*b.norm.natAbs=p := by
      simpa only [hab,Zsqrtd.norm_mul,Ć             ] using hjN
    have haD : a.norm.natAbs ∣ p := ⟨b.norm.natAbs,hEq.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ haD with hOne | hP
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hOne)
    · right
      apply Zsqrtd.norm_eq_one_iff.mp
      rw [hP] at hEq
      exact mul_left_cancel₀ hp.ne_zero (hEq.trans (mul_one p).symm)

theorem z32 {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    ∃ j : GaussianInt, Prime j ∧ j.norm = (p : ℤ) ∧ (j : ℂ) = jacobiSum χ χ ∧
      (jacobiSum χ χ)^2/(p : ℂ) = (j : ℂ)/conj (j : ℂ) := by
  obtain ⟨j,hj,hn⟩ := z131 hχ hψ
  rw [𝓦        ] at hn
  have hp := Fact.out (p := p.Prime)
  refine ⟨j,z103 hp hn,hn,hj,?_⟩
  have hEq : (j : ℂ)*conj (j : ℂ) = (p : ℂ) := by
    rw [𝕗               ,← GaussianInt.intCast_complex_norm,hn,𝒳               ]
  have hj0 : (j : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hEq
    exact hp.ne_zero (by exact_mod_cast hEq.symm)
  rw [← hj,← hEq,pow_two,mul_div_mul_left _ _ hj0]

end z374

namespace z374

open Complex

private noncomputable def z613 {F : Type} [Field F]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) : F →* GaussianInt where
  toFun a := Classical.choose (z237 hχ a)
  map_one' := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_one]
    exact (Classical.choose_spec (z237 hχ 1)).trans (map_one χ)
  map_mul' a b := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_mul,Classical.choose_spec (z237 hχ a),
      Classical.choose_spec (z237 hχ b),
      Classical.choose_spec (z237 hχ (a*b)),map_mul]

private theorem z486 {F : Type} [Field F]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (x : F) :
    ((z613 χ hχ x : GaussianInt) : ℂ) = χ x :=
  Classical.choose_spec (z237 hχ x)

end z374

namespace z374

private theorem z462 {F : Type} [Field F] (χ : MulChar F ℂ)
    (hχ : orderOf χ=4) : z613 χ hχ 0=0 := by
  apply GaussianInt.toComplex_injective
  rw [z486,GaussianInt.toComplex_zero,χ.map_nonunit not_isUnit_zero]

private noncomputable def z472 {F K : Type} [Field F] [Field K]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (ρ : GaussianInt →+* K) : MulChar F K where
  toMonoidHom := ρ.toMonoidHom.comp (z613 χ hχ)
  map_nonunit' x hx := by
    have hz : x=0 := by
      by_contra hn
      exact hx (isUnit_iff_ne_zero.mpr hn)
    subst x
    change ρ (z613 χ hχ 0) = 0
    rw [z462,map_zero]

theorem z292 {F K : Type} [Field F] [Fintype F] [Field K]
    (χ : MulChar F ℂ) (hχ : orderOf χ=4) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) :
    orderOf (z472 χ hχ ρ) = 4 ∧
      jacobiSum (z472 χ hχ ρ) (z472 χ hχ ρ) = ρ j := by
  classical
  let ξ := z472 χ hχ ρ
  have hξ (x : F) : ξ x = ρ (z613 χ hχ x) := rfl
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hξ4 : ξ^4=1 := by
    ext x
    have hLift : (z613 χ hχ (x : F))^4=1 := by
      apply GaussianInt.toComplex_injective
      rw [map_pow,z486,← χ.pow_apply_coe 4 x,hχ4,
        MulChar.one_apply_coe,GaussianInt.toComplex_one]
    rw [ξ.pow_apply_coe 4 x,hξ,← map_pow,hLift,map_one,MulChar.one_apply_coe]
  have hξ2 : ξ^2 ≠ 1 := by
    intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hGen : orderOf (χ (g : F)) = 4 := (z221 χ g hg).trans hχ
    have hSq : χ (g : F)^2 = -1 := by
      apply (sq_eq_one_iff.mp ?_).resolve_left
      · intro hn
        have hDiv := orderOf_dvd_of_pow_eq_one hn
        rw [hGen] at hDiv
        omega
      · rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hGen,pow_orderOf_eq_one]
    have hLiftSq : (z613 χ hχ (g : F))^2 = -1 := by
      apply GaussianInt.toComplex_injective
      rw [map_pow,z486,hSq,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
    have hh := congrArg (fun μ : MulChar F K => μ (g : F)) h
    rw [ξ.pow_apply_coe 2 g,MulChar.one_apply_coe,hξ,← map_pow,hLiftSq,map_neg,map_one] at hh
    exact hK hh
  have hOrd : orderOf ξ = 4 := by
    let : Fact (𝓮         2) := ⟨𝒬            ⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) hξ2 hξ4
  have hJ : j = ∑ x : F, z613 χ hχ x*z613 χ hχ (1-x) := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,map_sum,map_mul,z486] using hj
  refine ⟨hOrd,?_⟩
  change jacobiSum ξ ξ = ρ j
  simp only [jacobiSum,hJ,map_sum,map_mul,hξ]

end z374

namespace z374

open Finset

private theorem z47 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : ZMod p → ZMod 2) (hf : ∀ x, f (1-x)=f x) :
    (∑ x : ZMod p, f x) = f ((2 : ZMod p)⁻¹) := by
  let t := (2 : ZMod p)⁻¹
  have hp := (Fact.out : p.Prime).two_le
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact (𝔍                        (by decide) (by omega))
      ((𝒜                        _ _).mp h)
  have hT : 2*t=1 := mul_inv_cancel₀ h2
  have hInv (x : ZMod p) : 1-(1-x)=x := by ring
  have hFixed (x : ZMod p) (hx : 1-x=x) : x=t := by
    have hx2 : 2*x=1 := by linear_combination -hx
    exact mul_left_cancel₀ h2 (hx2.trans hT.symm)
  have hMem (x : ZMod p) (hx : x ∈ (univ : Finset (ZMod p)).erase t) :
      1-x ∈ (univ : Finset (ZMod p)).erase t := by
    have hne := (mem_erase.mp hx).1
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    apply hne
    linear_combination -h-hT
  have hSum : ∑ x ∈ (univ : Finset (ZMod p)).erase t, f x = 0 := by
    refine sum_involution (fun x _ => 1-x) ?_ ?_ hMem ?_
    · intro x _
      rw [hf,← two_mul,show (2 : ZMod 2)=0 by decide,zero_mul]
    · intro x hx _ he
      exact (mem_erase.mp hx).1 (hFixed _ he)
    · intro x _
      exact hInv x
  rw [← sum_erase_add _ _ (mem_univ t),hSum,zero_add]

theorem z45 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) (j : GaussianInt)
    (hj : (j : ℂ) = jacobiSum χ χ) :
    (j.re : ZMod 2)=1 ∧ (j.im : ZMod 2)=0 := by
  classical
  let u := z613 χ hχ
  let v (x : ZMod p) := u x*u (1-x)
  let t := (2 : ZMod p)⁻¹
  have ht : 1-t=t := by
    have hp := (Fact.out : p.Prime).two_le
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      exact (𝔍                        (by decide) (by omega))
        ((𝒜                        2 p).mp h)
    have h := mul_inv_cancel₀ h2
    change 1-(2 : ZMod p)⁻¹=(2 : ZMod p)⁻¹
    linear_combination -h
  have hJ : j = ∑ x, v x := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,v,u,map_sum,map_mul,z486] using hj
  have hSym (x : ZMod p) : v (1-x)=v x := by
    unfold v
    rw [show 1-(1-x)=x by ring,mul_comm]
  have hT : v t = 1 ∨ v t = -1 := by
    have ht0 : t ≠ 0 := by intro hn; rw [hn,sub_zero] at ht; exact one_ne_zero ht
    have hFour : (χ t)^4 = 1 := by
      rw [← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr ht0)]
    have hTwo : ((χ t)^2)^2=1 := by
      simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hFour
    have hV : (v t : ℂ) = (χ t)^2 := by
      simp only [v,ht,u,GaussianInt.toComplex_mul,z486,pow_two]
    rcases sq_eq_one_iff.mp hTwo with hh | hh
    · exact Or.inl (GaussianInt.toComplex_injective (hV.trans (hh.trans GaussianInt.toComplex_one.symm)))
    · right
      apply GaussianInt.toComplex_injective
      rw [hV,hh,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
  let reHom : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let imHom : GaussianInt →+ ℤ := { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hr : (j.re : ZMod 2) = ((v t).re : ZMod 2) := by
    rw [hJ]
    change ((reHom (∑ x, v x) : ℤ) : ZMod 2) = _
    rw [map_sum,Ś           ]
    exact z47 hp2 _ (fun x => by rw [hSym])
  have hi : (j.im : ZMod 2) = ((v t).im : ZMod 2) := by
    rw [hJ]
    change ((imHom (∑ x, v x) : ℤ) : ZMod 2) = _
    rw [map_sum,Ś           ]
    exact z47 hp2 _ (fun x => by rw [hSym])
  rcases hT with h | h <;> rw [hr,hi,h] <;> decide

end z374

namespace z374

open Finset ZMod

private theorem z219 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    χ^2 = z475 (ZMod p) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  apply (MulChar.eq_iff hg _ _).mpr
  have hG : orderOf (χ (g : ZMod p)) = 4 :=
    (z221 χ g hg).trans hχ
  have hχneg : χ (g : ZMod p)^2 = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left
    · intro h
      have hD := orderOf_dvd_of_pow_eq_one h
      rw [hG] at hD
      omega
    · rw [← pow_mul, show (2 : ℕ)*2=4 by decide, ← hG,pow_orderOf_eq_one]
  have hChar : z475 (ZMod p) ≠ 1 := by
    apply z458
    rwa [ringChar_zmod_n]
  have hQneg : z475 (ZMod p) (g : ZMod p) = -1 := by
    apply (sq_eq_one_iff.mp (z477 g.ne_zero)).resolve_left
    intro h
    apply hChar
    apply (MulChar.eq_iff hg _ _).mpr
    rw [h,MulChar.one_apply_coe]
  rw [χ.pow_apply_coe,hχneg,hQneg]

private theorem z168 {p : ℕ} [Fact p.Prime] (hp : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4) :
    χ (-1) = (legendreSym p 2 : ℂ) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hp2 : p ≠ 2 := by omega
  have hPrim : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, 𝒦                       ,𝔩                 ,𝓦        ]
  have hpRange := (Fact.out : p.Prime).two_le
  have he : (p-1)/2 * 2 = p-1 := by omega
  have he' : (p-1)/2 = 2*((p-1)/4) := by omega
  have hPow : (g : ZMod p)^((p-1)/2) = -1 := by
    have hEq : ((g : ZMod p)^((p-1)/2))^2 = 1 := by
      rw [← pow_mul,he,← hPrim,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
    apply (sq_eq_one_iff.mp hEq).resolve_left
    intro h
    have h' : g^((p-1)/2)=1 := Units.ext h
    have ht := orderOf_dvd_of_pow_eq_one h'
    rw [hPrim] at ht
    exact (𝔍                        (by omega) (by omega)) ht
  have hNeg : χ (g : ZMod p)^2 = -1 := by
    have hEqu := z219 hp2 hχ
    have hh : z475 (ZMod p) (g : ZMod p) ≠ 1 := by
      intro h
      have hN := z458 (F := ZMod p) (by rwa [ringChar_zmod_n])
      apply hN
      exact (MulChar.eq_iff hg _ _).2 (h.trans (MulChar.one_apply_coe g).symm)
    rw [← χ.pow_apply_coe,hEqu, (sq_eq_one_iff.mp (z477 g.ne_zero)).resolve_left hh]
  rw [← hPow,map_pow,he',pow_mul,hNeg,legendreSym.at_two hp2,ZMod.χ₈_nat_eq_if_mod_eight]
  have hOdd : p%2 ≠ 0 := by omega
  rw [if_neg hOdd]
  have hCases : p%8=1 ∨ p%8=5 := by omega
  rcases hCases with h1 | h5
  · have hE : Even ((p-1)/4) := by
      use p/8
      omega
    rw [hE.neg_one_pow]
    norm_num [h1]
  · have hE : Odd ((p-1)/4) := by
      use p/8
      omega
    rw [hE.neg_one_pow]
    norm_num [h5]

end z374

namespace z79

open Finset

private theorem z315 (p r : ℕ) :
    ((r.factorial : ℕ) : ZMod p) = ∏ i ∈ range r, ((i : ZMod p)+1) := by
  rw [Nat.factorial_eq_prod_range_add_one]
  simp only [𝔉            ,𝒹           ,𝓀           ]

private theorem z282 {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) :
    (((m.factorial : ℕ) : ZMod p))^2 = -1 := by
  have hReflect (i : ℕ) (hi : i ∈ range m) :
      (((m+i : ℕ) : ZMod p)+1) = -(((m-1-i : ℕ) : ZMod p)+1) := by
    have hlt := mem_range.mp hi
    have hNat : (m+i)+1+((m-1-i)+1)=p := by omega
    have hh := congrArg (fun x : ℕ => (x : ZMod p)) hNat
    simp only [𝒹           ,𝓀           ,𝓱                ] at hh
    simpa only [𝒹           ] using eq_neg_of_add_eq_zero_left hh
  have hTail : (∏ i ∈ range m, (((m+i : ℕ) : ZMod p)+1)) =
      ((m.factorial : ℕ) : ZMod p) := by
    calc
      _ = ∏ i ∈ range m, ((-1 : ZMod p)*(((m-1-i : ℕ) : ZMod p)+1)) :=
        prod_congr rfl (fun i hi => by rw [hReflect i hi,neg_one_mul])
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range,hm.neg_one_pow,one_mul,
          prod_range_reflect (fun i : ℕ => (i : ZMod p)+1) m,← z315]
  have hDouble : (((2*m).factorial : ℕ) : ZMod p) =
      ((m.factorial : ℕ) : ZMod p)^2 := by
    rw [z315,two_mul,prod_range_add,← z315,
      hTail,pow_two]
  have hWilson := ZMod.wilsons_lemma p
  rw [show p-1=2*m by omega,hDouble] at hWilson
  exact hWilson

theorem z160 {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) :
    (∏ k ∈ range (m-1), ((k : ZMod p)+2)*(1-((k : ZMod p)+2))) = -2 := by
  let U : ZMod p := ∏ k ∈ range (m-1), ((k : ZMod p)+2)*(1-((k : ZMod p)+2))
  let A : ZMod p := ((m.factorial : ℕ) : ZMod p)
  let B : ZMod p := (((m-1).factorial : ℕ) : ZMod p)
  have hA : A^2=-1 := z282 hp hm
  have hM : m-1+1=m := by omega
  have hF : A=(m : ZMod p)*B := by
    have h : m.factorial=m*(m-1).factorial := by
      calc
        m.factorial = (m-1+1).factorial := by rw [hM]
        _ = (m-1+1)*(m-1).factorial := Nat.factorial_succ _
        _ = _ := by rw [hM]
    simpa only [A,B,𝒷           ] using congrArg (fun n : ℕ => (n : ZMod p)) h
  have hP : (∏ k ∈ range (m-1), ((k : ZMod p)+2)) = A := by
    calc
      _ = ∏ k ∈ range ((m-1)+1), ((k : ZMod p)+1) := by
        rw [prod_range_succ']
        simp only [𝒹           ,𝓀           ,𝓢            ,zero_add,mul_one,add_assoc,one_add_one_eq_two]
      _ = _ := by rw [hM,← z315]
  have hmOdd : Odd (m-1) := by
    obtain ⟨t,ht⟩ := hm
    refine ⟨t-1,?_⟩
    omega
  have hU : U=(-1 : ZMod p)*A*B := by
    calc
      U = ∏ k ∈ range (m-1), (-1 : ZMod p)*(((k : ZMod p)+2)*((k : ZMod p)+1)) :=
        prod_congr rfl (fun k _ => by ring)
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range,hmOdd.neg_one_pow,prod_mul_distrib,
          hP,← z315]
        change (-1 : ZMod p)*(A*B)=(-1)*A*B
        ring
  have hUM : U*(m : ZMod p)=1 := by
    calc
      _ = (-1 : ZMod p)*(A*((m : ZMod p)*B)) := by rw [hU]; ring
      _ = _ := by rw [← hF,← pow_two,hA,neg_one_mul,neg_neg]
  have hNegTwo : (-2 : ZMod p)*(m : ZMod p)=1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp
    simp only [𝓱                ,𝒹           ,𝒷           ,𝓀           ,𝔑             ] at h
    linear_combination h
  have hmNe : (m : ZMod p) ≠ 0 := by
    intro h
    exact (𝔍                        hmPos (by omega)) ((𝒜                        m p).mp h)
  exact mul_right_cancel₀ hmNe (hUM.trans hNegTwo.symm)

end z79

namespace z79

open Finset

private theorem z283 {G : Type*} [AddCommMonoid G] {p : ℕ} [Fact p.Prime]
    (f : ZMod p → G) : (∑ x : ZMod p, f x) = ∑ a ∈ range p, f (a : ZMod p) := by
  let e := (Ċ             p).toEquiv
  have hE (a : Fin p) : (a.val : ZMod p) = e a := by
    have hVal : (e a).val=a.val := by
      cases p with
      | zero => exact Fin.elim0 a
      | succ p => rfl
    rw [← hVal,𝒲                    ]
  rw [← Fin.sum_univ_eq_sum_range (fun a : ℕ => f (a : ZMod p)) p]
  exact (𝓸                 e (fun a => f (a.val : ZMod p)) f
    (fun a => congrArg f (hE a))).symm

theorem z327 {G : Type*} [AddCommMonoid G] {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : 0 < m) (f : ZMod p → G)
    (h0 : f 0=0) (hf : ∀ x, f (1-x)=f x) :
    (∑ x : ZMod p, f x) = f ((m : ZMod p)+1)+2 •
      (∑ k ∈ range (m-1), f ((k : ZMod p)+2)) := by
  let F (a : ℕ) := f (a : ZMod p)
  let R := ∑ k ∈ range (m-1), f ((k : ZMod p)+2)
  have h1 : f 1=0 := by simpa [h0] using hf 0
  have hBelow : ∑ i ∈ range (m+1), F i = R := by
    have h : m+1 = 2+(m-1) := by omega
    conv_lhs => rw [h,sum_range_add]
    simp only [sum_range_succ,range_one,sum_singleton,F,𝓢            ,𝓀           ,h0,h1,zero_add]
    unfold R
    apply sum_congr rfl
    intro k _
    rw [𝒹           ,𝔑             ,add_comm]
  have hAbove : ∑ k ∈ range (m-1), F (m+2+k) = R := by
    rw [← sum_range_reflect (fun k => F (m+2+k)) (m-1)]
    apply sum_congr rfl
    intro k hk
    have hBounds := mem_range.mp hk
    have hNat : (m+2+(m-1-1-k))+(k+2)=p+1 := by omega
    have hCast := congrArg (fun a : ℕ => (a : ZMod p)) hNat
    simp only [𝒹           ,𝓀           ,𝔑             ,𝓱                ,zero_add] at hCast
    have hArg : ((m+2+(m-1-1-k) : ℕ) : ZMod p) = 1-((k : ZMod p)+2) := by
      apply eq_sub_of_add_eq
      push_cast
      exact hCast
    change f ((m+2+(m-1-1-k) : ℕ) : ZMod p) = f ((k : ZMod p)+2)
    rw [hArg,hf]
  rw [z283]
  change (∑ x ∈ range p, F x)=_
  have h : p=(m+2)+(m-1) := by omega
  rw [congrArg range h,sum_range_add,hAbove,show m+2=(m+1)+1 by omega,sum_range_succ,hBelow]
  simp only [F,𝒹           ,𝓀           ,two_nsmul,R]
  ac_rfl

end z79

namespace z79

open Finset Complex

private abbrev z644 : GaussianInt := Zsqrtd.sqrtd

private def z583 (z : GaussianInt) : ℤ := if z=(-1 : GaussianInt) then 1 else 0
private def z565 (z : GaussianInt) : ℤ := if z.re=0 then 1 else 0

private theorem z135 (z : GaussianInt) (hz : z^4=1) :
    z=1 ∨ z=-1 ∨ z=z644 ∨ z=-z644 := by
  have hi : z644^2=(-1 : GaussianInt) := by rw [pow_two]; exact Zsqrtd.dmuld
  have hs : (z^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hz
  rcases sq_eq_one_iff.mp hs with h | h
  · rcases sq_eq_one_iff.mp h with hp | hm
    · exact Or.inl hp
    · exact Or.inr (Or.inl hm)
  · have he : (z-z644)*(z+z644)=0 := by
      calc
        _ = z^2-z644^2 := by ring
        _ = _ := by rw [h,hi,sub_self]
    rcases mul_eq_zero.mp he with hp | hm
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hp)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hm)))

private theorem z295 (z : GaussianInt) (hz : z^4=1) :
    z.re=1-2*z583 z-z565 z ∧
      (z^2).re=1-2*z565 z := by
  rcases z135 z hz with h | h | h | h <;> rw [h] <;> decide

private theorem z522 (z : GaussianInt) (hz : z^4=1) :
    (z : ℂ)=(-1 : ℂ)^(z583 z)*I^z.im := by
  have hi : (z644 : ℂ)=I := by
    change ((⟨0,1⟩ : GaussianInt) : ℂ)=I
    rw [GaussianInt.toComplex_def']
    simp
  rcases z135 z hz with h | h | h | h
  · rw [h,GaussianInt.toComplex_one,show z583 (1 : GaussianInt)=0 by decide]
    simp
  · rw [h,GaussianInt.toComplex_neg,GaussianInt.toComplex_one,
      show z583 (-1 : GaussianInt)=1 by decide]
    simp
  · rw [h,hi,show z583 z644=0 by decide]
    simp
  · rw [h,GaussianInt.toComplex_neg,hi,show z583 (-z644)=0 by decide]
    simp [inv_I]

private theorem z262 {ι : Type*} (s : Finset ι) {v : ℂ} (hv : v≠0)
    (f : ι → ℤ) : (∏ i ∈ s, v^(f i))=v^(∑ i ∈ s, f i) := by
  classical
  induction s using 𝓔                   with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ hv]

theorem z201 {ι : Type*} (s : Finset ι) (v : ι → GaussianInt)
    (hV : ∀ i ∈ s, (v i)^4=1) :
    let A := ∑ i ∈ s, (v i).re
    let B := ∑ i ∈ s, (v i).im
    let C := ∑ i ∈ s, ((v i)^2).re
    let d := ∑ i ∈ s, z583 (v i)
    4*d = (s.card : ℤ)+C-2*A ∧
      (∏ i ∈ s, (v i : ℂ))=(-1 : ℂ)^d*I^B := by
  intro A B C d
  let j := ∑ i ∈ s, z565 (v i)
  have hA : A=(s.card : ℤ)-2*d-j := by
    calc
      A = ∑ i ∈ s, (1-2*z583 (v i)-z565 (v i)) :=
        sum_congr rfl fun i hi => (z295 (v i) (hV i hi)).1
      _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,d,j]
  have hC : C=(s.card : ℤ)-2*j := by
    calc
      C = ∑ i ∈ s, (1-2*z565 (v i)) :=
        sum_congr rfl fun i hi => (z295 (v i) (hV i hi)).2
      _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,j]
  refine ⟨by omega,?_⟩
  calc
    _ = ∏ i ∈ s, ((-1 : ℂ)^(z583 (v i))*I^(v i).im) :=
      prod_congr rfl fun i hi => z522 (v i) (hV i hi)
    _ = _ := by
      rw [prod_mul_distrib,z262 _ (by norm_num : (-1 : ℂ) ≠ 0),
        z262 _ I_ne_zero]

end z79

namespace z79

private theorem z373 (x : ℤ) : x^2 ≡ (x%8)^2 [ZMOD 16] := by
  apply Ń.mpr                
  refine ⟨-((x/8)*(x%8+4*(x/8))),?_⟩
  have he : x = x%8+8*(x/8) := by omega
  conv_lhs => enter [2,1]; rw [he]
  ring

theorem z204 (a b m ε d : ℤ)
    (hb : Even b) (hm : Even m)
    (hε : ε = if m%4=0 then 1 else -1)
    (hNorm : a^2+b^2=2*m+1) (hCount : 4*d=m-2-a+ε) :
    Even d ∧ a%4=3 ∧ b%4=m%4 := by
  obtain ⟨b₀,hb₀⟩ := hb
  obtain ⟨m₀,hm₀⟩ := hm
  have hAr : a%8=3 ∨ a%8=7 := by
    by_cases h0 : m%4=0
    · rw [if_pos h0] at hε
      omega
    · rw [if_neg h0] at hε
      omega
  have hBr : b%8=0 ∨ b%8=2 ∨ b%8=4 ∨ b%8=6 := by omega
  have hMr : m%8=0 ∨ m%8=2 ∨ m%8=4 ∨ m%8=6 := by omega
  have hN := (z373 a).add (z373 b)
  rw [hNorm] at hN
  have hTm : (2*m+1) ≡ (2*(m%8)+1) [ZMOD 16] := by
    apply Ń.mpr                
    refine ⟨-(m/8),?_⟩
    omega
  have hMod := hN.symm.trans hTm
  change (((a%8)^2+(b%8)^2)%16)=(2*(m%8)+1)%16 at hMod
  have hε' : ε=if (m%8)%4=0 then 1 else -1 := by
    rw [hε,show (m%8)%4=m%4 by omega]
  have ha4 : a%4=3 := by omega
  suffices H : d=d/2+d/2 ∧ b%4=m%4 from ⟨⟨d/2,H.1⟩,ha4,H.2⟩
  rcases hAr with ha | ha <;> rcases hBr with hb | hb | hb | hb <;>
    rcases hMr with hm | hm | hm | hm <;>
    norm_num [ha,hb,hm] at hMod <;> norm_num [hm] at hε' <;> omega

theorem z184 (a b m ε d : ℤ)
    (hb : Even b) (hm : Even m)
    (hε : ε = if m%4=0 then 1 else -1)
    (hNorm : a^2+b^2=2*m+1) (hCount : 4*d=m-2-a+ε) :
    Even d := (z204 a b m ε d hb hm hε hNorm hCount).1

end z79

namespace z374

open Finset Complex z79

private theorem z218 {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ=4) {x : F} (hx : IsUnit x) :
    (z613 χ hχ x)^4=1 := by
  apply GaussianInt.toComplex_injective
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  rw [map_pow,z486,← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),hχ4,
    MulChar.one_apply hx,GaussianInt.toComplex_one]

theorem z146 {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) :
    let ε := (z613 χ hχ (-1 : ZMod p)).re
    χ (2 : ZMod p)= (ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2) ∧
      (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im := by
  classical
  let u := z613 χ hχ
  let v (x : ZMod p) := u x*u (1-x)
  let t : ZMod p := (m : ZMod p)+1
  let ε := (u (-1 : ZMod p)).re
  let S := range (m-1)
  let X (k : ℕ) : ZMod p := (k : ZMod p)+2
  let A := ∑ k ∈ S, (v (X k)).re
  let B := ∑ k ∈ S, (v (X k)).im
  let C := ∑ k ∈ S, ((v (X k))^2).re
  let d := ∑ k ∈ S, z583 (v (X k))
  let reHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let imHom : GaussianInt →+ ℤ :=
    { toFun := Zsqrtd.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hV (x : ZMod p) : (v x : ℂ)=χ x*χ (1-x) := by
    simp only [v,u,GaussianInt.toComplex_mul,z486]
  have hv0 : v 0=0 := by
    simp [v,u,z462]
  have hvSym (x : ZMod p) : v (1-x)=v x := by
    unfold v
    rw [show 1-(1-x)=x by ring,mul_comm]
  have hPrime2 : p ≠ 2 := by omega
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχqSq : (χ^2)^2=1 := by rwa [← pow_mul]
  have hχqNe : χ^2≠1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hd
    omega
  have hχnegSq : (χ (-1 : ZMod p))^2=1 := by rw [← map_pow,neg_one_sq,map_one]
  have hχtwo : (χ (2 : ZMod p))^2=χ (-1 : ZMod p) := by
    rw [← χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),z219 hPrime2 hχ,
      z515,z168 hp1 hχ,legendreSym]
    push_cast
    rfl
  have ht2 : (2 : ZMod p)*t=1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hp
    simp only [𝓱                ,𝒹           ,𝒷           ,𝓀           ,𝔑             ] at hh
    dsimp only [t]
    linear_combination -hh
  have ht : 1-t=t := by linear_combination -ht2
  have htV : v t=u (-1) := by
    apply GaussianInt.toComplex_injective
    rw [hV,ht,← pow_two,z486]
    have h := congrArg (fun z : ℂ => z^2) (show χ t*χ (2 : ZMod p)=1 by
      rw [← map_mul,mul_comm,ht2,map_one])
    simp only [mul_pow,one_pow,hχtwo] at h
    rw [pow_two] at hχnegSq
    exact mul_right_cancel₀ (show χ (-1 : ZMod p) ≠ 0 from
      fun hz => by rw [hz,zero_mul] at hχnegSq; exact zero_ne_one hχnegSq)
      (h.trans hχnegSq.symm)
  have hε : χ (-1 : ZMod p) = (ε : ℂ) := by
    rcases sq_eq_one_iff.mp hχnegSq with h | h
    · have hu : u (-1)=1 := GaussianInt.toComplex_injective
        ((z486 χ hχ _).trans (h.trans GaussianInt.toComplex_one.symm))
      rw [h,show ε=1 from by dsimp only [ε]; rw [hu]; rfl,𝕏           ]
    · have hu : u (-1)=-1 := by
        apply GaussianInt.toComplex_injective
        rw [z486,h,GaussianInt.toComplex_neg,GaussianInt.toComplex_one]
      rw [h,show ε=-1 from by dsimp only [ε]; rw [hu]; rfl,𝔧           ,𝕏           ]
  have htIm : (v t).im=0 := by
    rw [htV]
    have hc : ((u (-1) : GaussianInt) : ℂ) = (ε : ℂ) := (z486 χ hχ _).trans hε
    have hh := congrArg ğ          hc
    simpa only [← GaussianInt.intCast_im,Complex.intCast_im,Int.cast_eq_zero] using hh
  have htSq : (v t)^2=1 := by
    apply GaussianInt.toComplex_injective
    rw [map_pow,htV,z486,hχnegSq,GaussianInt.toComplex_one]

  have hJ : j = ∑ x, v x := by
    apply GaussianInt.toComplex_injective
    simpa only [jacobiSum,map_sum,hV] using hj
  have hPair := z327 hp hmPos v hv0 hvSym
  change (∑ x, v x)=v t+2 • ∑ k ∈ S, v (X k) at hPair
  have hRe : j.re=ε+2*A := by
    have h := congrArg reHom (hJ.trans hPair)
    simp only [map_add,map_nsmul,map_sum] at h
    change j.re = (v t).re+2 • A at h
    rw [htV,two_nsmul] at h
    change j.re = ε+(A+A) at h
    omega
  have hIm : j.im=2*B := by
    have h := congrArg imHom (hJ.trans hPair)
    simp only [map_add,map_nsmul,map_sum] at h
    change j.im = (v t).im+2 • B at h
    rw [htIm,zero_add,two_nsmul] at h
    omega

  have hQuadJ : (∑ x, (v x)^2) = (-1 : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    have hInv : (χ^2)⁻¹=χ^2 := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
    have hQ := jacobiSum_nontrivial_inv hχqNe
    rw [hInv,χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),hχnegSq] at hQ
    simpa only [jacobiSum,χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),
      map_sum,map_pow,hV,mul_pow,GaussianInt.toComplex_neg,GaussianInt.toComplex_one] using hQ
  have hQuadPair := z327 hp hmPos (fun x => (v x)^2)
    (by rw [hv0,zero_pow (by decide : (2 : ℕ) ≠ 0)]) (fun x => by rw [hvSym])
  change (∑ x, (v x)^2)=(v t)^2+2 • ∑ k ∈ S, (v (X k))^2 at hQuadPair
  have hC : C=-1 := by
    have h := congrArg reHom (hQuadJ.symm.trans hQuadPair)
    rw [htSq,map_add,map_nsmul,map_sum,two_nsmul] at h
    change (-1 : ℤ)=1+(C+C) at h
    omega

  have hRoot (k : ℕ) (hk : k ∈ S) : (v (X k))^4=1 := by
    have hk' : k < m-1 := mem_range.mp hk
    have hN (a : ℕ) (ha : 0 < a) (hb : a < p) : (a : ZMod p) ≠ 0 :=
      fun h => (𝔍                        ha hb) ((𝒜                        a p).mp h)
    have hX : X k ≠ 0 := by
      simpa only [X,𝒹           ,𝔑             ] using hN (k+2) (by omega) (by omega)
    have hY : 1-X k ≠ 0 := by
      have hh : 1-X k = -((k+1 : ℕ) : ZMod p) := by unfold X; push_cast; ring
      rw [hh]
      exact neg_ne_zero.mpr (hN (k+1) (by omega) (by omega))
    unfold v u
    rw [mul_pow,z218 hχ (isUnit_iff_ne_zero.mpr hX),
      z218 hχ (isUnit_iff_ne_zero.mpr hY),one_mul]
  have hCounts := z201 S (fun k => v (X k)) hRoot
  change 4*d=(S.card : ℤ)+C-2*A ∧
    (∏ k ∈ S, (v (X k) : ℂ))=(-1 : ℂ)^d*I^B at hCounts
  have hDq : d = ((m : ℤ)-2-j.re+ε)/4 := by
    have hd := hCounts.1
    simp only [S,card_range,Ō               (show 1 ≤ m by omega),ō              ] at hd
    omega
  have hBq : B=j.im/2 := by omega
  have hProd : (∏ k ∈ S, (v (X k) : ℂ)) = χ (-2 : ZMod p) := by
    simp_rw [hV,← map_mul]
    rw [← map_prod]
    exact congrArg χ (z160 hp hm hmPos)
  have hP := hProd.symm.trans hCounts.2
  rw [show (-2 : ZMod p)=(-1)*2 by ring,map_mul,hε] at hP
  change (χ (2 : ZMod p)=(ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2)) ∧
    (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im
  refine ⟨?_,⟨d,?_⟩,⟨B,?_⟩⟩
  · rw [← hDq,← hBq,mul_assoc,← hP,← mul_assoc,← pow_two,← hε,hχnegSq,one_mul]
  · have hd := hCounts.1
    simp only [S,card_range,Ō               (show 1 ≤ m by omega),ō              ] at hd
    omega
  · omega

end z374

namespace z374

open Complex z79

private theorem z61 {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) :
    (z613 χ hχ (-1 : ZMod p)).re =
      if (m : ℤ)%4=0 then 1 else -1 := by
  let ε := (z613 χ hχ (-1 : ZMod p)).re
  have hp2 : p≠2 := by omega
  have hc := (z486 χ hχ (-1 : ZMod p)).trans (z168 hp1 hχ)
  have hre : ε = legendreSym p 2 := by
    have hh := congrArg 𝔄          hc
    simp only [← GaussianInt.intCast_re,𝕌                 ] at hh
    change (ε : ℝ) = (legendreSym p 2 : ℝ) at hh
    exact_mod_cast hh
  change ε = _
  rw [hre,legendreSym.at_two hp2,ZMod.χ₈_nat_eq_if_mod_eight]
  have hpOdd : p%2≠0 := by omega
  rw [if_neg hpOdd]
  obtain ⟨k,hk⟩ := hm
  by_cases h0 : (m : ℤ)%4=0
  · have he : p%8=1 := by omega
    simp [h0,he]
  · have he : p%8=5 := by omega
    simp [h0,he]

theorem z179 {p m : ℕ} [Fact p.Prime]
    (hp : p=2*m+1) (hm : Even m) (hmPos : 0 < m) (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (2 : ZMod p)=
      ((((if (m : ℤ)%4=0 then 1 else -1) : ℤ) : ℂ))*I^(j.im/2) := by
  have h := z146 hp hm hmPos hp1 hχ j hj
  let ε := (z613 χ hχ (-1 : ZMod p)).re
  change (χ (2 : ZMod p)= (ε : ℂ)*(-1 : ℂ)^(((m : ℤ)-2-j.re+ε)/4)*I^(j.im/2)) ∧
      (4 : ℤ) ∣ (m : ℤ)-2-j.re+ε ∧ Even j.im at h
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 := z61 hp hm hp1 hχ
  have hEvenM : Even ((m : ℕ) : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hEvenD := z184 j.re j.im m ε d h.2.2 hEvenM hε hNorm hd.symm
  have hdEq : ((m : ℤ)-2-j.re+ε)/4=d := by omega
  have hSign : (-1 : ℂ)^d=1 := hEvenD.neg_one_zpow
  rw [h.1,hdEq,hSign,mul_one,hε]

end z374

namespace z79

open Complex

private abbrev z459 := QuadraticAlgebra (ZMod 8) (-1) 0
private abbrev z669 := WithZero (Multiplicative (ZMod 4))

private def z453 (z : z459) : ZMod 8 :=
  if z.re.val%2=1 then
    if (z.re+z.im).val%4=1 then z.im else -z.im
  else
    if (z.im-z.re).val%4=1 then -z.re else z.re

private def twoCode (z : z459) : z669 :=
  if z.re.val%2=z.im.val%2 then 0
  else ↑(Multiplicative.ofAdd (-( ((z453 z).val/2 : ℕ) : ZMod 4)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem z229 :
    ∀ a b c d : ZMod 8, twoCode ((⟨a,b⟩ : z459)*⟨c,d⟩) =
      twoCode ⟨a,b⟩ * twoCode ⟨c,d⟩ := by decide

private theorem z623 (z w : z459) : twoCode (z*w)=twoCode z*twoCode w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  exact z229 a b c d

private theorem z82 :
    ∀ a b : ZMod 8, a.val%2 ≠ b.val%2 →
      ((⟨a,b⟩ : z459).norm.val).Coprime 8 := by decide

private theorem z523 (z : z459) (hz : ¬ IsUnit z) : twoCode z=0 := by
  unfold twoCode
  split
  · rfl
  · next h =>
    exfalso
    apply hz
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    have hN := z82 z.re z.im h
    rw [← 𝒲                     (z.norm)]
    exact (𝔐                       _ _).mpr hN

private noncomputable def z413 : z669 →*₀ ℂ :=
  WithZero.lift' (AddChar.zmodChar 4 (show I^4=1 by rw [show (4 : ℕ)=2*2 by decide,pow_mul,I_sq,neg_one_sq])).toMonoidHom

noncomputable def z308 : MulChar z459 ℂ where
  toFun z := z413 (twoCode z)
  map_one' := by rw [show twoCode (1 : z459)=1 by decide,map_one]
  map_mul' z w := by rw [z623,map_mul]
  map_nonunit' z hz := by rw [z523 z hz,map_zero]

end z79

namespace z79

open Complex

private theorem z632 : I^4=1 := by
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,I_sq,neg_one_sq]

private theorem z497 (n : ℤ) : I^n=I^(n%4) := by
  have hEq : n=4*(n/4)+n%4 := by omega
  conv_lhs => rw [hEq]
  rw [zpow_add₀ I_ne_zero,zpow_mul,show I^(4 : ℤ)=1 by exact z632,one_zpow,one_mul]

private theorem z366 :
    ∀ a b : ZMod 8, a.val%4=3 → b.val%2=0 →
      twoCode (⟨a,b⟩ : z459) =
        ↑(Multiplicative.ofAdd (((b.val/2+(if b.val%4=0 then 0 else 2) : ℕ) : ZMod 4))) := by
  decide

private theorem z118 (b : ℤ) :
    I^(b/2) = I^((b : ZMod 8).val/2) := by
  rw [z497,← zpow_natCast]
  congr 1
  rw [Int.natCast_ediv,𝕝               ]
  omega

theorem z11 (a b m : ℤ)
    (ha : a%4=3) (hb : Even b) (hbm : b%4=m%4) :
    z308 (⟨(a : ZMod 8),(b : ZMod 8)⟩ : z459) =
      (((if m%4=0 then 1 else -1) : ℤ) : ℂ)*I^(b/2) := by
  have haV : (a : ZMod 8).val%4=3 := by
    have h := 𝕝                (n := 8) a
    omega
  have hbV : (b : ZMod 8).val%2=0 := by
    obtain ⟨c,hc⟩ := hb
    have h := 𝕝                (n := 8) b
    omega
  have hd : (b : ZMod 8).val%4 = 0 ↔ m%4=0 := by
    have h := 𝕝                (n := 8) b
    omega
  rw [z118]
  change z413 (twoCode ⟨(a : ZMod 8),(b : ZMod 8)⟩)=_
  rw [z366 _ _ haV hbV]
  let k := (b : ZMod 8).val/2+(if (b : ZMod 8).val%4=0 then 0 else 2)
  change AddChar.zmodChar 4 z632 (k : ZMod 4) = _
  rw [AddChar.zmodChar_apply']
  by_cases h : m%4=0
  · have h' := hd.mpr h
    simp [k,h,h']
  · have h' : ¬ (b : ZMod 8).val%4=0 := fun hh => h (hd.mp hh)
    simp only [k,h,h',if_false,pow_add,I_sq,𝔧           ,𝕏           ]
    ring

end z79

namespace z79

open Complex

theorem z93 : z308 (-1 : z459) = 1 := by
  change z413 (twoCode (-1 : z459)) = 1
  rw [show twoCode (-1 : z459) = 1 by decide, map_one]

theorem z71 :
    z308 (⟨0,1⟩ : z459) = 1 := by
  change z413 (twoCode ⟨0,1⟩) = 1
  rw [show twoCode (⟨0,1⟩ : z459) = 1 by decide, map_one]

theorem z97 :
    z308 (⟨1,2⟩ : z459) = I := by
  change z413 (twoCode ⟨1,2⟩) = I
  rw [show twoCode (⟨1,2⟩ : z459) = ↑(Multiplicative.ofAdd (1 : ZMod 4)) by decide]
  exact pow_one I

end z79

namespace z374

open Complex z79

theorem z217 {p : ℕ} [Fact p.Prime] (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (2 : ZMod p) = z308
      (⟨(j.re : ZMod 8), (j.im : ZMod 8)⟩ : QuadraticAlgebra (ZMod 8) (-1) 0) := by
  let m := (p-1)/2
  have hPrime := Fact.out (p := p.Prime)
  have hp : p=2*m+1 := by dsimp [m]; omega
  have hm : Even m := by use m/2; omega
  have hmPos : 0 < m := by have := hPrime.two_le; dsimp [m]; omega
  have h := z146 hp hm hmPos hp1 hχ j hj
  let ε := (z613 χ hχ (-1 : ZMod p)).re
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 :=
    z61 hp hm hp1 hχ
  have hEvenM : Even (m : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hCoords := z204 j.re j.im m ε d
    h.2.2 hEvenM hε hNorm hd.symm
  rw [z179 hp hm hmPos hp1 hχ j hj hN,
    z11 j.re j.im m hCoords.2.1 h.2.2 hCoords.2.2]

end z374

namespace z374

open Complex z79

theorem z114 {p : ℕ} [Fact p.Prime] (hp1 : p%4=1)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    χ (-1 : ZMod p) = (z308
      (⟨(j.re : ZMod 8), (j.im : ZMod 8)⟩ : QuadraticAlgebra (ZMod 8) (-1) 0))^2 := by
  let m := (p-1)/2
  have hPrime := Fact.out (p := p.Prime)
  have hp : p=2*m+1 := by dsimp [m]; omega
  have hm : Even m := by use m/2; omega
  have hmPos : 0 < m := by have := hPrime.two_le; dsimp [m]; omega
  have h := z146 hp hm hmPos hp1 hχ j hj
  let ε := (z613 χ hχ (-1 : ZMod p)).re
  have hε : ε = if (m : ℤ)%4=0 then 1 else -1 :=
    z61 hp hm hp1 hχ
  have hEvenM : Even (m : ℤ) := by exact_mod_cast hm
  have hNorm : j.re^2+j.im^2=2*(m : ℤ)+1 := by
    have hh : (j.norm : ℤ)=2*(m : ℤ)+1 := by rw [hN,hp]; push_cast; ring
    rw [Zsqrtd.norm_def] at hh
    linear_combination hh
  obtain ⟨d,hd⟩ := h.2.1
  have hCoords := z204 j.re j.im m ε d
    h.2.2 hEvenM hε hNorm hd.symm
  have hSign : χ (-1 : ZMod p) = (ε : ℂ) := by
    have h := z168 hp1 hχ
    have hr := congrArg 𝔄          h
    have hLift := congrArg 𝔄          (z486 χ hχ (-1 : ZMod p))
    simp only [← GaussianInt.intCast_re, 𝕌                 ] at hLift
    rw [h, ← ĉ                     ]
    congr 1
    simpa [ε] using hr.symm.trans hLift.symm
  have hB : (2 : ℤ)*(j.im/2)=j.im := by obtain ⟨k,hk⟩ := h.2.2; omega
  have hε2 : (ε : ℂ)^2=1 := by rw [hε]; split <;> norm_num
  rw [← z217 hp1 hχ j hj hN, z179 hp hm hmPos hp1 hχ j hj hN,
    hSign, ←hε, mul_pow, hε2, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm (j.im/2)]
  change (ε : ℂ)=I^((2 : ℤ)*(j.im/2))
  rw [hB]
  have hb4 : j.im%4 = if (m : ℤ)%4=0 then 0 else 2 := by
    rw [hCoords.2.2]
    obtain ⟨k,hk⟩ := hEvenM
    split <;> omega
  rw [z497, hb4, hε]
  split <;> norm_num [I_sq]

end z374

namespace z79

open MulChar AddChar

private theorem z596 {F K : Type} [Field F] [Fintype F] [Field K]
    {χ : MulChar F K} (hχ : orderOf χ = 4) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    (gaussSum χ ψ)^4 = (𝒢            F : K)*(jacobiSum χ χ)^2 := by
  have h₂ : χ^2 ≠ 1 := by
    intro h
    have hh := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hh
    omega
  have hQuad : (χ^2).IsQuadratic := by
    apply MulChar.isQuadratic_iff_sq_eq_one.mpr
    rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hχ,pow_orderOf_eq_one]
  have hAtNeg : (χ^2) (-1)=1 := by
    rw [χ.pow_apply' (by decide : (2 : ℕ) ≠ 0),← map_pow,neg_one_sq,map_one]
  have hG := gaussSum_sq h₂ hQuad hψ
  rw [hAtNeg,one_mul] at hG
  have hJ := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by simpa only [pow_two] using h₂) ψ
  rw [← pow_two,← pow_two] at hJ
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,← hJ,mul_pow,hG]

theorem z427 {F K : Type} [Field F] [Fintype F] [Field K]
    {q n : ℕ} [Fact q.Prime] [CharP K q] (hq : q = 4*n+1)
    (hqU : IsUnit (q : F)) (hF : (𝒢            F : K) ≠ 0)
    {χ : MulChar F K} (hχ : orderOf χ = 4)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    χ (q : F)*((𝒢            F : K)*(jacobiSum χ χ)^2)^n = 1 := by
  let G := gaussSum χ ψ
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχq : χ^q=χ := by rw [hq,pow_succ,pow_mul,hχ4,one_pow,one_mul]
  have hGq : G^q = gaussSum χ (ψ.mulShift hqU.unit) := by
    dsimp only [G]
    rw [gaussSum_frob,hχq,pow_mulShift,hqU.unit_spec]
  have h := gaussSum_mulShift χ ψ hqU.unit
  rw [← hGq,hqU.unit_spec] at h
  change χ (q : F)*G^q = G at h
  have hGq' : G^q = (((𝒢            F : K)*(jacobiSum χ χ)^2)^n)*G := by
    rw [hq,pow_succ,pow_mul,show G^4 = _ from z596 hχ hψ]
  rw [hGq'] at h
  have hp : χ (q : F)*(((𝒢            F : K)*(jacobiSum χ χ)^2)^n)*G = 1*G := by
    rw [mul_assoc,h,one_mul]
  apply mul_right_cancel₀ ?_ hp
  apply gaussSum_ne_zero_of_nontrivial hF _ hψ
  intro hn
  simp [hn] at hχ

theorem z339 {F K : Type} [Field F] [Fintype F] [Field K]
    {q n : ℕ} [Fact q.Prime] [CharP K q] (hq : q+1 = 4*n)
    (hqU : IsUnit (q : F))
    {χ : MulChar F K} (hχ : orderOf χ = 4)
    {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    ((𝒢            F : K)*(jacobiSum χ χ)^2)^n =
      χ (q : F)*χ (-1)*(𝒢            F : K) := by
  let G := gaussSum χ ψ
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  have hχq : χ^q=χ⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ',hq,pow_mul,hχ4,one_pow]
  have hχ3 : χ^3=χ⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rwa [← pow_succ']
  have hGq : G^q = χ (q : F)*gaussSum (χ^3) ψ := by
    dsimp only [G]
    rw [gaussSum_frob,hχq,pow_mulShift,← hqU.unit_spec,gaussSum_mulShift_eq,inv_inv,← hχ3]
  have hNon : χ ≠ 1 := by
    intro hn
    simp [hn] at hχ
  have hProd := gaussSum_mul_gaussSum_pow_orderOf_sub_one hNon hψ
  rw [hχ,show (4 : ℕ)-1=3 by decide] at hProd
  change G*gaussSum (χ^3) ψ = χ (-1)*(𝒢            F : K) at hProd
  calc
    _ = (G^4)^n := by rw [show G^4 = _ from z596 hχ hψ]
    _ = G^q*G := by rw [← pow_mul,← hq,pow_succ]
    _ = χ (q : F)*(G*gaussSum (χ^3) ψ) := by rw [hGq]; ring
    _ = _ := by rw [hProd]; ring

end z79

namespace z374

open z79

theorem z56 {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K] [CharP K q]
    (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1)
    (hQ : IsUnit (q : ZMod p)) (hP : (p : K) ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive)
    (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) (hN : j.norm = (p : ℤ)) :
    let A := (ρ j*ρ (star j))*(ρ j)^2
    (∀ n : ℕ, q=4*n+1 → ρ (z613 χ hχ (q : ZMod p))*A^n=1) ∧
    (∀ n : ℕ, q+1=4*n →
      A^n = ρ (z613 χ hχ (-(q : ZMod p)))*(ρ j*ρ (star j))) := by
  let A := (ρ j*ρ (star j))*(ρ j)^2
  let ξ := z472 χ hχ ρ
  have hData := z292 χ hχ ρ hK j hj
  change orderOf ξ=4 ∧ jacobiSum ξ ξ=ρ j at hData
  have hF : (𝒢            (ZMod p) : K) ≠ 0 := by simpa only [𝓦        ] using hP
  have hNorm : (𝒢            (ZMod p) : K) = ρ j*ρ (star j) := by
    have h := congrArg ρ (Zsqrtd.norm_eq_mul_conj j)
    simpa only [hN,𝒳               ,map_natCast,map_mul,𝓦        ] using h
  refine ⟨?_,?_⟩
  · intro n hn
    have h := z427 hn hQ hF hData.1 hψ
    rw [hNorm,hData.2] at h
    exact h
  · intro n hn
    have h := z339 hn hQ hData.1 hψ
    have hMul : ξ (q : ZMod p)*ξ (-1)=ξ (-(q : ZMod p)) := by rw [← map_mul,mul_neg_one]
    rw [hNorm,hData.2,hMul] at h
    exact h

end z374

namespace z374

private theorem z284 {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (ρ : R →+* K) (hK : (-1 : K) ≠ 1) {u v : R}
    (hu : u^4=1) (hv : v^4=1) (he : ρ u=ρ v) : u=v := by
  let w := u*v^3
  have hw : w^4=1 := by
    unfold w
    rw [mul_pow,hu,one_mul,← pow_mul,pow_mul v 4 3,hv,one_pow]
  have hwMap : ρ w=1 := by
    have hvMap : (ρ v)^4=1 := by rw [← map_pow,hv,map_one]
    rw [show w=u*v^3 from rfl,map_mul,map_pow,he,← pow_succ',hvMap]
  have hh : (w^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hw
  have hp : w^2=1 := (sq_eq_one_iff.mp hh).resolve_right (by
    intro h
    have hR := congrArg ρ h
    rw [map_pow,hwMap,one_pow,map_neg,map_one] at hR
    exact hK hR.symm)
  have hw1 : w=1 := (sq_eq_one_iff.mp hp).resolve_right (by
    intro h
    rw [h,map_neg,map_one] at hwMap
    exact hK hwMap)
  have hvTerm : v^3*v=1 := by rwa [← pow_succ]
  calc
    u = u*(v^3*v) := by rw [hvTerm,mul_one]
    _ = w*v := by dsimp only [w]; ring
    _ = _ := by rw [hw1,one_mul]

private theorem z325 {F : Type} [Field F] {χ : MulChar F ℂ}
    (hχ : orderOf χ=4) {x : F} (hx : IsUnit x) :
    (z613 χ hχ x)^4=1 := by
  apply GaussianInt.toComplex_injective
  have hχ4 : χ^4=1 := by rw [← hχ,pow_orderOf_eq_one]
  rw [map_pow,z486,← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),hχ4,
    MulChar.one_apply hx,GaussianInt.toComplex_one]

end z374

namespace z374

private theorem z234 {K : Type} [Field K] {q n : ℕ}
    [Fact q.Prime] [CharP K q] (hq : q+1=4*n) (ρ : GaussianInt →+* K) (j : GaussianInt) :
    ρ (star j) = (ρ j)^q := by
  let i : GaussianInt := Zsqrtd.sqrtd
  let t := ρ i
  have hSq : t^2=(-1 : K) := by
    have h : ρ i*ρ i = ρ ((-1 : ℤ) : GaussianInt) := by
      rw [← map_mul,show i*i=((-1 : ℤ) : GaussianInt) from Zsqrtd.dmuld]
    rw [map_intCast,𝔧           ,𝕏           ] at h
    simpa only [t,pow_two] using h
  have hFour : t^4=1 := by
    rw [show (4 : ℕ)=2*2 by decide,pow_mul,hSq,neg_one_sq]
  have hq' : q=4*(n-1)+3 := by omega
  have htq : t^q=-t := by
    rw [hq',pow_add,pow_mul,hFour,one_pow,one_mul,show (3 : ℕ)=2+1 by decide,
      pow_succ,hSq,neg_one_mul]
  have hDec (a : GaussianInt) :
      ρ a = (a.re : K)+t*(a.im : K) := by
    obtain ⟨x,y⟩ := a
    conv_lhs => rw [Zsqrtd.decompose,map_add,map_mul,map_intCast,map_intCast]
  have hCast (b : ℤ) : ((b : ℤ) : K)^q = (b : K) := by
    rw [← frobenius_def,map_intCast]
  rw [hDec (star j),hDec j,Zsqrtd.re_star,Zsqrtd.im_star,𝔧           ]
  rw [← frobenius_def,map_add,map_mul]
  have hF : frobenius K q t = -t := htq
  rw [hF,show frobenius K q (j.re : K) = (j.re : K) from hCast _,
    show frobenius K q (j.im : K) = (j.im : K) from hCast _]
  ring

theorem z180 {p q n : ℕ}
    [Fact p.Prime] [Fact q.Prime] {K : Type} [Field K] [CharP K q]
    (hq : q+1=4*n) (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1)
    (hQ : IsUnit (q : ZMod p)) (hP : (p : K) ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4)
    {ψ : AddChar (ZMod p) K} (hψ : ψ.IsPrimitive)
    (j : GaussianInt) (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    ρ (z613 χ hχ (-(q : ZMod p))) = (ρ j)^((q-1)*n) := by
  have h := (z56 ρ hK hQ hP hχ hψ j hj hN).2 n hq
  have hNJ : ρ j*ρ (star j) = (ρ j)^(q+1) := by
    rw [z234 hq ρ j,pow_succ']
  rw [hNJ,← pow_add,← pow_mul] at h
  have hExp : (q+1+2)*n = (q-1)*n+(q+1) := by
    have hqPos : 1 ≤ q := (Fact.out : q.Prime).pos
    have he : q+1+2=(q-1)+4 := by omega
    rw [he,Nat.add_mul,← hq]
  have hNorm : (p : K)=(ρ j)^(q+1) := by
    have hp := congrArg ρ (Zsqrtd.norm_eq_mul_conj j)
    simpa only [hN,𝒳               ,map_natCast,map_mul,z234 hq ρ j,
      ← pow_succ'] using hp
  have hz : (ρ j)^(q+1) ≠ 0 := hNorm ▸ hP
  rw [hExp,pow_add] at h
  exact (mul_right_cancel₀ hz h).symm

end z374

namespace z374

private def z425 {K : Type} [Field K] (ρ : GaussianInt →+* K) :
    rootsOfUnity 4 GaussianInt →* rootsOfUnity 4 K where
  toFun z := ⟨Units.map ρ z.val,by
    apply (mem_rootsOfUnity' 4 _).mpr
    change (ρ (z.val : GaussianInt))^4=1
    rw [← map_pow,(mem_rootsOfUnity' 4 z.val).mp z.property,map_one]⟩
  map_one' := Subtype.ext (map_one (Units.map ρ.toMonoidHom))
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul (Units.map ρ.toMonoidHom) a.val b.val

private theorem z275 {K : Type} [Field K] (ρ : GaussianInt →+* K)
    (z : rootsOfUnity 4 GaussianInt) :
    ((z425 ρ z).val : K) = ρ (z.val : GaussianInt) := by
  change ((Units.map ρ.toMonoidHom z.val : Kˣ) : K) = _
  rw [Units.coe_map]
  rfl

theorem z120 {K : Type} [Field K] (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : 𝔨                  (z425 ρ) := by
  constructor
  · intro u v h
    apply rootsOfUnity.coe_injective
    have he := congrArg (fun z : rootsOfUnity 4 K => (z.val : K)) h
    rw [z275,z275] at he
    exact z284 ρ hK
      ((mem_rootsOfUnity' 4 u.val).mp u.property) ((mem_rootsOfUnity' 4 v.val).mp v.property) he
  · intro u
    let z : K := u.val
    let i : GaussianInt := Zsqrtd.sqrtd
    have hi : i^2=(-1 : GaussianInt) := by
      rw [pow_two]
      exact Zsqrtd.dmuld
    have hI : (ρ i)^2=(-1 : K) := by rw [← map_pow,hi,map_neg,map_one]
    have hi₄ : i^4=1 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,hi,neg_one_sq]
    have hz : z^4=1 := (mem_rootsOfUnity' 4 u.val).mp u.property
    have hz₂ : (z^2)^2=1 := by simpa only [← pow_mul,show (2 : ℕ)*2=4 by decide] using hz
    have hExist : ∃ v : GaussianInt, v^4=1 ∧ ρ v=z := by
      rcases sq_eq_one_iff.mp hz₂ with h | h
      · rcases sq_eq_one_iff.mp h with h' | h'
        · exact ⟨1,one_pow _,(map_one ρ).trans h'.symm⟩
        · exact ⟨-1,by norm_num,(by rw [h',map_neg,map_one])⟩
      · have hProd : (z-ρ i)*(z+ρ i)=0 := by
          calc
            _ = z^2-(ρ i)^2 := by ring
            _ = _ := by rw [h,hI,sub_self]
        rcases mul_eq_zero.mp hProd with h' | h'
        · exact ⟨i,hi₄,(sub_eq_zero.mp h').symm⟩
        · exact ⟨-i,by rw [(by decide : Even (4 : ℕ)).neg_pow,hi₄],
            (by rw [map_neg,eq_neg_of_add_eq_zero_left h'])⟩
    obtain ⟨v,hv,hvE⟩ := hExist
    refine ⟨rootsOfUnity.mkOfPowEq v hv,?_⟩
    apply rootsOfUnity.coe_injective
    change ((z425 ρ (rootsOfUnity.mkOfPowEq v hv)).val : K) = z
    rw [z275,rootsOfUnity.coe_mkOfPowEq,hvE]

private noncomputable def z256 {K : Type} [Field K]
    (ρ : GaussianInt →+* K) (hK : (-1 : K) ≠ 1) : rootsOfUnity 4 K ≃* rootsOfUnity 4 GaussianInt :=
  (MulEquiv.ofBijective _ (z120 ρ hK)).symm

end z374

namespace z374

private def z391 {K : Type} [Field K] [Fintype K] (n : ℕ)
    (hCard : 𝒢            K-1=4*n) : Kˣ →* rootsOfUnity 4 K where
  toFun x := ⟨x^n, (mem_rootsOfUnity _ _).mpr (by
    classical
    rw [← pow_mul,mul_comm n,← hCard,← 𝔩                 ]
    exact pow_card_eq_one)⟩
  map_one' := Subtype.ext (one_pow n)
  map_mul' _ _ := Subtype.ext (mul_pow _ _ _)

private theorem z78 {K : Type} [Field K] [Fintype K] (n : ℕ)
    (hCard : 𝒢            K-1=4*n) : Function.Surjective (z391 n hCard) := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hG : orderOf g=4*n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,𝒦                       ,𝔩                 ,hCard]
  intro u
  obtain ⟨a,ha⟩ := mem_powers_iff_mem_zpowers.mpr (hg u.val)
  change g^a = u.val at ha
  have hu : (u.val : Kˣ)^4=1 := (mem_rootsOfUnity 4 u.val).mp u.property
  rw [← ha,← pow_mul] at hu
  have hd := orderOf_dvd_of_pow_eq_one hu
  rw [hG,mul_comm a 4,Nat.mul_dvd_mul_iff_left (by decide : 0<4)] at hd
  obtain ⟨b,hb⟩ := hd
  refine ⟨g^b,Subtype.ext ?_⟩
  change (g^b)^n=u.val
  rw [← pow_mul,mul_comm b n,← hb,ha]

private noncomputable def z197 :
    rootsOfUnity 4 GaussianInt →* ℂˣ :=
  (Units.map GaussianInt.toComplex.toMonoidHom).comp (rootsOfUnity 4 GaussianInt).subtype

private noncomputable def z231 {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : 𝒢            K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : MulChar K ℂ :=
  MulChar.ofUnitHom
    (z197.comp
      ((z256 ρ hK).toMonoidHom.comp (z391 n hCard)))

theorem z116 {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : 𝒢            K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) (x : Kˣ) :
    ∃ z : GaussianInt, z^4=1 ∧
      (z : ℂ)=z231 n hCard ρ hK (x : K) ∧
      ρ z=(x : K)^n := by
  let e := z256 ρ hK
  let w := z391 n hCard x
  let u := e w
  have hU : z425 ρ u=w :=
    (MulEquiv.ofBijective _ (z120 ρ hK)).apply_symm_apply w
  refine ⟨u.val,(mem_rootsOfUnity' 4 u.val).mp u.property,?_,?_⟩
  · rw [z231,MulChar.ofUnitHom_coe]
    change _ = ((Units.map GaussianInt.toComplex.toMonoidHom u.val : ℂˣ) : ℂ)
    rw [Units.coe_map]
    rfl
  · have h := congrArg (fun z : rootsOfUnity 4 K => (z.val : K)) hU
    rw [z275] at h
    change ρ (u.val : GaussianInt) = ((x^n : Kˣ) : K) at h
    exact h.trans (Units.val_pow_eq_pow_val x n)

theorem z91 {K : Type} [Field K] [Fintype K]
    (n : ℕ) (hCard : 𝒢            K-1=4*n) (ρ : GaussianInt →+* K)
    (hK : (-1 : K) ≠ 1) : orderOf (z231 n hCard ρ hK)=4 := by
  let χ := z231 n hCard ρ hK
  have h4 : χ^4=1 := by
    ext x
    obtain ⟨z,hz,hZ,_⟩ := z116 n hCard ρ hK x
    change (z : ℂ)=χ (x : K) at hZ
    rw [χ.pow_apply_coe 4 x,MulChar.one_apply_coe,← hZ,← map_pow,hz,GaussianInt.toComplex_one]
  have h2 : χ^2≠1 := by
    intro h
    let i : GaussianInt := Zsqrtd.sqrtd
    have hi : i^2=(-1 : GaussianInt) := by rw [pow_two]; exact Zsqrtd.dmuld
    have hi₄ : i^4=1 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,hi,neg_one_sq]
    let u := rootsOfUnity.mkOfPowEq i hi₄
    let w := z425 ρ u
    obtain ⟨x,hX⟩ := z78 n hCard w
    have hx : χ (x : K)=(i : ℂ) := by
      change z231 n hCard ρ hK (x : K) = _
      rw [z231,MulChar.ofUnitHom_coe]
      have hu : z256 ρ hK (z391 n hCard x) = u := by
        rw [hX]
        exact (MulEquiv.ofBijective _ (z120 ρ hK)).symm_apply_apply u
      change ((Units.map GaussianInt.toComplex.toMonoidHom
        (z256 ρ hK (z391 n hCard x)).val : ℂˣ) : ℂ) = _
      rw [hu,Units.coe_map]
      rfl
    have he := congrArg (fun μ : MulChar K ℂ => μ (x : K)) h
    rw [χ.pow_apply_coe 2 x,MulChar.one_apply_coe,hx,← map_pow,hi,GaussianInt.toComplex_neg,
      GaussianInt.toComplex_one] at he
    exact (by norm_num : (-1 : ℂ) ≠ 1) he
  let : Fact (𝓮         2) := ⟨𝒬            ⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

end z374

namespace z374

abbrev z494 (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) 0

def z345 (q : ℕ) : GaussianInt →+* z494 q where
  toFun z := ⟨(z.re : ZMod q),(z.im : ZMod q)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

set_option maxHeartbeats 1000000 in

theorem z46 {q : ℕ} [Fact q.Prime] (hq : q%4=3) :
    ∃ θ : MulChar (z494 q) ℂ, orderOf θ=4 ∧ θ (-1) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p≠q →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
      ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
        χ (-(q : ZMod p)) = θ (z345 q j) := by
  let : Fact (∀ r : ZMod q, r^2≠(-1 : ZMod q)+0*r) := ⟨by
    intro r hr
    have h : r^2=(-1 : ZMod q) := by simpa using hr
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h hq⟩
  let R := z494 q
  let : Field R := inferInstance
  let e := QuadraticAlgebra.equivProd (-1 : ZMod q) 0
  let : Fintype R := 𝖎               (ZMod q × ZMod q) e.symm
  letI : CharP R q := charP_of_injective_algebraMap (algebraMap (ZMod q) R).injective q
  let n := (q+1)/4
  have hq4 : q+1=4*n := by dsimp [n]; omega
  have hqPrime := Fact.out (p := q.Prime)
  have hq2 : q≠2 := by omega
  have hRCard : 𝒢            R-1 = 4*((q-1)*n) := by
    have hC : 𝒢            R=q*q := by
      rw [← 𝒦                       , 𝓓              e, ď            , Nat.card_zmod]
    rw [hC]
    have h := 𝖂                  (show 1≤q by exact hqPrime.pos)
    have he : q*q-1=(q-1)*(q+1) := by
      rw [Ŝ          , Nat.sub_mul, 𝖓          , Nat.one_mul]
      have hqq : q ≤ q*q := 𝔒                       q hqPrime.pos
      omega
    rw [he,hq4]
    ring
  have hTwo {K : Type} [Field K] [CharP K q] : ((2 : ℕ) : K) ≠ 0 := by
    intro hz
    rcases 𝒬.eq_one_or_self_of_dvd             q ((CharP.cast_eq_zero_iff K q 2).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hq2 h
  have hNeg {K : Type} [Field K] [CharP K q] : (-1 : K)≠1 := by
    intro h
    apply hTwo (K := K)
    push_cast
    linear_combination -h
  let θ := z231 ((q-1)*n) hRCard (z345 q) (hNeg (K := R))
  have hMinus : θ (-1) = 1 := by
    let u : Rˣ := -1
    obtain ⟨z,hz,hzc,hzr⟩ :=
      z116 ((q-1)*n) hRCard (z345 q) (hNeg (K := R)) u
    have he : Even (q-1) := by use (q-1)/2; omega
    have he' : Even ((q-1)*n) := he.mul_right n
    change (z345 q) z = (-1 : R)^((q-1)*n) at hzr
    rw [he'.neg_one_pow, ← map_one (z345 q)] at hzr
    have hz₁ := z284 (z345 q) (hNeg (K := R))
      hz (one_pow 4) hzr
    simpa [hz₁,θ,u, Units.coe_neg_one] using hzc.symm
  refine ⟨θ,z91 _ hRCard _ (hNeg (K := R)),hMinus,?_⟩
  intro p hpI hpq χ hχ j hj hN
  let K := AlgebraicClosure R
  letI : CharP K q := charP_of_injective_algebraMap (algebraMap R K).injective q
  let ρ : GaussianInt →+* K := (algebraMap R K).comp (z345 q)
  have hP {S : Type} [Field S] [CharP S q] : (p : S)≠0 := by
    intro h0
    rcases hpI.out.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff S q p).mp h0) with h | h
    · exact hqPrime.ne_one h
    · exact hpq h.symm
  have hQ : IsUnit (q : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    rcases hqPrime.eq_one_or_self_of_dvd p ((𝒜                        q p).mp h0) with h | h
    · exact hpI.out.ne_one h
    · exact hpq h
  have hNZ : z345 q j ≠ 0 := by
    have h := congrArg (z345 q) (Zsqrtd.norm_eq_mul_conj j)
    rw [hN,𝒳               ,map_natCast,map_mul] at h
    intro hz
    rw [hz,zero_mul] at h
    exact hP h
  let x : Rˣ := (isUnit_iff_ne_zero.mpr hNZ).unit
  have hx : (x : R) = z345 q j := IsUnit.unit_spec _
  obtain ⟨z,hz,hzc,hzr⟩ := z116 ((q-1)*n) hRCard (z345 q) (hNeg (K := R)) x
  letI : NeZero (p : K) := ⟨hP⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  have hInert := z180 hq4 ρ hNeg hQ hP hχ
    (AddChar.zmodChar_primitive_of_primitive_root p hζ) j hj hN
  have hEq : ρ (z613 χ hχ (-(q : ZMod p))) = ρ z := by
    rw [hInert]
    have h := congrArg (algebraMap R K) hzr
    change ρ z = (algebraMap R K) ((x : R)^((q-1)*n)) at h
    rw [map_pow,hx] at h
    exact h.symm
  have hG := z284 ρ hNeg (z325 hχ hQ.neg) hz hEq
  have h := congrArg GaussianInt.toComplex hG
  rw [z486,hzc,hx] at h
  exact h

end z374

namespace z374

private def z321 {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q)) :
    z494 q →+* ZMod q where
  toFun z := z.re+z.im*t
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -a.im*b.im*ht

private theorem z526 {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q))
    (z : z494 q) :
    z321 t ht z *
      z321 (-t) (by simpa only [neg_mul_neg] using ht) z = z.norm := by
  change (z.re+z.im*t)*(z.re+z.im*(-t))=z.norm
  rw [QuadraticAlgebra.norm_def]
  linear_combination -z.im^2*ht

private def z435 {q : ℕ} (t : ZMod q) (ht : t*t=(-1 : ZMod q)) :
    (z494 q)ˣ →* (ZMod q)ˣ where
  toFun u := ((Units.map (z321 t ht).toMonoidHom u)^3 *
    Units.map (z321 (-t) (by simpa only [neg_mul_neg] using ht)).toMonoidHom u)⁻¹
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,mul_pow,mul_inv_rev]; ac_rfl

private theorem z183 (q : ℕ) (j : GaussianInt) :
    (z345 q j).norm=(j.norm : ZMod q) := by
  rw [QuadraticAlgebra.norm_def,Zsqrtd.norm_def]
  change (j.re : ZMod q)*(j.re : ZMod q)+0*(j.re : ZMod q)*(j.im : ZMod q)-
    (-1)*(j.im : ZMod q)*(j.im : ZMod q) =
    ((j.re*j.re-(-1)*j.im*j.im : ℤ) : ZMod q)
  push_cast
  ring

set_option maxHeartbeats 1000000 in

theorem z44 {q : ℕ} [Fact q.Prime] (hq : q%4=1) :
    ∃ θ : MulChar (z494 q) ℂ, orderOf θ=4 ∧ θ (-1) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p≠q →
      ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
      ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
        χ (q : ZMod p) = θ (z345 q j) := by
  let R := ZMod q
  let G := z494 q
  let n := (q-1)/4
  have hqPrime := Fact.out (p := q.Prime)
  have hq2 : q≠2 := by omega
  have hq4 : q=4*n+1 := by dsimp [n]; omega
  have hn : 𝒢            R-1=4*n := by change 𝒢            (ZMod q)-1=_; rw [𝓦        ,hq4]; omega
  obtain ⟨t,ht⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have ht' : t*t=(-1 : R) := ht.symm
  let a := z321 t ht'
  let b := z321 (-t) (by simpa only [neg_mul_neg] using ht')
  let ρ₀ : GaussianInt →+* R := a.comp (z345 q)
  let g := z435 t ht'
  have hTwo {K : Type} [Field K] [CharP K q] : ((2 : ℕ) : K) ≠ 0 := by
    intro hz
    rcases 𝒬.eq_one_or_self_of_dvd             q ((CharP.cast_eq_zero_iff K q 2).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hq2 h
  have hNeg {K : Type} [Field K] [CharP K q] : (-1 : K)≠1 := by
    intro h
    apply hTwo (K := K)
    push_cast
    linear_combination -h
  let φ := z231 n hn ρ₀ (hNeg (K := R))
  let θ : MulChar G ℂ := MulChar.ofUnitHom (φ.toUnitHom.comp g)
  have hEval (x : Gˣ) : θ (x : G)=φ (g x : R) := by simp [θ,MulChar.ofUnitHom_coe]
  have hOrd : orderOf θ=4 := by
    have hφO : orderOf φ=4 := z91 n hn ρ₀ (hNeg (K := R))
    have hφ₄ : φ^4=1 := by rw [← hφO,pow_orderOf_eq_one]
    have hθ₄ : θ^4=1 := by
      ext x
      rw [θ.pow_apply_coe 4 x,hEval,← φ.pow_apply_coe 4 (g x),hφ₄, MulChar.one_apply_coe, MulChar.one_apply_coe]
    have hθ₂ : θ^2≠1 := by
      intro h
      have hφ₂ : φ^2≠1 := by
        intro h
        have hd := orderOf_dvd_of_pow_eq_one h
        rw [hφO] at hd
        omega
      obtain ⟨x,hx⟩ := MulChar.ne_one_iff.mp hφ₂
      let z : G := ⟨((x : R)+1)/2,((x : R)-1)/(2*t)⟩
      have ht0 : t≠0 := by
        intro h
        exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) (by simpa [h] using ht'.symm)
      have h20 : (2 : ZMod q)≠0 := hTwo (K := ZMod q)
      have haz : a z=(x : R) := by
        change ((x : ZMod q)+1)/2+((x : ZMod q)-1)/(2*t)*t=_
        rw [← div_div, div_mul_cancel₀ _ ht0, ← add_div]
        rw [show (x : ZMod q)+1+((x : ZMod q)-1) = (x : ZMod q)*2 by ring]
        exact mul_div_cancel_right₀ _ h20
      have hbz : b z=1 := by
        change ((x : ZMod q)+1)/2+((x : ZMod q)-1)/(2*t)*(-t)=_
        rw [mul_neg, ← div_div, div_mul_cancel₀ _ ht0, ← sub_eq_add_neg, ← sub_div]
        rw [show (x : ZMod q)+1-((x : ZMod q)-1) = 2 by ring, div_self h20]
      have hUnit : IsUnit z := by
        apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        have h := z526 t ht' z
        change a z*b z=z.norm at h
        rw [haz,hbz,mul_one] at h
        exact h ▸ x.isUnit
      let u := hUnit.unit
      have hu : (u : G)=z := hUnit.unit_spec
      have hG : g u=(x^3)⁻¹ := by
        apply Units.ext
        change (↑(((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹) : R) =
          (↑((x^3 : Rˣ)⁻¹) : R)
        simp only [Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,
          Units.coe_map]
        change ((a (u : G))^3*b (u : G))⁻¹=((x : R)^3)⁻¹
        rw [hu,haz,hbz,mul_one]
      have hφx : (φ (x : R))^4=1 := by rw [← φ.pow_apply_coe 4 x,hφ₄,MulChar.one_apply_coe]
      have hφinv : φ (((x^3)⁻¹ : Rˣ) : R) = φ (x : R) := by
        rw [← MulChar.coe_toUnitHom, map_inv,map_pow,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
          MulChar.coe_toUnitHom]
        have hne : φ (x : R) ≠ 0 := by
          rw [← MulChar.coe_toUnitHom]
          exact Units.ne_zero _
        apply mul_right_cancel₀ (pow_ne_zero 3 hne)
        rw [inv_mul_cancel₀ (pow_ne_zero 3 hne),← pow_succ',hφx]
      have hh := congrArg (fun μ : MulChar G ℂ => μ (u : G)) h
      rw [θ.pow_apply_coe 2 u,MulChar.one_apply_coe,hEval,hG,hφinv] at hh
      rw [φ.pow_apply_coe 2 x] at hx
      exact hx hh
    let : Fact (𝓮         2) := ⟨𝒬            ⟩
    exact orderOf_eq_prime_pow (p:=2) (n:=1) hθ₂ hθ₄
  have hMinus : θ (-1) = 1 := by
    let u : Gˣ := -1
    have hg : g u = 1 := by
      apply Units.ext
      change (↑(((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹) : R) = 1
      simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map]
      change ((a (-1))^3*b (-1))⁻¹ = (1 : R)
      rw [map_neg,map_one,map_neg,map_one]
      norm_num
    change θ (u : G) = 1
    rw [hEval,hg,Units.val_one,map_one]
  refine ⟨θ,hOrd,hMinus,?_⟩
  intro p hpI hpq χ hχ j hj hN
  let K := AlgebraicClosure R
  letI : CharP K q := charP_of_injective_algebraMap (algebraMap R K).injective q
  let ρ : GaussianInt →+* K := (algebraMap R K).comp ρ₀
  have hP {S : Type} [Field S] [CharP S q] : (p : S)≠0 := by
    intro hz
    rcases hpI.out.eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff S q p).mp hz) with h | h
    · exact hqPrime.ne_one h
    · exact hpq h.symm
  have hQ : IsUnit (q : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rcases hqPrime.eq_one_or_self_of_dvd p ((𝒜                        q p).mp hz) with h | h
    · exact hpI.out.ne_one h
    · exact hpq h
  let w := z345 q j
  have hWNorm : w.norm=(p : R) := by dsimp only [w]; rw [z183,hN,𝒳               ]
  have hW : IsUnit w := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hWNorm ▸ isUnit_iff_ne_zero.mpr hP)
  let u := hW.unit
  have hu : (u : G)=w := hW.unit_spec
  obtain ⟨z,hz,hzc,hzR⟩ := z116 n hn ρ₀ (hNeg (K := R)) (g u)
  have hzθ : (z : ℂ)=θ w := by rw [hzc,← hEval,hu]
  letI : NeZero (p : K) := ⟨hP⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K p
  have hF := (z56 ρ hNeg hQ hP hχ
    (AddChar.zmodChar_primitive_of_primitive_root p hζ) j hj hN).1 n hq4
  let A := (ρ j)^3*ρ (star j)
  have hA : (ρ j*ρ (star j))*(ρ j)^2 = A := by dsimp only [A]; ring
  simp only [hA] at hF
  have haW : a w = ρ₀ j := rfl
  have hbW : b w = ρ₀ (star j) := by
    change (j.re : R)+(j.im : R)*(-t) = ((star j).re : R)+((star j).im : R)*t
    rw [Zsqrtd.re_star,Zsqrtd.im_star,𝔧           ]
    ring
  have hBlend : (g u : Rˣ).val = ((ρ₀ j)^3*ρ₀ (star j))⁻¹ := by
    change (((Units.map a.toMonoidHom u)^3*Units.map b.toMonoidHom u)⁻¹ : Rˣ).val = _
    rw [Units.val_inv_eq_inv_val,Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_map,Units.coe_map]
    change ((a (u : G))^3*b (u : G))⁻¹=_
    rw [hu,haW,hbW]
  have hzMap := congrArg (algebraMap R K) hzR
  change ρ z=(algebraMap R K) (((g u : Rˣ) : R)^n) at hzMap
  rw [hBlend,map_pow,map_inv₀,map_mul,map_pow] at hzMap
  change ρ z=(A⁻¹)^n at hzMap
  rw [inv_pow] at hzMap
  have hA0 : A^n≠0 := by intro h; rw [h,mul_zero] at hF; exact zero_ne_one hF
  have hEq : ρ (z613 χ hχ (q : ZMod p))=ρ z :=
    mul_right_cancel₀ hA0 (hF.trans (by rw [hzMap,inv_mul_cancel₀ hA0]))
  have hG := z284 ρ hNeg (z325 hχ hQ) hz hEq
  have h := congrArg GaussianInt.toComplex hG
  rw [z486,hzθ] at h
  exact h

end z374

namespace z374

open Finset

private theorem z553 (k : Pattern) (G : Fin 3 → ℂ) :
    ∏ i, G (k i) = G 0^z531 k 0 * G 1^z531 k 1 *
      G 2^z531 k 2 := by
  calc
    ∏ i, G (k i) = ∏ j : Fin 3, ∏ _i ∈ 𝒶.filter           (fun i => k i = j), G j :=
      (Finset.prod_fiberwise' 𝒶           k G).symm
    _ = _ := by simp only [𝓣                ,Fin.prod_univ_three,z531]

noncomputable def z640 {F : Type} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (k : Pattern) : ℂ :=
  (∏ i, gaussSum (χ^z659 (k i)) ψ)/(𝒢            F : ℂ)^2

theorem z428 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (k : Pattern) :
    (shape k = (2,0,2) → z640 χ ψ k = 1) ∧
    (shape k = (1,2,1) → z640 χ ψ k = χ (-1)) ∧
    (shape k = (4,0,0) → z640 χ ψ k =
      (jacobiSum χ χ)^2/(𝒢            F : ℂ)) := by
  let Q : ℂ := 𝒢            F
  let G₁ : ℂ := gaussSum χ ψ
  let G₂ : ℂ := gaussSum (χ^2) ψ
  let G₃ : ℂ := gaussSum (χ^3) ψ
  have hQ : Q ≠ 0 := by
    dsimp only [Q]
    exact_mod_cast Ē                   
  obtain ⟨h₂,h₁₃,h₁₄⟩ := z377 hχ hψ
  change G₂^2 = Q at h₂
  change G₁*G₃ = χ (-1)*Q at h₁₃
  change G₁^4 = Q*(jacobiSum χ χ)^2 at h₁₄
  have hSign : χ (-1)^2=1 := by rw [← map_pow,neg_one_sq,map_one]
  have hFactors : z640 χ ψ k =
      (G₁^z531 k 0*G₂^z531 k 1*G₃^z531 k 2)/Q^2 := by
    unfold z640
    rw [z553 k (fun j => gaussSum (χ^z659 j) ψ)]
    have e0 : z659 0=1 := by decide
    have e1 : z659 1=2 := by decide
    have e2 : z659 2=3 := by decide
    simp only [e0,e1,e2,pow_one,G₁,G₂,G₃,Q]
  refine ⟨?_,?_,?_⟩
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change z531 k 0 = 2 at h0
    change z531 k 1 = 0 at h1
    change z531 k 2 = 2 at h2
    rw [hFactors,h0,h1,h2,pow_zero,mul_one,← mul_pow,h₁₃,mul_pow,hSign,one_mul]
    exact div_self (pow_ne_zero 2 hQ)
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change z531 k 0 = 1 at h0
    change z531 k 1 = 2 at h1
    change z531 k 2 = 1 at h2
    simp only [hFactors,h0,h1,h2,pow_one,h₂]
    rw [show G₁*Q*G₃ = (G₁*G₃)*Q by ring,h₁₃]
    rw [mul_assoc,← pow_two,mul_div_cancel_right₀ _ (pow_ne_zero 2 hQ)]
  · intro hk
    have h0 := congrArg Prod.fst hk
    have h1 := congrArg (fun z => z.2.1) hk
    have h2 := congrArg (fun z => z.2.2) hk
    change z531 k 0 = 4 at h0
    change z531 k 1 = 0 at h1
    change z531 k 2 = 0 at h2
    rw [hFactors,h0,h1,h2,pow_zero,pow_zero,mul_one,mul_one,h₁₄]
    change (Q*(jacobiSum χ χ)^2)/Q^2 = (jacobiSum χ χ)^2/Q
    field_simp

theorem z281 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (k : Pattern)
    (hk : shape k = (0,0,4)) :
    z640 χ ψ k = (jacobiSum (χ^3) (χ^3))^2/(𝒢            F : ℂ) := by
  have h0 := congrArg Prod.fst hk
  have h1 := congrArg (fun z => z.2.1) hk
  have h2 := congrArg (fun z => z.2.2) hk
  change z531 k 0 = 0 at h0
  change z531 k 1 = 0 at h1
  change z531 k 2 = 4 at h2
  have hOrder : orderOf (χ^3) = 4 := by
    rw [orderOf_pow' _ (by decide : (3 : ℕ) ≠ 0),hχ]
    decide
  have hG := (z377 hOrder hψ).2.2
  have hQ : (𝒢            F : ℂ) ≠ 0 := by exact_mod_cast Ē                   
  unfold z640
  rw [z553 k (fun j => gaussSum (χ^z659 j) ψ)]
  have e2 : z659 2 = 3 := by decide
  simp only [h0,h1,h2,pow_zero,one_mul,e2,hG]
  field_simp

end z374

namespace z374

open Finset

def z367 {R : Type} [CommMonoid R] (a : Fin 4 → R) (k : Pattern) : R :=
  ∏ i, a i^(4-z659 (k i))

theorem z510 (j : Fin 3) : 1 ≤ z659 j ∧ z659 j ≤ 3 := by
  revert j
  decide

theorem z324 {F : Type} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : orderOf χ = 4)
    (ψ : AddChar F ℂ) (a : Fin 4 → F) (k : Pattern) :
    z643 χ ψ a k/(𝒢            F : ℂ)^2 =
      χ (z367 a k)*z640 χ ψ k := by
  have hinv (j : Fin 3) : (χ^z659 j)⁻¹ = χ^(4-z659 j) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, 𝖍                 (by have := (z510 j).2; omega),
      ← hχ, pow_orderOf_eq_one]
  have hprod : (∏ i, (χ^z659 (k i))⁻¹ (a i)) = χ (z367 a k) := by
    rw [z367,map_prod]
    apply prod_congr rfl
    intro i _
    rw [hinv,χ.pow_apply' (by have := (z510 (k i)).2; omega),map_pow]
  unfold z643 z640
  rw [prod_mul_distrib,hprod,mul_div_assoc]

theorem z111 {p : ℕ} (a : Fin 4 → ℕ) (k : Pattern) :
    ((z367 a k : ℕ) : ZMod p) =
      z367 (fun i => (a i : ZMod p)) k := by
  simp only [z367,𝔉            ,𝒻           ]

theorem z150 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i) (k : Pattern) :
    0 < z367 a k ∧ z367 a k ≤ (∏ i, a i)^3 := by
  unfold z367
  refine ⟨𝓋               (fun i _ => pow_pos (ha i) _),?_⟩
  rw [← 𝕀              ]
  apply Finset.prod_le_prod'
  intro i _
  have h := (z510 (k i)).1
  exact Nat.pow_le_pow_right (ha i) (by omega)

end z374

namespace z374

open Finset

set_option maxHeartbeats 1000000 in
private theorem z488 (k : Pattern) (hk : shape k = (2,0,2)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, k (σ i) = ![2,2,0,0] i := by
  revert k
  decide

set_option maxHeartbeats 1000000 in
private theorem z499 (k : Pattern) (hk : shape k = (1,2,1)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, k (σ i) = ![2,0,1,1] i := by
  revert k
  decide

private theorem z119 (a : Fin 4 → ℕ) (k : Pattern)
    (σ : Equiv.Perm (Fin 4)) :
    z367 (fun i => a (σ i)) (fun i => k (σ i)) =
      z367 a k := by
  unfold z367
  exact 𝕶                  σ _ _ (fun _ => rfl)

theorem z108 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (k : Pattern) (hk : shape k = (2,0,2)) :
    ∃ t : ℕ, 0 < t ∧ z367 a k = (∏ i, a i)*t^2 := by
  obtain ⟨σ,hσ⟩ := z488 k hk
  let b (i : Fin 4) := a (σ i)
  have hReindex := z119 a k σ
  have hshape : (fun i => k (σ i)) = ![2,2,0,0] := funext hσ
  rw [hshape] at hReindex
  have hD : ∏ i, b i = ∏ i, a i := z151 a σ
  refine ⟨b 2*b 3,𝕯           (ha _) (ha _),?_⟩
  rw [← hReindex,← hD]
  unfold z367
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  change b 0^1*b 1^1*b 2^3*b 3^3 = (b 0*b 1*b 2*b 3)*(b 2*b 3)^2
  ring

theorem z31 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ z572 a) (k : Pattern) (hk : shape k = (2,0,2)) :
    ¬ ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = ((z367 a k : ℕ) : ℂ) := by
  let R := z367 a k
  have hR : 0 < (R : ℚ) := by exact_mod_cast (z150 a ha k).1
  intro h
  have hc : ((R : ℚ) : ℂ) = (R : ℂ) := by norm_cast
  change ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = (R : ℂ) at h
  rw [← hc] at h
  obtain ⟨w,hw⟩ := (z100 hR).mp h
  obtain ⟨t,ht,htR⟩ := z108 a ha k hk
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (R : ℚ) = ((∏ i, a i : ℕ) : ℚ)*(t : ℚ)^2 := by exact_mod_cast htR
  apply hA
  left
  apply 𝔊.mp                       
  refine ⟨w^2/(t : ℚ),?_⟩
  rw [he] at hw
  field_simp
  linear_combination hw

theorem z33 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ z572 a) (k : Pattern) (hk : shape k = (1,2,1)) :
    ¬ ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -((z367 a k : ℕ) : ℂ) := by
  let R := z367 a k
  have hR : 0 < (R : ℚ) := by exact_mod_cast (z150 a ha k).1
  intro h
  have hc : ((R : ℚ) : ℂ) = (R : ℂ) := by norm_cast
  change ∃ x y : ℚ, ((x : ℂ)+(y : ℂ)*Complex.I)^4 = -(R : ℂ) at h
  rw [← hc] at h
  obtain ⟨w,hw⟩ := (z96 hR).mp h
  obtain ⟨σ,hσ⟩ := z499 k hk
  have hReindex := z119 a k σ
  rw [show (fun i => k (σ i)) = ![2,0,1,1] from funext hσ] at hReindex
  have he : R = a (σ 0)*a (σ 1)^3*a (σ 2)^2*a (σ 3)^2 := by
    change z367 a k = _
    rw [← hReindex]
    unfold z367
    rw [Fin.prod_univ_four]
    change a (σ 0)^1*a (σ 1)^3*a (σ 2)^2*a (σ 3)^2 = _
    rw [pow_one]
  apply hA
  right
  refine ⟨σ,w,?_⟩
  rw [he] at hw
  push_cast at hw
  exact hw

end z374

namespace z374

open Finset

private theorem z512 (p : ℕ) (z : ℂ) :
    (z/(p : ℂ)^2).re = z.re/(p : ℝ)^2 := by
  rw [show (p : ℂ)^2 = ((p : ℝ)^2 : ℝ) by push_cast; rfl,
    div_eq_mul_inv,← Complex.ofReal_inv,𝔀             ,𝔘                ,
    𝕒                ,mul_zero,sub_zero,← div_eq_mul_inv]

theorem z195 {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → ℕ) (ha : ∀ i, ¬p ∣ a i) :
    z631 a p = ∑ k ∈ z551,
      (z643 χ ψ (fun i => (a i : ZMod p)) k/(p : ℂ)^2).re := by
  let b (i : Fin 4) : ZMod p := a i
  have hb (i : Fin 4) : b i ≠ 0 :=
    fun h => ha i ((𝒜                        _ _).mp h)
  have hId := z243 hχ hψ b hb
  rw [𝓦        ] at hId
  let T := ∑ k ∈ z551, z643 χ ψ b k
  have hC : (p : ℂ)*(count b 0 : ℂ) = (p : ℂ)^4+((p : ℂ)-1)*T := hId
  have hR := congrArg 𝔄          hC
  have hE : (p : ℝ)*(count b 0 : ℝ) = (p : ℝ)^4+((p : ℝ)-1)*T.re := by
    simpa [pow_succ,𝕊             ,𝔀             ,𝔫             ,𝔚             ,𝕆             ]
      using hR
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  simp_rw [z512]
  rw [← 𝕍             ]
  have hTr : (∑ k ∈ z551, (z643 χ ψ b k).re) = T.re := by
    unfold T
    exact (Complex.re_sum _ _).symm
  change ((count b 0 : ℝ)-(p : ℝ)^3)/((p : ℝ)*((p : ℝ)-1)) =
    (∑ k ∈ z551, (z643 χ ψ b k).re)/(p : ℝ)^2
  rw [hTr]
  field_simp
  linear_combination hE

def z481 : Pattern := fun _ => 1

theorem z313 : z481 ∈ z551 := by decide

set_option maxHeartbeats 600000 in

theorem z311 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) (a : Fin 4 → ℕ) :
    (z643 χ ψ (fun i => (a i : ZMod p)) z481/(p : ℂ)^2).re =
      z394 a p := by
  let b (i : Fin 4) : ZMod p := a i
  let G : ℂ := gaussSum (χ^2) ψ
  have hs : (χ^2)^2=1 := by
    rw [← pow_mul,show (2 : ℕ)*2=4 by decide,← hχ,pow_orderOf_eq_one]
  have hi : (χ^2)⁻¹=χ^2 := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  have hG : G^2 = (p : ℂ) := by
    simpa only [G,𝓦        ] using (z377 hχ hψ).1
  have hG4 : G^4 = (p : ℂ)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,hG]
  have hTrace : z643 χ ψ b z481 = (χ^2) (∏ i, b i)*(p : ℂ)^2 := by
    have hk (i : Fin 4) : z659 (z481 i) = 2 := rfl
    unfold z643
    simp only [hk,hi,𝓖                      ,← map_prod,𝓣                ,𝓾               ,
      𝓶               ]
    rw [show gaussSum (χ^2) ψ ^ 4 = (p : ℂ)^2 from hG4]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hSym : (χ^2) (∏ i, b i) = (legendreSym p ((∏ i, a i : ℕ) : ℤ) : ℂ) := by
    rw [z219 hp2 hχ]
    simp only [b,z515,legendreSym,𝒳               ,𝕾            ,𝔉            ]
  change (z643 χ ψ b z481/(p : ℂ)^2).re = _
  rw [hTrace,mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0),hSym,𝕌                 ]
  unfold z394
  rw [jacobiSym.legendreSym.to_jacobiSym]

theorem z58 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive)
    (a : Fin 4 → ℕ) (ha : ∀ i, ¬p ∣ a i) :
    z631 a p-z394 a p =
      ∑ k ∈ z551.erase z481,
        (z643 χ ψ (fun i => (a i : ZMod p)) k/(p : ℂ)^2).re := by
  rw [z195 hχ hψ a ha,← 𝓏                    _ _ z313,
    z311 hp2 hχ hψ,add_sub_cancel_right]

end z374

namespace z81

abbrev Res (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) 0

def z663 {m n : ℕ} (h : n ∣ m) : Res m →+* Res n where
  toFun z := ⟨𝓽            h (ZMod n) z.re, 𝓽            h (ZMod n) z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_add' z w := by
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' z w := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      map_add, map_mul, map_zero, map_one, map_neg]

def reduce (m : ℕ) : GaussianInt →+* Res m where
  toFun z := ⟨(z.re : ZMod m), (z.im : ZMod m)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]

@[simp] theorem restrict_reduce {m n : ℕ} (h : n ∣ m) (z : GaussianInt) :
    z663 h (reduce m z) = reduce n z := by
  ext
  · change (𝓽            h (ZMod n)) (z.re : ZMod m) = (z.re : ZMod n)
    rw [map_intCast]
  · change (𝓽            h (ZMod n)) (z.im : ZMod m) = (z.im : ZMod n)
    rw [map_intCast]

private theorem z172 {m n : ℕ} (h : m.Coprime n) (k : ℤ) :
    𝓛                     h (k : ZMod (m*n)) = ((k : ZMod m),(k : ZMod n)) := by
  rw [map_intCast]
  rfl

private theorem z187 {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n)) :
    ((𝓽            (dvd_mul_right m n) (ZMod m) z), (𝓽            (dvd_mul_left n m) (ZMod n) z)) =
      𝓛                     h z := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast,map_intCast,z172]

def z616 {m n : ℕ} (h : m.Coprime n) : Res (m*n) ≃+* Res m × Res n where
  toFun z := (z663 (dvd_mul_right m n) z, z663 (dvd_mul_left n m) z)
  invFun z := ⟨(𝓛                     h).symm (z.1.re,z.2.re),
    (𝓛                     h).symm (z.1.im,z.2.im)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext
    · change (𝓛                     h).symm
        (𝓽            (dvd_mul_right m n) (ZMod m) z.re,
          𝓽            (dvd_mul_left n m) (ZMod n) z.re) = z.re
      rw [z187 h,RingEquiv.symm_apply_apply]
    · change (𝓛                     h).symm
        (𝓽            (dvd_mul_right m n) (ZMod m) z.im,
          𝓽            (dvd_mul_left n m) (ZMod n) z.im) = z.im
      rw [z187 h,RingEquiv.symm_apply_apply]
  right_inv z := by
    have hRe := (𝓛                     h).apply_symm_apply (z.1.re,z.2.re)
    have hIm := (𝓛                     h).apply_symm_apply (z.1.im,z.2.im)
    rw [← z187 h] at hRe hIm
    exact Prod.ext
      (QuadraticAlgebra.ext (congrArg Prod.fst hRe) (congrArg Prod.fst hIm))
      (QuadraticAlgebra.ext (congrArg Prod.snd hRe) (congrArg Prod.snd hIm))
  map_mul' z w := Prod.ext (map_mul _ _ _) (map_mul _ _ _)
  map_add' z w := Prod.ext (map_add _ _ _) (map_add _ _ _)

theorem z657 {m n : ℕ} (h : m.Coprime n) (u : (Res m)ˣ) (v : (Res n)ˣ) :
    ∃ w : (Res (m*n))ˣ, z663 (dvd_mul_right m n) (w : Res (m*n)) = u ∧
      z663 (dvd_mul_left n m) (w : Res (m*n)) = v := by
  let uv : (Res m × Res n)ˣ :=
    ⟨((u : Res m),(v : Res n)), ((↑u⁻¹ : Res m),(↑v⁻¹ : Res n)),
      Prod.ext (u.val_inv) (v.val_inv), Prod.ext (u.inv_val) (v.inv_val)⟩
  let w := Units.map (z616 h).symm.toMonoidHom uv
  have hw : (z616 h) (w : Res (m*n)) = ((u : Res m),(v : Res n)) :=
    (z616 h).apply_symm_apply ((u : Res m),(v : Res n))
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

end z81

namespace z81

open Finset

noncomputable def z557 {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) : MulChar (Res (m*n)) ℂ :=
  MulChar.ofUnitHom
    ((A.toUnitHom.comp (Units.map (z663 (dvd_mul_right m n)).toMonoidHom)) *
      (B.toUnitHom.comp (Units.map (z663 (dvd_mul_left n m)).toMonoidHom)))

theorem z400 {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) (x : (Res (m*n))ˣ) :
    z557 A B (x : Res (m*n)) =
      A (z663 (dvd_mul_right m n) (x : Res (m*n))) *
        B (z663 (dvd_mul_left n m) (x : Res (m*n))) := by
  rw [z557,MulChar.ofUnitHom_coe]
  simp only [MonoidHom.mul_apply,Units.val_mul,MonoidHom.comp_apply,MulChar.coe_toUnitHom,
    Units.coe_map]
  rfl

theorem z171 {m n : ℕ} (A : MulChar (Res m) ℂ)
    (B : MulChar (Res n) ℂ) (z : GaussianInt) (hz : IsUnit (reduce (m*n) z)) :
    z557 A B (reduce (m*n) z) = A (reduce m z)*B (reduce n z) := by
  simpa only [hz.unit_spec,restrict_reduce] using z400 A B hz.unit

theorem z301 {m n : ℕ} (h : m.Coprime n)
    (A : MulChar (Res m) ℂ) (B : MulChar (Res n) ℂ) :
    z557 A B = 1 ↔ A = 1 ∧ B = 1 := by
  constructor
  · intro hAB
    constructor
    · ext u
      obtain ⟨w,hw₁,hw₂⟩ := z657 h u 1
      have hw := z400 A B w
      rw [hAB, MulChar.one_apply_coe, hw₁,hw₂,Units.val_one,map_one,mul_one] at hw
      rw [MulChar.one_apply_coe, ←hw]
    · ext v
      obtain ⟨w,hw₁,hw₂⟩ := z657 h 1 v
      have hw := z400 A B w
      rw [hAB, MulChar.one_apply_coe, hw₁,hw₂,Units.val_one,map_one,one_mul] at hw
      rw [MulChar.one_apply_coe, ←hw]
  · rintro ⟨rfl,rfl⟩
    ext w
    rw [z400,MulChar.one_apply_coe]
    have hm : IsUnit (z663 (dvd_mul_right m n) (w : Res (m*n))) :=
      w.isUnit.map (z663 (dvd_mul_right m n)).toMonoidHom
    have hn : IsUnit (z663 (dvd_mul_left n m) (w : Res (m*n))) :=
      w.isUnit.map (z663 (dvd_mul_left n m)).toMonoidHom
    rw [MulChar.one_apply hm,MulChar.one_apply hn,one_mul]

theorem z182 (s : Finset ℕ) (period : ℕ → ℕ)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (period i).Coprime (period j))
    (base : ℕ) (hBase : ∀ i ∈ s, (period i).Coprime base)
    (A : MulChar (Res base) ℂ) (C : ∀ i, MulChar (Res (period i)) ℂ) :
    ∃ θ : MulChar (Res ((∏ i ∈ s, period i)*base)) ℂ,
      (θ=1 ↔ A=1 ∧ ∀ i ∈ s, C i=1) ∧
      ∀ z : GaussianInt, IsUnit (reduce ((∏ i ∈ s, period i)*base) z) →
        θ (reduce ((∏ i ∈ s, period i)*base) z) =
          A (reduce base z)*(∏ i ∈ s, C i (reduce (period i) z)) := by
  classical
  induction s using 𝓔                   with
  | empty =>
    rw [show (∏ j ∈ (∅ : Finset ℕ), period j)*base = base by simp]
    simpa using (show ∃ θ : MulChar (Res base) ℂ,
      (θ=1 ↔ A=1) ∧ ∀ z : GaussianInt, IsUnit (reduce base z) →
        θ (reduce base z)=A (reduce base z) from ⟨A,Iff.rfl,fun _ _ => rfl⟩)
  | @insert i s hi ih =>
    obtain ⟨θ,hθp,hθe⟩ := ih
      (fun j hj k hk hne => hDistinct j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
      (fun j hj => hBase j (mem_insert_of_mem hj))
    have hCoprime : (period i).Coprime ((∏ j ∈ s, period j)*base) :=
      𝖘                    
        (𝓊                      fun j hj =>
          hDistinct i (mem_insert_self _ _) j (mem_insert_of_mem hj)
            (fun h => hi (h ▸ hj)))
        (hBase i (mem_insert_self _ _))
    rw [show (∏ j ∈ insert i s, period j)*base = period i*((∏ j ∈ s, period j)*base) by
      rw [𝔗                  hi,mul_assoc]]
    refine ⟨z557 (C i) θ, ?_, ?_⟩
    · rw [z301 hCoprime, hθp]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    · intro z hz
      have hUnit : IsUnit (reduce ((∏ j ∈ s, period j)*base) z) := by
        have hUnit' : IsUnit (z663 (dvd_mul_left ((∏ j ∈ s, period j)*base) (period i))
            (reduce (period i*((∏ j ∈ s, period j)*base)) z)) :=
          hz.map (z663 (dvd_mul_left ((∏ j ∈ s, period j)*base) (period i))).toMonoidHom
        rwa [restrict_reduce] at hUnit'
      rw [z171 _ _ _ hz, hθe z hUnit, 𝔗                  hi]
      ac_rfl

end z81

namespace z81

open Finset Complex

def z642 (R : ℕ) : Finset ℕ := R.primeFactors.erase 2

def z535 (R : ℕ) : ℕ := (∏ q ∈ z642 R, q)*8

theorem z528 {R q : ℕ} (h : q ∈ z642 R) : q.Prime ∧ q ≠ 2 ∧ q ∣ R := by
  obtain ⟨hq2,hq⟩ := 𝒴.mp                h
  exact ⟨𝓈                             hq,hq2,ā                           hq⟩

theorem z384 (R : ℕ) : 0 < z535 R :=
  𝕯           (𝓋               fun _ h => (z528 h).1.pos) (by decide)

theorem z356 (R : ℕ) : 2 ∣ z535 R := by
  exact dvd_mul_of_dvd_right (by decide : 2 ∣ 8) _

theorem z426 {R : ℕ} (hR : 0 < R) : z535 R ≤ 8*R := by
  have hd := 𝖋                              _ _ (fun q : ℕ => q) (𝕭                   2 R.primeFactors)
  have h := Ď             hR (hd.trans (č                         R))
  rw [z535,mul_comm]
  exact 𝔎                   8 h

theorem z376 {R : ℕ} {i j : ℕ} (hi : i ∈ z642 R)
    (hj : j ∈ z642 R) (hne : i ≠ j) : i.Coprime j :=
  (𝔁                  (z528 hi).1 (z528 hj).1).mpr hne

theorem z192 {R q : ℕ} (h : q ∈ z642 R) : q.Coprime 8 := by
  have hh := (𝔁                  (z528 h).1 𝒬            ).mpr (z528 h).2.1
  exact hh.pow_right 3

theorem z242 {R : ℕ} (hR : R ≠ 0) :
    R = 2^R.factorization 2*(∏ q ∈ z642 R, q^R.factorization q) := by
  nth_rw 1 [𝔞                                       hR]
  change (∏ q ∈ R.primeFactors, q^R.factorization q) =
    2^R.factorization 2*(∏ q ∈ z642 R, q^R.factorization q)
  by_cases h : 2 ∈ R.primeFactors
  · exact (Finset.mul_prod_erase _ _ h).symm
  · have he : R.factorization 2 = 0 := by
      exact Finsupp.notMem_support_iff.mp h
    simp [z642,Finset.erase_eq_of_notMem h,he]

theorem z90 {R p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpR : ¬ p ∣ R) : p.Coprime (z535 R) := by
  apply 𝖘                    
  · apply 𝓊                     
    intro q hq
    exact (𝔁                  hp (z528 hq).1).mpr
      (fun h => hpR (h ▸ (z528 hq).2.2))
  · exact ((𝔁                  hp 𝒬            ).mpr hp2).pow_right 3

theorem z605 (m : ℕ) (z : GaussianInt) :
    (reduce m z).norm=(z.norm : ZMod m) := by
  rw [QuadraticAlgebra.norm_def,Zsqrtd.norm_def]
  change (z.re : ZMod m)*(z.re : ZMod m)+0*(z.re : ZMod m)*(z.im : ZMod m)-
    (-1)*(z.im : ZMod m)*(z.im : ZMod m) = ((z.re*z.re-(-1)*z.im*z.im : ℤ) : ZMod m)
  push_cast
  ring

theorem z132 {m p : ℕ} (z : GaussianInt) (hN : z.norm=(p : ℤ))
    (h : p.Coprime m) : IsUnit (reduce m z) := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  rw [z605, hN,𝒳               ]
  exact (𝔐                       _ _).mpr h

private theorem z393 {R : ℕ} (h : ∀ q ∈ z642 R, 4 ∣ R.factorization q) :
    ∃ w : ℕ, (∏ q ∈ z642 R, q^R.factorization q) = w^4 := by
  refine ⟨∏ q ∈ z642 R, q^(R.factorization q/4),?_⟩
  rw [← 𝕀              ]
  apply 𝓙                 rfl
  intro q hq
  rw [← pow_mul]
  congr 1
  have := Ŋ               (R.factorization q) 4
  rw [Nat.mod_eq_zero_of_dvd (h q hq),zero_add,mul_comm] at this
  exact this.symm

theorem z60 {R : ℕ} (hR : R ≠ 0) (negative : Bool)
    (hOdd : ∀ q ∈ z642 R, 4 ∣ R.factorization q)
    (hTwo : 4 ∣ R.factorization 2+2*(if negative then 1 else 0)) :
    ∃ w : GaussianInt, (w : ℂ)^4 = (if negative then -(R : ℂ) else (R : ℂ)) := by
  obtain ⟨w,hw⟩ := z393 hOdd
  have hRepr := z242 hR
  rw [hw] at hRepr
  cases negative
  · simp only [ĺ                 ,if_false,mul_zero,add_zero] at hTwo ⊢
    let k := 2^(R.factorization 2/4)*w
    have hRk : R=k^4 := by
      have he : (R.factorization 2/4)*4=R.factorization 2 := by
        obtain ⟨j,hj⟩ := hTwo
        omega
      change R=(2^(R.factorization 2/4)*w)^4
      rwa [mul_pow,← pow_mul,he]
    refine ⟨(k : GaussianInt),?_⟩
    simpa using congrArg (fun x : ℕ => (x : ℂ)) hRk.symm
  · simp only [if_true, mul_one] at hTwo ⊢
    let k := 2^(R.factorization 2/4)*w
    have he : R.factorization 2=(R.factorization 2/4)*4+2 := by
      obtain ⟨j,hj⟩ := hTwo
      omega
    have hRk : R=4*k^4 := by
      change R=4*(2^(R.factorization 2/4)*w)^4
      nth_rw 1 [hRepr]
      rw [mul_pow,← pow_mul]
      nth_rw 1 [he]
      rw [pow_add]
      ring
    refine ⟨⟨k,k⟩,?_⟩
    rw [hRk,GaussianInt.toComplex_def]
    push_cast
    have hh : ((1 : ℂ)+I)^4 = -4 := by
      rw [show (4 : ℕ)=2*2 by decide, pow_mul, add_sq, I_sq]
      ring_nf
      rw [I_sq]
      norm_num
    rw [← show (k : ℂ)*(1+I)=(k : ℂ)+(k : ℂ)*I by ring, mul_pow,hh]
    ring

end z81

namespace z139

open Finset

theorem z278 {f : ℕ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hp : 𝒾                 f m)
    (hzero : ∑ i ∈ range m, f i = 0) (hA : ∀ i, ‖f i‖ ≤ A) (N : ℕ) :
    ‖∑ i ∈ range N, f i‖ ≤ m*A := by
  have hA0 : 0 ≤ A := (norm_nonneg (f 0)).trans (hA 0)
  have hshift (k i : ℕ) : f (m*k+i) = f i := by
    simpa [nsmul_eq_mul,add_comm,mul_comm] using hp.nsmul k i
  have hblocks (k : ℕ) : ∑ i ∈ range (m*k), f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ŕ           ,sum_range_add,ih,zero_add]
      simpa only [hshift] using hzero
  have hmod : (∑ i ∈ range N, f i) = ∑ i ∈ range (N%m), f i := by
    conv_lhs => rw [← 𝓻               N m,sum_range_add,hblocks,zero_add]
    simp_rw [hshift]
  rw [hmod]
  calc
    _ ≤ ∑ i ∈ range (N%m), ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range (N%m), A := sum_le_sum fun i _ => hA i
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (𝓪          N hm).le) hA0

theorem z215 {f : ℕ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hp : 𝒾                 f m)
    (hzero : ∑ i ∈ range m, f i = 0) (hA : ∀ i, ‖f i‖ ≤ A)
    (w : ℕ → ℂ) (N : ℕ) :
    ‖∑ i ∈ range N, w i*f i‖ ≤
      (m*A)*(‖w (N-1)‖ + ∑ i ∈ range (N-1), ‖w (i+1)-w i‖) := by
  let S (j : ℕ) := ∑ i ∈ range j, f i
  have hS (j : ℕ) : ‖S j‖ ≤ m*A := z278 hm hp hzero hA j
  have hparts : ∑ i ∈ range N, w i*f i =
      w (N-1)*S N - ∑ i ∈ range (N-1), (w (i+1)-w i)*S (i+1) :=
    sum_range_by_parts w f N
  rw [hparts]
  calc
    _ ≤ ‖w (N-1)*S N‖ + ‖∑ i ∈ range (N-1), (w (i+1)-w i)*S (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ ‖w (N-1)‖*(m*A) + ∑ i ∈ range (N-1), ‖w (i+1)-w i‖*(m*A) := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS N) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hS (i+1)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul,← add_mul,mul_comm]

end z139

namespace z139

open Finset

private noncomputable def z627 (f : ℤ → ℂ) (m : ℕ) : ℂ :=
  (∑ i ∈ range m, f i)/(m : ℂ)

private theorem z411 {f : ℤ → ℂ} {m : ℕ} (hm : 0 < m)
    (hf : 𝒾                 f (m : ℤ)) (a : ℤ) :
    (∑ i ∈ range m, f (a+i)) = ∑ i ∈ range m, f i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let S (b : ℤ) := ∑ i ∈ range (n+1), f (b+i)
  have hS : 𝒾                 S (1 : ℤ) := by
    intro b
    have hShift (i : ℕ) : b+1+(i : ℤ) = b+((i+1 : ℕ) : ℤ) := by
      push_cast
      ring
    have hleft : S (b+1) = (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + f b := by
      dsimp [S]
      rw [sum_range_succ]
      simp_rw [hShift]
      simpa [𝒹           ] using congrArg (fun z => (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + z) (hf b)
    have hright : S b = (∑ i ∈ range n, f (b+((i+1 : ℕ) : ℤ))) + f b := by
      dsimp [S]
      simp only [sum_range_succ',𝒹           ,𝓀           ,𝓢            ,add_zero]
    exact hleft.trans hright.symm
  simpa [zero_add,zsmul_eq_mul,mul_one,S] using (hS.zsmul a) 0

private theorem z381 {f : ℤ → ℂ} {m : ℕ} {A : ℝ} (hm : 0 < m)
    (hA : ∀ i, ‖f i‖ ≤ A) : ‖z627 f m‖ ≤ A := by
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  rw [z627,norm_div,𝔴                   ,div_le_iff₀ hM]
  have hNorm : ‖∑ i ∈ range m, f (i : ℤ)‖ ≤ ∑ _ ∈ range m, A :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hA i)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using hNorm

theorem z50 {f : ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hf : 𝒾                 f (m : ℤ)) (hA : ∀ i, ‖f i‖ ≤ A)
    (w : ℤ → ℂ) (a : ℤ) (N : ℕ) :
    ‖∑ i ∈ range N, w (a+i)*(f (a+i)-z627 f m)‖ ≤
      (m*(2*A))*(‖w (a+((N-1 : ℕ) : ℤ))‖ +
        ∑ i ∈ range (N-1), ‖w (a+((i+1 : ℕ) : ℤ))-w (a+i)‖) := by
  let g (i : ℕ) := f (a+i)-z627 f m
  have hp : 𝒾                 g m := by
    intro i
    dsimp [g]
    rw [← add_assoc,hf (a+(i : ℤ))]
  have hzero : ∑ i ∈ range m, g i = 0 := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [g,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [z411 hm hf a,z627]
    field_simp
    ring
  have hBound (i : ℕ) : ‖g i‖ ≤ 2*A := by
    have h := add_le_add (hA (a+i)) (z381 hm hA)
    simpa only [two_mul] using (norm_sub_le _ _).trans h
  exact z215 hm hp hzero hBound (fun i => w (a+i)) N

end z139

namespace z139

open Finset

private noncomputable def z554 (w : ℤ → ℂ) (a : ℤ) (N : ℕ) : ℝ :=
  ‖w (a+((N-1 : ℕ) : ℤ))‖ +
    ∑ i ∈ range (N-1), ‖w (a+((i+1 : ℕ) : ℤ))-w (a+i)‖

theorem z250 {f w : ℤ → ℤ → ℂ} {m : ℕ} {A K : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, 𝒾                 (fun x => f x y) (m : ℤ))
    (hy : ∀ x, 𝒾                 (f x) (m : ℤ))
    (a : ℤ) (N : ℕ)
    (hX : ∀ y, z554 (fun x => w x y) a N ≤ K)
    (hY : ∀ x, z554 (w x) a N ≤ K)
    (hMean : z627 (fun x => z627 (f x) m) m = 0 ∨
      (∑ i ∈ range N, ∑ j ∈ range N, w (a+i) (a+j)) = 0) :
    ‖∑ i ∈ range N, ∑ j ∈ range N, w (a+i) (a+j)*f (a+i) (a+j)‖ ≤
      4*m*A*K*N := by
  let v (i : ℕ) : ℤ := a+i
  let g (x : ℤ) : ℂ := z627 (f x) m
  let μ : ℂ := z627 g m
  let U : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*(f (v i) (v j)-g (v i))
  let V : ℂ := ∑ j ∈ range N, ∑ i ∈ range N, w (v i) (v j)*(g (v i)-μ)
  let W : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)
  have ha₀ : 0 ≤ A := (norm_nonneg (f 0 0)).trans (hA 0 0)
  have hScale : 0 ≤ (m : ℝ)*(2*A) := by positivity
  have hg (x : ℤ) : ‖g x‖ ≤ A := z381 hm (hA x)
  have hgP : 𝒾                 g (m : ℤ) := by
    intro x
    dsimp [g,z627]
    congr 1
    exact sum_congr rfl fun y _ => hx y x
  have hU : ‖U‖ ≤ (N : ℝ)*(m*(2*A)*K) := by
    calc
      _ ≤ ∑ i ∈ range N, ‖∑ j ∈ range N, w (v i) (v j)*(f (v i) (v j)-g (v i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ range N, (m*(2*A)*K) := by
        apply sum_le_sum
        intro i _
        exact (z50 hm (hy (v i)) (hA (v i)) (w (v i)) a N).trans
          (mul_le_mul_of_nonneg_left (hY (v i)) hScale)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hV : ‖V‖ ≤ (N : ℝ)*(m*(2*A)*K) := by
    calc
      _ ≤ ∑ j ∈ range N, ‖∑ i ∈ range N, w (v i) (v j)*(g (v i)-μ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ range N, (m*(2*A)*K) := by
        apply sum_le_sum
        intro j _
        exact (z50 hm hgP hg (fun x => w x (v j)) a N).trans
          (mul_le_mul_of_nonneg_left (hX (v j)) hScale)
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hsplit : ∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*f (v i) (v j) =
      U+V+W*μ := by
    calc
      _ = ∑ i ∈ range N, ∑ j ∈ range N,
          (w (v i) (v j)*(f (v i) (v j)-g (v i)) +
            w (v i) (v j)*(g (v i)-μ) + w (v i) (v j)*μ) := by
        apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        have hSwap : (∑ i ∈ range N, ∑ j ∈ range N,
            w (v i) (v j)*(g (v i)-μ)) = V :=
          𝔃              
        have hConst : (∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*μ) = W*μ := by
          simp only [← sum_mul,W]
        simp only [sum_add_distrib,hSwap,hConst,U]
  have hzero : W*μ = 0 := hMean.elim (fun h => mul_eq_zero_of_right _ h)
    (fun h => mul_eq_zero_of_left h _)
  change ‖∑ i ∈ range N, ∑ j ∈ range N, w (v i) (v j)*f (v i) (v j)‖ ≤ _
  rw [hsplit,hzero,add_zero]
  calc
    _ ≤ ‖U‖+‖V‖ := norm_add_le _ _
    _ ≤ (N : ℝ)*(m*(2*A)*K)+(N : ℝ)*(m*(2*A)*K) := add_le_add hU hV
    _ = _ := by ring

end z139

namespace z139

open Finset

theorem z80 (w : ℤ → ℤ → ℂ)
    (hRot : ∀ x y, w (-y) x = -w x y) (R : ℕ) :
    (∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      w (-(R : ℤ)+i) (-(R : ℤ)+j)) = 0 := by
  let N := 2*R+1
  let d (i : ℕ) : ℤ := -(R : ℤ)+i
  let S : ℂ := ∑ i ∈ range N, ∑ j ∈ range N, w (d i) (d j)
  have hflip (j : ℕ) (hj : j ∈ range N) : d (N-1-j) = -d j := by
    have h' := mem_range.mp hj
    dsimp [N,d] at *
    omega
  have hReflect (i : ℕ) :
      (∑ j ∈ range N, w (d j) (d i)) = ∑ j ∈ range N, w (-d j) (d i) := by
    rw [← sum_range_reflect (fun j => w (d j) (d i)) N]
    exact sum_congr rfl fun j hj => congrArg (fun x => w x (d i)) (hflip j hj)
  have hNeg : S = -S := by
    calc
      S = ∑ i ∈ range N, ∑ j ∈ range N, w (d j) (d i) := sum_comm
      _ = ∑ i ∈ range N, ∑ j ∈ range N, w (-d j) (d i) :=
        sum_congr rfl fun i _ => hReflect i
      _ = -S := by simp only [hRot,sum_neg_distrib,S]
  change S = 0
  linear_combination (1/2 : ℂ)*hNeg

end z139

namespace z139

open Finset Complex
open scoped ComplexConjugate

private noncomputable def z591 (x y : ℝ) : ℂ := (x : ℂ)+(y : ℂ)*I

private noncomputable def z635 (x y : ℝ) : ℂ :=
  z591 x y / conj (z591 x y)

private theorem z433 (x y : ℝ) :
    conj (z591 x y) = (x : ℂ)-(y : ℂ)*I := by
  simp [z591,sub_eq_add_neg]

private theorem z251 (x y : ℝ) : ‖z635 x y‖ ≤ 1 := by
  unfold z635
  rw [norm_div,norm_conj]
  by_cases h : ‖z591 x y‖ = 0
  · simp [h]
  · rw [div_self h]

private theorem z370 (x y : ℝ) :
    z635 (-y) x = -z635 x y := by
  have hr : z591 (-y) x = I*z591 x y := by
    simp only [z591,ofReal_neg,mul_add,← mul_assoc]
    rw [mul_comm I (y : ℂ),mul_assoc,I_mul_I]
    ring
  unfold z635
  rw [hr,map_mul,conj_I,neg_mul,div_neg,mul_div_mul_left _ _ I_ne_zero]

private noncomputable def z533 (X : ℕ) (x y : ℤ) : ℂ :=
  if x^2+y^2 ≤ (X : ℤ) then z635 x y else 0

theorem z210 (R X : ℕ) :
    (∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      z533 X (-(R : ℤ)+i) (-(R : ℤ)+j)) = 0 := by
  apply z80
  intro x y
  have hR : (-y)^2+x^2 = x^2+y^2 := by ring
  unfold z533
  rw [hR]
  push_cast
  split
  · exact z370 _ _
  · simp

private theorem z323 {x y : ℝ} (hx : x ≠ 0) :
    z591 x y ≠ 0 := by
  intro h
  exact hx (by simpa [z591,add_re,mul_re] using congrArg 𝔄          h)

theorem z359 {x : ℝ} (hx : x ≠ 0) (y z : ℝ) :
    ‖z635 x z-z635 x y‖ =
      2 * |x| * |z-y|/(‖z591 x z‖*‖z591 x y‖) := by
  have hZ : conj (z591 x z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (z323 hx)
  have hY : conj (z591 x y) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (z323 hx)
  have hE : z591 x z*conj (z591 x y) -
      conj (z591 x z)*z591 x y =
      2*(x : ℂ)*((z-y : ℝ) : ℂ)*I := by
    rw [z433,z433]
    simp only [z591,ofReal_sub]
    ring
  unfold z635
  rw [div_sub_div _ _ hZ hY,hE,norm_div]
  simp only [norm_mul,norm_conj,norm_I,mul_one,norm_real,𝒵               ]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]

end z139

namespace z139

open Finset Complex

private theorem z340 (x y : ℝ) : |x| ≤ ‖z591 x y‖ := by
  simpa [z591,add_re,mul_re] using abs_re_le_norm (z591 x y)

private theorem z334 (x y : ℝ) : |y| ≤ ‖z591 x y‖ := by
  simpa [z591,add_im,mul_im] using abs_im_le_norm (z591 x y)

private theorem z316 (n k : ℕ) (hn : 0 < n) :
    (∑ j ∈ range k, (2*(n : ℝ))/(((n : ℝ)+j+1)*((n : ℝ)+j))) =
      2-(2*(n : ℝ))/((n : ℝ)+k) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero =>
    simp only [range_zero,sum_empty,𝓢            ,add_zero]
    rw [mul_div_cancel_right₀ _ hnR.ne',sub_self]
  | succ k ih =>
    rw [sum_range_succ,ih,𝕽            ]
    have h₁ : (n : ℝ)+k ≠ 0 := by positivity
    have h₂ : (n : ℝ)+k+1 ≠ 0 := by positivity
    rw [← add_assoc (n : ℝ) (k : ℝ) 1]
    field_simp
    ring

theorem z73 (x : ℤ) (hx : x ≠ 0) (R : ℕ) :
    (∑ y ∈ range R, ‖z635 (x : ℝ) ((y : ℝ)+1)-z635 (x : ℝ) y‖) ≤ 4 := by
  let n := x.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hAbs : |(x : ℝ)| = (n : ℝ) := by
    rw [← Int.cast_abs]
    simpa only [𝒳               ,n] using congrArg (fun j : ℤ => (j : ℝ)) (Int.abs_eq_natAbs x)
  let step (y : ℕ) : ℝ := ‖z635 (x : ℝ) ((y : ℝ)+1)-z635 (x : ℝ) y‖
  have hStep (y : ℕ) :
      step y = 2*(n : ℝ)/(‖z591 x ((y : ℝ)+1)‖*‖z591 x y‖) := by
    unfold step
    rw [z359 hxR,hAbs,add_sub_cancel_left,abs_one,mul_one]
  have hShort (r : ℕ) (hr : r ≤ n) : (∑ y ∈ range r, step y) ≤ 2 := by
    have hCap (y : ℕ) : step y ≤ 2/(n : ℝ) := by
      rw [hStep]
      have h₁ := z340 (x : ℝ) ((y : ℝ)+1)
      have h₂ := z340 (x : ℝ) y
      rw [hAbs] at h₁ h₂
      calc
        _ ≤ 2*(n : ℝ)/((n : ℝ)*n) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hnR hnR)
            (mul_le_mul h₁ h₂ hnR.le (norm_nonneg _))
        _ = _ := by rw [← div_div, mul_div_cancel_right₀ _ hnR.ne']
    calc
      _ ≤ ∑ _ ∈ range r, 2/(n : ℝ) := sum_le_sum fun y _ => hCap y
      _ = (r : ℝ)*(2/(n : ℝ)) := by simp only [sum_const,card_range,nsmul_eq_mul]
      _ ≤ (n : ℝ)*(2/(n : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = _ := by rw [mul_div_assoc',mul_comm (n : ℝ) 2,mul_div_cancel_right₀ _ hnR.ne']
  have hTail (k : ℕ) : (∑ j ∈ range k, step (n+j)) ≤ 2 := by
    have hCap (j : ℕ) :
        step (n+j) ≤ 2*(n : ℝ)/(((n : ℝ)+j+1)*((n : ℝ)+j)) := by
      rw [hStep,𝒹           ]
      have h₁ := z334 (x : ℝ) ((n : ℝ)+j+1)
      have h₂ := z334 (x : ℝ) ((n : ℝ)+j)
      rw [abs_of_nonneg (by positivity)] at h₁
      rw [abs_of_nonneg (by positivity)] at h₂
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _))
    calc
      _ ≤ ∑ j ∈ range k, 2*(n : ℝ)/(((n : ℝ)+j+1)*((n : ℝ)+j)) :=
        sum_le_sum fun j _ => hCap j
      _ = _ := z316 n k hn
      _ ≤ _ := sub_le_self _ (by positivity)
  change (∑ y ∈ range R, step y) ≤ 4
  by_cases hR : R ≤ n
  · linarith [hShort R hR]
  · rw [← 𝖍                 (Nat.le_of_not_ge hR),sum_range_add]
    linarith [hShort n le_rfl,hTail (R-n)]

end z139

namespace z139

open Finset Complex
open scoped ComplexConjugate

private theorem z507 (y : ℕ) :
    z635 0 y = if y = 0 then 0 else -1 := by
  by_cases h : y = 0
  · simp [h,z635,z591]
  · rw [if_neg h]
    have hN : (y : ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
    unfold z635
    rw [z433]
    simp only [z591,ofReal_zero,zero_add,zero_sub,ofReal_natCast,div_neg,div_self hN]

private theorem z34 (x : ℤ) (R : ℕ) :
    (∑ y ∈ range R, ‖z635 (x : ℝ) ((y : ℝ)+1)-z635 (x : ℝ) y‖) ≤ 4 := by
  by_cases hx : x = 0
  · subst x
    rw [Đ            ]
    cases R with
    | zero => simp
    | succ R =>
      simp_rw [← 𝕽            ,z507]
      rw [sum_range_succ']
      simp
  · exact z73 x hx R

private theorem z140 (X : ℕ) (x y : ℤ) :
    ‖z533 X x y‖ ≤ 1 := by
  unfold z533
  split
  · exact z251 _ _
  · simp

private theorem z525 (x y : ℝ) : z635 x (-y) = conj (z635 x y) := by
  have h : z591 x (-y) = conj (z591 x y) := by
    rw [z433]
    simp [z591,sub_eq_add_neg]
  unfold z635
  rw [h,map_div₀]

private theorem z353 (X : ℕ) (x y : ℤ) :
    z533 X x (-y) = conj (z533 X x y) := by
  unfold z533
  rw [neg_sq]
  split
  · rw [𝔧           ,z525]
  · simp

private theorem z501 (g : ℕ → ℝ) (R : ℕ) :
    (∑ i ∈ range R, (g i-g (i+1))) = g 0-g R := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ,ih]; ring

private theorem z36 (x : ℤ) (R X : ℕ) :
    (∑ y ∈ range R, ‖z533 X x ((y : ℤ)+1)-z533 X x y‖) ≤ 5 := by
  let P (y : ℕ) : Prop := x^2+(y : ℤ)^2 ≤ (X : ℤ)
  let g (y : ℕ) : ℝ := if P y then 1 else 0
  let δ (y : ℕ) : ℝ := ‖z635 (x : ℝ) ((y : ℝ)+1)-z635 (x : ℝ) y‖
  have hP (y : ℕ) (hy : P (y+1)) : P y := by
    dsimp [P] at *
    have ht : (0 : ℤ) ≤ y := by positivity
    nlinarith
  have hStep (y : ℕ) :
      ‖z533 X x ((y : ℤ)+1)-z533 X x y‖ ≤
        δ y+(g y-g (y+1)) := by
    have hsucc : ((y+1 : ℕ) : ℤ) = (y : ℤ)+1 := by push_cast; rfl
    have hnonneg : 0 ≤ δ y := norm_nonneg _
    rw [← hsucc]
    change ‖(if P (y+1) then z635 (x : ℝ) (((y+1 : ℕ) : ℤ) : ℝ) else 0) -
      (if P y then z635 (x : ℝ) (((y : ℕ) : ℤ) : ℝ) else 0)‖ ≤ δ y+(g y-g (y+1))
    by_cases hn : P (y+1)
    · have hp := hP y hn
      simp [hn,hp,g,δ]
    · by_cases hp : P y
      · simp only [hn,hp,g,if_false,if_true,zero_sub,norm_neg,sub_zero,𝒳               ]
        linarith [z251 (x : ℝ) (y : ℝ)]
      · simp [hn,hp,g,hnonneg]
  calc
    _ ≤ ∑ y ∈ range R, (δ y+(g y-g (y+1))) := sum_le_sum fun y _ => hStep y
    _ = (∑ y ∈ range R, δ y)+(g 0-g R) := by rw [sum_add_distrib,z501]
    _ ≤ _ := by
      have h0 : g 0 ≤ 1 := by unfold g; split <;> norm_num
      have hR : 0 ≤ g R := by unfold g; split <;> norm_num
      linarith [z34 x R]

private theorem z273 (w : ℤ → ℂ) (R : ℕ) (K : ℝ)
    (hEnd : ∀ y, ‖w y‖ ≤ 1)
    (hEven : ∀ y : ℤ, ‖w (-(y+1)+1)-w (-(y+1))‖ = ‖w (y+1)-w y‖)
    (hBase : (∑ i ∈ range R, ‖w ((i : ℤ)+1)-w (i : ℤ)‖) ≤ K) :
    z554 w (-(R : ℤ)) (2*R+1) ≤ 1+2*K := by
  let step (y : ℤ) : ℝ := ‖w (y+1)-w y‖
  have hReflect :
      (∑ i ∈ range R, step (-(R : ℤ)+i)) = ∑ i ∈ range R, step (i : ℤ) := by
    rw [← sum_range_reflect (fun i => step (-(R : ℤ)+i)) R]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : -(R : ℤ)+((R-1-i : ℕ) : ℤ) = -((i : ℤ)+1) := by omega
    rw [he]
    exact hEven (i : ℤ)
  have hPos :
      (∑ i ∈ range R, step (-(R : ℤ)+((R+i : ℕ) : ℤ))) = ∑ i ∈ range R, step (i : ℤ) := by
    apply sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring
  have hN : 2*R+1-1 = R+R := by omega
  unfold z554
  change ‖w (-(R : ℤ)+((2*R+1-1 : ℕ) : ℤ))‖ +
    (∑ i ∈ range (2*R+1-1), ‖w (-(R : ℤ)+((i+1 : ℕ) : ℤ))-w (-(R : ℤ)+i)‖) ≤ 1+2*K
  have hstep (i : ℕ) :
      ‖w (-(R : ℤ)+((i+1 : ℕ) : ℤ))-w (-(R : ℤ)+i)‖ = step (-(R : ℤ)+i) := by
    dsimp [step]
    rw [← add_assoc]
  simp_rw [hstep]
  rw [hN,sum_range_add,hReflect,hPos]
  linarith [hEnd (-(R : ℤ)+((R+R : ℕ) : ℤ))]

private theorem z155 (x : ℤ) (R X : ℕ) :
    z554 (z533 X x) (-(R : ℤ)) (2*R+1) ≤ 11 := by
  refine (z273 (z533 X x) R 5 (z140 X x) ?_ ?_).trans
    (by norm_num)
  · intro y
    have h : -(y+1)+1 = -y := by omega
    rw [h,z353,z353,← map_sub,norm_conj,norm_sub_rev]
  · exact z36 x R X

private theorem z227 (y : ℤ) (R X : ℕ) :
    z554 (fun x => z533 X x y) (-(R : ℤ)) (2*R+1) ≤ 11 := by
  have h (x : ℤ) : z533 X x y = -z533 X (-y) x := by
    have he : (-y)^2+x^2 = x^2+y^2 := by ring
    unfold z533
    rw [he]
    push_cast
    split
    · rw [z370,neg_neg]
    · simp
  have hstep (i j : ℤ) :
      ‖z533 X i y-z533 X j y‖ =
        ‖z533 X (-y) i-z533 X (-y) j‖ := by
    rw [h i,h j,show -z533 X (-y) i - -z533 X (-y) j =
      -(z533 X (-y) i-z533 X (-y) j) by ring,norm_neg]
  unfold z554
  simp only [hstep]
  have hEndpoint (i : ℤ) : ‖z533 X i y‖ = ‖z533 X (-y) i‖ := by
    rw [h i,norm_neg]
  rw [hEndpoint]
  exact z155 (-y) R X

theorem z55 {f : ℤ → ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, 𝒾                 (fun x => f x y) (m : ℤ))
    (hy : ∀ x, 𝒾                 (f x) (m : ℤ)) (R X : ℕ) :
    ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      z533 X (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      4*m*A*11*((2*R+1 : ℕ) : ℝ) :=
  z250 hm hA hx hy (-(R : ℤ)) (2*R+1)
    (fun y => z227 y R X) (fun x => z155 x R X)
    (Or.inr (z210 R X))

end z139

namespace z139

open Finset

abbrev z517 (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) 0

private def z493 (m : ℕ) (x y : ℤ) : z517 m := ⟨(x : ZMod m),(y : ZMod m)⟩

private theorem z86 (m : ℕ) (y : ℤ) :
    𝒾                 (fun x => z493 m x y) (m : ℤ) := by
  intro x
  simp [z493,Ğ           ,𝒳               ]

private theorem z64 (m : ℕ) (x : ℤ) :
    𝒾                 (z493 m x) (m : ℤ) := by
  intro y
  simp [z493,Ğ           ,𝒳               ]

theorem z26 {m : ℕ} [NeZero m]
    {χ : MulChar (z517 m) ℂ} (hχ : χ ≠ 1) :
    z627 (fun x => z627 (fun y => χ (z493 m x y)) m) m = 0 := by
  classical
  let e := (Ċ             m).toEquiv
  let q := (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  let : Fintype (z517 m) := 𝖎               (ZMod m × ZMod m) q
  have hCast (i : Fin m) : (e i : ZMod m) = (i.val : ZMod m) := by
    have hVal : (e i).val = i.val := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ m => rfl
    rw [← hVal,𝒲                    ]
  have hSum : (∑ i ∈ range m, ∑ j ∈ range m,
      χ (z493 m (i : ℤ) (j : ℤ))) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m, χ (z493 m (i : ℤ) (j : ℤ))) m]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => χ (z493 m (_ : ℤ) (j : ℤ))) m]
    rw [← ć                     ]
    let E := (Equiv.prodCongr e e).trans q
    have hE (z : Fin m × Fin m) :
        χ (z493 m (z.1.val : ℤ) (z.2.val : ℤ)) = χ (E z) := by
      simp only [z493,E,Equiv.trans_apply,Equiv.prodCongr_apply,q,
        QuadraticAlgebra.equivProd_symm_apply,𝒳               ]
      congr 1
      ext <;> exact (hCast _).symm
    rw [𝓸                 E _ _ hE]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  unfold z627
  rw [← sum_div,hSum,zero_div,zero_div]

end z139

namespace z139

open Finset

private noncomputable def z573 (X : ℕ) (x y : ℤ) : ℂ :=
  if x^2+y^2 ≤ (X : ℤ) then 1 else 0

private theorem z429 (X : ℕ) (x y : ℤ) :
    z573 X x (-y) = z573 X x y := by
  unfold z573
  rw [neg_sq]

private theorem z385 (X : ℕ) (x y : ℤ) :
    z573 X x y = z573 X y x := by
  unfold z573
  rw [add_comm]

private theorem z163 (x : ℤ) (R X : ℕ) :
    z554 (z573 X x) (-(R : ℤ)) (2*R+1) ≤ 3 := by
  refine (z273 (z573 X x) R 1 ?_ ?_ ?_).trans (by norm_num)
  · intro y
    unfold z573
    split <;> simp
  · intro y
    have h : -(y+1)+1 = -y := by omega
    rw [h,z429,z429,norm_sub_rev]
  · let P (y : ℕ) : Prop := x^2+(y : ℤ)^2 ≤ (X : ℤ)
    let g (y : ℕ) : ℝ := if P y then 1 else 0
    have hP (y : ℕ) (hy : P (y+1)) : P y := by
      dsimp [P] at *
      have ht : (0 : ℤ) ≤ y := by positivity
      nlinarith
    have hg (y : ℕ) : ‖z573 X x ((y : ℤ)+1)-z573 X x y‖ = g y-g (y+1) := by
      change ‖(if P (y+1) then (1 : ℂ) else 0) - (if P y then 1 else 0)‖ = g y-g (y+1)
      by_cases hn : P (y+1)
      · simp [g,hn,hP y hn]
      · by_cases hp : P y <;> simp [g,hn,hp]
    simp_rw [hg]
    rw [z501]
    have h0 : g 0 ≤ 1 := by unfold g; split <;> norm_num
    have hR : 0 ≤ g R := by unfold g; split <;> norm_num
    linarith

theorem z48 {f : ℤ → ℤ → ℂ} {m : ℕ} {A : ℝ}
    (hm : 0 < m) (hA : ∀ x y, ‖f x y‖ ≤ A)
    (hx : ∀ y, 𝒾                 (fun x => f x y) (m : ℤ))
    (hy : ∀ x, 𝒾                 (f x) (m : ℤ))
    (hMean : z627 (fun x => z627 (f x) m) m = 0) (R X : ℕ) :
    ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      z573 X (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      4*m*A*3*((2*R+1 : ℕ) : ℝ) := by
  apply z250 hm hA hx hy _ _ _ _ (Or.inl hMean)
  · intro y
    simpa only [z385 X _ y] using z163 y R X
  · exact fun x => z163 x R X

end z139

namespace z139

open Finset

private theorem z22 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (z : z517 m) : ‖χ z‖ ≤ 1 := by
  let q := (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  let : Fintype (z517 m) := 𝖎               (ZMod m × ZMod m) q
  by_cases h : IsUnit z
  · obtain ⟨u,rfl⟩ := h
    suffices ‖χ (u : z517 m)‖ = 1 from this.le
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      (ĝ            (α := (z517 m)ˣ)).ne').mp ?_
    rw [← norm_pow,← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one,
      norm_one]
  · rw [χ.map_nonunit h,norm_zero]
    exact zero_le_one

theorem z27 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (R X : ℕ) :
    (χ ≠ 1 →
      ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
        z573 X (-(R : ℤ)+i) (-(R : ℤ)+j)*
          χ (z493 m (-(R : ℤ)+i) (-(R : ℤ)+j))‖ ≤
        12*m*((2*R+1 : ℕ) : ℝ)) ∧
    (‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      z533 X (-(R : ℤ)+i) (-(R : ℤ)+j)*
        χ (z493 m (-(R : ℤ)+i) (-(R : ℤ)+j))‖ ≤
      44*m*((2*R+1 : ℕ) : ℝ)) := by
  let f (x y : ℤ) := χ (z493 m x y)
  have hA (x y : ℤ) : ‖f x y‖ ≤ 1 := z22 χ _
  have hx (y : ℤ) : 𝒾                 (fun x => f x y) (m : ℤ) := by
    intro x
    exact congrArg χ (z86 m y x)
  have hy (x : ℤ) : 𝒾                 (f x) (m : ℤ) := by
    intro y
    exact congrArg χ (z64 m x y)
  constructor
  · intro hχ
    have h := z48 (NeZero.pos m) hA hx hy
      (z26 hχ) R X
    convert h using 1 <;> ring
  · have h := z55 (NeZero.pos m) hA hx hy R X
    convert h using 1 <;> ring

end z139

namespace z139

open Finset

private def z585 (z : ℤ × ℤ) : ℕ := z.1.natAbs^2+z.2.natAbs^2

private theorem z423 (z : ℤ × ℤ) :
    (z585 z : ℤ) = z.1^2+z.2^2 := by
  simp only [z585, Int.natCast_add,Int.natCast_pow,𝓷                 ,sq_abs]

private noncomputable def z606 (R : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(R : ℤ)) R) ×ˢ (Icc (-(R : ℤ)) R)

private theorem z230 {z : ℤ × ℤ} {N : ℕ} (h : z585 z ≤ N) :
    z ∈ z606 N.sqrt := by
  rw [z585] at h
  have hleft : z.1.natAbs ≤ N.sqrt := 𝕣.mpr            (le_trans (Nat.le_add_right _ _) h)
  have hright : z.2.natAbs ≤ N.sqrt := 𝕣.mpr            (le_trans (Nat.le_add_left _ _) h)
  have hleft' : |z.1| ≤ (N.sqrt : ℤ) := by
    have hleft'' : (z.1.natAbs : ℤ) ≤ (N.sqrt : ℤ) := by exact_mod_cast hleft
    simpa only [𝓷                 ] using hleft''
  have hright' : |z.2| ≤ (N.sqrt : ℤ) := by
    have hright'' : (z.2.natAbs : ℤ) ≤ (N.sqrt : ℤ) := by exact_mod_cast hright
    simpa only [𝓷                 ] using hright''
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hleft'),mem_Icc.mpr (abs_le.mp hright')⟩

private noncomputable def z574 (n : ℕ) : Finset (ℤ × ℤ) :=
  (z606 n.sqrt).filter (fun z => z585 z = n)

private theorem z206 {G : Type*} [AddCommMonoid G] (a : ℤ × ℤ → G) (N : ℕ) :
    (∑ n ∈ range N, ∑ z ∈ z574 n, a z) =
      ∑ z ∈ (z606 N.sqrt).filter (fun z => z585 z < N), a z := by
  let t := (z606 N.sqrt).filter (fun z => z585 z < N)
  have hFiber (n : ℕ) (hn : n ∈ range N) : z574 n = t.filter (fun z => z585 z=n) := by
    ext z
    simp only [z574,t,mem_filter]
    constructor
    · rintro ⟨_,hz⟩
      have hlt : z585 z < N := hz ▸ mem_range.mp hn
      exact ⟨⟨z230 hlt.le,hlt⟩,hz⟩
    · rintro ⟨_,hz⟩
      exact ⟨z230 hz.le,hz⟩
  calc
    _ = ∑ n ∈ range N, ∑ z ∈ t.filter (fun z => z585 z=n), a z := by
      apply sum_congr rfl
      intro n hn
      rw [hFiber n hn]
    _ = _ := sum_fiberwise_of_maps_to (g := z585)
      (fun z hz => mem_range.mpr (mem_filter.mp hz).2) a

private theorem z500 {G : Type*} [AddCommMonoid G] (a : ℤ × ℤ → G) (R : ℕ) :
    (∑ z ∈ z606 R, a z) =
      ∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1), a (-(R : ℤ)+i,-(R : ℤ)+j) := by
  have hN : ((R : ℤ)+1-(-(R : ℤ))).toNat = 2*R+1 := by omega
  unfold z606
  rw [sum_product,Int.Icc_eq_finset_map,hN]
  simp only [sum_map,Function.Embedding.trans_apply,Nat.castEmbedding_apply,addLeftEmbedding_apply]

private theorem z466 (R : ℕ) : (z606 R).card = (2*R+1)^2 := by
  have hN : ((R : ℤ)+1-(-(R : ℤ))).toNat = 2*R+1 := by omega
  simp only [z606,card_product,Int.card_Icc,hN,pow_two]

private noncomputable def z536 (angular : Bool) (z : ℤ × ℤ) : ℂ :=
  if angular then z635 z.1 z.2 else 1

private noncomputable def z333 {m : ℕ} (χ : MulChar (z517 m) ℂ)
    (angular : Bool) (n : ℕ) : ℂ :=
  ∑ z ∈ z574 n, z536 angular z*χ (z493 m z.1 z.2)

private theorem z107 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (angular : Bool) (N : ℕ) :
    (∑ n ∈ range N, ‖z333 χ angular n‖) ≤ 9*(N : ℝ) := by
  by_cases hN : N=0
  · simp [hN]
  have hSize : (z606 N.sqrt).card ≤ 9*N := by
    rw [z466]
    have hSq := Ŕ            N
    have hS : 1 ≤ N.sqrt := 𝕣.mpr            (by simpa using 𝓳.mpr                      hN)
    have hLe : 2*N.sqrt+1 ≤ 3*N.sqrt := by omega
    exact (Nat.pow_le_pow_left hLe 2).trans (by nlinarith only [hSq])
  calc
    _ ≤ ∑ n ∈ range N, ∑ z ∈ z574 n, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      rw [norm_mul]
      have hf : ‖z536 angular z‖ ≤ 1 := by
        cases angular
        · simp [z536]
        · exact z251 _ _
      exact mul_le_one₀ hf (norm_nonneg _) (z22 χ _)
    _ ≤ _ := by
      rw [z206]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have hCard := (card_filter_le (z606 N.sqrt) (fun z => z585 z < N)).trans hSize
      exact_mod_cast hCard

end z139

namespace z139

open Finset

private theorem z19 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hχ : angular = false → χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, z333 χ angular n‖ ≤ ((m : ℝ)*132)*𝓗         N := by
  by_cases hN : N = 0
  · simp [hN]
  let R := N.sqrt
  let X := N-1
  let f (x y : ℤ) := χ (z493 m x y)
  let w (x y : ℤ) := if angular then z533 X x y else z573 X x y
  have hIff (z : ℤ × ℤ) : z585 z < N ↔ z.1^2+z.2^2 ≤ (X : ℤ) := by
    rw [← z423]
    change z585 z < N ↔ (z585 z : ℤ) ≤ ((N-1 : ℕ) : ℤ)
    omega
  have hLocal (z : ℤ × ℤ) :
      (if z585 z < N then z536 angular z*f z.1 z.2 else 0) =
        w z.1 z.2*f z.1 z.2 := by
    by_cases hs : z585 z < N
    · have h := (hIff z).mp hs
      cases angular <;> simp [hs,z536,w,z533,z573,h]
    · have h : ¬z.1^2+z.2^2 ≤ (X : ℤ) := fun hz => hs ((hIff z).mpr hz)
      cases angular <;> simp [hs,w,z533,z573,h]
  simp only [z333]
  rw [z206,sum_filter,z500]
  change ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
     (if z585 (-(R : ℤ)+i,-(R : ℤ)+j) < N then
         z536 angular (-(R : ℤ)+i,-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)
       else 0)‖ ≤ _
  simp_rw [hLocal]
  have hSum : ‖∑ i ∈ range (2*R+1), ∑ j ∈ range (2*R+1),
      w (-(R : ℤ)+i) (-(R : ℤ)+j)*f (-(R : ℤ)+i) (-(R : ℤ)+j)‖ ≤
      44*m*((2*R+1 : ℕ) : ℝ) := by
    have h := z27 χ R X
    cases angular with
    | true => exact h.2
    | false =>
      refine (h.1 (hχ rfl)).trans ?_
      gcongr <;> norm_num
  have hSq : (R : ℝ)^2 ≤ N := by exact_mod_cast Ŕ            N
  have hRs : (R : ℝ) ≤ 𝓗         N := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rwa [𝔱            (by positivity)]
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast 𝓳.mpr                      hN
  have hOne : (1 : ℝ) ≤ 𝓗         N := by
    simpa only [Real.sqrt_one] using 𝖉                 hNR
  refine hSum.trans ?_
  push_cast
  have hR : 2*(R : ℝ)+1 ≤ 3*𝓗         N := by linarith
  calc
    _ ≤ 44*m*(3*𝓗         N) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

end z139

namespace z139

open Finset

private noncomputable def invNat (n : ℕ) : ℝ := (n : ℝ)⁻¹
private noncomputable def invSqrt (n : ℕ) : ℝ := (𝓗         n)⁻¹

private theorem z409 (n : ℕ) (hn : 0 < n) :
    (invNat n-invNat (n+1))*𝓗         (n+1 : ℕ) ≤ 3*(invSqrt n-invSqrt (n+1)) := by
  let a := 𝓗         (n : ℝ)
  let b := 𝓗         (n+1 : ℕ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := 𝔈                    hnR
  have hb : 0 < b := 𝔈                    (by positivity)
  have ha2 : a^2 = (n : ℝ) := 𝔱            hnR.le
  have hb2 : b^2 = (n : ℝ)+1 := by
    unfold b
    rw [𝔱            (by positivity),𝒹           ,𝓀           ]
  have hab : a ≤ b := 𝖉                 (by exact_mod_cast 𝕁           n)
  have hbcap : b ≤ 2*a := by
    apply (sq_le_sq₀ hb.le (by positivity)).mp
    rw [mul_pow,ha2,hb2]
    have hnR' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hf : (a+b)/a ≤ 3 := (div_le_iff₀ ha).mpr (by linarith)
  change ((n : ℝ)⁻¹-((n+1 : ℕ) : ℝ)⁻¹)*b ≤ 3*(a⁻¹-b⁻¹)
  have hnB : ((n+1 : ℕ) : ℝ) = b^2 := by simpa [𝒹           ] using hb2.symm
  rw [← ha2,hnB]
  have hEq : ((a^2)⁻¹-(b^2)⁻¹)*b = ((a+b)/a)*(a⁻¹-b⁻¹) := by
    field_simp
    ring
  rw [hEq]
  apply mul_le_mul_of_nonneg_right hf
  exact sub_nonneg.mpr (inv_le_inv₀ hb ha |>.mpr hab)

private theorem z369 {N : ℕ} (hN : 2 ≤ N) :
    invNat (N-1)*𝓗         N ≤ 2*invSqrt N := by
  have hn : (0 : ℝ) < N := by positivity
  have hS : 0 < 𝓗         N := 𝔈                    hn
  have hP : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
  have hNN : (N : ℝ) ≤ 2*((N-1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2*(N-1) by omega)
  unfold invNat invSqrt
  rw [inv_mul_eq_div,← div_eq_mul_inv]
  apply (div_le_div_iff₀ hP hS).mpr
  rwa [← pow_two,𝔱            hn.le]

theorem z222 {f : ℕ → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hF : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ C*𝓗         n)
    {M N : ℕ} (hM : 0 < M) (hMN : M < N) :
    ‖∑ i ∈ Ico M N, invNat i • f i‖ ≤ 5*C*invSqrt M := by
  let S (n : ℕ) := ∑ i ∈ range n, f i
  have hPos (i : ℕ) : 0 ≤ invNat i := by unfold invNat; positivity
  have hDec (i : ℕ) (hi : M ≤ i) : invNat (i+1) ≤ invNat i := by
    have hi' : (0 : ℝ) < i := by exact_mod_cast (hM.trans_le hi)
    exact inv_le_inv₀ (by positivity) hi' |>.mpr (by exact_mod_cast 𝕁           i)
  have hPart := sum_Ico_by_parts invNat f hMN
  change (∑ i ∈ Ico M N, invNat i • f i) = invNat (N-1) • S N -
    invNat M • S M - ∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1) at hPart
  rw [hPart]
  have hTop : ‖invNat (N-1) • S N‖ ≤ C*(2*invSqrt N) := by
    rw [norm_smul,𝒵               ,abs_of_nonneg (hPos _)]
    calc
      _ ≤ invNat (N-1)*(C*𝓗         N) := mul_le_mul_of_nonneg_left (hF N) (hPos _)
      _ = C*(invNat (N-1)*𝓗         N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (z369 (by omega)) hC
  have hBot : ‖invNat M • S M‖ ≤ C*invSqrt M := by
    rw [norm_smul,𝒵               ,abs_of_nonneg (hPos _)]
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hr : (𝓗         M)^2 = (M : ℝ) := 𝔱            hMR.le
    have hs : 𝓗         M ≠ 0 := (𝔈                    hMR).ne'
    calc
      _ ≤ invNat M*(C*𝓗         M) := mul_le_mul_of_nonneg_left (hF M) (hPos _)
      _ = _ := by
        have hWeight : invNat M = ((𝓗         M)^2)⁻¹ := by rw [hr,invNat]
        rw [hWeight,invSqrt]
        field_simp
  have hSum :
      ‖∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1)‖ ≤
        3*C*(invSqrt M-invSqrt (N-1)) := by
    calc
      _ ≤ ∑ i ∈ Ico M (N-1), 3*C*(invSqrt i-invSqrt (i+1)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        have hD := hDec i (mem_Ico.mp hi).1
        rw [norm_smul,𝒵               ,abs_of_nonpos (sub_nonpos.mpr hD),neg_sub]
        calc
          _ ≤ (invNat i-invNat (i+1))*(C*𝓗         (i+1 : ℕ)) :=
            mul_le_mul_of_nonneg_left (hF _) (sub_nonneg.mpr hD)
          _ = C*((invNat i-invNat (i+1))*𝓗         (i+1 : ℕ)) := by ring
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_left
              (z409 i (hM.trans_le (mem_Ico.mp hi).1)) hC
            linarith only [hh]
      _ = _ := by
        rw [← mul_sum]
        simp_rw [← neg_sub (invSqrt (_+1)) (invSqrt _),sum_neg_distrib]
        rw [sum_Ico_sub _ (by omega),neg_sub]
  have hMon : invSqrt N ≤ invSqrt (N-1) := by
    have hN' : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
    have hs := 𝖉                 (by exact_mod_cast Ş          N 1 : ((N-1 : ℕ) : ℝ) ≤ N)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hM.trans hMN
    exact (inv_le_inv₀ (𝔈                    hNR) (𝔈                    hN')).mpr hs
  have hL : 0 ≤ invSqrt (N-1) := by unfold invSqrt; positivity
  calc
    _ ≤ ‖invNat (N-1) • S N‖ + ‖invNat M • S M‖ +
        ‖∑ i ∈ Ico M (N-1), (invNat (i+1)-invNat i) • S (i+1)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ C*(2*invSqrt N) + C*invSqrt M + 3*C*(invSqrt M-invSqrt (N-1)) :=
      add_le_add (add_le_add hTop hBot) hSum
    _ ≤ _ := by
      have hZ : 0 ≤ invSqrt M := by unfold invSqrt; positivity
      nlinarith only [mul_le_mul_of_nonneg_left hMon hC,mul_nonneg hC hL,mul_nonneg hC hZ]

end z139

namespace z139

open Finset

private theorem z263 {g : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hg : ∀ n, 0 ≤ g n)
    (hMass : ∀ n, (∑ i ∈ range n, g i) ≤ A*n) (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ range N, invNat i*g i) ≤ A*(3+𝒞        N) := by
  have h1 : 1 ≤ N := hN
  rw [← sum_range_add_sum_Ico _ h1]
  simp only [range_one,sum_singleton,invNat,𝓢            ,inv_zero,zero_mul,zero_add]
  by_cases hN' : N=1
  · simp [hN',mul_nonneg hA (by norm_num : (0 : ℝ) ≤ 3)]
  have hTR : 1 < N := lt_of_le_of_ne h1 (Ne.symm hN')
  let S (n : ℕ) := ∑ i ∈ range n, g i
  have hp := sum_Ico_by_parts invNat g hTR
  simp only [smul_eq_mul] at hp
  change (∑ i ∈ Ico 1 N, invNat i*g i) = invNat (N-1)*S N-invNat 1*S 1-
    ∑ i ∈ Ico 1 (N-1), (invNat (i+1)-invNat i)*S (i+1) at hp
  change (∑ i ∈ Ico 1 N, invNat i*g i) ≤ _
  rw [hp,sub_eq_add_neg,sub_eq_add_neg,← sum_neg_distrib]
  have hStart : 0 ≤ invNat 1*S 1 := by
    exact mul_nonneg (by unfold invNat; positivity) (sum_nonneg fun i _ => hg i)
  have hTop : invNat (N-1)*S N ≤ 2*A := by
    have hR : (0 : ℝ) < (N-1 : ℕ) := by exact_mod_cast (show 0 < N-1 by omega)
    have hNum : (N : ℝ) ≤ 2*((N-1 : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2*(N-1) by omega)
    calc
      _ ≤ invNat (N-1)*(A*(N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hMass N) (by unfold invNat; positivity)
      _ = A*((N : ℝ)/((N-1 : ℕ) : ℝ)) := by rw [invNat,div_eq_mul_inv]; ring
      _ ≤ A*2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hNum) hA
      _ = _ := mul_comm _ _
  have hSteps : (∑ i ∈ Ico 1 (N-1), -((invNat (i+1)-invNat i)*S (i+1))) ≤
      A*(1+𝒞        N) := by
    calc
      _ ≤ ∑ i ∈ Ico 1 (N-1), A*invNat i := by
        apply sum_le_sum
        intro i hi
        have hiR : (0 : ℝ) < i := by exact_mod_cast (mem_Ico.mp hi).1
        have hDelta : 0 ≤ invNat i-invNat (i+1) := by
          unfold invNat
          exact sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hiR).mpr (by exact_mod_cast 𝕁           i))
        have hStep : (invNat i-invNat (i+1))*((i+1 : ℕ) : ℝ) = invNat i := by
          unfold invNat
          rw [𝒹           ,𝓀           ]
          have hi' : (i : ℝ)+1 ≠ 0 := by positivity
          field_simp
          ring
        rw [← neg_mul,neg_sub]
        calc
          _ ≤ (invNat i-invNat (i+1))*(A*((i+1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hMass _) hDelta
          _ = A*((invNat i-invNat (i+1))*((i+1 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hStep]
      _ = A*(∑ i ∈ Ico 1 (N-1), invNat i) := by rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        calc
          _ ≤ (harmonic N : ℝ) := by
            unfold invNat
            rw [harmonic_eq_sum_Icc]
            push_cast
            apply sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_Ico] at hi
              exact mem_Icc.mpr ⟨hi.1,by omega⟩
            · intro _ _ _
              positivity
          _ ≤ _ := harmonic_le_one_add_log N
  linarith only [hTop,hSteps,hStart]

theorem z177 {f : ℕ → ℂ} (m : ℕ) (hm : 0 < m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n)
    (hCancel : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ ((m : ℝ)*B)*𝓗         n)
    (N : ℕ) :
    ‖∑ i ∈ range N, invNat i • f i‖ ≤ A*(3+𝒞        (m^2 : ℕ))+5*B := by
  let M := m^2
  have hM : 0 < M := pow_pos hm _
  have hMassN (k : ℕ) (hk : k ≤ M) :
      ‖∑ i ∈ range k, invNat i • f i‖ ≤ A*(3+𝒞        M) := by
    calc
      _ ≤ ∑ i ∈ range k, ‖invNat i • f i‖ := norm_sum_le _ _
      _ = ∑ i ∈ range k, invNat i*‖f i‖ := by
        apply sum_congr rfl
        intro i _
        rw [norm_smul,𝒵               ,abs_of_nonneg]
        unfold invNat
        positivity
      _ ≤ ∑ i ∈ range M, invNat i*‖f i‖ :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => by unfold invNat; positivity)
      _ ≤ _ := z263 hA (fun i => norm_nonneg _) hMass M hM
  by_cases hNM : N ≤ M
  · exact (hMassN N hNM).trans (le_add_of_nonneg_right (by positivity))
  have hMN : M < N := Nat.lt_of_not_ge hNM
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hTail := z222 (show 0 ≤ (m : ℝ)*B by positivity) hCancel hM hMN
  have hEq : 5*((m : ℝ)*B)*invSqrt M = 5*B := by
    unfold M invSqrt
    rw [𝒻           ,Ĕ            hmR.le]
    field_simp
  rw [hEq] at hTail
  rw [← sum_range_add_sum_Ico _ hMN.le]
  exact (norm_add_le _ _).trans (add_le_add (hMassN M le_rfl) hTail)

end z139

namespace z139

open Finset Filter

private theorem z124 {f : ℕ → ℂ} {w : ℕ → ℝ} {C : ℝ}
    (hF : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ C)
    (hW0 : ∀ n, 0 ≤ w n) (hW : Antitone w) (N : ℕ) :
    ‖∑ i ∈ range N, w i • f i‖ ≤ C*w 0 := by
  let S (n : ℕ) := ∑ i ∈ range n, f i
  have hPart := sum_range_by_parts w f N
  change (∑ i ∈ range N, w i • f i) = w (N-1) • S N -
    ∑ i ∈ range (N-1), (w (i+1)-w i) • S (i+1) at hPart
  rw [hPart]
  calc
    _ ≤ ‖w (N-1) • S N‖ + ‖∑ i ∈ range (N-1), (w (i+1)-w i) • S (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ w (N-1)*C + ∑ i ∈ range (N-1), (w i-w (i+1))*C := by
      apply add_le_add
      · rw [norm_smul,𝒵               ,abs_of_nonneg (hW0 _)]
        exact mul_le_mul_of_nonneg_left (hF N) (hW0 _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        have hD := sub_nonneg.mpr (hW (𝕁           i))
        rw [norm_smul,𝒵               ,abs_of_nonpos (sub_nonpos.mpr (hW (𝕁           i))),neg_sub]
        exact mul_le_mul_of_nonneg_left (hF _) hD
    _ = _ := by
      rw [← sum_mul]
      have hTel (k : ℕ) : (∑ i ∈ range k, (w i-w (i+1))) = w 0-w k := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,ih]; ring
      rw [hTel]
      ring

theorem z213 {f : ℕ → ℂ} (m : ℕ) (hm : 0 < m)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n)
    (hCancel : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ ((m : ℝ)*B)*𝓗         n)
    {s : ℝ} (hs : 1 < s)
    (hS : Summable (fun n : ℕ => (n : ℝ)^(-s) • f n)) :
    ‖∑' n : ℕ, (n : ℝ)^(-s) • f n‖ ≤ A*(3+𝒞        (m^2 : ℕ))+5*B := by
  let w (n : ℕ) : ℝ := if n=0 then 1 else (n : ℝ)^(1-s)
  let g (n : ℕ) : ℂ := invNat n • f n
  have hW0 (n : ℕ) : 0 ≤ w n := by unfold w; split <;> positivity
  have hW : Antitone w := by
    intro a b hab
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [w,ha,hb]
      · simp only [w,ha,hb,if_true,if_false]
        have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast 𝓳.mpr                      hb
        exact 𝕺                                    hB1 (by linarith)
    · have hb : b ≠ 0 := fun hz => ha (𝓴                      (hz ▸ hab))
      simp only [w,ha,hb,if_false]
      have hAp : (0 : ℝ) < a := by exact_mod_cast 𝒩                  ha
      exact 𝔛                           hAp (by exact_mod_cast hab) (by linarith)
  have hTerm (n : ℕ) : (n : ℝ)^(-s) • f n = w n • g n := by
    by_cases hn : n = 0
    · simp [hn,w,g,invNat,𝔟              (show -s ≠ 0 by linarith)]
    have hnp : (0 : ℝ) < n := by exact_mod_cast 𝒩                  hn
    simp only [w,hn,if_false,g,invNat,smul_smul]
    rw [← 𝓲                ,← 𝓯             hnp]
    congr 2
    ring
  apply le_of_tendsto hS.hasSum.tendsto_sum_nat.norm
  filter_upwards with N
  simp only [hTerm]
  have hG (n : ℕ) : ‖∑ i ∈ range n, g i‖ ≤ A*(3+𝒞        (m^2 : ℕ))+5*B :=
    z177 m hm hA hB hMass hCancel n
  have h := z124 hG hW0 hW N
  have hWz : w 0 = 1 := by simp [w]
  rwa [hWz,mul_one] at h

end z139

namespace z139

open Finset

private theorem z476 {g w : ℕ → ℝ} {A : ℝ}
    (hW0 : ∀ n, 0 ≤ w n) (hW : Antitone w)
    (hMass : ∀ n, (∑ i ∈ range n, g i) ≤ A*n) (N : ℕ) :
    (∑ i ∈ range N, w i*g i) ≤ ∑ i ∈ range N, w i*A := by
  have hG := sum_range_by_parts w g N
  have hA := sum_range_by_parts w (fun _ => A) N
  simp only [smul_eq_mul,sum_const,card_range,nsmul_eq_mul] at hG hA
  rw [hG,hA]
  apply sub_le_sub
  · simpa only [mul_comm A] using mul_le_mul_of_nonneg_left (hMass N) (hW0 _)
  · apply sum_le_sum
    intro i _
    have hd := sub_nonpos.mpr (hW (𝕁           i))
    simpa only [mul_comm A] using mul_le_mul_of_nonpos_left (hMass (i+1)) hd

theorem z18 {f : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ‖(n : ℝ)^(-s) • f n‖) := by
  let w (n : ℕ) : ℝ := if n=0 then 1 else (n : ℝ)^(-s)
  have hW0 (n : ℕ) : 0 ≤ w n := by unfold w; split <;> positivity
  have hW : Antitone w := by
    intro a b hab
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · simp [w,ha,hb]
      · simp only [w,ha,hb,if_true,if_false]
        have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast 𝓳.mpr                      hb
        exact 𝕺                                    hb₁ (by linarith)
    · have hb : b ≠ 0 := fun hz => ha (𝓴                      (hz ▸ hab))
      simp only [w,ha,hb,if_false]
      have hap : (0 : ℝ) < a := by exact_mod_cast 𝒩                  ha
      exact 𝔛                           hap (by exact_mod_cast hab) (by linarith)
  have hS : Summable w := by
    apply (summable_nat_add_iff 1).mp
    have h := (summable_nat_add_iff 1).mpr
      (𝓒.mpr                      (show -s < -1 by linarith))
    simpa [w] using h
  have hSeq : Summable (fun i : ℕ => w i*A) := hS.mul_right A
  refine summable_of_sum_range_le (fun i => norm_nonneg _) (c := ∑' i, w i*A) ?_
  intro N
  calc
    _ ≤ ∑ i ∈ range N, w i*‖f i‖ := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,𝒵               ,abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hi : i = 0
      · simp [w,hi,𝔟              (show -s ≠ 0 by linarith)]
      · simp [w,hi]
    _ ≤ ∑ i ∈ range N, w i*A := z476 hW0 hW hMass N
    _ ≤ _ := hSeq.sum_le_tsum _ (fun i _ => mul_nonneg (hW0 i) hA)

theorem z43 {f : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hMass : ∀ n, (∑ i ∈ range n, ‖f i‖) ≤ A*n) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (n : ℝ)^(-s) • f n) :=
  (z18 hA hMass hs).of_norm

end z139

namespace z139

theorem z72 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hχ : angular = false → χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    ‖∑' n : ℕ, (n : ℝ)^(-s) • z333 χ angular n‖ ≤
      9*(3+𝒞        (m^2 : ℕ))+660 := by
  have hMass := z107 χ angular
  have hCancel := z19 χ angular hχ
  have hS := z43 (by norm_num : (0 : ℝ) ≤ 9) hMass hs
  have h := z213 m (NeZero.pos m) (by norm_num : (0 : ℝ) ≤ 9)
    (by norm_num : (0 : ℝ) ≤ 132) hMass hCancel hs hS
  norm_num at h ⊢
  exact h

end z139

namespace z139

def z582 (z : GaussianInt) := z.norm.natAbs

private theorem z471 (u v : GaussianInt) :
    z582 (u*v) = z582 u*z582 v := by
  simp only [z582,Zsqrtd.norm_mul,Ć             ]

private theorem z307 (n : ℕ) :
    z582 (n : GaussianInt) = n*n := by
  rw [z582,Zsqrtd.norm_natCast,Ć             ,𝖃                 ]

private theorem z489 (z : GaussianInt) : z ∣ (z582 z : GaussianInt) := by
  refine ⟨star z,?_⟩
  have h := Zsqrtd.norm_eq_mul_conj z
  rwa [z582,← 𝒳               ,GaussianInt.abs_natCast_norm]

private theorem z448 {u v : GaussianInt} (h : u ∣ v) :
    z582 u ∣ z582 v := by
  rcases h with ⟨w,rfl⟩
  rw [z471]
  exact dvd_mul_right _ _

theorem z16 {z : GaussianInt} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (hz : z582 z=m*n) :
    ∃ u v : GaussianInt, z=u*v ∧ z582 u=m ∧ z582 v=n := by
  letI := EuclideanDomain.gcdMonoid GaussianInt
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by simpa [hz] using z489 z
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hU₁ := z448 hu
  have hV₁ := z448 hv
  rw [z307] at hU₁ hV₁
  have hMul : z582 u*z582 v=m*n := by rwa [huv,z471] at hz
  have hU₂ : z582 u ∣ m*n := ⟨z582 v,hMul.symm⟩
  have hV₂ : z582 v ∣ n*m := ⟨z582 u,by rw [mul_comm n,← hMul,mul_comm]⟩
  have hUd := 𝖔           hU₁ hU₂
  have hVd := 𝖔           hV₁ hV₂
  rw [ņ               ,hcop.gcd_eq_one,mul_one] at hUd
  rw [ņ               ,hcop.symm.gcd_eq_one,mul_one] at hVd
  obtain ⟨r,hr⟩ := hUd
  obtain ⟨s,hs⟩ := hVd
  have hPos : 0 < z582 u*z582 v := by rw [hMul]; exact 𝕯           hm hn
  have hOne : r*s=1 := by
    have hEq : (z582 u*z582 v)*(r*s) =
        (z582 u*z582 v)*1 := by
      calc
        _ = (z582 u*r)*(z582 v*s) := by ring
        _ = _ := by rw [← hr,← hs,hMul,mul_one]
    exact mul_left_cancel₀ hPos.ne' hEq
  have hr1 : r = 1 := ħ                     ⟨s,hOne.symm⟩
  have hs1 : s = 1 := ħ                     ⟨r,by rw [mul_comm,hOne]⟩
  exact ⟨u,v,huv,by simpa only [hr1,mul_one] using hr.symm,
    by simpa only [hs1,mul_one] using hs.symm⟩

theorem z9 {u v u' v' : GaussianInt} {m n : ℕ}
    (hcop : m.Coprime n) (hProd : u*v=u'*v')
    (hu : z582 u=m) (hu' : z582 u'=m)
    (hv : z582 v=n) (hv' : z582 v'=n) :
    Associated u u' ∧ Associated v v' := by
  have hC : IsCoprime (m : GaussianInt) (n : GaussianInt) := hcop.cast
  have hUC : u ∣ (m : GaussianInt) := by simpa only [hu] using z489 u
  have hUC' : u' ∣ (m : GaussianInt) := by simpa only [hu'] using z489 u'
  have hVC : v ∣ (n : GaussianInt) := by simpa only [hv] using z489 v
  have hVC' : v' ∣ (n : GaussianInt) := by simpa only [hv'] using z489 v'
  constructor
  · apply associated_of_dvd_dvd
    · apply (hC.of_isCoprime_of_dvd_left hUC |>.of_isCoprime_of_dvd_right hVC').dvd_of_dvd_mul_right
      exact ⟨v,hProd.symm⟩
    · apply (hC.of_isCoprime_of_dvd_left hUC' |>.of_isCoprime_of_dvd_right hVC).dvd_of_dvd_mul_right
      exact ⟨v',hProd⟩
  · apply associated_of_dvd_dvd
    · apply (hC.symm.of_isCoprime_of_dvd_left hVC |>.of_isCoprime_of_dvd_right hUC').dvd_of_dvd_mul_left
      exact ⟨u,by rw [← hProd,mul_comm]⟩
    · apply (hC.symm.of_isCoprime_of_dvd_left hVC' |>.of_isCoprime_of_dvd_right hUC).dvd_of_dvd_mul_left
      exact ⟨u',by rw [hProd,mul_comm]⟩

end z139

namespace z139

private noncomputable def z285 : Associates GaussianInt →* ℕ where
  toFun := Quotient.lift z582 (fun a b h => by
    obtain ⟨u,rfl⟩ := h
    rw [z471,show z582 (u : GaussianInt)=1 from
      Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one])
  map_one' := by change z582 1 = 1; simp [z582]
  map_mul' a b := by
    obtain ⟨a,rfl⟩ := Associates.mk_surjective a
    obtain ⟨b,rfl⟩ := Associates.mk_surjective b
    exact z471 a b

abbrev z379 (m : ℕ) :=
  {z : Associates GaussianInt // z285 z=m}

private noncomputable def z270 (m n : ℕ) :
    z379 m × z379 n → z379 (m*n) :=
  fun uv => ⟨uv.1.val*uv.2.val,by rw [map_mul,uv.1.property,uv.2.property]⟩

theorem z62 (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    𝔨                  (z270 m n) := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩ ⟨⟨u',hu'⟩,⟨v',hv'⟩⟩ h
    obtain ⟨u,rfl⟩ := Associates.mk_surjective u
    obtain ⟨v,rfl⟩ := Associates.mk_surjective v
    obtain ⟨u',rfl⟩ := Associates.mk_surjective u'
    obtain ⟨v',rfl⟩ := Associates.mk_surjective v'
    have hEq : Associates.mk (u'*v') = Associates.mk (u*v) := by
      exact (congrArg Subtype.val h).symm
    obtain ⟨e,he⟩ := Associates.mk_eq_mk_iff_associated.mp hEq
    have heq : u*v=(u'*(e : GaussianInt))*v' := by
      rw [← he]
      ring
    have hNu : z582 (u'*(e : GaussianInt))=m := by
      change z582 u'=m at hu'
      rw [z471,show z582 (e : GaussianInt)=1 from
        Zsqrtd.norm_eq_one_iff.mpr e.isUnit,mul_one,hu']
    obtain ⟨hU,hV⟩ := z9 hcop heq hu hNu hv hv'
    apply Prod.ext
    · apply Subtype.ext
      apply Associates.mk_eq_mk_iff_associated.mpr
      exact hU.trans (show Associated u' (u'*(e : GaussianInt)) from ⟨e,rfl⟩).symm
    · exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hV)
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := Associates.mk_surjective z
    obtain ⟨u,v,rfl,hu,hv⟩ := z16 hm hn hcop hz
    refine ⟨(⟨Associates.mk u,hu⟩,⟨Associates.mk v,hv⟩),?_⟩
    apply Subtype.ext
    rfl

end z139

namespace z139

open Finset

private noncomputable def z191
    [∀ n, Fintype (z379 n)] (f : Associates GaussianInt →* ℂ) (n : ℕ) : ℂ :=
  ∑ z : z379 n, f z.val

theorem z102
    [∀ n, Fintype (z379 n)] (f : Associates GaussianInt →* ℂ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    z191 f (m*n) = z191 f m*z191 f n := by
  classical
  let e := Equiv.ofBijective (z270 m n)
    (z62 m n hm hn hcop)
  have hE (z : z379 m × z379 n) :
      f z.1.val*f z.2.val = f (e z).val := (map_mul f _ _).symm
  unfold z191
  rw [sum_mul_sum,← ć                     ]
  exact (𝓸                 e _ _ hE).symm

private theorem z84 (z : z379 1) : z.val=1 := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have haN : z582 a=1 := by exact (congrArg z285 ha).trans z.property
  have haU : IsUnit a := Zsqrtd.norm_eq_one_iff.mp haN
  rw [← ha]
  exact Associates.mk_eq_mk_iff_associated.mpr (associated_one_iff_isUnit.mpr haU)

private theorem z109
    [∀ n, Fintype (z379 n)] (f : Associates GaussianInt →* ℂ) :
    z191 f 1=1 := by
  classical
  let z : z379 1 := ⟨1,map_one z285⟩
  have hZ (x : z379 1) : x=z := Subtype.ext (z84 x)
  change (∑ x, f (x : z379 1).val)=1
  rw [show (𝒶           : Finset (z379 1)) = {z} from
    ő          (fun x => by simp [hZ x])]
  simp [z]

noncomputable def z265 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) : ArithmeticFunction ℂ where
  toFun n := if n=0 then 0 else z191 f n
  map_zero' := if_pos rfl

theorem z12 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) :
    (z265 f).IsMultiplicative := by
  constructor
  · change (if (1 : ℕ)=0 then 0 else z191 f 1)=1
    rw [if_neg one_ne_zero,z109]
  · intro m n hcop
    by_cases hm : m=0
    · simp [hm]
    by_cases hn : n=0
    · simp [hn]
    change (if m*n=0 then 0 else z191 f (m*n)) =
      (if m=0 then 0 else z191 f m)*(if n=0 then 0 else z191 f n)
    rw [if_neg (mul_ne_zero hm hn),if_neg hm,if_neg hn]
    exact z102 f (𝒩                  hm) (𝒩                  hn) hcop

end z139

namespace z139

private abbrev z422 (n : ℕ) := {z : GaussianInt // z582 z=n}

private theorem z193 (n : ℕ) : Finite (z422 n) := by
  let box := (Œ          (-(n.sqrt : ℤ)) n.sqrt) ×ˢ (Œ          (-(n.sqrt : ℤ)) n.sqrt)
  let into (z : z422 n) : {w // w ∈ box} :=
    ⟨(z.val.re,z.val.im),by
      have h : z.val.re.natAbs^2+z.val.im.natAbs^2=n := by
        simpa only [z582,GaussianInt.natAbs_norm_eq,pow_two] using z.property
      have hR : z.val.re.natAbs ≤ n.sqrt := 𝕣.mpr            (by omega)
      have hI : z.val.im.natAbs ≤ n.sqrt := 𝕣.mpr            (by omega)
      apply 𝕹.mpr                 
      constructor
      · apply 𝖗.mpr             
        apply abs_le.mp
        have hCast : (z.val.re.natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast hR
        simpa only [𝓷                 ] using hCast
      · apply 𝖗.mpr             
        apply abs_le.mp
        have hCast : (z.val.im.natAbs : ℤ) ≤ n.sqrt := by exact_mod_cast hI
        simpa only [𝓷                 ] using hCast⟩
  apply ģ                   into
  intro x y h
  apply Subtype.ext
  have hv : (x.val.re,x.val.im)=(y.val.re,y.val.im) := congrArg Subtype.val h
  exact Zsqrtd.ext (congrArg Prod.fst hv) (congrArg Prod.snd hv)

theorem z173 (n : ℕ) : Finite (z379 n) := by
  let : Finite (z422 n) := z193 n
  let f (z : z422 n) : z379 n :=
    ⟨Associates.mk z.val,z.property⟩
  apply Finite.of_surjective f
  rintro ⟨z,hz⟩
  obtain ⟨z,rfl⟩ := Associates.mk_surjective z
  exact ⟨⟨z,hz⟩,rfl⟩

private noncomputable def z209 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) (s : ℝ) : ArithmeticFunction ℂ where
  toFun n := (n : ℝ)^(-s) • z265 f n
  map_zero' := by rw [(z265 f).map_zero,smul_zero]

private theorem z8
    [∀ n, Fintype (z379 n)] (f : Associates GaussianInt →* ℂ) (s : ℝ) :
    (z209 f s).IsMultiplicative := by
  have hf := z12 f
  constructor
  · change (↑(1 : ℕ) : ℝ)^(-s) • z265 f 1 = 1
    rw [𝓀           ,Real.one_rpow,one_smul,hf.1]
  · intro m n hcop
    change (↑(m*n) : ℝ)^(-s) • z265 f (m*n) =
      (m : ℝ)^(-s) • z265 f m * ((n : ℝ)^(-s) • z265 f n)
    rw [𝒷           ,Č             (by positivity) (by positivity),hf.2 hcop]
    simp only [𝔬                ,Complex.ofReal_mul]
    ring

theorem z130 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) (s : ℝ)
    (hS : Summable (fun n : ℕ => ‖z209 f s n‖)) :
    HasProd (fun p : 𝒥          => ∑' e, z209 f s ((p : ℕ)^e))
      (∑' n : ℕ, z209 f s n) :=
  (z8 f s).eulerProduct_hasProd hS

end z139

namespace z139

abbrev z644 : GaussianInt := Zsqrtd.sqrtd

theorem z220 (z : GaussianInt) (hz : z582 z=1) :
    z=1 ∨ z=-1 ∨ z=z644 ∨ z=-z644 := by
  have hSq : z.re.natAbs^2+z.im.natAbs^2=1 := by
    simpa only [z582,GaussianInt.natAbs_norm_eq,pow_two] using hz
  have hR : z.re.natAbs ≤ 1 := by nlinarith
  have hI : z.im.natAbs ≤ 1 := by nlinarith
  have hr : |z.re| ≤ (1 : ℤ) := by rw [← 𝓷                 ]; exact_mod_cast hR
  have hi : |z.im| ≤ (1 : ℤ) := by rw [← 𝓷                 ]; exact_mod_cast hI
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  have hr' : z.re=(-1 : ℤ) ∨ z.re=0 ∨ z.re=1 := by omega
  have hi' : z.im=(-1 : ℤ) ∨ z.im=0 ∨ z.im=1 := by omega
  rcases hr' with hR | hR | hR <;> rcases hi' with hI | hI | hI <;>
    norm_num [hR,hI] at hSq
  · exact Or.inr (Or.inl (by ext <;> simp [hR,hI]))
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [hR,hI])))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hR,hI])))
  · exact Or.inl (by ext <;> simp [hR,hI])

def z556 : GaussianIntˣ :=
  Units.mkOfMulEqOne z644 (-z644) (by
    rw [mul_neg,Zsqrtd.dmuld]
    rfl)

private def z328 : Fin 4 → GaussianIntˣ :=
  ![1,-1,z556,-z556]

theorem z75 : 𝔨                  z328 := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h)
  · intro u
    have hNorm : z582 (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    rcases z220 _ hNorm with h | h | h | h
    · exact ⟨0,Units.ext h.symm⟩
    · exact ⟨1,Units.ext h.symm⟩
    · exact ⟨2,Units.ext h.symm⟩
    · exact ⟨3,Units.ext h.symm⟩

theorem z1 {z : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hp2 : p≠2) (hz : z582 z=p) :
    ¬ Associated z (star z) := by
  have hNorm : z.re.natAbs^2+z.im.natAbs^2=p := by
    simpa only [z582,GaussianInt.natAbs_norm_eq,pow_two] using hz
  have hNotSquare : ∀ n : ℕ, n^2 ≠ p := by
    intro n h
    have hd : n ∣ p := ⟨n,by rw [← h,pow_two]⟩
    rcases hp.eq_one_or_self_of_dvd n hd with hn | hn
    · simp [hn,hp.ne_one.symm] at h
    · have hi := hp.one_lt
      rw [hn] at h
      nlinarith
  have hOdd : p%2=1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega
  rintro ⟨u,hu⟩
  have hUnit : z582 (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rcases z220 _ hUnit with h | h | h | h
  · rw [h,mul_one] at hu
    have hIm := congrArg Zsqrtd.im hu
    rw [Zsqrtd.im_star] at hIm
    have hi : z.im=0 := by omega
    exact hNotSquare z.re.natAbs (by simpa [hi] using hNorm)
  · rw [h,mul_neg_one] at hu
    have hRe := congrArg Zsqrtd.re hu
    rw [Zsqrtd.re_star,Zsqrtd.re_neg] at hRe
    have hr : z.re=0 := by omega
    exact hNotSquare z.im.natAbs (by simpa [hr] using hNorm)
  · rw [h] at hu
    have hRe := congrArg Zsqrtd.re hu
    simp [Zsqrtd.re_mul,Zsqrtd.re_star] at hRe
    have hAbs : z.re.natAbs=z.im.natAbs := by rw [← hRe,Int.natAbs_neg]
    rw [hAbs] at hNorm
    omega
  · rw [h,mul_neg] at hu
    have hRe := congrArg Zsqrtd.re hu
    simp [Zsqrtd.re_mul,Zsqrtd.re_star] at hRe
    rw [← hRe] at hNorm
    omega

end z139

namespace z139

private def z514 {n : ℕ} (z : z422 n) : z379 n :=
  ⟨Associates.mk z.val,z.property⟩

private theorem z305 {n : ℕ} (hn : 0 < n) (z : z379 n)
    [Fintype {x : z422 n // z514 x=z}] :
    𝒢            {x : z422 n // z514 x=z} = 4 := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have haN : z582 a=n := (congrArg z285 ha).trans z.property
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz,z582] at haN
    exact hn.ne' haN.symm
  let U := {x : z422 n // z514 x=z}
  let g (u : GaussianIntˣ) : U :=
    ⟨⟨a*(u : GaussianInt),by
      rw [z471,show z582 (u : GaussianInt)=1 from
        Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one,haN]⟩,Subtype.ext
      ((Associates.mk_eq_mk_iff_associated.mpr (show Associated a (a*(u : GaussianInt)) from
        ⟨u,rfl⟩)).symm.trans ha)⟩
  have hG : 𝔨                  g := by
    constructor
    · intro u v h
      have hp : a*(u : GaussianInt)=a*(v : GaussianInt) :=
        congrArg (fun w : U => w.val.val) h
      exact Units.ext (mul_left_cancel₀ ha0 hp)
    · intro x
      have hEq : Associates.mk a=Associates.mk x.val.val :=
        ha.trans (congrArg Subtype.val x.property).symm
      obtain ⟨u,hu⟩ := Associates.mk_eq_mk_iff_associated.mp hEq
      exact ⟨u,Subtype.ext (Subtype.ext hu)⟩
  let e := (Equiv.ofBijective _ z75).trans (Equiv.ofBijective g hG)
  simpa using (ġ                  e).symm

theorem z30 {n : ℕ} (hn : 0 < n)
    [Fintype (z422 n)] [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) :
    (∑ w : z422 n, f (Associates.mk w.val)) =
      4*z191 f n := by
  classical
  let g : z422 n → z379 n := z514
  change (∑ w : z422 n, f (g w).val) = _
  rw [← Fintype.sum_fiberwise' g (fun z => f z.val)]
  unfold z191
  rw [𝒸             ]
  apply 𝒪                rfl
  intro z _
  have hc : 𝒢            {x : z422 n // g x=z} = 4 := z305 hn z
  simp [hc]

end z139

namespace z139

private theorem z450 (z : GaussianInt) (n : ℕ) :
    z582 (z^n)=(z582 z)^n :=
  map_pow (z285.comp Associates.mkMonoidHom) z n

theorem z417 (z : GaussianInt) :
    z582 (star z)=z582 z := by
  rw [z582,Zsqrtd.norm_conj,z582]

private theorem z158 {z w : GaussianInt} (h : Associated z w) :
    z582 z=z582 w :=
  congrArg z285 (Associates.mk_eq_mk_iff_associated.mpr h)

private theorem z49 {p : ℕ} {j : GaussianInt}
    (hj : z582 j=p) : (p : GaussianInt)=j*star j := by
  have h := Zsqrtd.norm_eq_mul_conj j
  rw [← GaussianInt.abs_natCast_norm j,𝒳               ] at h
  exact (show j.norm.natAbs=p from hj) ▸ h

theorem z83 {p e : ℕ} (hp : p.Prime)
    {j z : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hN : z582 j=p) (hz : z582 z=p^e) :
    ∃ k ≤ e, Associated z (j^k*(star j)^(e-k)) := by
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  have hd : z ∣ j^e*(star j)^e := by
    have h := z489 z
    rw [hz,𝒻           ,z49 hN,mul_pow] at h
    exact h
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨a,ha,ha'⟩ := (dvd_prime_pow hj e).mp hu
  obtain ⟨b,_,hb'⟩ := (dvd_prime_pow hj' e).mp hv
  have hab : Associated z (j^a*(star j)^b) := huv ▸ ha'.mul_mul hb'
  have hEq := z158 hab
  rw [hz,z471,z450,z450,z417,hN,← pow_add] at hEq
  have hExp : e=a+b := (pow_right_inj₀ hp.pos hp.ne_one).mp hEq
  refine ⟨a,ha,?_⟩
  rwa [show e-a=b by omega]

theorem z76 {p e : ℕ} (hp : p.Prime)
    (hP : Prime (p : GaussianInt)) {z : GaussianInt} (hz : z582 z=p^e) :
    ∃ k : ℕ, e=2*k ∧ Associated z ((p : GaussianInt)^k) := by
  have hd : z ∣ (p : GaussianInt)^e := by
    have h := z489 z
    rwa [hz,𝒻           ] at h
  obtain ⟨k,_,hk⟩ := (dvd_prime_pow hP e).mp hd
  have hEq := z158 hk
  rw [hz,z450,z307,← pow_two,← pow_mul] at hEq
  exact ⟨k,(pow_right_inj₀ hp.pos hp.ne_one).mp hEq,hk⟩

end z139

namespace z139

open Finset

private theorem z40 {j : GaussianInt}
    (hj : Prime j) (hj' : Prime (star j)) (hNon : ¬ Associated j (star j)) (e : ℕ) :
    𝓧                  (fun k : ℕ => Associates.mk (j^k*(star j)^(e-k))) := by
  have hNo {a b : ℕ} (hab : a < b)
      (hEq : Associates.mk (j^a*(star j)^(e-a)) = Associates.mk (j^b*(star j)^(e-b))) :
      False := by
    have hD : j^b ∣ j^a*(star j)^(e-a) :=
      (dvd_mul_right _ _).trans (Associates.mk_eq_mk_iff_associated.mp hEq.symm).dvd
    have hRe : b = a+(b-a) := by omega
    rw [hRe,pow_add] at hD
    have hh : j^(b-a) ∣ (star j)^(e-a) :=
      (mul_dvd_mul_iff_left (pow_ne_zero a hj.ne_zero)).mp hD
    have hd : j ∣ star j := hj.dvd_of_dvd_pow
      ((dvd_pow_self _ (by omega : b-a ≠ 0)).trans hh)
    exact hNon (hj.irreducible.associated_of_dvd hj'.irreducible hd)
  intro a b h
  apply le_antisymm
  · exact le_of_not_gt (fun hlt => hNo hlt h.symm)
  · exact le_of_not_gt (fun hlt => hNo hlt h)

private noncomputable def z419 {p : ℕ} {j : GaussianInt}
    (hN : z582 j=p) (e : ℕ) (k : Fin (e+1)) : z379 (p^e) :=
  ⟨Associates.mk (j^k.val*(star j)^(e-k.val)),by
    change z582 (j^k.val*(star j)^(e-k.val))=_
    rw [z471,z450,z450,z417,hN,← pow_add]
    have h : k.val+(e-k.val)=e := by omega
    rw [h]⟩

private theorem z128 {p : ℕ} (hp : p.Prime)
    {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hNon : ¬ Associated j (star j)) (hN : z582 j=p) (e : ℕ) :
    𝔨                  (z419 hN e) := by
  constructor
  · intro k l h
    apply Fin.ext
    exact z40 hj hj' hNon e (congrArg Subtype.val h)
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := Associates.mk_surjective z
    obtain ⟨k,hk,ha⟩ := z83 hp hj hj' hN hz
    exact ⟨⟨k,by omega⟩,Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr ha.symm)⟩

theorem z37
    [∀ n, Fintype (z379 n)] (f : Associates GaussianInt →* ℂ)
    {p : ℕ} (hp : p.Prime) {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j))
    (hNon : ¬ Associated j (star j)) (hN : z582 j=p) (e : ℕ) :
    z265 f (p^e) =
      ∑ k ∈ range (e+1), (f (Associates.mk j))^k*(f (Associates.mk (star j)))^(e-k) := by
  classical
  let F := f.comp Associates.mkMonoidHom
  let E := Equiv.ofBijective _ (z128 hp hj hj' hNon hN e)
  change (if p^e=0 then 0 else z191 f (p^e)) = _
  rw [if_neg (pow_ne_zero _ hp.ne_zero)]
  change z191 f (p^e) = ∑ k ∈ range (e+1), (F j)^k*(F (star j))^(e-k)
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (F j)^k*(F (star j))^(e-k)) (e+1)]
  unfold z191
  apply (𝓸                 E (fun (k : Fin (e+1)) => (F j)^k.val*(F (star j))^(e-k.val))
    (fun w : z379 (p^e) => f w.val) ?_).symm
  intro k
  change (F j)^k.val*(F (star j))^(e-k.val)=F (j^k.val*(star j)^(e-k.val))
  rw [map_mul,map_pow,map_pow]

private theorem z125
    {p e : ℕ} (hp : p.Prime) (hP : Prime (p : GaussianInt))
    (he : ¬ 2 ∣ e) :
    IsEmpty (z379 (p^e)) := by
  refine ⟨?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨z,rfl⟩ := Associates.mk_surjective z
  obtain ⟨k,hk,_⟩ := z76 hp hP hz
  exact he ⟨k,hk⟩

private theorem z149 {p k : ℕ}
    (hp : p.Prime) (hP : Prime (p : GaussianInt)) (z : z379 (p^(2*k))) :
    z.val = Associates.mk ((p : GaussianInt)^k) := by
  obtain ⟨a,ha⟩ := Associates.mk_surjective z.val
  have hN : z582 a=p^(2*k) :=
    (congrArg z285 ha).trans z.property
  obtain ⟨l,hl,hA⟩ := z76 hp hP hN
  have h : l=k := by omega
  rw [h] at hA
  exact ha.symm.trans (Associates.mk_eq_mk_iff_associated.mpr hA)

theorem z29 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime) (hP : Prime (p : GaussianInt))
    (k : ℕ) :
    z265 f (p^(2*k)) = (f (Associates.mk (p : GaussianInt)))^k ∧
      z265 f (p^(2*k+1)) = 0 := by
  classical
  let a : z379 (p^(2*k)) :=
    ⟨Associates.mk ((p : GaussianInt)^k),by
      change z582 ((p : GaussianInt)^k)=_
      rw [z450,z307,← pow_two,← pow_mul]⟩
  constructor
  · change (if p^(2*k)=0 then 0 else z191 f (p^(2*k)))=_
    rw [if_neg (pow_ne_zero _ hp.ne_zero)]
    unfold z191
    have ha (z : z379 (p^(2*k))) : z=a :=
      Subtype.ext (z149 hp hP z)
    rw [show (univ : Finset (z379 (p^(2*k))))={a} from
      ő          (fun z => by simp [ha z]),sum_singleton]
    exact map_pow (f.comp Associates.mkMonoidHom) (p : GaussianInt) k
  · change (if p^(2*k+1)=0 then 0 else z191 f (p^(2*k+1)))=_
    rw [if_neg (pow_ne_zero _ hp.ne_zero)]
    have : IsEmpty (z379 (p^(2*k+1))) :=
      z125 hp hP (by omega)
    simp [z191]

end z139

namespace z139

open Finset

private noncomputable def z346 (p : ℕ) (s : ℝ) : ℂ :=
  ((p : ℝ)^(-s) : ℝ)

private theorem z402 (p e : ℕ) (s : ℝ) :
    (((↑(p^e) : ℝ)^(-s) : ℝ) : ℂ) = (z346 p s)^e := by
  have he : ((p:ℝ)^e)^(-s) = ((p : ℝ)^(-s))^e := by
    rw [← 𝕧                     (by positivity),mul_comm,𝔂                     (by positivity)]
  rw [z346,← Complex.ofReal_pow,𝒻           ,he]

private theorem z405 {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    ‖z346 p s‖ < 1 := by
  rw [z346,𝕓                ,𝒵               ,abs_of_nonneg (by positivity)]
  exact 𝔯                                 (by exact_mod_cast hp.one_lt) (by linarith)

theorem z207 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime)
    {j : GaussianInt} (hj : Prime j) (hj' : Prime (star j)) (hNon : ¬ Associated j (star j))
    (hN : z582 j=p) {s : ℝ} (hs : 1 < s)
    (ha : ‖f (Associates.mk j)‖ ≤ 1) (hb : ‖f (Associates.mk (star j))‖ ≤ 1) :
    let w := z346 p s
    (∑' e, z209 f s (p^e)) =
      (1-f (Associates.mk j)*w)⁻¹*(1-f (Associates.mk (star j))*w)⁻¹ := by
  let w := z346 p s
  let a := f (Associates.mk j)
  let b := f (Associates.mk (star j))
  have hw := z405 hp hs
  have hA : ‖a*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hw
  have hB : ‖b*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hw
  have hTerm (e : ℕ) : z209 f s (p^e) =
      ∑ k ∈ range (e+1), (a*w)^k*(b*w)^(e-k) := by
    change ((↑(p^e) : ℝ)^(-s)) • z265 f (p^e) = _
    rw [z37 f hp hj hj' hNon hN,𝔬                ,z402,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hke := mem_range.mp hk
    have hE : k+(e-k)=e := by omega
    change w^e*(a^k*b^(e-k)) = _
    calc
      _ = (w^k*w^(e-k))*(a^k*b^(e-k)) := by rw [← pow_add,hE]
      _ = _ := by rw [mul_pow,mul_pow]; ring
  change (∑' e, z209 f s (p^e)) = (1-a*w)⁻¹*(1-b*w)⁻¹
  simp_rw [hTerm]
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_norm_geometric_of_norm_lt_one hA) (summable_norm_geometric_of_norm_lt_one hB),
    tsum_geometric_of_norm_lt_one hA,tsum_geometric_of_norm_lt_one hB]

set_option maxHeartbeats 600000 in

theorem z190 [∀ n, Fintype (z379 n)]
    (f : Associates GaussianInt →* ℂ) {p : ℕ} (hp : p.Prime)
    (hP : Prime (p : GaussianInt)) {s : ℝ} (hs : 1 < s)
    (ha : ‖f (Associates.mk (p : GaussianInt))‖ ≤ 1) :
    (∑' e, z209 f s (p^e)) =
      (1-f (Associates.mk (p : GaussianInt))*(z346 p s)^2)⁻¹ := by
  let w := z346 p s
  let a := f (Associates.mk (p : GaussianInt))
  have hw := z405 hp hs
  have hA : ‖a*w^2‖ < 1 := by
    rw [norm_mul,norm_pow]
    apply (mul_le_of_le_one_left (by positivity) ha).trans_lt
    exact (pow_lt_pow_left₀ hw (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).trans_eq (one_pow 2)
  have hEven (k : ℕ) : z209 f s (p^(2*k)) = (a*w^2)^k := by
    change ((↑(p^(2*k)) : ℝ)^(-s)) • z265 f (p^(2*k)) = _
    rw [(z29 f hp hP k).1,𝔬                ,z402]
    change w^(2*k)*a^k = _
    calc
      _ = (w^2)^k*a^k := by rw [pow_mul]
      _ = _ := by rw [mul_pow,mul_comm]
  have hOdd (k : ℕ) : z209 f s (p^(2*k+1)) = 0 := by
    change ((↑(p^(2*k+1)) : ℝ)^(-s)) • z265 f (p^(2*k+1)) = _
    rw [(z29 f hp hP k).2,smul_zero]
  have hSE : Summable (fun k => z209 f s (p^(2*k))) := by
    simp_rw [hEven]
    exact summable_geometric_of_norm_lt_one hA
  have hSO : Summable (fun k => z209 f s (p^(2*k+1))) := by
    simp_rw [hOdd]
    exact summable_zero
  have hSplit := tsum_even_add_odd (f := fun e : ℕ => z209 f s (p^e)) hSE hSO
  calc
    _ = (∑' k, z209 f s (p^(2*k))) +
        (∑' k, z209 f s (p^(2*k+1))) := hSplit.symm
    _ = _ := by
      simp_rw [hEven,hOdd,tsum_zero,add_zero]
      exact tsum_geometric_of_norm_lt_one hA

end z139

namespace z139

open Finset Complex
open scoped ComplexConjugate

def z416 (m : ℕ) : GaussianInt →+* z517 m where
  toFun z := z493 m z.re z.im
  map_zero' := by ext <;> simp [z493]
  map_one' := by ext <;> simp [z493,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp [z493]
  map_mul' z w := by
    ext <;> simp [z493,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

noncomputable def z455 : GaussianInt →* ℂ where
  toFun z := (z : ℂ)/conj (z : ℂ)
  map_one' := by simp only [GaussianInt.toComplex_one,map_one,div_one]
  map_mul' z w := by
    rw [GaussianInt.toComplex_mul,map_mul,div_mul_div_comm]

noncomputable def z170 {m : ℕ}
    (χ : MulChar (z517 m) ℂ) (angular : Bool) : GaussianInt →* ℂ :=
  (if angular then z455 else 1)*(χ.toMonoidHom.comp (z416 m).toMonoidHom)

private theorem z70 {m : ℕ}
    (χ : MulChar (z517 m) ℂ) (angular : Bool) (z : GaussianInt) :
    z170 χ angular z =
      z536 angular (z.re,z.im)*χ (z493 m z.re z.im) := by
  have hAngle : z455 z = z635 (z.re : ℝ) (z.im : ℝ) := by
    change (z : ℂ)/conj (z : ℂ) = z635 _ _
    rw [GaussianInt.toComplex_def]
    simp only [z635,z591,ĉ                     ]
  cases angular <;> simp [z170,z536,z416,hAngle]

private noncomputable def z126 {f : GaussianInt →* ℂ}
    (hUnit : ∀ u : GaussianIntˣ, f u = 1) : Associates GaussianInt →* ℂ where
  toFun := Quotient.lift f (fun a b h => by obtain ⟨u,rfl⟩ := h; rw [map_mul,hUnit,mul_one])
  map_one' := map_one f
  map_mul' a b := by
    obtain ⟨a,rfl⟩ := Associates.mk_surjective a
    obtain ⟨b,rfl⟩ := Associates.mk_surjective b
    exact map_mul f a b

private noncomputable def z280 (n : ℕ) :
    {z // z ∈ z574 n} ≃ z422 n where
  toFun z := ⟨⟨z.val.1,z.val.2⟩,by
    have hz := (mem_filter.mp z.property).2
    simpa only [z585,z582,GaussianInt.natAbs_norm_eq,pow_two] using hz⟩
  invFun z := ⟨(z.val.re,z.val.im),by
    have hz : z585 (z.val.re,z.val.im)=n := by
      simpa only [z585,z582,GaussianInt.natAbs_norm_eq,pow_two] using z.property
    exact mem_filter.mpr ⟨z230 hz.le,hz⟩⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

private theorem z121 {m n : ℕ} (hn : 0 < n)
    [Fintype (z422 n)] [∀ n, Fintype (z379 n)]
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1) :
    z333 χ angular n =
      4*z191 (z126 hUnit) n := by
  classical
  let e := z280 n
  let f := z126 hUnit
  have h := z30 hn f
  rw [← h]
  have hE (z : {z // z ∈ z574 n}) :
      z536 angular z.val*χ (z493 m z.val.1 z.val.2) =
        f (Associates.mk (e z).val) := by
    change _ = z170 χ angular ⟨z.val.1,z.val.2⟩
    rw [z70]
  have hSum := 𝓸                 e
    (fun z : {z // z ∈ z574 n} => z536 angular z.val*χ (z493 m z.val.1 z.val.2))
    (fun w : z422 n => f (Associates.mk w.val)) hE
  unfold z333
  rw [← hSum]
  exact (𝕿                 _ _).symm

end z139

namespace z139

theorem z74 {m : ℕ} [NeZero m]
    [∀ n, Fintype (z379 n)]
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1)
    {s : ℝ} (hs : 1 < s) :
    let g := z209 (z126 hUnit) s
    HasProd (fun p : 𝒥          => ∑' e, g ((p : ℕ)^e)) (∑' n, g n) ∧
      ‖∑' n, g n‖ ≤ (9*(3+𝒞        (m^2 : ℕ))+660)/4 := by
  let f := z126 hUnit
  let g := z209 f s
  let r (n : ℕ) := (n : ℝ)^(-s) • z333 χ angular n
  have hTerm (n : ℕ) : r n = (4 : ℂ)*g n := by
    change r n = 4*((n : ℝ)^(-s) • z265 f n)
    by_cases hn : n=0
    · simp [hn,r,𝔟              (show -s ≠ 0 by linarith)]
    · let : Finite (z422 n) := z193 n
      let : Fintype (z422 n) := Ĳ                _
      have h := z121 (𝒩                  hn) χ angular hUnit
      change ((n : ℝ)^(-s) • z333 χ angular n) =
        4*((n : ℝ)^(-s) • (if n=0 then 0 else z191 f n))
      rw [if_neg hn,h]
      simp only [𝔬                ]
      ring
  have hr := z18 (by norm_num : (0 : ℝ) ≤ 9)
    (z107 χ angular) hs
  have hg : Summable (fun n => ‖g n‖) := by
    have hS : Summable (fun n => ‖r n‖/4) := hr.div_const 4
    apply hS.congr
    intro n
    rw [hTerm n,norm_mul,show ‖(4 : ℂ)‖=4 by norm_num,mul_comm (4 : ℝ),mul_div_cancel_right₀]
    norm_num
  have hSum : (∑' n, r n) = (4 : ℂ)*(∑' n, g n) := by simp_rw [hTerm,tsum_mul_left]
  have hBound := z72 χ angular hχ hs
  change ‖∑' n, r n‖ ≤ _ at hBound
  rw [hSum,norm_mul,show ‖(4 : ℂ)‖=4 by norm_num] at hBound
  refine ⟨z130 f s hg,?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  rwa [mul_comm]

end z139

namespace z139

open Finset

private theorem z248 (m : ℕ) (z : GaussianInt) :
    (z416 m z).norm = (z582 z : ZMod m) := by
  have h : (z582 z : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  have h' : (z582 z : ZMod m) = (z.norm : ZMod m) := by
    simpa only [𝒳               ] using congrArg (fun a : ℤ => (a : ZMod m)) h
  rw [h',QuadraticAlgebra.norm_def]
  simp only [z416,z493,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [Zsqrtd.norm_def]
  push_cast
  ring

private theorem z3 {m : ℕ} (hm : 2 ∣ m)
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (z : GaussianInt) (hz : 2 ∣ z582 z) :
    z170 χ angular z=0 := by
  have hU : ¬ IsUnit (z416 m z) := by
    intro h
    have hn := h.map (QuadraticAlgebra.norm (R := ZMod m) (a := -1) (b := 0))
    rw [z248] at hn
    have h2 := hn.map (𝓽            hm (ZMod 2))
    rw [map_natCast,(𝒜                        _ _).mpr hz] at h2
    exact not_isUnit_zero h2
  have h0 : χ (z493 m z.re z.im)=0 := χ.map_nonunit hU
  rw [z70,h0,mul_zero]

theorem z21 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (angular : Bool) (z : GaussianInt) :
    ‖z170 χ angular z‖ ≤ 1 := by
  rw [z70,norm_mul]
  apply mul_le_one₀ _ (norm_nonneg _) (z22 χ _)
  cases angular
  · simp [z536]
  · exact z251 _ _

private theorem z10 {m : ℕ} [NeZero m]
    (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1)
    (a : Associates GaussianInt) : ‖z126 hUnit a‖ ≤ 1 := by
  obtain ⟨z,rfl⟩ := Associates.mk_surjective a
  exact z21 χ angular z

theorem z112 [∀ n, Fintype (z379 n)]
    {m : ℕ} (hm : 2 ∣ m) (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1) (s : ℝ) :
    (∑' e, z209 (z126 hUnit) s (2^e))=1 := by
  let f := z126 hUnit
  have hz (e : ℕ) (he : e≠0) : z209 f s (2^e)=0 := by
    have hN : z265 f (2^e)=0 := by
      change (if (2:ℕ)^e=0 then 0 else z191 f (2^e))=0
      rw [if_neg (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
      unfold z191
      apply Ĩ                 
      intro z _
      obtain ⟨w,hw⟩ := Associates.mk_surjective z.val
      rw [← hw]
      have hzN : z582 w=2^e :=
        (congrArg z285 hw).trans z.property
      have hD : 2 ∣ z582 w := by rw [hzN]; exact dvd_pow_self _ he
      exact z3 hm χ angular w hD
    change ((↑((2 : ℕ)^e) : ℝ)^(-s)) • z265 f (2^e)=0
    rw [hN,smul_zero]
  change (∑' e, z209 f s (2^e))=1
  rw [tsum_eq_single 0 (fun e he => hz e he),pow_zero]
  exact (z8 f s).1

end z139

namespace z139

private theorem z485 (z : ℂ) (hz : ‖z‖ < 1) :
    z.re-‖z‖^2/2 ≤ (-𝔙           (1-z)).re := by
  have hz1 : (1 : ℂ)-z ≠ 0 := by
    intro h
    have he : z=1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hPos := norm_pos_iff.mpr hz1
  have hId : ‖(1 : ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
    rw [𝕞              ,𝕞              ,𝔵                   ,𝔵                   ]
    simp only [𝔚             ,𝕆             ,Ľ             ,ľ             ]
    ring
  have h := 𝖟                          (pow_pos hPos 2)
  rw [𝓨           ] at h
  norm_num at h
  rw [hId] at h
  rw [𝖐             ,Ŀ             ]
  linarith

private theorem z309 {s : ℝ} (hs : 1 < s) :
    Summable (fun p : 𝒥          => (p.val : ℝ)^(-s)) :=
  (𝓒.mpr                      (by linarith : -s < -1)).comp_injective Subtype.val_injective

theorem z144 {s : ℝ} (hs : 1 < s)
    (z₁ z₂ : 𝒥          → ℂ)
    (h₁ : ∀ p, ‖z₁ p‖ ≤ (p.val : ℝ)^(-s))
    (h₂ : ∀ p, ‖z₂ p‖ ≤ (p.val : ℝ)^(-s))
    {L : ℂ} (hProd : HasProd (fun p => (1-z₁ p)⁻¹*(1-z₂ p)⁻¹) L)
    {T : ℝ} (hT : ‖L‖ ≤ T) :
    (∑' p : 𝒥         , ((z₁ p).re+(z₂ p).re)) ≤ 𝒞        T +
      (∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ))) := by
  let pWeight (p : 𝒥         ) := (p.val : ℝ)^(-s)
  let e (p : 𝒥         ) : ℂ := (-𝔙           (1-z₁ p))+(-𝔙           (1-z₂ p))
  have hLt (p : 𝒥         ) : pWeight p < 1 := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact 𝔯                                 hp (by linarith)
  have hNe {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ)-z ≠ 0 := by
    intro he
    have he' : z=1 := (sub_eq_zero.mp he).symm
    simp [he'] at hz
  have hS₁ : Summable z₁ := (z309 hs).of_norm_bounded h₁
  have hS₂ : Summable z₂ := (z309 hs).of_norm_bounded h₂
  have hLog : Summable e := hS₁.clog_one_sub.neg.add hS₂.clog_one_sub.neg
  have hExp : ŏ           (∑' p, e p) = L := by
    have h := hLog.hasSum.cexp.tprod_eq
    simp only [𝕨                  ,e,Complex.exp_add,Complex.exp_neg,
      Ĺ               (hNe ((h₁ _).trans_lt (hLt _))),
      Ĺ               (hNe ((h₂ _).trans_lt (hLt _)))] at h
    exact h.symm.trans hProd.tprod_eq
  have hLn : ‖L‖ ≠ 0 := by rw [← hExp,𝖄               ]; exact 𝖏                _
  have hLogRe : (∑' p, (e p).re) = 𝒞        ‖L‖ := by
    rw [← hExp,𝖄               ,𝖇           ]
    exact (𝓘.map_tsum             hLog).symm
  have hSq {z : 𝒥          → ℂ} (hz : ∀ p, ‖z p‖ ≤ pWeight p) (p : 𝒥         ) :
      ‖z p‖^2 ≤ (p.val : ℝ)^(-(2 : ℝ)) := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    calc
      _ ≤ (pWeight p)^2 := pow_le_pow_left₀ (norm_nonneg _) (hz p) _
      _ = (p.val : ℝ)^(-s*2) := (𝔂                     (by positivity) _ 2).symm
      _ ≤ _ := 𝒿                                hp (by linarith)
  have hTerm (p : 𝒥         ) :
      (z₁ p).re+(z₂ p).re ≤ (e p).re+(p.val : ℝ)^(-(2 : ℝ)) := by
    have ha := z485 (z₁ p) ((h₁ p).trans_lt (hLt p))
    have hb := z485 (z₂ p) ((h₂ p).trans_lt (hLt p))
    change _ ≤ ((-𝔙           (1-z₁ p))+(-𝔙           (1-z₂ p))).re+_
    rw [𝕊             ]
    linarith [hSq h₁ p,hSq h₂ p]
  have hSin := (hS₁.map 𝓘             𝓘.continuous            ).add
    (hS₂.map 𝓘             𝓘.continuous            )
  have hSE : Summable (fun p : 𝒥          => (e p).re) :=
    hLog.map 𝓘             𝓘.continuous            
  have hSS := z309 (by norm_num : (1 : ℝ) < 2)
  calc
    _ ≤ ∑' p, ((e p).re+(p.val : ℝ)^(-(2 : ℝ))) :=
      Summable.tsum_le_tsum hTerm hSin (hSE.add hSS)
    _ = 𝒞        ‖L‖ + ∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ)) := by
      rw [hSE.tsum_add hSS,hLogRe]
    _ ≤ _ := add_le_add_left (𝓠               (norm_pos_iff.mpr (fun h => hLn (by rw [h,norm_zero]))) hT) _

end z139

namespace z139

open Finset

theorem z25 {m : ℕ} [NeZero m]
    [∀ n, Fintype (z379 n)]
    (hm : 2 ∣ m) (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1)
    (J : 𝒥          → GaussianInt)
    (hJ : ∀ p : 𝒥         , p.val%4=1 →
      Prime (J p) ∧ Prime (star (J p)) ∧ z582 (J p)=p.val)
    {s : ℝ} (hs : 1 < s) :
    (∑' p : 𝒥         , if p.val%4=1 then
      ((z170 χ angular (J p)).re+
        (z170 χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0) ≤
      𝒞        ((9*(3+𝒞        (m^2 : ℕ))+660)/4) +
        2*(∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ))) := by
  classical
  let f := z126 hUnit
  let L := ∑' n : ℕ, z209 f s n
  let T := (9*(3+𝒞        (m^2 : ℕ))+660)/4
  let w (p : 𝒥         ) := z346 p.val s
  let a (p : 𝒥         ) : ℂ :=
    if p.val%4=1 then f (Associates.mk (J p))*w p
    else if p.val=2 then 0 else f (Associates.mk (p.val : GaussianInt))*(w p)^2
  let b (p : 𝒥         ) : ℂ :=
    if p.val%4=1 then f (Associates.mk (star (J p)))*w p else 0
  let v (p : 𝒥         ) : ℝ := if p.val%4=1 then
      ((z170 χ angular (J p)).re+
        (z170 χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0
  let P (p : 𝒥         ) := (p.val : ℝ)^(-s)
  let Q (p : 𝒥         ) := (p.val : ℝ)^(-(2 : ℝ))
  have hW (p : 𝒥         ) : ‖w p‖ = P p := Complex.norm_of_nonneg (by positivity)
  have hW₂ (p : 𝒥         ) : ‖(w p)^2‖ ≤ Q p := by
    rw [norm_pow,hW]
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    change ((p.val : ℝ)^(-s))^2 ≤ (p.val : ℝ)^(-(2 : ℝ))
    rw [← 𝔂                     (by positivity)]
    apply 𝒿                                hp
    norm_num
    linarith
  have hf (x : Associates GaussianInt) : ‖f x‖ ≤ 1 :=
    z10 χ angular hUnit x
  have hBasic (x : Associates GaussianInt) (p : 𝒥         ) : ‖f x*w p‖ ≤ P p := by
    rw [norm_mul,← hW]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  have hInert (p : 𝒥         ) : ‖f (Associates.mk (p.val : GaussianInt))*(w p)^2‖ ≤ Q p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hW₂ p)
  have ha (p : 𝒥         ) : ‖a p‖ ≤ P p := by
    unfold a
    split
    · exact hBasic _ _
    · split
      · simpa using (show 0 ≤ P p by unfold P; positivity)
      · rw [← hW,norm_mul,norm_pow]
        have hw := (z405 p.property hs).le
        have hsq : ‖w p‖^2 ≤ ‖w p‖ := by
          rw [pow_two]
          exact mul_le_of_le_one_left (norm_nonneg _) hw
        exact (mul_le_of_le_one_left (by positivity) (hf _)).trans hsq
  have hb (p : 𝒥         ) : ‖b p‖ ≤ P p := by
    unfold b
    split
    · exact hBasic _ _
    · simpa using (show 0 ≤ P p by unfold P; positivity)
  have hLoc (p : 𝒥         ) :
      (∑' e, z209 f s (p.val^e)) = (1-a p)⁻¹*(1-b p)⁻¹ := by
    by_cases h₄ : p.val%4=1
    · obtain ⟨hp,hp',hN⟩ := hJ p h₄
      have h₂ : p.val ≠ 2 := by omega
      have hNon := z1 p.property h₂ hN
      simpa only [a,b,h₄,if_true,w] using
        z207 f p.property hp hp' hNon hN hs (hf _) (hf _)
    · by_cases h₂ : p.val=2
      · have ha0 : a p=0 := by unfold a; rw [if_neg h₄,if_pos h₂]
        have hb0 : b p=0 := by simp only [b,h₄,if_false]
        rw [ha0,hb0,sub_zero,inv_one,mul_one,h₂]
        exact z112 hm χ angular hUnit s
      · have hOdd := p.property.odd_of_ne_two h₂
        obtain ⟨k,hk⟩ := hOdd
        have h₃ : p.val%4=3 := by omega
        let : Fact p.val.Prime := ⟨p.property⟩
        have hp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p.val h₃
        simpa only [a,b,h₄,h₂,if_false,w,sub_zero,inv_one,mul_one] using
          z190 f p.property hp hs (hf _)
  have hE := z74 χ angular hχ hUnit hs
  change HasProd (fun p : 𝒥          => ∑' e, z209 f s (p.val^e)) L ∧
    ‖L‖ ≤ T at hE
  have hProd := hE.1
  simp_rw [hLoc] at hProd
  have hTotal := z144 hs a b ha hb hProd hE.2
  have hRe (p : 𝒥         ) (x : ℂ) : (x*w p).re = x.re*P p := by
    simp only [w,z346,𝔀             ,𝔘                ,𝕒                ,
      mul_zero,sub_zero,P]
  have hCmp (p : 𝒥         ) : v p ≤ (a p).re+(b p).re+Q p := by
    have hQ0 : 0 ≤ Q p := by unfold Q; positivity
    by_cases h₄ : p.val%4=1
    · simp only [v,a,b,h₄,if_true,hRe]
      have h₁ : f (Associates.mk (J p)) = z170 χ angular (J p) := rfl
      have h₂ : f (Associates.mk (star (J p))) = z170 χ angular (star (J p)) := rfl
      rw [h₁,h₂,← add_mul]
      exact le_add_of_nonneg_right hQ0
    · by_cases h₂ : p.val=2
      · simpa [v,a,b,h₄,h₂] using hQ0
      · have hl := (𝔓                      _).trans (hInert p)
        simp only [v,a,b,h₄,h₂,if_false,Complex.zero_re,add_zero]
        linarith [(abs_le.mp hl).1]
  have hPS := z309 hs
  have hQS : Summable Q := z309 (by norm_num : (1 : ℝ) < 2)
  have hV : Summable v := by
    apply (hPS.mul_left 2).of_norm_bounded
    intro p
    by_cases h₄ : p.val%4=1
    · have hReNorm (z : GaussianInt) : |(z170 χ angular z).re| ≤ 1 :=
        (𝔓                      _).trans (z21 χ angular z)
      have h0 : 0 ≤ P p := by unfold P; positivity
      simp only [v,h₄,if_true,𝒵               ,abs_mul]
      change |(z170 χ angular (J p)).re+
        (z170 χ angular (star (J p))).re| * |P p| ≤ 2*P p
      rw [abs_of_nonneg h0]
      apply mul_le_mul_of_nonneg_right _ h0
      exact (abs_add_le _ _).trans (by linarith [hReNorm (J p),hReNorm (star (J p))])
    · simp [v,h₄,P,ŀ               ]
  have hAB : Summable (fun p : 𝒥          => (a p).re+(b p).re) := by
    have hA : Summable a := hPS.of_norm_bounded ha
    have hB : Summable b := hPS.of_norm_bounded hb
    exact (hA.map 𝓘             𝓘.continuous            ).add (hB.map 𝓘             𝓘.continuous            )
  change (∑' p, v p) ≤ 𝒞        T + 2*(∑' p, Q p)
  calc
    _ ≤ ∑' p, ((a p).re+(b p).re+Q p) := Summable.tsum_le_tsum hCmp hV (hAB.add hQS)
    _ ≤ _ := by rw [hAB.tsum_add hQS]; linarith only [hTotal]

end z139

namespace z15

open Finset Filter
open scoped Topology

def z552 (B : ℕ) : Finset ℕ := (𝓍            (B+1)).filter 𝓮        

theorem z438 {B p : ℕ} : p ∈ z552 B ↔ p.Prime ∧ p ≤ B := by
  simp [z552, and_comm]

private theorem z264 (B : ℕ) : B.factorial.primeFactors = z552 B := by
  ext p
  rw [𝓆                   , z438]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,𝕫                     _⟩

private theorem z300 {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [𝕐                           hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := 𝔷                   
    (s := 𝔔          1 k) (f := fun i => B/p^i) (fun i _ => 𝖑           _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem z174 {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Į           hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (𝓻               _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := 𝕻                  
        ((𝓪          _ hp).le.trans (𝔒                       p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

theorem z318 {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ z552 B, 𝒞        p / (p : ℝ)) ≤ 2*𝒞        B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ z552 B, (B.factorial.factorization p : ℝ)*𝒞        p) =
      𝒞        (B.factorial : ℝ) := by
    rw [𝔰                                , Finsupp.sum, 𝔇                        ,
      z264]
  have hFact : 𝒞        (B.factorial : ℝ) ≤ (B : ℝ)*𝒞        B := by
    rw [← 𝓨           ]
    apply 𝓠               (by exact_mod_cast 𝖌                 B)
    exact_mod_cast 𝕵                    B
  calc
    _ ≤ ∑ p ∈ z552 B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*𝒞        p) := by
      apply 𝒰                
      intro p hp
      obtain ⟨hPrime,hpB⟩ := z438.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ 𝒞        p := 𝓎               (by exact_mod_cast hPrime.pos)
      have hq := z174 hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast z300 hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*𝒞        p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * 𝒞        p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*𝒞        (B.factorial : ℝ) := by rw [← 𝒸             , hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*𝒞        B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

end z15

namespace z15

open Finset

private noncomputable def z441 (B : ℕ) : ℝ := 1 / 𝒞        B

private theorem z274 {B : ℕ} (hB : 1 < B) : 0 < z441 B :=
  one_div_pos.mpr (𝔥            (by exact_mod_cast hB))

private theorem z362 {B k : ℕ} (hB : 1 < B) (hk : 1 ≤ k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B^k ≤ p ∧ p < B^(k+1)) :
    (∑ p ∈ S, (1 : ℝ)/p) ≤ 4 := by
  have hlog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ)*𝒞        B := mul_pos hk0 hlog
  have hS' : S ⊆ z552 (B^(k+1)) :=
    fun p hp => z438.mpr ⟨(hS p hp).1,(hS p hp).2.2.le⟩
  have hB' : 0 < B^(k+1) := pow_pos (by omega) _
  have hC (p : ℕ) (hp : p ∈ S) : (k : ℝ)*𝒞        B ≤ 𝒞        p := by
    rw [← 𝓨           ,← 𝒻           ]
    exact 𝓠               (by exact_mod_cast (show 0 < B^k by positivity))
      (by exact_mod_cast (hS p hp).2.1)
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    _ = ∑ p ∈ S, ((k : ℝ)*𝒞        B) / (p : ℝ) := by simp only [𝒸             ,div_eq_mul_inv,one_mul]
    _ ≤ ∑ p ∈ S, 𝒞        p/(p : ℝ) :=
      𝒰                 fun p hp => div_le_div_of_nonneg_right (hC p hp) (by positivity)
    _ ≤ ∑ p ∈ z552 (B^(k+1)), 𝒞        p/(p : ℝ) := by
      apply 𝓂                                     hS'
      intro p hp _
      exact div_nonneg (𝓎               (by exact_mod_cast (z438.mp hp).1.pos)) (by positivity)
    _ ≤ 2*𝒞        (↑(B^(k+1)) : ℝ) := z318 hB'
    _ = 2*((k : ℝ)+1)*𝒞        B := by rw [𝒻           ,𝓨           ,𝒹           ,𝓀           ]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hlog.le]

theorem z77 {B : ℕ} (hB : 1 < B) :
    (∑' p : {p : ℕ // p.Prime ∧ B < p},
      (p.val : ℝ)^(-(1+z441 B))) ≤
      ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
  classical
  let I := {p : ℕ // p.Prime ∧ B < p}
  let f (p : I) : ℝ := (p.val : ℝ)^(-(1+z441 B))
  let g (k : ℕ) : ℝ := 4*𝒯        (-(k : ℝ))
  have hG : Summable g := by
    have hq : 𝒯        (-1) < 1 := į.mpr                   (by norm_num)
    have hs := (summable_geometric_of_lt_one (𝔪               (-1)) hq).mul_left (4 : ℝ)
    simpa only [g,← Ł               ,mul_neg,mul_one] using hs
  have hF : Summable f := by
    have hq : -(1+z441 B) < -1 := by linarith [z274 hB]
    exact ((𝓒.mpr                      hq)).comp_injective Subtype.val_injective
  apply hF.tsum_le_of_sum_le
  intro S
  let k (p : I) := Nat.log B p.val
  let K := S.image k
  have hMap (p : I) (hp : p ∈ S) : k p ∈ K := 𝕛                       _ hp
  have hGroup (j : ℕ) (hj : j ∈ K) : (∑ p ∈ S.filter (fun p => k p=j), f p) ≤ g j := by
    obtain ⟨p,hp,rfl⟩ := 𝖊.mp                hj
    let j := k p
    have hj : 1 ≤ j := İ                    hB (by simpa using p.property.2.le)
    let R := S.filter (fun q => k q=j)
    let R' := R.map (⟨Subtype.val,Subtype.val_injective⟩ : I ↪ ℕ)
    have hBounds (q : I) (hq : q ∈ R) : B^j ≤ q.val ∧ q.val < B^(j+1) := by
      have he := (𝒱.mp                 hq).2
      rw [← he]
      exact ⟨Ķ                   _ q.property.1.ne_zero,đ                        hB _⟩
    have hRec : (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ)) ≤ 4 := by
      have hr := z362 hB hj R' (by
        intro q hq
        obtain ⟨v,hv,rfl⟩ := 𝖖.mp              hq
        exact ⟨v.property.1,hBounds v hv⟩)
      dsimp only [R'] at hr
      rw [𝖕             ] at hr
      exact hr
    have hf (q : I) (hq : q ∈ R) :
        f q ≤ (1/(q.val : ℝ))*𝒯        (-(j : ℝ)) := by
      have hqR : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1.pos
      have hB' : 0 < B^j := pow_pos (by omega) _
      have hD : (j : ℝ)*𝒞        B ≤ 𝒞        q.val := by
        rw [← 𝓨           ,← 𝒻           ]
        exact 𝓠               (by exact_mod_cast hB') (by exact_mod_cast (hBounds q hq).1)
      have hLog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
      have hE : (q.val : ℝ)^(-z441 B) ≤ 𝒯        (-(j : ℝ)) := by
        rw [𝓭                    hqR]
        apply 𝔅.mpr              
        unfold z441
        have hh := (le_div_iff₀ hLog).mpr hD
        rw [mul_neg,mul_one_div]
        exact neg_le_neg hh
      unfold f
      rw [neg_add,𝓯             hqR,𝓲                ,← one_div]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    calc
      _ ≤ ∑ q ∈ R, (1/(q.val : ℝ))*𝒯        (-(j : ℝ)) := 𝒰                 hf
      _ = (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ))*𝒯        (-(j : ℝ)) := (𝔜              _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hRec (𝔪               _)
  change (∑ p ∈ S, f p) ≤ _
  rw [← 𝖅                               hMap f]
  exact (𝒰                 hGroup).trans (hG.sum_le_tsum K (fun _ _ => by unfold g; positivity))

theorem z245 {B : ℕ} (hB : 1 < B) :
    (∑ p ∈ z552 B, ((1 : ℝ)/p - (p : ℝ)^(-(1+z441 B)))) ≤ 2 := by
  have hlog : 0 < 𝒞        B := 𝔥            (by exact_mod_cast hB)
  let δ := z441 B
  have hδ : 0 < δ := z274 hB
  calc
    _ ≤ ∑ p ∈ z552 B, δ*(𝒞        p/(p : ℝ)) := by
      apply 𝒰                
      intro p hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast (z438.mp hp).1.pos
      have hE := 𝓥                   (𝒞        p * (-δ))
      have he : 1 - 𝒯        (𝒞        p*(-δ)) ≤ δ*𝒞        p := by linarith
      have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (1 : ℝ)/p by positivity)
      change (1 : ℝ)/p - (p : ℝ)^(-(1+δ)) ≤ _
      rw [neg_add,𝓯             hpR,𝓲                ,𝓭                    hpR]
      calc
        _ = (1/(p : ℝ))*(1-𝒯        (𝒞        p*(-δ))) := by ring
        _ ≤ (1/(p : ℝ))*(δ*𝒞        p) := hx
        _ = _ := by ring
    _ = δ*(∑ p ∈ z552 B, 𝒞        p/(p : ℝ)) := (𝒸              _ _ _).symm
    _ ≤ δ*(2*𝒞        B) := mul_le_mul_of_nonneg_left (z318 (by omega)) hδ.le
    _ = _ := by unfold δ z441; field_simp

end z15

namespace z15

open Finset

theorem z166 {B : ℕ} (hB : 1 < B) (w : ℕ → ℝ)
    (hw : ∀ p, p.Prime → |w p| ≤ 1) :
    (∑ p ∈ z552 B, w p/(p : ℝ)) ≤
      (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-(1+z441 B))) +
         2 + ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
  classical
  let e := -(1+z441 B)
  let P := (z552 B).subtype 𝓮        
  let f (p : {p : ℕ // p.Prime}) := w p.val*(p.val : ℝ)^e
  have he : e < -1 := by dsimp [e]; linarith [z274 hB]
  have heS : Summable (fun n : ℕ => (n : ℝ)^e) := 𝓒.mpr                      he
  have hSf : Summable f := by
    apply (heS.comp_injective (i := @Subtype.val ℕ 𝓮        ) Subtype.val_injective).of_norm_bounded
    intro p
    rw [𝒵               ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ)^e)]
    exact mul_le_of_le_one_left (by positivity) (hw _ p.property)
  have hEq : (∑ p ∈ P, f p) = ∑ p ∈ z552 B, w p*(p : ℝ)^e := by
    have hMem (p : ℕ) (hp : p ∈ z552 B) : p.Prime := (z438.mp hp).1
    have hSum := 𝖀                                (s := z552 B)
      (fun p : ℕ => w p*(p : ℝ)^e) (p := 𝓮        )
    rw [𝖝                         hMem] at hSum
    exact hSum
  have hBelow : (∑ p ∈ z552 B, w p/(p : ℝ)) ≤ (∑ p ∈ P, f p)+2 := by
    rw [hEq]
    apply sub_le_iff_le_add'.mp
    rw [← 𝔮                     ]
    refine le_trans (𝒰                 ?_) (z245 hB)
    intro p hp
    obtain ⟨hpPrime,_⟩ := z438.mp hp
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.pos
    have hR : (p : ℝ)^e ≤ 1/(p : ℝ) := by
      rw [one_div,← 𝓲                ]
      exact 𝒿                                hpR he.le
    have hW : w p ≤ 1 := (le_abs_self _).trans (hw _ hpPrime)
    calc
      _ = w p*(1/(p : ℝ)-(p : ℝ)^e) := by ring
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hR) hW
  let T := {p : {p : ℕ // p.Prime} // p ∉ P}
  let U := {p : ℕ // p.Prime ∧ B < p}
  have hP (p : {p : ℕ // p.Prime}) : p ∈ P ↔ p.val ≤ B := by
    unfold P
    rw [Ĭ                 ,z438]
    exact ⟨And.right,fun h => ⟨p.property,h⟩⟩
  let E : T ≃ U :=
    { toFun := fun p => ⟨p.val.val,p.val.property,not_le.mp (fun h => p.property ((hP _).mpr h))⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,fun h => (not_le_of_gt p.property.2) ((hP _).mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTailS : Summable (fun p : T => (p.val.val : ℝ)^e) :=
    heS.comp_injective (Subtype.val_injective.comp Subtype.val_injective)
  have hTail : -(∑' p : T, f p.val) ≤ ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := by
    rw [← tsum_neg]
    calc
      _ ≤ ∑' p : T, (p.val.val : ℝ)^e := by
        apply ((hSf.subtype _).neg).tsum_le_tsum _ hTailS
        intro p
        change -(w p.val.val*(p.val.val : ℝ)^e) ≤ _
        rw [← neg_mul]
        have hw' : -w p.val.val ≤ 1 := (neg_le_abs _).trans (hw _ p.val.property)
        exact mul_le_of_le_one_left (by positivity) hw'
      _ = ∑' p : U, (p.val : ℝ)^e := E.tsum_eq (fun p : U => (p.val : ℝ)^e)
      _ ≤ _ := z77 hB
  have hs := hSf.sum_add_tsum_subtype_compl P
  change (∑ p ∈ P, f p)+(∑' p : T, f p.val) = ∑' p : {p : ℕ // p.Prime}, f p at hs
  change (∑ p ∈ z552 B, w p/(p : ℝ)) ≤
    (∑' p : {p : ℕ // p.Prime}, f p)+2+∑' k : ℕ, 4*𝒯        (-(k : ℝ))
  linarith

end z15

namespace z139

open Finset z15

noncomputable def z347 {m : ℕ}
    (χ : MulChar (z517 m) ℂ) (angular : Bool) (J : 𝒥          → GaussianInt)
    (p : ℕ) : ℝ :=
  if hp : p.Prime then
    if p%4=1 then
      (z170 χ angular (J ⟨p,hp⟩)).re+
        (z170 χ angular (star (J ⟨p,hp⟩))).re
    else 0
  else 0

theorem z24 {m : ℕ} [NeZero m]
    [∀ n, Fintype (z379 n)]
    (hm : 2 ∣ m) (χ : MulChar (z517 m) ℂ) (angular : Bool)
    (hχ : angular=false → χ≠1)
    (hUnit : ∀ u : GaussianIntˣ, z170 χ angular u=1)
    (J : 𝒥          → GaussianInt)
    (hJ : ∀ p : 𝒥         , p.val%4=1 →
      Prime (J p) ∧ Prime (star (J p)) ∧ z582 (J p)=p.val) (B : ℕ) :
    (∑ p ∈ z552 B, z347 χ angular J p/(p : ℝ)) ≤
      𝒞        ((9*(3+𝒞        (m^2 : ℕ))+660)/4) +
        2*(∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ))) + 4 +
        2*(∑' k : ℕ, 4*𝒯        (-(k : ℝ))) := by
  let w := z347 χ angular J
  have hW (p : ℕ) (hp : p.Prime) : |w p/2| ≤ 1 := by
    have hRe (z : GaussianInt) : |(z170 χ angular z).re| ≤ 1 :=
      (𝔓                      _).trans (z21 χ angular _)
    unfold w z347
    rw [dif_pos hp]
    split
    · rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
      exact (abs_add_le _ _).trans (by linarith [hRe (J ⟨p,hp⟩),hRe (star (J ⟨p,hp⟩))])
    · simp
  by_cases hB : 1 < B
  · let s := 1+z441 B
    have hs : 1 < s := by dsimp [s]; linarith [z274 hB]
    have h := z166 hB (fun n => w n/2) hW
    have hE := z25 hm χ angular hχ hUnit J hJ hs
    have hF : (∑ p ∈ z552 B, (w p/2)/(p : ℝ)) =
        (∑ p ∈ z552 B, w p/(p : ℝ))/2 := by
      rw [𝕍             ]
      apply 𝒪                rfl
      intro p _
      rw [div_div,div_div,mul_comm]
    have hA : (∑' p : 𝒥         , (w p.val/2)*(p.val : ℝ)^(-s)) =
        (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-s))/2 := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro p
      ring
    have hS :
        (∑' p : 𝒥         , w p.val*(p.val : ℝ)^(-s)) =
          ∑' p : 𝒥         , if p.val%4=1 then
            ((z170 χ angular (J p)).re+
              (z170 χ angular (star (J p))).re)*(p.val : ℝ)^(-s) else 0 := by
      apply tsum_congr
      rintro ⟨p,hp⟩
      unfold w z347
      rw [dif_pos hp]
      split <;> simp
    change (∑ p ∈ z552 B, (w p/2)/(p : ℝ)) ≤
      (∑' p : 𝒥         , (w p.val/2)*(p.val : ℝ)^(-s))+2+
        (∑' k : ℕ, 4*𝒯        (-(k : ℝ))) at h
    rw [hF,hA,hS] at h
    change (∑ p ∈ z552 B, w p/(p : ℝ)) ≤ _
    linarith only [h,hE]
  · have hempty : z552 B=∅ := by
      apply 𝕼.mpr                                
      intro p hp
      obtain ⟨hp,hle⟩ := z438.mp hp
      have := hp.two_le
      omega
    rw [hempty,sum_empty]
    have hm₁ : (1 : ℝ) ≤ (m^2 : ℕ) := by
      exact_mod_cast (show 1 ≤ m^2 from 𝓳.mpr                      (pow_ne_zero 2 (NeZero.ne m)))
    have hLog : 0 ≤ 𝒞        ((9*(3+𝒞        (m^2 : ℕ))+660)/4) := by
      apply 𝓎              
      linarith [𝓎               hm₁]
    have hp0 : 0 ≤ ∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ)) := tsum_nonneg (fun p => by positivity)
    have hK : 0 ≤ ∑' k : ℕ, 4*𝒯        (-(k : ℝ)) := tsum_nonneg (fun k => by positivity)
    linarith

end z139

namespace z139

theorem z368 (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ, ∀ m D : ℕ, 0 < m → 0 < D → (m : ℝ) ≤ A*(D : ℝ)^k →
      𝒞        ((9*(3+𝒞        (m^2 : ℕ))+660)/4) ≤ C+η*𝒞        D := by
  let U := 172+5*𝒞        A+5*(k : ℝ)/η
  refine ⟨𝒞        U,?_⟩
  intro m D hm hD hCap
  have hA0 : 0 < A := (by norm_num : (0 : ℝ)<1).trans_le hA
  have hM0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hL := 𝓠               hM0 hCap
  rw [𝖆            hA0.ne' (pow_ne_zero k hD0.ne'),𝓨           ] at hL
  have hM : 0 ≤ 𝒞        (m : ℝ) := 𝓎               (by exact_mod_cast hm)
  have hDN : 0 ≤ 𝒞        (D : ℝ) := 𝓎               (by exact_mod_cast hD)
  have hAN : 0 ≤ 𝒞        A := 𝓎               hA
  have hU : 0 < U := by unfold U; positivity
  have hU' : (9/2 : ℝ)*(k : ℝ) ≤ U*η := by
    unfold U
    have hEq : (5*(k : ℝ)/η)*η = 5*k := div_mul_cancel₀ _ hη.ne'
    have hK : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 172+5*𝒞        A by positivity) hη.le]
  have hExp := 𝓥                   (η*𝒞        D)
  have hT : 0 < (9*(3+𝒞        (m^2 : ℕ))+660)/4 := by
    rw [𝒻           ,𝓨           ]
    positivity
  have hTU : (9*(3+𝒞        (m^2 : ℕ))+660)/4 ≤ U*𝒯        (η*𝒞        D) := by
    calc
      _ ≤ U+U*η*𝒞        D := by
        rw [𝒻           ,𝓨           ]
        have h₁ : (687/4 : ℝ)+(9/2:ℝ)*𝒞        A ≤ U := by
          unfold U
          linarith [show 0 ≤ 5*(k : ℝ)/η by positivity]
        have h₂ := mul_le_mul_of_nonneg_right hU' hDN
        linarith [mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 9/2)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hExp hU.le
        linarith
  exact (𝓠               hT hTU).trans_eq (by
    rw [𝖆            hU.ne' (𝖏                _),𝖇           ])

end z139

namespace z139

open Zsqrtd Complex

private abbrev z530 := QuadraticAlgebra (ZMod 2) (-1) 0

private def z670 (z : z530) : ℤ :=
  if z.re=z.im then 0 else if z.im=0 then 1 else -1

private theorem z588 (z w : z530) :
    z670 (z*w) = z670 z*z670 w := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem z478 (z : z530) (hz : ¬ IsUnit z) : z670 z = 0 := by
  by_contra h
  apply hz
  apply IsUnit.of_mul_eq_one z
  rcases z with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> first | decide | exact (h (by decide)).elim

noncomputable def z431 : MulChar z530 ℂ where
  toFun z := (z670 z : ℂ)
  map_one' := by norm_num [show z670 (1 : z530)=1 by decide]
  map_mul' z w := by rw [z588,Int.cast_mul]
  map_nonunit' z hz := by rw [z478 z hz,Đ            ]

theorem z115 :
    z431 (⟨0,1⟩ : z530) = (-1 : ℂ) := by
  change (z670 (⟨0,1⟩ : z530) : ℂ) = _
  rw [show z670 (⟨0,1⟩ : z530) = -1 by decide,𝔧           ,𝕏           ]

theorem z6 (z : GaussianInt)
    (hr : (z.re : ZMod 2)=1) (hi : (z.im : ZMod 2)=0) :
    z431 ⟨(z.re : ZMod 2),(z.im : ZMod 2)⟩ = 1 := by
  rw [hr,hi]
  exact z431.map_one

end z139

namespace z374

open Finset Complex z81 z139 z79
open scoped ComplexConjugate

private theorem z152 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ θ : MulChar (Res q) ℂ, orderOf θ = 4 ∧ θ (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p≠q →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = 4 →
        ∀ j : GaussianInt, (j : ℂ) = jacobiSum χ χ → j.norm = (p : ℤ) →
          χ (if q%4=3 then -(q : ZMod p) else (q : ZMod p)) = θ (reduce q j) := by
  let : Fact q.Prime := ⟨hq⟩
  rcases 𝓡.mp                    ((hq.mod_two_eq_one_iff_ne_two).mpr hq2) with h | h
  · obtain ⟨θ,hOrd,hNeg,hEval⟩ := z44 h
    refine ⟨θ,hOrd,hNeg,fun p hp hpq χ hχ j hj hN => ?_⟩
    rw [if_neg (by omega)]
    exact hEval p hpq χ hχ j hj hN
  · obtain ⟨θ,hOrd,hNeg,hEval⟩ := z46 h
    refine ⟨θ,hOrd,hNeg,fun p hp hpq χ hχ j hj hN => ?_⟩
    rw [if_pos h]
    exact hEval p hpq χ hχ j hj hN

private noncomputable def z661 (R q : ℕ) : MulChar (Res q) ℂ :=
  if hq : q ∈ z642 R then
    Classical.choose (z152 (z528 hq).1 (z528 hq).2.1)
  else 1

private theorem z558 {R q : ℕ} (hq : q ∈ z642 R) :
    orderOf (z661 R q) = 4 ∧ z661 R q (-1) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime], p≠q →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ = 4 →
        ∀ j : GaussianInt, (j : ℂ) = jacobiSum χ χ → j.norm = (p : ℤ) →
          χ (if q%4=3 then -(q : ZMod p) else (q : ZMod p)) = z661 R q (reduce q j) := by
  rw [z661,dif_pos hq]
  exact Classical.choose_spec (z152 (z528 hq).1 (z528 hq).2.1)

private def z442 (R : ℕ) : ℕ :=
  ∑ q ∈ z642 R, if q%4=3 then R.factorization q else 0

private def z415 (R : ℕ) (negative : Bool) : ℕ :=
  R.factorization 2+2*((if negative then 1 else 0)+z442 R)

def z538 {R' : Type*} [Ring R'] (R : ℕ) (negative : Bool) : R' :=
  if negative then -(R : R') else (R : R')

private noncomputable def z618 : MulChar (Res 8) ℂ :=
  MulChar.ofUnitHom <| z431.toUnitHom.comp
    (Units.map (z663 (by decide : 2 ∣ 8)).toMonoidHom)

private theorem z474 (z : GaussianInt) (hz : IsUnit (reduce 8 z)) :
    z618 (reduce 8 z) = z431 (reduce 2 z) := by
  rw [← hz.unit_spec]
  change MulChar.ofUnitHom _ _ = _
  rw [MulChar.ofUnitHom_coe]
  simp only [MonoidHom.comp_apply,MulChar.coe_toUnitHom,Units.coe_map]
  change z431 (z663 (by decide : 2 ∣ 8) (hz.unit : Res 8)) = _
  rw [hz.unit_spec,restrict_reduce]

def z652 : GaussianInt := ⟨0,1⟩

theorem z579 : z652^2 = -1 := by decide

theorem z461 : IsUnit z652 :=
  IsUnit.of_mul_eq_one (-z652) (by rw [mul_neg,← pow_two,z579,neg_neg])

private theorem z293 (m : ℕ) : IsUnit (reduce m z652) :=
  z461.map (reduce m).toMonoidHom

private theorem z365 (m : ℕ) : IsUnit (reduce m (-1)) :=
  isUnit_neg_one.map (reduce m).toMonoidHom

private theorem z267 : z618 (reduce 8 z652) = -1 := by
  rw [z474 z652 (z293 8)]
  exact z115

private theorem z338 : z618 (reduce 8 (⟨1,2⟩ : GaussianInt)) = 1 := by
  have hu : IsUnit (reduce 8 (⟨1,2⟩ : GaussianInt)) :=
    z132 _ (p := 5) (by decide) (by decide)
  rw [z474 _ hu]
  exact z6 (⟨1,2⟩ : GaussianInt) (by decide) (by decide)

private theorem z330 : z618 (reduce 8 (-1)) = 1 := by
  rw [z474 _ (z365 8)]
  exact z6 (-1) (by decide) (by decide)

private noncomputable def z646 (e b : ℕ) : MulChar (Res 8) ℂ :=
  z308^e * z618^b

private theorem z541 (e b : ℕ) (x : Res 8) (hx : IsUnit x) :
    z646 e b x = (z308 x)^e * (z618 x)^b := by
  have h1 := z308.pow_apply_coe e hx.unit
  have h2 := z618.pow_apply_coe b hx.unit
  rw [hx.unit_spec] at h1 h2
  rw [z646, MulChar.mul_apply, h1, h2]

private theorem z157 {e b : ℕ} (h : z646 e b = 1) : 4 ∣ e := by
  let z : GaussianInt := ⟨1,2⟩
  have hz : IsUnit (reduce 8 z) := z132 _ (p := 5) (by decide) (by decide)
  have he := z541 e b (reduce 8 z) hz
  rw [h,MulChar.one_apply hz,z338,one_pow,mul_one] at he
  change 1 = (z308 (⟨1,2⟩ : Res 8))^e at he
  rw [z97] at he
  exact 𝖚.dvd_of_pow_eq_one                         e he.symm

private theorem z272 {R : ℕ} (h : ∀ q ∈ z642 R, 4 ∣ R.factorization q) :
    4 ∣ z442 R := by
  apply ń             
  intro q hq
  split <;> simp [h q hq]

private theorem z159 {R : ℕ} (hR : R ≠ 0) (neg : Bool) (b : ℕ)
    (h : ¬ ∃ w : GaussianInt, (w : ℂ)^4 = z538 R neg) :
    ¬ (z646 (z415 R neg) b = 1 ∧
      ∀ q ∈ z642 R, (z661 R q)^R.factorization q = 1) := by
  rintro ⟨hTwo,hOdd⟩
  have hOdd' : ∀ q ∈ z642 R, 4 ∣ R.factorization q := by
    intro q hq
    rw [← (z558 hq).1]
    exact orderOf_dvd_of_pow_eq_one (hOdd q hq)
  have he := z157 hTwo
  unfold z415 at he
  have hMinus : 4 ∣ 2*z442 R := dvd_mul_of_dvd_right (z272 hOdd') _
  have he' : 4 ∣ R.factorization 2+2*(if neg then 1 else 0) := by
    apply (𝕂                    hMinus).mpr
    simpa only [mul_add, ← add_assoc] using he
  exact h (z60 hR neg hOdd' he')

end z374

namespace z374

open Finset Complex z81 z139 z79

private theorem z371 {R p : ℕ} (hR : R ≠ 0) [Fact p.Prime]
    (hp1 : p%4=1) (hpR : ¬ p ∣ R) (negative : Bool)
    {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ = 4)
    (j : GaussianInt) (hj : (j : ℂ) = jacobiSum χ χ) (hN : j.norm = (p : ℤ)) :
    χ (z538 R negative) =
      (z308 (reduce 8 j))^z415 R negative *
        ∏ q ∈ z642 R, (z661 R q (reduce q j))^R.factorization q := by
  let ε : ℂ := χ (-1 : ZMod p)
  have hε : ε^2=1 := by rw [←map_pow, neg_one_sq,map_one]
  have hq (q : ℕ) (hq : q ∈ z642 R) :
      (χ (q : ZMod p))^R.factorization q =
        ε^(if q%4=3 then R.factorization q else 0) *
          (z661 R q (reduce q j))^R.factorization q := by
    have hpq : p≠q := fun h => hpR (h ▸ (z528 hq).2.2)
    have hLoc := (z558 hq).2.2 p hpq χ hχ j hj hN
    by_cases h : q%4=3
    · rw [if_pos h, ← hLoc, if_pos h, ← neg_one_mul, map_mul]
      change (χ (q : ZMod p))^R.factorization q =
        ε^R.factorization q * (ε*χ (q : ZMod p))^R.factorization q
      rw [← mul_pow, ← mul_assoc, ← pow_two, hε,one_mul]
    · rw [if_neg h, pow_zero, one_mul, ← hLoc, if_neg h]
  have hFact : χ (R : ZMod p) =
      (χ (2 : ZMod p))^R.factorization 2 * ∏ q ∈ z642 R, (χ (q : ZMod p))^R.factorization q := by
    have h := congrArg (fun n : ℕ => χ (n : ZMod p)) (z242 hR)
    simpa only [𝒷           ,𝒻           ,𝔉            ,map_prod,map_mul,map_pow,𝔑             ] using h
  have hSign : χ (z538 R negative) =
      ε^(if negative then 1 else 0)*χ (R : ZMod p) := by
    cases negative
    · simp [z538]
    · rw [z538, if_pos rfl, ← neg_one_mul,map_mul]
      simp [ε]
  have hProd :
      (∏ q ∈ z642 R, (χ (q : ZMod p))^R.factorization q) =
        ε^z442 R * ∏ q ∈ z642 R, (z661 R q (reduce q j))^R.factorization q := by
    rw [z442, ← Finset.prod_pow_eq_pow_sum,← 𝓖                      ]
    exact 𝓙                 rfl hq
  have hTwo : χ (2 : ZMod p) = z308 (reduce 8 j) :=
    z217 hp1 hχ j hj hN
  have hNeg : ε = (z308 (reduce 8 j))^2 :=
    z114 hp1 hχ j hj hN
  rw [hSign,hFact,hProd,hTwo,hNeg, z415, mul_add, pow_add,pow_add,pow_mul,pow_mul]
  ac_rfl

private noncomputable def z594 (R : ℕ) : ℂ :=
  ∏ q ∈ z642 R, (z661 R q (reduce q z652))^R.factorization q

private theorem z509 (R : ℕ) : (z594 R)^2 = 1 := by
  unfold z594
  rw [← 𝕀              ]
  apply ī                 
  intro q hq
  have hI : (z661 R q (reduce q z652))^2=1 := by
    rw [←map_pow, ← (reduce q).map_pow, z579, map_neg,map_one,(z558 hq).2.1]
  rw [← pow_mul,mul_comm, pow_mul, hI,one_pow]

private noncomputable def z621 (R : ℕ) (angular : Bool) : ℕ :=
  if z594 R = (if angular then (-1 : ℂ) else 1) then 0 else 1

private theorem z452 (R : ℕ) (angular : Bool) :
    (-1 : ℂ)^z621 R angular*z594 R = if angular then -1 else 1 := by
  have h := z509 R
  have hval : z594 R = 1 ∨ z594 R = -1 := by
    exact sq_eq_one_iff.mp h
  rcases hval with h | h <;> cases angular <;> norm_num [z621,h]

set_option maxHeartbeats 1000000 in

theorem z35 {R : ℕ} (hR : 0 < R) (negative angular : Bool) :
    ∃ θ : MulChar (Res (z535 R)) ℂ,
      (θ (reduce (z535 R) (-1)) = 1) ∧
      (θ (reduce (z535 R) z652) = if angular then -1 else 1) ∧
      ((¬ ∃ w : GaussianInt, (w : ℂ)^4 = z538 R negative) → θ≠1) ∧
      ∀ (p : ℕ) [Fact p.Prime], p%4=1 → ¬p ∣ R →
        ∀ (χ : MulChar (ZMod p) ℂ), orderOf χ=4 →
        ∀ j : GaussianInt, (j : ℂ)=jacobiSum χ χ → j.norm=(p : ℤ) →
          θ (reduce (z535 R) j) = χ (z538 R negative) := by
  let e := z415 R negative
  let b := z621 R angular
  let A := z646 e b
  let C (q : ℕ) := (z661 R q)^R.factorization q
  obtain ⟨θ,hθp,hθe⟩ := z182 (z642 R) id
    (fun _ hi _ hj hne => z376 hi hj hne) 8 (fun _ h => z192 h)
    A C
  change MulChar (Res (z535 R)) ℂ at θ
  have hOnUnits (z : GaussianInt) (hz : IsUnit (reduce (z535 R) z)) :
      θ (reduce (z535 R) z) =
        (z308 (reduce 8 z))^e*(z618 (reduce 8 z))^b *
          ∏ q ∈ z642 R, (z661 R q (reduce q z))^R.factorization q := by
    have hdiv₈ : 8 ∣ z535 R := dvd_mul_left 8 (∏ q ∈ z642 R,q)
    have hz₈' : IsUnit (z663 hdiv₈ (reduce (z535 R) z)) :=
      hz.map (z663 hdiv₈).toMonoidHom
    have hz₈ : IsUnit (reduce 8 z) := by rwa [restrict_reduce hdiv₈ z] at hz₈'
    have hz' := hθe z hz
    change θ (reduce (z535 R) z) = A (reduce 8 z) *
      ∏ q ∈ z642 R, C q (reduce q z) at hz'
    rw [hz',z541 e b _ hz₈]
    congr 1
    apply 𝓙                 rfl
    intro q hq
    have hqd : q ∣ z535 R :=
      dvd_mul_of_dvd_left (𝓐                      (fun q : ℕ => q) hq) 8
    have hqUnit' : IsUnit (z663 hqd (reduce (z535 R) z)) :=
      hz.map (z663 hqd).toMonoidHom
    have hqUnit : IsUnit (reduce q z) := by simpa only [restrict_reduce] using hqUnit'
    have hp := (z661 R q).pow_apply_coe (R.factorization q) hqUnit.unit
    rwa [hqUnit.unit_spec] at hp
  refine ⟨θ,?_,?_,fun h h₁ => z159 hR.ne' negative b h (hθp.mp h₁),?_⟩
  · rw [hOnUnits _ (z365 _),z330,one_pow,mul_one,
      map_neg,map_one,z93,one_pow,one_mul]
    apply ī                 
    intro q hq
    rw [map_neg,map_one,(z558 hq).2.1,one_pow]
  · rw [hOnUnits _ (z293 _),z267]
    have hTwo : z308 (reduce 8 z652)=1 := z71
    rw [hTwo,one_pow,one_mul]
    exact z452 R angular
  · intro p hp hp1 hpR χ hχ j hj hN
    have hp2 : p≠2 := by omega
    have hz := z132 j hN (z90 hp.out hp2 hpR)
    have hz₈ := z132 j hN (((𝔁                  hp.out 𝒬            ).mpr hp2).pow_right 3)
    obtain ⟨hre,him⟩ := z45 hp2 hχ j hj
    have hParity : z618 (reduce 8 j)=1 := by
      rw [z474 j hz₈]
      exact z6 j hre him
    rw [hOnUnits _ hz,hParity,one_pow,mul_one,z371 hR.ne' hp1 hpR negative hχ j hj hN]

end z374

namespace z374

open Finset Complex z81 z139
open scoped ComplexConjugate

instance fact_prime_subtype (p : 𝒥         ) : Fact p.val.Prime := ⟨p.property⟩

noncomputable def z560 (angular : Bool) (z : GaussianInt) : ℂ :=
  if angular then (z : ℂ)/conj (z : ℂ) else 1

private theorem z555 {m : ℕ} (θ : MulChar (Res m) ℂ) (angular : Bool) (z : GaussianInt) :
    z170 θ angular z = z560 angular z * θ (reduce m z) := by
  cases angular <;> rfl

private theorem z322 {m : ℕ} (θ : MulChar (Res m) ℂ) (angular : Bool)
    (hNeg : θ (reduce m (-1))=1)
    (hImag : θ (reduce m z652) = if angular then -1 else 1)
    (u : GaussianIntˣ) : z170 θ angular u = 1 := by
  let f := z170 θ angular
  have hNeg' : f (-1)=1 := by
    rw [z555 θ angular (-1),hNeg,mul_one]
    cases angular <;> simp [z560, GaussianInt.toComplex_neg, GaussianInt.toComplex_one]
  have hImag' : f z652=1 := by
    rw [z555 θ angular z652,hImag]
    have hI : (z652 : ℂ)=I := by simp [z652, GaussianInt.toComplex_def]
    have hDiv : I/(-I)=-1 := by
      rw [div_neg,div_self I_ne_zero]
    cases angular <;> simp [z560,hI,conj_I,hDiv]
  have hNorm : z582 (u : GaussianInt)=1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  change f (u : GaussianInt) = 1
  rcases z220 _ hNorm with h | h | h | h
  · rw [h,map_one]
  · rw [h,hNeg']
  · change (u : GaussianInt)=z652 at h
    rw [h,hImag']
  · change (u : GaussianInt)= -z652 at h
    have hMul : (-z652 : GaussianInt)=(-1 : GaussianInt)*z652 := (neg_one_mul _).symm
    rw [h,hMul,map_mul,hNeg',hImag',one_mul]

private theorem z88 {R p : ℕ} (hR : R ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpR : p ∣ R)
    (θ : MulChar (Res (z535 R)) ℂ) (angular : Bool)
    (j : GaussianInt) (hN : j.norm=(p : ℤ)) :
    z170 θ angular j=0 := by
  have hs : p ∈ z642 R :=
    𝒴.mpr                ⟨hp2, 𝓆.mpr                    ⟨hp,hpR,hR⟩⟩
  have hd : p ∣ z535 R :=
    dvd_mul_of_dvd_left (𝓐                      (fun q : ℕ => q) hs) 8
  have hn : ¬ IsUnit (reduce (z535 R) j) := by
    intro h
    have hj : IsUnit (z663 hd (reduce (z535 R) j)) :=
      h.map (z663 hd).toMonoidHom
    rw [restrict_reduce] at hj
    have h := hj.map QuadraticAlgebra.norm
    change IsUnit (reduce p j).norm at h
    rw [z605,hN,𝒳               ,(𝒜                        _ _).mpr (dvd_refl p)] at h
    haveI : Fact p.Prime := ⟨hp⟩
    exact not_isUnit_zero h
  rw [z555,θ.map_nonunit hn,mul_zero]

theorem z619 {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} {j : GaussianInt}
    (hj : (j : ℂ) = jacobiSum χ χ) :
    ((star j : GaussianInt) : ℂ) = jacobiSum (star χ) (star χ) := by
  rw [GaussianInt.toComplex_star,hj]
  exact (jacobiSum_ringHomComp χ χ (starRingEnd ℂ)).symm

noncomputable def z181
    (χ : (p : 𝒥         ) → MulChar (ZMod p.val) ℂ) (J : 𝒥          → GaussianInt)
    (R : ℕ) (negative angular : Bool) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    if p%4=1 ∧ ¬p ∣ R then
      (z560 angular (J ⟨p,hp⟩)*χ ⟨p,hp⟩ (z538 R negative)).re
    else 0
  else 0

theorem z66 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ B D R : ℕ, 0 < R → R ≤ D^3 →
      ∀ (negative angular : Bool),
        (angular=false → ¬ ∃ w : GaussianInt, (w : ℂ)^4 = z538 R negative) →
      ∀ (χ : (p : 𝒥         ) → MulChar (ZMod p.val) ℂ) (J : 𝒥          → GaussianInt),
      (∀ p : 𝒥         , p.val%4=1 →
        orderOf (χ p)=4 ∧ (J p : ℂ)=jacobiSum (χ p) (χ p) ∧ (J p).norm=(p.val : ℤ) ∧
        Prime (J p) ∧ Prime (star (J p))) →
      (∑ p ∈ z59.z552 B,
        z181 χ J R negative angular p/(p : ℝ)) ≤
          C+η*𝒞        D := by
  let E : ℝ := 2*(∑' p : 𝒥         , (p.val : ℝ)^(-(2 : ℝ))) + 4 +
    2*(∑' k : ℕ, 4*𝒯        (-(k : ℝ)))
  obtain ⟨C,hC⟩ := z368 8 (2*η) (by norm_num) (by positivity) 3
  refine ⟨(C+E)/2,?_⟩
  intro B D R hR hRD negative angular hNon χ J hJ
  obtain ⟨θ,hNeg,hImag,hPrincipal,hEval⟩ := z35 hR negative angular
  have hD : 0 < D := by
    by_contra h
    have h0 : D=0 := by omega
    subst D
    simp at hRD
    omega
  let m := z535 R
  have hm : 0 < m := z384 R
  letI : NeZero m := ⟨hm.ne'⟩
  letI (n : ℕ) : Fintype (z379 n) := @Ĳ                _ (z173 n)
  have hχ : angular=false → θ≠1 := fun ha => hPrincipal (hNon ha)
  have hCap : (m : ℝ) ≤ 8*(D : ℝ)^3 := by
    have h : m ≤ 8*D^3 := (z426 hR).trans (𝔎                   8 hRD)
    exact_mod_cast h
  have hA := z24 (m := m) (z356 R)
    θ angular hχ (z322 θ angular hNeg hImag) J (fun p hp => by
      obtain ⟨_,_,hn,hP,hP'⟩ := hJ p hp
      exact ⟨hP,hP',by rw [z582,hn,𝖃                 ]⟩) B
  have hSum :
      (∑ p ∈ z15.z552 B,
        z347 θ angular J p/(p : ℝ)) =
        2*(∑ p ∈ z59.z552 B,
          z181 χ J R negative angular p/(p : ℝ)) := by
    have hSets : z15.z552 B =
        z59.z552 B := by
      ext p
      simp only [z15.z438,
        z59.z438]
    rw [hSets, 𝒸             ]
    apply 𝒪                rfl
    intro p hpMem
    have hp : p.Prime := (z59.z438.mp hpMem).1
    letI : Fact p.Prime := ⟨hp⟩
    unfold z347 z181
    rw [dif_pos hp,dif_pos hp]
    by_cases hp1 : p%4=1
    · rw [if_pos hp1]
      obtain ⟨hOrder,hJχ,hN,_,_⟩ := hJ ⟨p,hp⟩ hp1
      have hNS : (star (J ⟨p,hp⟩)).norm=(p : ℤ) := by simpa only [Zsqrtd.norm_conj] using hN
      by_cases hpR : p ∣ R
      · rw [if_neg (fun h => h.2 hpR),
          z88 hR.ne' hp (by omega) hpR θ angular _ hN,
          z88 hR.ne' hp (by omega) hpR θ angular _ hNS]
        simp
      · rw [if_pos ⟨hp1,hpR⟩]
        have hEval1 := hEval p hp1 hpR _ hOrder _ hJχ hN
        have hOrder' : orderOf (star (χ ⟨p,hp⟩))=4 := by rw [MulChar.star_eq_inv,orderOf_inv,hOrder]
        have hEval2 := hEval p hp1 hpR _ hOrder' _ (z619 hJχ) hNS
        have hConj : z560 angular (star (J ⟨p,hp⟩)) =
            conj (z560 angular (J ⟨p,hp⟩)) := by
          cases angular <;> simp [z560, GaussianInt.toComplex_star, map_div₀]
        rw [z555,z555,hEval1,hEval2,hConj,MulChar.star_apply]
        let a := z560 angular (J ⟨p,hp⟩)
        let b := χ ⟨p,hp⟩ (z538 R negative)
        change ((a*b).re+(conj a*conj b).re)/(p : ℝ) = 2*((a*b).re/(p : ℝ))
        rw [← (starRingEnd ℂ).map_mul, Complex.conj_re]
        ring
    · rw [if_neg hp1,if_neg (fun h => hp1 h.1)]
      simp
  rw [hSum] at hA
  have hLog := hC m D hm hD hCap
  dsimp only [E]
  linarith

end z374

namespace z374

open Finset Complex z59
open scoped ComplexConjugate

private theorem z630 (p : 𝒥         ) :
    ∃ (χ : MulChar (ZMod p.val) ℂ) (j : GaussianInt), p.val%4=1 →
      orderOf χ=4 ∧ (j : ℂ)=jacobiSum χ χ ∧ j.norm=(p.val : ℤ) ∧
        Prime j ∧ Prime (star j) := by
  by_cases h : p.val%4=1
  · have hD : 4 ∣ 𝒢            (ZMod p.val) - 1 := by rw [𝓦        ]; omega
    obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p.val) hD 𝖚                        
    obtain ⟨j,hP,hN,hj,_⟩ := z32 hχ (𝓿                           p.val)
    exact ⟨χ,j,fun _ => ⟨hχ,hj,hN,hP,
      z103 p.property (by simpa only [Zsqrtd.norm_conj] using hN)⟩⟩
  · exact ⟨1,0,fun h' => (h h').elim⟩

private noncomputable def z651 (p : 𝒥         ) : MulChar (ZMod p.val) ℂ :=
  (z630 p).choose

private noncomputable def z622 (p : 𝒥         ) : GaussianInt :=
  (z630 p).choose_spec.choose

private theorem z590 (p : 𝒥         ) (hp : p.val%4=1) :
    orderOf (z651 p)=4 ∧ (z622 p : ℂ)=jacobiSum (z651 p) (z651 p) ∧
      (z622 p).norm=(p.val : ℤ) ∧ Prime (z622 p) ∧ Prime (star (z622 p)) :=
  (z630 p).choose_spec.choose_spec hp

private def z607 (k : Pattern) : Bool :=
  decide (shape k = (1,2,1))

private def z544 (k : Pattern) : Bool :=
  decide (shape k = (4,0,0) ∨ shape k = (0,0,4))

private def z491 (a : Fin 4 → ℕ) (k : Pattern) : ℕ :=
  if shape k = (0,0,4) then (∏ i, a i)^3 else z367 a k

private noncomputable def z601 (k : Pattern) (p : 𝒥         ) : MulChar (ZMod p.val) ℂ :=
  if shape k = (0,0,4) then star (z651 p) else z651 p

private noncomputable def z570 (k : Pattern) (p : 𝒥         ) : GaussianInt :=
  if shape k = (0,0,4) then star (z622 p) else z622 p

private theorem z529 (k : Pattern) (p : 𝒥         ) (hp : p.val%4=1) :
    orderOf (z601 k p)=4 ∧
      (z570 k p : ℂ)=jacobiSum (z601 k p) (z601 k p) ∧
      (z570 k p).norm=(p.val : ℤ) ∧ Prime (z570 k p) ∧ Prime (star (z570 k p)) := by
  obtain ⟨hOrd,hj,hN,hP,hP'⟩ := z590 p hp
  by_cases h : shape k = (0,0,4)
  · simp only [z601,z570,if_pos h]
    exact ⟨by rw [MulChar.star_eq_inv,orderOf_inv,hOrd],z619 hj,
      by simpa only [Zsqrtd.norm_conj] using hN,hP',by simpa using hP⟩
  · simpa only [z601,z570,if_neg h] using z590 p hp

private theorem z539 {k : Pattern} (hk : k ∈ z551.erase z481) :
    shape k = (2,0,2) ∨ shape k = (1,2,1) ∨ shape k = (4,0,0) ∨ shape k = (0,0,4) := by
  have hQ : ∀ k : Pattern, shape k = (0,4,0) → k = z481 := by decide
  obtain ⟨hne,hk⟩ := 𝒴.mp                hk
  exact ((z439 k).mp hk).resolve_left (fun h => hne (hQ k h))

private theorem z252 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i) (k : Pattern) :
    0 < z491 a k ∧ z491 a k ≤ (∏ i, a i)^3 := by
  unfold z491
  split
  · exact ⟨pow_pos (𝓋               (fun i _ => ha i)) _,le_rfl⟩
  · exact z150 a ha k

private theorem z169 {p : ℕ} (hp : p.Prime)
    (a : Fin 4 → ℕ) (k : Pattern) :
    p ∣ z491 a k ↔ p ∣ ∏ i, a i := by
  unfold z491
  split
  · exact ⟨hp.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ (by decide))⟩
  · simp only [z367, hp.prime.dvd_finsetProd_iff]
    constructor <;> rintro ⟨i,hi,hdiv⟩
    · exact ⟨i,hi,hp.dvd_of_dvd_pow hdiv⟩
    · have h := (z510 (k i)).2
      exact ⟨i,hi,hdiv.trans (dvd_pow_self _ (by omega))⟩

private theorem z303 (a : Fin 4 → ℕ) (ha : ∀ i, 0 < a i)
    (hA : ¬ z572 a) {k : Pattern} (hk : k ∈ z551.erase z481)
    (ha₀ : z544 k = false) :
    ¬ ∃ w : GaussianInt, (w : ℂ)^4 = z538 (z491 a k) (z607 k) := by
  have hshape : ¬ (shape k = (4,0,0) ∨ shape k = (0,0,4)) :=
    fun h => by simp [z544,h] at ha₀
  rcases z539 hk with h | h | h | h
  · rintro ⟨w,hw⟩
    apply z31 a ha hA k h
    refine ⟨(w.re : ℚ),(w.im : ℚ),?_⟩
    simpa [z538,z491,z607,h, GaussianInt.toComplex_def] using hw
  · rintro ⟨w,hw⟩
    apply z33 a ha hA k h
    refine ⟨(w.re : ℚ),(w.im : ℚ),?_⟩
    simpa [z538,z491,z607,h, GaussianInt.toComplex_def] using hw
  · exact (hshape (Or.inl h)).elim
  · exact (hshape (Or.inr h)).elim

private theorem z357 {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    {j : GaussianInt} (hj : (j : ℂ)=jacobiSum χ χ) (hN : j.norm=(p : ℤ)) :
    (jacobiSum χ χ)^2/(p : ℂ) = z560 true j := by
  have hEq : (j : ℂ)*conj (j : ℂ) = (p : ℂ) := by
    rw [𝕗               ,← GaussianInt.intCast_complex_norm,hN,𝒳               ]
  have hj0 : (j : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hEq
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hEq.symm)
  change _ = (j : ℂ)/conj (j : ℂ)
  rw [← hj,← hEq,pow_two,mul_div_mul_left _ _ hj0]

private theorem z406 {p : ℕ} {χ : MulChar (ZMod p) ℂ} (hχ : orderOf χ=4) :
    star χ=χ^3 := by
  rw [MulChar.star_eq_inv]
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ, show (3 : ℕ)+1=4 by decide,←hχ,pow_orderOf_eq_one]

private theorem z586 {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : orderOf χ=4) (x : ZMod p) (hx : x ≠ 0) : (star χ) (x^3) = χ x := by
  have h4 : (χ x)^4=1 := by
    rw [←χ.pow_apply' (by decide : (4 : ℕ) ≠ 0),← hχ,pow_orderOf_eq_one,MulChar.one_apply hx.isUnit]
  rw [z406 hχ, map_pow,χ.pow_apply' (by decide : (3 : ℕ) ≠ 0),← pow_mul,
    show (3 : ℕ)*3=4*2+1 by decide,pow_add,pow_mul,h4,one_pow,one_mul,pow_one]

set_option maxHeartbeats 1000000 in
private theorem z464 (a : Fin 4 → ℕ) (p : 𝒥         )
    (hp1 : p.val%4=1) (hpD : ¬p.val ∣ ∏ i, a i) {k : Pattern}
    (hk : k ∈ z551.erase z481) :
    z181 (z601 k) (z570 k) (z491 a k)
      (z607 k) (z544 k) p.val =
        (z643 (z651 p) (𝕥               (N := p.val)) (fun i => (a i : ZMod p.val)) k /
          (p.val : ℂ)^2).re := by
  obtain ⟨hOrd,hj,hN,hP,hP'⟩ := z590 p hp1
  have hR : ¬p.val ∣ z491 a k := fun h => hpD ((z169 p.property a k).mp h)
  have hK := z324 hOrd (𝕥               (N := p.val)) (fun i => (a i : ZMod p.val)) k
  rw [𝓦        , ← z111] at hK
  unfold z181
  rw [dif_pos p.property, if_pos ⟨hp1,hR⟩,hK]
  change (z560 (z544 k) (z570 k p) *
    z601 k p (z538 (z491 a k) (z607 k))).re = _
  apply congrArg 𝔄         
  have hψ := 𝓿                           p.val
  obtain ⟨hB,hM,hH⟩ := z428 hOrd hψ k
  rcases z539 hk with h | h | h | h
  · simp [z601,z570,z544,z607,z491,
      z560,z538,h,hB h]
  · simp [z601,z544,z607,z491,z560,z538,h,hM h]
    rw [← neg_one_mul,map_mul,mul_comm]
  · have hPhase := hH h
    rw [𝓦        ,z357 hj hN] at hPhase
    simp [z601,z570,z544,z607,z491,
      z538,h,hPhase,mul_comm]
  · have hUnique : ∀ k : Pattern, shape k = (0,0,4) → ∀ i, k i = 2 := by decide
    have hRad : z367 a k = ∏ i, a i := by
      unfold z367
      apply 𝓙                 rfl
      intro i _
      rw [hUnique k h i]
      exact pow_one (a i)
    have hPhase := z281 hOrd hψ k h
    rw [𝓦        ,← z406 hOrd,
      z357 (z619 hj) (by simpa only [Zsqrtd.norm_conj] using hN)] at hPhase
    have hx : ((∏ i, a i : ℕ) : ZMod p.val) ≠ 0 :=
      fun hz => hpD ((𝒜                        _ _).mp hz)
    have he := z586 hOrd _ hx
    have hSign : z607 k = false := by simp [z607,h]
    have hAngle : z544 k = true := by simp [z544,h]
    simp only [z601,z570,z491,h,if_true,hSign,hAngle,
      z538,ĺ                 ,if_false,hPhase,hRad,𝒻           ,he]
    rw [mul_comm]

end z374

namespace z374

open Finset Complex z59

private def z593 (B : ℕ) (a : Fin 4 → ℕ) : Finset ℕ :=
  (z446 B).filter (fun p => ¬p ∣ ∏ i, a i ∧ p%4=1)

private theorem z360 (B : ℕ) (a : Fin 4 → ℕ) :
    z593 B a ⊆ z552 B := by
  intro p hp
  exact (𝒴.mp                (𝒱.mp                 hp).1).2

private theorem z127 {B : ℕ} {a : Fin 4 → ℕ} {p : ℕ}
    (hp : p ∈ z552 B) (hBad : p ∉ z593 B a) (k : Pattern) :
    z181 (z601 k) (z570 k) (z491 a k)
      (z607 k) (z544 k) p = 0 := by
  have hpP := (z438.mp hp).1
  unfold z181
  rw [dif_pos hpP]
  apply if_neg
  rintro ⟨hp1,hR⟩
  have hp2 : p ≠ 2 := by omega
  apply hBad
  refine 𝒱.mpr                 ⟨𝒴.mpr                ⟨hp2,hp⟩,?_,hp1⟩
  exact fun h => hR ((z169 hpP a k).mpr h)

private theorem z28 (B : ℕ) (a : Fin 4 → ℕ) :
    z341 B a =
      ∑ k ∈ z551.erase z481,
        ∑ p ∈ z552 B,
          z181 (z601 k) (z570 k) (z491 a k)
            (z607 k) (z544 k) p/(p : ℝ) := by
  let T := z551.erase z481
  let W (k : Pattern) (p : ℕ) := z181
    (z601 k) (z570 k) (z491 a k) (z607 k) (z544 k) p
  change (∑ p ∈ z593 B a, (z631 a p-z394 a p)/(p : ℝ)) =
    ∑ k ∈ T, ∑ p ∈ z552 B, W k p/(p : ℝ)
  have hSwap : (∑ p ∈ z593 B a, (z631 a p-z394 a p)/(p : ℝ)) =
      ∑ p ∈ z593 B a, ∑ k ∈ T, W k p/(p : ℝ) := by
    apply 𝒪                rfl
    intro p hp
    obtain ⟨hpOdd,hpD,hp1⟩ := 𝒱.mp                 hp
    obtain ⟨hpP,hp2⟩ := z299 B p hpOdd
    let q : 𝒥          := ⟨p,hpP⟩
    let : Fact p.Prime := ⟨hpP⟩
    have hOrd := (z590 q hp1).1
    have hψ := 𝓿                           p
    rw [z58 hp2 hOrd hψ a (z39 a hpD),
      𝕍             ]
    apply 𝒪                rfl
    intro k hk
    exact congrArg (fun x : ℝ => x/(p : ℝ)) (z464 a q hp1 hpD hk).symm
  rw [hSwap,𝔃              ]
  apply 𝒪                rfl
  intro k hk
  apply Ĵ                 (z360 B a)
  intro p hp hBad
  rw [show W k p=0 from z127 hp hBad k,zero_div]

theorem z92 :
    ∃ C : ℝ, ∀ B : ℕ, ∀ a : Fin 4 → ℕ, (∀ i, 0 < a i) → ¬z572 a →
      z341 B a ≤ C+(1/200)*𝒞        (∏ i, a i : ℕ) := by
  obtain ⟨C,hC⟩ := z66 (1/4000) (by norm_num)
  refine ⟨20*C,?_⟩
  intro B a ha hd
  let D := ∏ i, a i
  have hCard : (z551.erase z481).card = 20 := by
    rw [Ą                        z313,z398]
  rw [z28]
  calc
    _ ≤ ∑ k ∈ z551.erase z481,
        (C+(1/4000)*𝒞        D) := by
      apply 𝒰                
      intro k hk
      exact hC B D (z491 a k)
        (z252 a ha k).1 (z252 a ha k).2
        (z607 k) (z544 k) (z303 a ha hd hk)
        (z601 k) (z570 k) (z529 k)
    _ = 20*C+(1/200)*𝒞        D := by
      rw [𝓩               ,hCard,nsmul_eq_mul]
      ring

end z374

theorem Child2.result : z0.H2 := by
  obtain ⟨C,hC⟩ := z374.z92
  refine ⟨C,?_⟩
  intro B a ha
  dsimp
  intro h
  exact hC B a (fun i => (ha i).1) h

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1.H2 :=
  z0.main Child1.result Child2.result