import OMAStatements.S_mo_503314
import Mathlib
open Complex renaming norm_real → 𝓙,re_le_norm → 𝔚,tendsto_tsum_powerSeries_nhdsWithin_lt → 𝕚,real_smul → 𝕛,ofReal_inv → 𝕜,ofReal_cpow → 𝕝,norm_natCast → 𝕞,ext → 𝕟
open Finset renaming sum_congr → 𝒥,mem_filter → 𝒩,sum_add_distrib → 𝒯,mul_sum → 𝒱,mem_insert_of_mem → 𝒳,sum_eq_zero → 𝒵,sum_comm → 𝒶,sum_mul → 𝒹,mem_univ → 𝒿,sum_sub_distrib → 𝓁,eq_of_subset_of_card_le → 𝓇,mem_insert_self → 𝓉,card_image_of_injOn → 𝓋,mem_image → 𝓌,univ → 𝓏,mem_range → 𝓔,mem_singleton_self → 𝓚,subset_union_left → 𝓜,mem_of_mem_erase → 𝓣,sum_range_succ → 𝓩,sum_range_sub' → 𝓪,mem_singleton → 𝓬,induction_on → 𝓮,disjoint_filter_filter_not → 𝓲,card_range → 𝓳,sum_const → 𝓸,mem_union → 𝓹,sum_eq_sum_Ico_succ_bot → 𝓺,pred_card_le_card_erase → 𝓻,card_pos → 𝓽,Icc → 𝔀,mem_Ico → 𝔁,mem_Icc → 𝔂,filter_eq_empty_iff → 𝔄,card_erase_of_mem → 𝔇,sum_neg_distrib → 𝔍,prod_primes_dvd → 𝔎,min_of_nonempty → 𝔏,mem_union_right → 𝔐,sum_const_zero → 𝔑,sum_range_add → 𝔔,sum_fiberwise → 𝔖,disjoint_left → 𝔗,range_eq_Ico → 𝔘,notMem_empty → 𝔙,sum_ite_eq' → 𝔞,sum_le_sum → 𝔣,sum_ite_eq → 𝔤,mem_of_min → 𝔥,lcm_insert → 𝔦,sum_empty → 𝔧,mem_erase → 𝔨,coe_range → 𝔩,card_univ → 𝔪,mem_coe → 𝔯,sum_range_succ' → 𝕤,sum_range_add_sum_Ico → 𝕥,sum_nbij' → 𝕦,sum_insert → 𝕧,sum_filter → 𝕨,sum_eq_single → 𝕩,sum_boole → 𝕪,sum_bij → 𝕫,sum_apply' → 𝕬,subset_union_right → 𝕭,subset_singleton_iff → 𝕮,subset_insert → 𝕯,ssubset_iff_of_subset → 𝕰,single_le_sum → 𝕱,prod_singleton → 𝕲,prod_pos → 𝕳,prod_pair → 𝕴,prod_image → 𝕵,prod_congr → 𝕶,notMem_erase → 𝕷,nonempty_iff_ne_empty → 𝕸,ne_of_mem_erase → 𝕹,min_empty → 𝕺,mem_insert → 𝕻,lcm_eq_zero_iff → 𝕼,lcm_dvd → 𝕽,insert_subset_iff → 𝕾,filter_union_filter_not_eq → 𝕿,filter_subset → 𝖀,filter_congr → 𝖁,exists_ne_zero_of_sum_ne_zero → 𝖂,erase_subset → 𝖃,empty_union → 𝖄,empty_subset → 𝖅,dvd_lcm → 𝖆,card_pair → 𝖇,card_lt_card → 𝖈,card_le_one_iff_subset_singleton → 𝖉,card_le_one → 𝖊,card_eq_zero → 𝖋,add_sum_erase → 𝖌,Ico → 𝖍
open Fintype renaming sum_equiv → 𝒷,card → 𝓱,sum_congr → 𝕗,card_subtype → 𝕘,card_pos → 𝕙
open Function renaming Injective → 𝔓,Surjective → 𝕖
open Int renaming natCast_dvd_natCast → 𝓨,natCast_dvd → 𝔸
open Nat renaming dvd_of_mem_primeFactors → 𝒞,prime_of_mem_primeFactors → 𝒢,div_dvd_of_dvd → 𝒦,mul_div_cancel' → 𝒻,prod_primeFactors_of_squarefree → 𝓂,mul_div_cancel_left → 𝓈,modEq_iff_dvd → 𝓊,eq_zero_of_dvd_of_lt → 𝓐,eq_zero_or_pos → 𝓑,cast_mul → 𝓓,le_of_dvd → 𝓖,mem_primeFactors → 𝓗,pos_of_ne_zero → 𝓛,pos_of_mul_pos_left → 𝓧,factorization_gcd → 𝓭,isUnit_iff → 𝓯,gcd_ne_zero_left → 𝓰,sub_add_cancel → 𝓵,coprime_primes → 𝓶,gcd_dvd_left → 𝓿,coprime_of_squarefree_mul → 𝔃,div_eq_of_eq_mul_left → 𝔊,strong_induction_on → 𝔒,pos_of_dvd_of_pos → 𝔛,factorization_lcm → 𝔜,div_pos → 𝔟,mul_dvd_mul_left → 𝔢,mod_lt → 𝔫,gcd_dvd_right → 𝔮,succ_ne_zero → 𝔰,mod_eq_of_lt → 𝔱,dvd_antisymm → 𝔲,div_div_self → 𝔳,radical_pos → 𝔵,mod_add_div → 𝔶,lcm_ne_zero → 𝔷,cast_pow → 𝔹,zero_le → 𝕀
open Nat.Coprime renaming coprime_dvd_right → 𝓒,orderOf_pow → 𝕁,dvd_of_dvd_mul_right → 𝕂,dvd_of_dvd_mul_left → 𝕃
open Nat.ModEq renaming eq_of_lt_of_lt → 𝓘,mul_left_cancel' → 𝕒,cancel_left_of_coprime → 𝕓,add_right_cancel' → 𝕔
open Nat.Prime renaming coprime_iff_not_dvd → 𝓴
open Polynomial renaming nthRootsFinset → 𝒴,mem_nthRootsFinset → 𝓆,cyclotomic → 𝓢,eval_sub → 𝕄,eval_prod → 𝕆,eval_one_cyclotomic_prime → 𝕊,eval_one_cyclotomic_not_prime_pow → 𝕌,eval_X → 𝕍,eval_C → 𝕎,cyclotomic_eq_prod_X_sub_primitiveRoots → 𝕏,card_nthRoots → 𝕐
open Real renaming log → 𝒲,norm_eq_abs → 𝓥,log_prod → 𝔉,rpow_neg → Ā,rpow_le_rpow_of_nonpos → ā,log_pow → Ă,log_one → ă,log_mul → Ą,log_injOn_pos → ą
open Set renaming InjOn → 𝓾,mem_Ioi → 𝔾
open ZMod renaming cast → 𝒜,cast_pow → 𝒪,cast_one → 𝒬,natCast_eq_zero_iff → 𝒰,cast_sub → 𝒸,cast_neg → 𝒽,cast_mul → 𝒾,cast_natCast → 𝓀,natCast_zmod_val → 𝓃,cast_add → 𝓅,castHom → 𝓍,injective_stdAddChar → 𝓎,val_lt → 𝓠,isUnit_iff_coprime → 𝓦,stdAddChar_apply → 𝓫,natCast_self → 𝓷,val_eq_zero → 𝓼,dft → 𝔅,unitsMap → 𝔈,neg_one_ne_one → 𝔡,cast_intCast → 𝔬,cast_eq_val → 𝔭,val_natCast → 𝖎,val_injective → 𝖏,val_coe_unit_coprime → 𝖐,unitsMap_val → 𝖑,unitsMap_surjective → 𝖒,unitsMap_def → 𝖓,stdAddChar_coe → 𝖔,ringEquivCongr → 𝖕,nontrivial_iff → 𝖖,natCast_eq_natCast_iff' → 𝖗,inv_mul_of_unit → 𝖘,invDFT_apply → 𝖙,dft_apply → 𝖚,coe_int_isUnit_iff_isCoprime → 𝖛,chineseRemainder → 𝖜,castHom_apply → 𝖝,card_units_eq_totient → 𝖞,card → 𝖟


-- ===== Analytic =====

/-!
# Analytic core for MO 503314

For an even primitive Dirichlet character `ψ ≠ 1` modulo `N`,
`∑ w, ψ⁻¹ w * log ‖1 - e(w)‖ ≠ 0` where `e = ZMod.stdAddChar`.
-/

open Complex Filter Topology Finset ZMod

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- Partial sums of a nontrivial Dirichlet character are bounded. -/
lemma norm_sum_range_le (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, ψ (i : ZMod N)‖ ≤ N := by
  have hper : ∀ k, ∑ i ∈ range (k * N), ψ (i : ZMod N) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, 𝔔                   , ih, zero_add]
      have : ∑ x ∈ range N, ψ ((k * N + x : ℕ) : ZMod N) = ∑ x ∈ range N, ψ (x : ZMod N) := by
        refine 𝒥                rfl fun x _ => ?_
        congr 1
        push_cast
        simp
      rw [this]
      have h0 : ∑ a : ZMod N, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ
      rw [← h0]
      exact (𝕫              (fun (x : ℕ) _ => (x : ZMod N))
        (fun _ _ => 𝒿               _)
        (fun a ha b hb hab => by
          simp only [𝓔               ] at ha hb
          exact (𝖗                            a b N).1 hab |> fun h => by
            rwa [𝔱                ha, 𝔱                hb] at h)
        (fun b _ => ⟨b.val, by simpa using 𝓠           b, by simp⟩)
        (fun _ _ => rfl))
  have hNpos : 0 < N := 𝓛                  (NeZero.ne N)
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < N ∧ n = k * N + r :=
    ⟨n / N, n % N, 𝔫          _ hNpos, by rw [mul_comm]; exact (Nat.div_add_mod n N).symm⟩
  rw [𝔔                   , hper, zero_add]
  calc ‖∑ x ∈ range r, ψ ((k * N + x : ℕ) : ZMod N)‖
      ≤ ∑ x ∈ range r, ‖ψ ((k * N + x : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ range r, (1 : ℝ) := by
        refine 𝔣                 fun x _ => ?_
        exact DirichletCharacter.norm_le_one ψ _
    _ = r := by simp
    _ ≤ N := by exact_mod_cast hr.le

/-- A nontrivial Dirichlet character vanishes at `0`. -/
lemma apply_zero_of_ne_one (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) : ψ 0 = 0 := by
  have : Nontrivial (ZMod N) := 𝖖.2                   fun h ↦ hψ (by subst h; exact Subsingleton.elim _ _)
  exact MulChar.map_zero ψ

/-- The partial sums of `ψ n / n` converge. -/
lemma exists_tendsto_sum (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) :
    ∃ S : ℂ, Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S) := by
  set f : ℕ → ℝ := fun n ↦ 1 / (max n 1 : ℕ) with hf
  have hanti : Antitone f := by
    intro a b hab
    simp only [hf]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast max_le_max hab le_rfl)
  have h0 : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [hf, max_eq_left hn]
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded h0
    (z := fun i ↦ ψ (i : ZMod N)) (b := N) (norm_sum_range_le ψ hψ)
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨S, hS.congr fun K ↦ 𝒥                rfl fun n _ ↦ ?_⟩
  rcases 𝓑                  n with rfl | hn
  · simp [apply_zero_of_ne_one ψ hψ]
  · have hn' : 1 ≤ n := hn
    simp only [hf, max_eq_left hn', smul_eq_mul, 𝕛                ]
    push_cast
    ring


lemma norm_e (w : ZMod N) : ‖stdAddChar w‖ = 1 := by
  rw [𝓫                    ]; exact Circle.norm_coe _

lemma e_neg (w : ZMod N) : stdAddChar (-w) = (starRingEnd ℂ) (stdAddChar w) := by
  rw [𝓫                    , 𝓫                    , AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Gauss sums of primitive characters do not vanish. -/
lemma gaussSum_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    gaussSum χ stdAddChar ≠ 0 := by
  intro h
  have hF : 𝓕 (χ : ZMod N → ℂ) = 0 := by
    funext k
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hχ, h, mul_zero]
    rfl
  have h0 : (χ : ZMod N → ℂ) = 0 := by
    have := (𝔅        (E := ℂ) (N := N)).injective (a₁ := (χ : ZMod N → ℂ)) (a₂ := 0)
    exact this (by rw [map_zero]; exact hF)
  have := congrFun h0 1
  simp at this

lemma isPrimitive_inv (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive at *
  rw [DirichletCharacter.conductor_inv]; exact hχ

/-- Twisted power-series identity. -/
lemma hasSum_twisted (ψ : DirichletCharacter ℂ N) (hψ : ψ.IsPrimitive) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ gaussSum ψ⁻¹ stdAddChar * (ψ (n : ZMod N) / n * (r : ℂ) ^ n))
      (∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * stdAddChar w))) := by
  have hw : ∀ w : ZMod N, HasSum (fun n : ℕ ↦ ψ⁻¹ w * (((r : ℂ) * stdAddChar w) ^ n / n))
      (ψ⁻¹ w * (-log (1 - r * stdAddChar w))) := by
    intro w
    refine (hasSum_taylorSeries_neg_log ?_).mul_left _
    rw [norm_mul, norm_e, mul_one, 𝓙                , 𝓥               , abs_of_nonneg hr0]
    exact hr1
  have := hasSum_sum (s := 𝓏          ) (fun w _ ↦ hw w)
  refine this.congr_fun ?_
  intro n
  have hg : ∑ w : ZMod N, ψ⁻¹ w * stdAddChar w ^ n = ψ (n : ZMod N) * gaussSum ψ⁻¹ stdAddChar := by
    have h1 := gaussSum_mulShift_of_isPrimitive stdAddChar (isPrimitive_inv ψ hψ) (n : ZMod N)
    rw [inv_inv] at h1
    rw [← h1, gaussSum]
    refine 𝒥                rfl fun w _ ↦ ?_
    rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  symm
  calc ∑ w : ZMod N, ψ⁻¹ w * (((r : ℂ) * stdAddChar w) ^ n / n)
      = ((r : ℂ) ^ n / n) * ∑ w : ZMod N, ψ⁻¹ w * stdAddChar w ^ n := by
        rw [𝒱             ]; refine 𝒥                rfl fun w _ ↦ ?_; rw [mul_pow]; ring
    _ = _ := by rw [hg]; ring

lemma one_sub_e_mem_slitPlane (w : ZMod N) (hw : w ≠ 0) : 1 - stdAddChar w ∈ slitPlane := by
  have hre : (stdAddChar w).re ≤ 1 := by
    have := 𝔚                  (stdAddChar w); rw [norm_e] at this; exact this
  rcases lt_or_eq_of_le hre with h | h
  · left; simp only [sub_re, one_re]; linarith
  · right
    intro him
    apply hw
    have h1 : stdAddChar w = 1 := by
      have hn := norm_e w
      have him' : (stdAddChar w).im = 0 := by simpa using him
      apply 𝕟           <;> simp [h, him']
    have : stdAddChar w = stdAddChar (0 : ZMod N) := by rw [h1, AddChar.map_zero_eq_one]
    exact 𝓎                         this

/-- Limit of the twisted logarithm sum as `r → 1⁻`. -/
lemma tendsto_twisted_log (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) :
    Tendsto (fun r : ℝ ↦ ∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * stdAddChar w))) (𝓝[<] 1)
      (𝓝 (∑ w : ZMod N, ψ⁻¹ w * (-log (1 - stdAddChar w)))) := by
  refine tendsto_finset_sum _ fun w _ ↦ ?_
  by_cases hw : w = 0
  · subst hw
    have : ψ⁻¹ 0 = 0 := apply_zero_of_ne_one ψ⁻¹ (inv_ne_one.mpr hψ)
    simp [this]
  · refine Tendsto.const_mul _ (Tendsto.neg ?_)
    have hc : ContinuousAt (fun r : ℝ ↦ log (1 - (r : ℂ) * stdAddChar w)) 1 := by
      refine ContinuousAt.clog ?_ (by simpa using one_sub_e_mem_slitPlane w hw)
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The arguments cancel for even characters. -/
lemma sum_log_eq (ψ : DirichletCharacter ℂ N) (hev : ψ.Even) :
    ∑ w : ZMod N, ψ⁻¹ w * log (1 - stdAddChar w) = ∑ w : ZMod N, ψ⁻¹ w * (𝒲        ‖1 - stdAddChar w‖ : ℂ) := by
  have hev' : ∀ w, ψ⁻¹ (-w) = ψ⁻¹ w := by
    intro w
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hev.eval_neg]
  have harg : ∀ w : ZMod N, arg (1 - stdAddChar (-w)) = - arg (1 - stdAddChar w) := by
    intro w
    rw [e_neg, ← map_one (starRingEnd ℂ), ← map_sub, arg_conj]
    have : arg (1 - stdAddChar w) ≠ Real.pi := by
      rw [Ne, arg_eq_pi_iff]
      intro h
      have := 𝔚                  (stdAddChar w); rw [norm_e] at this
      simp only [sub_re, one_re] at h; linarith [h.1]
    simp [this]
  have hsum : ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - stdAddChar w) : ℂ) = 0 := by
    have h1 : ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - stdAddChar w) : ℂ)
        = ∑ w : ZMod N, ψ⁻¹ (-w) * (arg (1 - stdAddChar (-w)) : ℂ) :=
      (𝒷                 (Equiv.neg (ZMod N)) _ _ (fun w ↦ rfl)).symm
    have h2 : ∑ w : ZMod N, ψ⁻¹ (-w) * (arg (1 - stdAddChar (-w)) : ℂ)
        = - ∑ w : ZMod N, ψ⁻¹ w * (arg (1 - stdAddChar w) : ℂ) := by
      rw [← 𝔍                     ]
      refine 𝒥                rfl fun w _ ↦ ?_
      rw [hev', harg]; push_cast; ring
    have := h1.trans h2
    linear_combination this / 2
  have hlog : ∀ z : ℂ, log z = (𝒲        ‖z‖ : ℂ) + (arg z : ℂ) * I := fun z ↦ rfl
  simp only [hlog, mul_add, 𝒯                     ]
  rw [show ∑ w : ZMod N, ψ⁻¹ w * ((arg (1 - stdAddChar w) : ℂ) * I)
      = (∑ w : ZMod N, ψ⁻¹ w * (arg (1 - stdAddChar w) : ℂ)) * I by
    rw [𝒹             ]; refine 𝒥                rfl fun w _ ↦ ?_; ring]
  rw [hsum, zero_mul, add_zero]

/-- Core identity: `τ(ψ⁻¹) · S = - ∑ ψ⁻¹(w) log ‖1 - e w‖`, where `S = ∑ ψ(n)/n`. -/
lemma gauss_mul_S (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    (hev : ψ.Even) {S : ℂ}
    (hS : Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S)) :
    gaussSum ψ⁻¹ stdAddChar * S = - ∑ w : ZMod N, ψ⁻¹ w * (𝒲        ‖1 - stdAddChar w‖ : ℂ) := by
  have habel := 𝕚                                              hS
  have h1 : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 S) :=
    habel.comp tendsto_map
  have h2 : Tendsto (fun r : ℝ ↦ gaussSum ψ⁻¹ stdAddChar * ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (gaussSum ψ⁻¹ stdAddChar * S)) := h1.const_mul _
  have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, gaussSum ψ⁻¹ stdAddChar * ∑' n : ℕ, ψ (n : ZMod N) / n * (r : ℂ) ^ n
      = ∑ w : ZMod N, ψ⁻¹ w * (-log (1 - r * stdAddChar w)) := by
    have : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := by
      have : Set.Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [this] with r hr using hr.1
    filter_upwards [this, self_mem_nhdsWithin] with r hr0 hr1
    rw [← tsum_mul_left]
    exact (hasSum_twisted ψ hprim hr0.le hr1).tsum_eq
  have h4 := (h2.congr' h3)
  have h5 := tendsto_nhds_unique h4 (tendsto_twisted_log ψ hψ)
  rw [h5]
  simp only [mul_neg, 𝔍                     ]
  rw [sum_log_eq ψ hev]

/-- Summation by parts. -/
lemma sum_mul_eq_by_parts (a : ℕ → ℂ) (w : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range K, a n * (w n : ℂ) = (w K : ℂ) * ∑ n ∈ range K, a n
      + ∑ j ∈ range K, ((w j - w (j + 1) : ℝ) : ℂ) * ∑ n ∈ range (j + 1), a n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [𝓩                    , ih, 𝓩                     (fun j ↦ ((w j - w (j + 1) : ℝ) : ℂ) * _),
      𝓩                     a K]
    push_cast
    ring

/-- An Abelian theorem for weighted sums. -/
lemma tendsto_tsum_weighted {ι : Type*} {l : Filter ι} (a : ℕ → ℂ) {S : ℂ}
    (hA : Tendsto (fun K ↦ ∑ n ∈ range K, a n) atTop (𝓝 S)) (w : ι → ℕ → ℝ)
    (hanti : ∀ᶠ i in l, Antitone (w i)) (hnn : ∀ᶠ i in l, ∀ n, 0 ≤ w i n)
    (hz : ∀ᶠ i in l, Tendsto (w i) atTop (𝓝 0)) (hpt : ∀ n, Tendsto (fun i ↦ w i n) l (𝓝 1))
    (hsumm : ∀ᶠ i in l, Summable (fun n ↦ a n * (w i n : ℂ))) :
    Tendsto (fun i ↦ ∑' n, a n * (w i n : ℂ)) l (𝓝 S) := by
  set A : ℕ → ℂ := fun K ↦ ∑ n ∈ range K, a n with hAdef
  obtain ⟨C, hC⟩ : ∃ C, ∀ K, ‖A K - S‖ ≤ C :=
    (Metric.isBounded_range_of_tendsto _ (hA.sub_const S)).exists_norm_le.imp fun C h K ↦ h _ ⟨K, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 8 with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ : ∃ J, ∀ K ≥ J, ‖A K - S‖ ≤ δ :=
    (Metric.tendsto_atTop.1 hA δ hδpos).imp fun J h K hK ↦ by simpa [dist_eq_norm] using (h K hK).le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h0 := hpt 0
  have hJt := hpt J
  -- eventually: w 0 ≤ 2, |w 0 - 1| ‖S‖ ≤ δ, C (w 0 - w J) ≤ δ
  have e1 : ∀ᶠ i in l, w i 0 ≤ 2 := h0.eventually (ge_mem_nhds (by norm_num))
  have e2 : ∀ᶠ i in l, |w i 0 - 1| * ‖S‖ ≤ δ := by
    have : Tendsto (fun i ↦ |w i 0 - 1| * ‖S‖) l (𝓝 (|1 - 1| * ‖S‖)) :=
      ((h0.sub_const 1).abs).mul_const _
    simp only [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (ge_mem_nhds hδpos)
  have e3 : ∀ᶠ i in l, C * (w i 0 - w i J) ≤ δ := by
    have : Tendsto (fun i ↦ C * (w i 0 - w i J)) l (𝓝 (C * (1 - 1))) := (h0.sub hJt).const_mul _
    simp only [sub_self, mul_zero] at this
    exact this.eventually (ge_mem_nhds hδpos)
  filter_upwards [hanti, hnn, hz, hsumm, e1, e2, e3] with i hai hni hzi hsi h1 h2 h3
  -- bound on partial sums
  have hbound : ∀ K ≥ J, ‖∑ n ∈ range K, a n * (w i n : ℂ) - S‖ ≤ 6 * δ := by
    intro K hK
    have hR : ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * A (j + 1)
        = ((w i 0 - w i K : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S) := by
      have ht : ∑ j ∈ range K, (w i j - w i (j + 1)) = w i 0 - w i K := by
        rw [𝓪                     (fun j ↦ w i j)]
      have : ((w i 0 - w i K : ℝ) : ℂ) * S
          = ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * S := by
        rw [← 𝒹             , ← ht]; push_cast; rfl
      rw [this, ← 𝒯                     ]
      refine 𝒥                rfl fun j _ ↦ ?_; ring
    rw [sum_mul_eq_by_parts, hR]
    have hexp : (w i K : ℂ) * A K + (((w i 0 - w i K : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)) - S
        = (w i K : ℂ) * (A K - S) + ((w i 0 - 1 : ℝ) : ℂ) * S
          + ∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S) := by
      push_cast; ring
    rw [hexp]
    have hwK : 0 ≤ w i K := hni K
    have hwK0 : w i K ≤ w i 0 := hai (𝕀           K)
    have t1 : ‖(w i K : ℂ) * (A K - S)‖ ≤ 2 * δ := by
      rw [norm_mul, 𝓙                , 𝓥               , abs_of_nonneg hwK]
      exact mul_le_mul (hwK0.trans h1) (hJ K hK) (norm_nonneg _) (by norm_num)
    have t2 : ‖((w i 0 - 1 : ℝ) : ℂ) * S‖ ≤ δ := by
      rw [norm_mul, 𝓙                , 𝓥               ]; exact h2
    have t3 : ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖ ≤ 3 * δ := by
      have hc : ∀ j, 0 ≤ w i j - w i (j + 1) := fun j ↦ sub_nonneg.2 (hai (Nat.le_succ j))
      calc ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖
          ≤ ∑ j ∈ range K, (w i j - w i (j + 1)) * ‖A (j + 1) - S‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine 𝒥                rfl fun j _ ↦ ?_
            rw [norm_mul, 𝓙                , 𝓥               , abs_of_nonneg (hc j)]
        _ ≤ ∑ j ∈ range K, ((w i j - w i (j + 1)) * (if j < J then C else 0)
              + (w i j - w i (j + 1)) * δ) := by
            refine 𝔣                 fun j _ ↦ ?_
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (hc j)
            split_ifs with hj
            · linarith [hC (j + 1)]
            · simp only [zero_add]; exact hJ _ (by omega)
        _ = C * (w i 0 - w i J) + δ * (w i 0 - w i K) := by
            rw [𝒯                     ]
            congr 1
            · have hsplit : ∑ j ∈ range K, (w i j - w i (j + 1)) * (if j < J then C else 0)
                  = ∑ j ∈ range J, (w i j - w i (j + 1)) * C := by
                rw [← 𝕥                            _ hK]
                have : ∑ j ∈ 𝖍          J K, (w i j - w i (j + 1)) * (if j < J then C else 0) = 0 :=
                  𝒵                  fun j hj ↦ by
                    simp only [𝔁             ] at hj; simp [show ¬ j < J by omega]
                rw [this, add_zero]
                refine 𝒥                rfl fun j hj ↦ ?_
                simp only [𝓔               ] at hj; simp [hj]
              rw [hsplit, ← 𝒹             , 𝓪                     (fun j ↦ w i j), mul_comm]
            · rw [← 𝒹             , 𝓪                     (fun j ↦ w i j), mul_comm]
        _ ≤ δ + δ * 2 := by
            have : δ * (w i 0 - w i K) ≤ δ * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hδpos.le
            linarith
        _ = 3 * δ := by ring
    calc _ ≤ ‖(w i K : ℂ) * (A K - S) + ((w i 0 - 1 : ℝ) : ℂ) * S‖
          + ‖∑ j ∈ range K, ((w i j - w i (j + 1) : ℝ) : ℂ) * (A (j + 1) - S)‖ := norm_add_le _ _
      _ ≤ (2 * δ + δ) + 3 * δ := add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3
      _ = 6 * δ := by ring
  have hlim := hsi.hasSum.tendsto_sum_nat
  have : ‖∑' n, a n * (w i n : ℂ) - S‖ ≤ 6 * δ := by
    have ht : Tendsto (fun K ↦ ‖∑ n ∈ range K, a n * (w i n : ℂ) - S‖) atTop
        (𝓝 ‖∑' n, a n * (w i n : ℂ) - S‖) := (hlim.sub_const S).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨J, hbound⟩)
  rw [dist_eq_norm]
  calc _ ≤ 6 * δ := this
    _ < ε := by rw [hδ]; linarith

lemma term_succ_eq (ψ : DirichletCharacter ℂ N) {ε : ℝ} (n : ℕ) :
    LSeries.term (fun k ↦ ψ k) (1 + ε) (n + 1)
      = ψ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℕ) : ℂ) * ((((n : ℝ) + 1) ^ (-ε) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero (𝔰                n)]
  have hx : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝔰                n
  rw [cpow_add _ _ hx, cpow_one]
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Ā             hpos, 𝕜                 , 𝕝                   hpos]
  push_cast
  field_simp

/-- The value `L(1, ψ)` is the (conditionally convergent) sum `∑ ψ(n)/n`. -/
lemma LFunction_one_eq (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) {S : ℂ}
    (hS : Tendsto (fun K ↦ ∑ n ∈ range K, ψ (n : ZMod N) / n) atTop (𝓝 S)) :
    ψ.LFunction 1 = S := by
  set a : ℕ → ℂ := fun n ↦ ψ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℕ) : ℂ) with ha
  have hA : Tendsto (fun K ↦ ∑ n ∈ range K, a n) atTop (𝓝 S) := by
    have := (tendsto_add_atTop_iff_nat 1).2 hS
    refine this.congr fun K ↦ ?_
    rw [𝕤                     ]
    simp [ha]
  set w : ℝ → ℕ → ℝ := fun ε n ↦ ((n : ℝ) + 1) ^ (-ε) with hw
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hanti : ∀ᶠ ε in 𝓝[>] (0:ℝ), Antitone (w ε) := by
    filter_upwards [hpos] with ε hε m n hmn
    exact ā                           (by positivity) (by simpa using hmn) (by linarith)
  have hnn : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ n, 0 ≤ w ε n :=
    Filter.Eventually.of_forall fun ε n ↦ by simp only [hw]; positivity
  have hz : ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (w ε) atTop (𝓝 0) := by
    filter_upwards [hpos] with ε hε
    exact (tendsto_rpow_neg_atTop hε).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpt : ∀ n, Tendsto (fun ε ↦ w ε n) (𝓝[>] 0) (𝓝 1) := fun n ↦ by
    simpa [hw] using ((continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity))).tendsto.mono_left
      nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ((n : ℝ) + 1) ^ (-ε)) (𝓝[>] 0) _)
  have hsumm : ∀ᶠ ε in 𝓝[>] (0:ℝ), Summable (fun n ↦ a n * (w ε n : ℂ)) := by
    filter_upwards [hpos] with ε hε
    have hs : LSeriesSummable (fun k ↦ ψ k) (1 + ε) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re ψ (by simp; linarith)
    have := (summable_nat_add_iff 1).2 hs
    refine this.congr fun n ↦ ?_
    rw [term_succ_eq]
  have hmain := tendsto_tsum_weighted a hA w hanti hnn hz hpt hsumm
  have heq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∑' n, a n * (w ε n : ℂ) = ψ.LFunction (1 + ε) := by
    filter_upwards [hpos] with ε hε
    rw [DirichletCharacter.LFunction_eq_LSeries ψ (by simp; linarith), LSeries,
      (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ (s := 1 + ε) (by simp; linarith)).tsum_eq_zero_add,
      LSeries.term_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [term_succ_eq]
  have hcont : Tendsto (fun ε : ℝ ↦ ψ.LFunction (1 + ε)) (𝓝[>] 0) (𝓝 (ψ.LFunction 1)) := by
    have hc : Continuous ψ.LFunction := (DirichletCharacter.differentiable_LFunction hψ).continuous
    exact (hc.tendsto 1).comp (((continuous_const.add continuous_ofReal).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds)
  exact tendsto_nhds_unique (hcont.congr' (heq.mono fun ε h ↦ h.symm)) hmain

/-- **Analytic core.** For an even primitive Dirichlet character `ψ ≠ 1`,
`∑_w ψ⁻¹(w) log ‖1 - stdAddChar(w)‖ ≠ 0`. -/
theorem sum_inv_mul_log_ne_zero (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (hprim : ψ.IsPrimitive) (hev : ψ.Even) :
    ∑ w : ZMod N, ψ⁻¹ w * (𝒲        ‖1 - stdAddChar w‖ : ℂ) ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_tendsto_sum ψ hψ
  have h1 := gauss_mul_S ψ hψ hprim hev hS
  have h2 : S ≠ 0 := by
    rw [← LFunction_one_eq ψ hψ hS]; exact DirichletCharacter.LFunction_apply_one_ne_zero hψ
  have h3 := gaussSum_ne_zero ψ⁻¹ (isPrimitive_inv ψ hprim)
  intro h
  rw [h, neg_zero] at h1
  exact mul_ne_zero h3 h2 h1

end MO503314


-- ===== Norms =====

open Complex Finset ZMod


/-!
# Lemma 2(c) for MO 503314: from equal log-products to equal character sums.
-/

namespace MO503314

variable {N : ℕ} [NeZero N]


/-- For a primitive character, twisted sums of a dilated function vanish at non-units. -/
lemma sum_char_mul_comp_mul_nonunit (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (F : ZMod N → ℂ) {a : ZMod N} (ha : ¬ IsUnit a) :
    ∑ u : ZMod N, χ u * F (u * a) = 0 := by
  have hF : ∀ y, F y = (N : ℂ)⁻¹ * ∑ j : ZMod N, stdAddChar (j * y) * 𝓕 F j := by
    intro y
    have := congrFun ((𝔅        (E := ℂ) (N := N)).symm_apply_apply F) y
    rw [← this, 𝖙                ]
    simp [smul_eq_mul]
  simp_rw [hF, 𝒱             ]
  rw [𝒶              ]
  refine 𝒵                  fun j _ ↦ ?_
  have hg : ∑ u : ZMod N, χ u * stdAddChar (u * (j * a)) = 0 := by
    have h1 := gaussSum_mulShift_of_isPrimitive stdAddChar hχ (j * a)
    have hnu : ¬ IsUnit (j * a) := fun h ↦ ha (isUnit_of_mul_isUnit_right h)
    rw [MulChar.map_nonunit _ hnu, zero_mul] at h1
    rw [← h1, gaussSum]
    refine 𝒥                rfl fun u _ ↦ ?_
    rw [AddChar.mulShift_apply, mul_comm (j * a) u]
  calc ∑ u : ZMod N, χ u * ((N : ℂ)⁻¹ * (stdAddChar (j * (u * a)) * 𝓕 F j))
      = (N : ℂ)⁻¹ * 𝓕 F j * ∑ u : ZMod N, χ u * stdAddChar (u * (j * a)) := by
        rw [𝒱             ]; refine 𝒥                rfl fun u _ ↦ ?_; ring_nf
    _ = 0 := by rw [hg, mul_zero]

/-- At a unit, the twisted sum picks up a character value. -/
lemma sum_char_mul_comp_mul_unit (χ : DirichletCharacter ℂ N) (F : ZMod N → ℂ) (a : (ZMod N)ˣ) :
    ∑ u : ZMod N, χ u * F (u * a) = χ⁻¹ a * ∑ u : ZMod N, χ u * F u := by
  rw [𝒱             ]
  refine 𝒷                 (Units.mulRight a) _ _ (fun u ↦ ?_)
  simp only [Units.mulRight_apply]
  have h1 : χ⁻¹ (a : ZMod N) * χ a = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
  rw [map_mul]
  linear_combination (χ u * F (u * a)) * h1.symm

/-! ## Fourier lemmas for Lemma 3 -/

/-- A function invariant under translation by `c` has vanishing Fourier coefficients at every `k`
with `e (k * c) ≠ 1`. -/
lemma sum_mul_e_eq_zero_of_periodic (F : ZMod N → ℂ) (c k : ZMod N) (hF : ∀ x, F (x + c) = F x)
    (hk : stdAddChar (k * c) ≠ 1) : ∑ x : ZMod N, F x * stdAddChar (k * x) = 0 := by
  have h : ∑ x : ZMod N, F x * stdAddChar (k * x) = stdAddChar (k * c) * ∑ x : ZMod N, F x * stdAddChar (k * x) := by
    rw [𝒱             ]
    refine (𝒷                 (Equiv.subRight c) _ _ (fun x ↦ ?_))
    have hx : F (x - c) = F x := by simpa using (hF (x - c)).symm
    simp only [Equiv.subRight_apply, hx, mul_sub, AddChar.map_sub_eq_div]
    have : stdAddChar (k * c) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_e (k * c)
    field_simp
  exact (mul_eq_zero.1 (by rw [sub_mul, one_mul, ← h, sub_self] : (1 - stdAddChar (k * c)) * _ = 0)).resolve_left
    (sub_ne_zero.2 (Ne.symm hk))

/-- Three-point weights: for distinct nonzero `z₁ z₂ z₃`, the Lagrange weights
`wᵢ = zᵢ / ∏_{j ≠ i} (zᵢ - zⱼ)` satisfy `∑ w = 0`, `∑ w z = 1`, `∑ w / z = 0`. -/
lemma three_point_weights {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    let w₁ := z₁ / ((z₁ - z₂) * (z₁ - z₃))
    let w₂ := z₂ / ((z₂ - z₁) * (z₂ - z₃))
    let w₃ := z₃ / ((z₃ - z₁) * (z₃ - z₂))
    w₁ + w₂ + w₃ = 0 ∧ w₁ * z₁ + w₂ * z₂ + w₃ * z₃ = 1 ∧ w₁ / z₁ + w₂ / z₂ + w₃ / z₃ = 0 := by
  intro w₁ w₂ w₃
  have a := sub_ne_zero.2 h12
  have b := sub_ne_zero.2 h13
  have c := sub_ne_zero.2 h23
  have a' := sub_ne_zero.2 h12.symm
  have b' := sub_ne_zero.2 h13.symm
  have c' := sub_ne_zero.2 h23.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [w₁, w₂, w₃] <;> field_simp <;> ring

/-! ## Norms: sums of `log ‖1 - stdAddChar(u a)‖` over units -/

lemma isPrimitiveRoot_e (a : ZMod N) : IsPrimitiveRoot (stdAddChar a) (addOrderOf a) := by
  have hinj : 𝔓                  (AddChar.toMonoidHom (stdAddChar (N := N))) := by
    intro x y hxy
    exact Multiplicative.toAdd.injective (𝓎                         hxy)
  have h := orderOf_injective (AddChar.toMonoidHom stdAddChar) hinj (Multiplicative.ofAdd a)
  rw [orderOf_ofAdd_eq_addOrderOf] at h
  have h2 : (AddChar.toMonoidHom stdAddChar) (Multiplicative.ofAdd a) = stdAddChar a := rfl
  rw [h2] at h
  rw [← h]
  exact IsPrimitiveRoot.orderOf _

lemma e_mul (u a : ZMod N) : stdAddChar (u * a) = stdAddChar a ^ u.val := by
  conv_lhs => rw [← 𝓃                     u]
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- Sum over a surjective group hom: each fibre has the size of the kernel. -/
lemma sum_comp_surj {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : 𝕖                   f) (g : H → ℝ) :
    ∑ x : G, g (f x) = (𝓱            f.ker : ℝ) * ∑ y : H, g y := by
  classical
  rw [← 𝔖                    𝓏           f (fun x ↦ g (f x))]
  rw [𝒱             ]
  refine 𝒥                rfl fun y _ ↦ ?_
  have hfib : (𝓏.filter           fun x ↦ f x = y).card = 𝓱            f.ker := by
    obtain ⟨x0, rfl⟩ := hf y
    have := MonoidHom.card_fiber_eq_of_mem_range f (x := f x0) (y := 1) ⟨x0, rfl⟩ ⟨1, map_one f⟩
    rw [𝕘                   ]
    convert this using 2
    · simp [MonoidHom.mem_ker]
  rw [𝒥                rfl (g := fun _ ↦ g y) (by intro x hx; simp only [𝒩                ] at hx; rw [hx.2]),
    𝓸               , hfib, nsmul_eq_mul]

/-- Product of `1 - ζ^v` over units `v` mod `o` is the cyclotomic value at `1`. -/
lemma prod_units_one_sub_pow {o : ℕ} [NeZero o] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ o) :
    ∏ v : (ZMod o)ˣ, (1 - ζ ^ (v : ZMod o).val) = (𝓢                     o ℂ).eval 1 := by
  classical
  have ho : 0 < o := 𝓛                  (NeZero.ne o)
  rw [𝕏                                                  hζ, 𝕆                   ]
  simp only [𝕄                  , 𝕍                , 𝕎                ]
  have hinj : 𝓾         (fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val) ↑(𝓏           : Finset (ZMod o)ˣ) := by
    intro v _ w _ hvw
    have := hζ.pow_inj (𝓠           _) (𝓠           _) hvw
    exact Units.ext (𝖏                  o this)
  have hsub : 𝓏.image           (fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val) ⊆ primitiveRoots o ℂ := by
    intro μ hμ
    obtain ⟨v, -, rfl⟩ := 𝓌.1                hμ
    rw [mem_primitiveRoots ho]
    refine hζ.pow_of_coprime _ ?_
    have := 𝖐                         v
    exact this
  have hcard : (primitiveRoots o ℂ).card ≤ (𝓏.image           fun v : (ZMod o)ˣ ↦ ζ ^ (v : ZMod o).val).card := by
    rw [𝓋                          hinj, hζ.card_primitiveRoots, 𝔪               ,
      𝖞                         ]
  have heq := 𝓇                              hsub hcard
  rw [← heq, 𝕵                 hinj]

/-- **Norm lemma.** For `a ≠ 0` of additive order `o`, the sum of `log ‖1 - e(u a)‖` over units `u`
is `|ker| · log ‖Φ_o(1)‖`. -/
lemma sum_log_units (a : ZMod N) (ha : a ≠ 0) {o : ℕ} (ho : addOrderOf a = o) (hodvd : o ∣ N) :
    ∑ u : (ZMod N)ˣ, 𝒲        ‖1 - stdAddChar (N := N) (u * a)‖
      = (𝓱            (𝔈             hodvd).ker : ℝ)
        * 𝒲        ‖(𝓢                     o ℂ).eval 1‖ := by
  classical
  have hopos : 0 < o := ho ▸ addOrderOf_pos a
  haveI : NeZero o := ⟨hopos.ne'⟩
  have ho2 : 2 ≤ o := by
    rcases Nat.lt_or_ge o 2 with h | h
    · have h1 : addOrderOf a = 1 := by omega
      exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h1) ha
    · exact h
  have hζ : IsPrimitiveRoot (stdAddChar a) o := ho ▸ isPrimitiveRoot_e a
  set g : (ZMod o)ˣ → ℝ := fun v ↦ 𝒲        ‖1 - stdAddChar a ^ (v : ZMod o).val‖ with hg
  have hcomp : ∀ u : (ZMod N)ˣ, 𝒲        ‖1 - stdAddChar (N := N) (u * a)‖ = g (𝔈             hodvd u) := by
    intro u
    simp only [hg, 𝖓                , Units.coe_map, MonoidHom.coe_coe, 𝖝                 ]
    rw [e_mul, 𝔭               , 𝖎               ]
    have hmod : ∀ n : ℕ, stdAddChar a ^ (n % o) = stdAddChar a ^ n := by
      intro n
      conv_rhs => rw [← 𝔶               n o]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hmod]
  simp_rw [hcomp]
  rw [sum_comp_surj _ (𝖒                        hodvd) g]
  congr 1
  rw [← prod_units_one_sub_pow hζ, norm_prod, 𝔉            ]
  intro v _
  rw [norm_ne_zero_iff, sub_ne_zero]
  intro h
  have h1 := (hζ.pow_eq_one_iff_dvd _).1 h.symm
  have hv : (v : ZMod o).val = 0 := 𝓐                        h1 (𝓠           _)
  have : (v : ZMod o) = 0 := (𝓼                _).1 hv
  have hnu := v.isUnit
  rw [this] at hnu
  have : Fact (1 < o) := ⟨by omega⟩
  exact not_isUnit_zero hnu

/-- For a divisor `o ≥ 2` of a squarefree number, `log ‖Φ_o(1)‖` is `log o` if `o` is prime, else `0`. -/
lemma log_norm_cyclotomic_one {o : ℕ} (hsq : Squarefree o) (ho : 2 ≤ o) :
    𝒲        ‖(𝓢                     o ℂ).eval 1‖ = if o.Prime then 𝒲        o else 0 := by
  split_ifs with hp
  · have : Fact o.Prime := ⟨hp⟩
    rw [𝕊                                   , 𝕞                   ]
  · rw [𝕌                                           , norm_one, ă           ]
    intro q hq k hk
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; exact hp (hk ▸ hq)
    · have : q * q ∣ o := ⟨q ^ k, by rw [← hk]; ring⟩
      have := hsq q this
      exact hq.one_lt.ne' (𝓯.1              this)

end MO503314

-- ===== UnitDFT =====

/-!
# DFT injectivity relative to a set of primes (MO 503314, replaces `τ(χ) ≠ 0`)

Let `T` be a set of primes `p ∣ N` with `p² ∤ N`.  A function on `ZMod N` vanishing at every `x`
divisible by some `p ∈ T`, whose additive Fourier coefficients vanish at every frequency prime to
all of `T`, is zero.  Proof: the coefficients at the other frequencies vanish too, by induction on
the number of `p ∈ T` dividing the frequency (sum over the fibre `k + (N/p) i`).
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]


/-- `x` is prime to every `p ∈ T`. -/
def Cop (T : Finset ℕ) (x : ZMod N) : Prop := ∀ p ∈ T, (𝒜         x : ZMod p) ≠ 0

/-- The number of `p ∈ T` dividing `k`. -/
noncomputable def nuT (T : Finset ℕ) (k : ZMod N) : ℕ :=
  (T.filter (fun p ↦ (𝒜         k : ZMod p) = 0)).card

lemma cast_eq_zero_iff_dvd_val {p : ℕ} (k : ZMod N) : (𝒜         k : ZMod p) = 0 ↔ p ∣ k.val := by
  rw [𝔭               , 𝒰                       ]

lemma cop_of_nuT_eq_zero {T : Finset ℕ} {k : ZMod N} (h : nuT T k = 0) : Cop T k := by
  intro p hp hpk
  rw [nuT, 𝖋                  , 𝔄                         ] at h
  exact h hp hpk

lemma e_eq_one_iff (y : ZMod N) : stdAddChar y = 1 ↔ y = 0 :=
  𝓎.eq_iff'                         (AddChar.map_zero_eq_one _)

lemma nat_dvd_div_mul_iff {N p v : ℕ} (hN : 0 < N) (hp : 0 < p) (hpN : p ∣ N) :
    N ∣ N / p * v ↔ p ∣ v := by
  obtain ⟨k, rfl⟩ := hpN
  have hk : 0 < k := 𝓧                       hN
  rw [𝓈                       k hp, mul_comm k v]
  exact Nat.mul_dvd_mul_iff_right hk

lemma nat_dvd_mul_iff_div {N q v : ℕ} (hq : 0 < q) (hqN : q ∣ N) :
    N ∣ q * v ↔ N / q ∣ v := by
  obtain ⟨k, rfl⟩ := hqN
  rw [𝓈                       k hq]
  exact Nat.mul_dvd_mul_iff_left hq

/-- `(N/p) * y = 0` iff `p ∣ y`. -/
lemma natDiv_mul_eq_zero_iff {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (y : ZMod N) :
    ((N / p : ℕ) : ZMod N) * y = 0 ↔ (𝒜         y : ZMod p) = 0 := by
  rw [cast_eq_zero_iff_dvd_val]
  conv_lhs => rw [← 𝓃                     y, ← 𝓓           , 𝒰                       ]
  exact nat_dvd_div_mul_iff (𝓛                  (NeZero.ne N)) hp.pos hpN

/-- The fibre sum of Fourier coefficients over `k + (N/p) i` vanishes. -/
lemma sum_fibre_dft_eq_zero (A : ZMod N → ℂ) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hA : ∀ x, (𝒜         x : ZMod p) = 0 → A x = 0) (k : ZMod N) :
    ∑ i ∈ range p, ∑ x : ZMod N, A x * stdAddChar ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = 0 := by
  rw [𝒶              ]
  refine 𝒵                  fun x _ ↦ ?_
  by_cases hx : (𝒜         x : ZMod p) = 0
  · simp [hA x hx]
  · set z := stdAddChar (((N / p : ℕ) : ZMod N) * x) with hz
    have hsplit : ∀ i : ℕ, stdAddChar ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = stdAddChar (k * x) * z ^ i := by
      intro i
      rw [hz, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
      congr 1
      rw [nsmul_eq_mul]; ring
    simp_rw [hsplit]
    rw [← 𝒱             , ← 𝒱              (s := range p) (f := fun i ↦ z ^ i)]
    have hz1 : z ≠ 1 := by
      rw [hz, Ne, e_eq_one_iff, natDiv_mul_eq_zero_iff hp hpN]
      exact hx
    have hzp : z ^ p = 1 := by
      rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← 𝓓           ,
        𝒻                   hpN, 𝓷                , zero_mul, AddChar.map_zero_eq_one]
    rw [geom_sum_eq hz1, hzp, sub_self, zero_div]; simp

/-- Hypotheses on `T`: primes dividing `N` exactly once. -/
def GoodPrimes (N : ℕ) (T : Finset ℕ) : Prop := ∀ p ∈ T, p.Prime ∧ p ∣ N ∧ ¬ p * p ∣ N

lemma nuT_lt {T : Finset ℕ} (hT : GoodPrimes N T) {p : ℕ} (hpT : p ∈ T) (k : ZMod N)
    (hpk : (𝒜         k : ZMod p) = 0) {i : ℕ} (hi0 : 0 < i) (hip : i < p) :
    nuT T (k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) < nuT T k := by
  obtain ⟨hp, hpN, hsq⟩ := hT p hpT
  unfold nuT
  apply 𝖈                  
  rw [𝕰                           ]
  · refine ⟨p, 𝒩.2                 ⟨hpT, hpk⟩, ?_⟩
    rw [𝒩                , 𝓅             hpN, 𝒾             hpN, 𝓀                 hpN,
      𝓀                 hpN, hpk, zero_add]
    rintro ⟨-, h⟩
    haveI : Fact p.Prime := ⟨hp⟩
    rcases mul_eq_zero.1 h with h | h
    · rw [𝒰                       ] at h
      apply hsq
      have := 𝔢                    p h
      rwa [𝒻                   hpN] at this
    · rw [𝒰                       ] at h
      exact absurd (𝓖             hi0 h) (not_le.2 hip)
  · intro q hq
    rw [𝒩                ] at hq ⊢
    refine ⟨hq.1, ?_⟩
    obtain ⟨hqp', hqN, -⟩ := hT q hq.1
    have hq2 := hq.2
    rw [𝓅             hqN, 𝒾             hqN, 𝓀                 hqN, 𝓀                 hqN] at hq2
    by_cases hqp : q = p
    · subst hqp; exact hpk
    · have hq' : q ∣ N / p := by
        have hcop : Nat.Coprime q p := (𝓶                  hqp' hp).2 hqp
        exact hcop.dvd_of_dvd_mul_left (by rwa [𝒻                   hpN])
      rw [(𝒰                        _ _).2 hq', zero_mul, add_zero] at hq2
      exact hq2

/-- All Fourier coefficients vanish once they vanish at frequencies prime to `T`. -/
lemma dft_eq_zero_of_cop {T : Finset ℕ} (hT : GoodPrimes N T) (A : ZMod N → ℂ)
    (hA : ∀ x, ¬ Cop T x → A x = 0)
    (hF : ∀ k : ZMod N, Cop T k → ∑ x, A x * stdAddChar (k * x) = 0) (k : ZMod N) :
    ∑ x, A x * stdAddChar (k * x) = 0 := by
  induction hn : nuT T k using 𝔒                       generalizing k with
  | _ n ih =>
    rcases 𝓑                  n with h0 | hpos
    · exact hF k (cop_of_nuT_eq_zero (hn.trans h0))
    · obtain ⟨p, hp⟩ := 𝓽.1               (hn ▸ hpos : 0 < nuT T k)
      rw [𝒩                ] at hp
      obtain ⟨hpp, hpN, -⟩ := hT p hp.1
      have hA' : ∀ x, (𝒜         x : ZMod p) = 0 → A x = 0 :=
        fun x hx ↦ hA x (fun h ↦ h p hp.1 hx)
      have h := sum_fibre_dft_eq_zero A hpp hpN hA' k
      rw [𝔘                  , 𝓺                              hpp.pos] at h
      have h2 : ∑ i ∈ Ico (0 + 1) p, ∑ x : ZMod N,
          A x * stdAddChar ((k + ((N / p : ℕ) : ZMod N) * ((i : ℕ) : ZMod N)) * x) = 0 := by
        refine 𝒵                  fun i hi ↦ ?_
        rw [𝔁             ] at hi
        exact ih _ (hn ▸ nuT_lt hT hp.1 k hp.2 (by omega) hi.2) _ rfl
      rw [h2, add_zero] at h
      simpa using h

/-- **DFT injectivity relative to `T`.** -/
theorem eq_zero_of_dft_cop {T : Finset ℕ} (hT : GoodPrimes N T) (A : ZMod N → ℂ)
    (hA : ∀ x, ¬ Cop T x → A x = 0)
    (hF : ∀ k : ZMod N, Cop T k → ∑ x, A x * stdAddChar (k * x) = 0) : A = 0 := by
  have h : 𝔅        A = 𝔅        0 := by
    ext k
    rw [𝖚             , map_zero, Pi.zero_apply]
    have := dft_eq_zero_of_cop hT A hA hF (-k)
    rw [← this]
    refine 𝒥                rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]; congr 2; ring
  exact 𝔅.injective        h

end MO503314

-- ===== Lemma3 =====

/-!
# Lemma 3 (K-invariance vanishing) for MO 503314, coordinate-free

`N` squarefree, `T` a nonempty set of prime factors of `N`, and for `p ∈ T` a unit `t p ≠ 1` with
`t p ^ 2 ≠ 1` and `t p ≡ 1 (mod N/p)`.  If `A, B` are invariant under every `t p` and
`A (x + 1) + B (x - 1) = ∑_{p ∈ T} F p x` whenever `x` is prime to every `p ∈ T`, where each
`F p` is `N/p`-periodic, then `Â` and `B̂` vanish at every unit.  The proof averages over the
three multipliers `1, t p, t p ^ 2` with Lagrange weights, one prime at a time (operator `Om`).
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]


/-- `n p = N / p` in `ZMod N`. -/
noncomputable abbrev nn (N p : ℕ) : ZMod N := ((N / p : ℕ) : ZMod N)

/-- `R` is `N/p`-periodic. -/
def Periodic' (p : ℕ) (R : ZMod N → ℂ) : Prop := ∀ k y : ZMod N, R (k + nn N p * y) = R k

lemma nn_mul_nn {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hpq : p ≠ q) :
    nn N p * nn N q = 0 := by
  have hpp := 𝒢                             hp
  have hqp := 𝒢                             hq
  have hcop : Nat.Coprime p q := (𝓶                  hpp hqp).2 hpq
  obtain ⟨r, hr⟩ := hcop.mul_dvd_of_dvd_of_dvd (𝒞                           hp)
    (𝒞                           hq)
  have h1 : N / p = q * r := by
    rw [hr, mul_assoc]; exact 𝓈                       _ hpp.pos
  have h2 : N / q = p * r := by
    rw [hr, mul_comm p q, mul_assoc]; exact 𝓈                       _ hqp.pos
  rw [nn, nn, ← 𝓓           , h1, h2, 𝒰                       ]
  exact ⟨r, by rw [hr]; ring⟩

lemma nn_mul_eq_zero_iff {p : ℕ} (hp : p ∈ N.primeFactors) (y : ZMod N) :
    nn N p * y = 0 ↔ (𝒜         y : ZMod p) = 0 :=
  natDiv_mul_eq_zero_iff (𝒢                             hp) (𝒞                           hp) y

lemma nn_mul_ne_zero {p : ℕ} (hp : p ∈ N.primeFactors) {k : ZMod N}
    (hk : (𝒜         k : ZMod p) ≠ 0) : nn N p * k ≠ 0 := (nn_mul_eq_zero_iff hp k).not.2 hk

lemma nn_mul_eq_zero_of_cast {p : ℕ} (hp : p ∈ N.primeFactors) {x : ZMod N}
    (hx : (𝒜         x : ZMod p) = 0) : nn N p * x = 0 := (nn_mul_eq_zero_iff hp x).2 hx

lemma isUnit_cast_of_isUnit {n : ℕ} (hn : n ∣ N) {ρ : ZMod N} (hu : IsUnit ρ) :
    IsUnit (𝒜         ρ : ZMod n) := by
  have := hu.map (𝓍            hn (ZMod n))
  simpa using this

/-- Units split as units mod `N/p` and nonzero mod `p`. -/
lemma cast_ne_zero_of_isUnit {q : ℕ} (hq : q ∈ N.primeFactors) {t : ZMod N} (ht : IsUnit t) :
    (𝒜         t : ZMod q) ≠ 0 := by
  haveI : Fact q.Prime := ⟨𝒢                             hq⟩
  exact (isUnit_cast_of_isUnit (𝒞                           hq) ht).ne_zero

lemma cop_mul {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {t k : ZMod N} (ht : IsUnit t)
    (hk : Cop T k) : Cop T (t * k) := by
  intro q hq
  haveI : Fact q.Prime := ⟨𝒢                             (hT hq)⟩
  rw [𝒾             (𝒞                           (hT hq))]
  exact mul_ne_zero (cast_ne_zero_of_isUnit (hT hq) ht) (hk q hq)

lemma cop_neg {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {k : ZMod N} (hk : Cop T k) :
    Cop T (-k) := by
  intro q hq
  rw [𝒽             (𝒞                           (hT hq)), neg_ne_zero]
  exact hk q hq

lemma e_ne_zero (y : ZMod N) : stdAddChar y ≠ 0 := fun h ↦ by simpa [h] using norm_e y

/-! ### The averaging operator -/

/-- The three multipliers `1, t, t²`. -/
def tau (t : ZMod N) : Fin 3 → ZMod N := ![1, t, t ^ 2]

/-- Lagrange weights for three points. -/
noncomputable def wt (z₁ z₂ z₃ : ℂ) : Fin 3 → ℂ :=
  ![z₁ / ((z₁ - z₂) * (z₁ - z₃)), z₂ / ((z₂ - z₁) * (z₂ - z₃)), z₃ / ((z₃ - z₁) * (z₃ - z₂))]

/-- The points `e((τ - 1) k)`. -/
noncomputable def zz (t k : ZMod N) (a : Fin 3) : ℂ := stdAddChar ((tau t a - 1) * k)

noncomputable def ww (t k : ZMod N) : Fin 3 → ℂ := wt (zz t k 0) (zz t k 1) (zz t k 2)

/-- The averaging operator attached to `t`. -/
noncomputable def Om (t : ZMod N) (Q : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ a : Fin 3, ww t k a * Q (tau t a * k)

/-- Hypotheses on a multiplier for the prime `p`. -/
structure GoodMult (p : ℕ) (t : ZMod N) : Prop where
  isunit : IsUnit t
  ne_one : t ≠ 1
  sq_ne_one : t ^ 2 ≠ 1
  cong : ∃ a : ZMod N, t = 1 + nn N p * a

lemma tau_isUnit {t : ZMod N} (ht : IsUnit t) (a : Fin 3) : IsUnit (tau t a) := by
  fin_cases a <;> simp [tau, ht, ht.pow]

lemma tau_sub_one {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (a : Fin 3) :
    ∃ b, tau t a - 1 = nn N p * b := by
  obtain ⟨c, hc⟩ := ht.cong
  fin_cases a
  · exact ⟨0, by simp [tau]⟩
  · exact ⟨c, by simp [tau, hc]⟩
  · exact ⟨c * (t + 1), by simp only [tau]; simp; rw [hc]; ring⟩

lemma tau_mul_eq {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (a : Fin 3) (k : ZMod N) :
    ∃ b, tau t a * k = k + nn N p * b := by
  obtain ⟨b, hb⟩ := tau_sub_one ht a
  exact ⟨b * k, by rw [← mul_assoc, ← hb]; ring⟩

lemma zz_injective {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {k : ZMod N} (hk : (𝒜         k : ZMod p) ≠ 0) : 𝔓                  (zz t k) := by
  intro a b hab
  have h1 := 𝓎                         hab
  have h2 : tau t a = tau t b := by
    obtain ⟨ba, hba⟩ := tau_sub_one ht a
    obtain ⟨bb, hbb⟩ := tau_sub_one ht b
    have h3 : nn N p * ((ba - bb) * k) = 0 := by
      have : (tau t a - 1) * k - (tau t b - 1) * k = 0 := sub_eq_zero.2 h1
      rw [hba, hbb] at this; rw [← this]; ring
    rw [nn_mul_eq_zero_iff hp] at h3
    haveI : Fact p.Prime := ⟨𝒢                             hp⟩
    rw [𝒾             (𝒞                           hp)] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_right hk
    rw [← nn_mul_eq_zero_iff hp] at h4
    have : tau t a - 1 - (tau t b - 1) = 0 := by rw [hba, hbb, ← mul_sub, h4]
    exact sub_eq_zero.1 (by rw [← this]; ring)
  have hne1 := ht.ne_one
  have hne2 := ht.sq_ne_one
  have hne3 : t ^ 2 ≠ t := fun h ↦ hne1 (ht.isunit.mul_left_cancel (by rw [← pow_two, h, mul_one]))
  revert h2
  fin_cases a <;> fin_cases b <;> simp [tau] <;> intro h <;> first | exact absurd h hne1 | exact absurd h.symm hne1 | exact absurd h hne2 | exact absurd h.symm hne2 | exact absurd h hne3 | exact absurd h.symm hne3

lemma ww_sums {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t) {k : ZMod N}
    (hk : (𝒜         k : ZMod p) ≠ 0) :
    ∑ a, ww t k a = 0 ∧ ∑ a, ww t k a * zz t k a = 1 ∧ ∑ a, ww t k a / zz t k a = 0 := by
  have hinj := zz_injective hp ht hk
  have h := three_point_weights (e_ne_zero _) (e_ne_zero _) (e_ne_zero _)
    (fun h ↦ absurd (hinj h) (by decide : (0 : Fin 3) ≠ 1))
    (fun h ↦ absurd (hinj h) (by decide : (0 : Fin 3) ≠ 2))
    (fun h ↦ absurd (hinj h) (by decide : (1 : Fin 3) ≠ 2))
  simp only [Fin.sum_univ_three, ww, wt, zz]
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h

lemma zz_periodic {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hpq : p ≠ q)
    {t : ZMod N} (ht : GoodMult p t) (k y : ZMod N) (a : Fin 3) :
    zz t (k + nn N q * y) a = zz t k a := by
  obtain ⟨b, hb⟩ := tau_sub_one ht a
  simp only [zz]
  congr 1
  rw [hb, mul_add, show nn N p * b * (nn N q * y) = (nn N p * nn N q) * (b * y) by ring,
    nn_mul_nn hp hq hpq, zero_mul, add_zero]

/-- `Om` kills `N/p`-periodic functions. -/
lemma Om_periodic_self {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {R : ZMod N → ℂ} (hR : Periodic' p R) {k : ZMod N} (hk : (𝒜         k : ZMod p) ≠ 0) :
    Om t R k = 0 := by
  have h : ∀ a, R (tau t a * k) = R k := by
    intro a; obtain ⟨b, hb⟩ := tau_mul_eq ht a k; rw [hb, hR]
  simp only [Om, h, ← 𝒹             , (ww_sums hp ht hk).1, zero_mul]

/-- `Om` for `p` preserves `N/q`-periodicity, `q ≠ p`. -/
lemma Om_periodic_other {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hpq : p ≠ q) {t : ZMod N} (ht : GoodMult p t) {R : ZMod N → ℂ} (hR : Periodic' q R) :
    Periodic' q (Om t R) := by
  intro k y
  simp only [Om, ww, zz_periodic hp hq hpq ht k y]
  refine 𝒥                rfl fun a _ ↦ ?_
  congr 1
  rw [mul_add, show tau t a * (nn N q * y) = nn N q * (tau t a * y) by ring, hR]

lemma e_tau_mul {p : ℕ} {t : ZMod N} (ht : GoodMult p t) (k : ZMod N) (a : Fin 3) :
    stdAddChar (tau t a * k) = stdAddChar k * zz t k a := by
  rw [zz, ← AddChar.map_add_eq_mul]; congr 1; ring

/-- `Om` fixes `e · β` for `t`-invariant `β`. -/
lemma Om_e_mul {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {β : ZMod N → ℂ} (hβ : ∀ a k, β (tau t a * k) = β k) {k : ZMod N}
    (hk : (𝒜         k : ZMod p) ≠ 0) :
    Om t (fun k ↦ stdAddChar k * β k) k = stdAddChar k * β k := by
  have h := (ww_sums hp ht hk).2.1
  simp only [Om, e_tau_mul ht, hβ, Fin.sum_univ_three] at h ⊢
  linear_combination stdAddChar k * β k * h

/-- `Om` kills `e(-·) · β` for `t`-invariant `β`. -/
lemma Om_e_neg_mul {p : ℕ} (hp : p ∈ N.primeFactors) {t : ZMod N} (ht : GoodMult p t)
    {β : ZMod N → ℂ} (hβ : ∀ a k, β (tau t a * k) = β k) {k : ZMod N}
    (hk : (𝒜         k : ZMod p) ≠ 0) :
    Om t (fun k ↦ stdAddChar (-k) * β k) k = 0 := by
  simp only [Om, hβ]
  have h := (ww_sums hp ht hk).2.2
  have h2 : ∀ a, stdAddChar (-(tau t a * k)) = stdAddChar (-k) / zz t k a := by
    intro a
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, e_tau_mul ht, mul_inv, div_eq_mul_inv]
  simp only [h2, Fin.sum_univ_three] at h ⊢
  linear_combination stdAddChar (-k) * β k * h

lemma Om_sum {t : ZMod N} {ι : Type*} (S : Finset ι) (R : ι → ZMod N → ℂ) (k : ZMod N) :
    Om t (fun k ↦ ∑ j ∈ S, R j k) k = ∑ j ∈ S, Om t (R j) k := by
  simp only [Om, 𝒱             ]; rw [𝒶              ]

lemma Om_congr {T : Finset ℕ} (hT : T ⊆ N.primeFactors) {p : ℕ} {t : ZMod N}
    (ht : GoodMult p t) {Q₁ Q₂ : ZMod N → ℂ}
    (h : ∀ k, Cop T k → Q₁ k = Q₂ k) {k : ZMod N} (hk : Cop T k) : Om t Q₁ k = Om t Q₂ k := by
  simp only [Om]
  refine 𝒥                rfl fun a _ ↦ ?_
  rw [h _ (cop_mul hT (tau_isUnit ht.isunit a) hk)]

/-- Peeling primes one at a time. -/
lemma peel (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (t : ℕ → ZMod N)
    (ht : ∀ p ∈ T, GoodMult p (t p)) (β : ZMod N → ℂ)
    (hβ : ∀ p ∈ T, ∀ a k, β (tau (t p) a * k) = β k) :
    ∀ S ⊆ T, ∀ R : ℕ → ZMod N → ℂ, (∀ j ∈ S, Periodic' j (R j)) →
      (∀ k, Cop T k → stdAddChar k * β k = ∑ j ∈ S, R j k) → ∀ k, Cop T k → β k = 0 := by
  intro S
  induction S using 𝓮                   with
  | empty =>
    intro _ R _ h k hk
    have := h k hk
    rw [𝔧               ] at this
    exact (mul_eq_zero.1 this).resolve_left (e_ne_zero k)
  | insert i S hi ih =>
    intro hST R hR h
    have hiT : i ∈ T := hST (𝓉                      i S)
    have hiP := hT hiT
    have hti := ht i hiT
    refine ih ((𝕯                    i S).trans hST) (fun j ↦ Om (t i) (R j)) ?_ ?_
    · intro j hj
      have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
      exact Om_periodic_other hiP (hT (hST (𝒳                        hj))) hji hti
        (hR j (𝒳                        hj))
    · intro k hk
      have h1 := Om_congr hT hti (Q₁ := fun k ↦ stdAddChar k * β k)
        (Q₂ := fun k ↦ ∑ j ∈ insert i S, R j k) h hk
      rw [Om_e_mul hiP hti (hβ i hiT) (hk i hiT), Om_sum, 𝕧                 hi,
        Om_periodic_self hiP hti (hR i (𝓉                      i S)) (hk i hiT), zero_add] at h1
      exact h1

/-- Removing the `e(-k)` term with one prime, then peeling the rest. -/
lemma vanish_of_identity (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (α β : ZMod N → ℂ)
    (hα : ∀ p ∈ T, ∀ a k, α (tau (t p) a * k) = α k)
    (hβ : ∀ p ∈ T, ∀ a k, β (tau (t p) a * k) = β k)
    (R : ℕ → ZMod N → ℂ) (hR : ∀ j ∈ T, Periodic' j (R j))
    (h : ∀ k, Cop T k → stdAddChar (-k) * α k + stdAddChar k * β k = ∑ j ∈ T, R j k) :
    ∀ k, Cop T k → β k = 0 := by
  obtain ⟨i, hiT⟩ := hne
  have hiP := hT hiT
  have hti := ht i hiT
  refine peel T hT t ht β hβ (T.erase i) (𝖃                   i T) (fun j ↦ Om (t i) (R j)) ?_ ?_
  · intro j hj
    have hji : i ≠ j := fun h ↦ (𝕷                   i T) (h ▸ hj)
    exact Om_periodic_other hiP (hT (𝓣                       hj)) hji hti
      (hR j (𝓣                       hj))
  · intro k hk
    have h1 := Om_congr hT hti (Q₁ := fun k ↦ stdAddChar (-k) * α k + stdAddChar k * β k)
      (Q₂ := fun k ↦ ∑ j ∈ T, R j k) h hk
    have hadd : Om (t i) (fun k ↦ stdAddChar (-k) * α k + stdAddChar k * β k) k
        = Om (t i) (fun k ↦ stdAddChar (-k) * α k) k + Om (t i) (fun k ↦ stdAddChar k * β k) k := by
      simp only [Om, mul_add, 𝒯                     ]
    rw [hadd, Om_e_neg_mul hiP hti (hα i hiT) (hk i hiT), Om_e_mul hiP hti (hβ i hiT) (hk i hiT),
      zero_add, Om_sum, ← 𝖌                    T _ hiT, Om_periodic_self hiP hti (hR i hiT) (hk i hiT),
      zero_add] at h1
    exact h1

/-! ### The Fourier identity -/

/-- Fourier coefficient. -/
noncomputable def fc (A : ZMod N → ℂ) (k : ZMod N) : ℂ := ∑ x, A x * stdAddChar (k * x)

lemma fc_invariant {A : ZMod N → ℂ} {s : ZMod N} (hs : IsUnit s) (hA : ∀ x, A (s * x) = A x)
    (k : ZMod N) : fc A (s * k) = fc A k := by
  simp only [fc]
  refine 𝒷                 (Units.mulLeft hs.unit) _ _ (fun x ↦ ?_)
  simp only [Units.mulLeft_apply, IsUnit.unit_spec, hA]
  congr 2; ring

lemma fc_shift_add (A : ZMod N → ℂ) (k : ZMod N) :
    ∑ x, A (x + 1) * stdAddChar (k * x) = stdAddChar (-k) * fc A k := by
  simp only [fc, 𝒱             ]
  refine 𝒷                 (Equiv.addRight 1) _ _ (fun x ↦ ?_)
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring

lemma fc_shift_sub (B : ZMod N → ℂ) (k : ZMod N) :
    ∑ x, B (x - 1) * stdAddChar (k * x) = stdAddChar k * fc B k := by
  simp only [fc, 𝒱             ]
  refine 𝒷                 (Equiv.subRight 1) _ _ (fun x ↦ ?_)
  simp only [Equiv.subRight_apply]
  rw [mul_left_comm, ← AddChar.map_add_eq_mul]; congr 2; ring

lemma fc_periodic_of_support {p : ℕ} (hp : p ∈ N.primeFactors) (E : ZMod N → ℂ)
    (hE : ∀ x, (𝒜         x : ZMod p) ≠ 0 → E x = 0) : Periodic' p (fc E) := by
  intro k y
  simp only [fc]
  refine 𝒥                rfl fun x _ ↦ ?_
  by_cases hx : (𝒜         x : ZMod p) = 0
  · rw [add_mul, show nn N p * y * x = y * (nn N p * x) by ring, nn_mul_eq_zero_of_cast hp hx,
      mul_zero, add_zero]
  · rw [hE x hx, zero_mul, zero_mul]

lemma fc_eq_zero_of_periodic {p : ℕ} (hp : p ∈ N.primeFactors) (F : ZMod N → ℂ)
    (hF : ∀ x, F (x + nn N p) = F x) {k : ZMod N} (hk : (𝒜         k : ZMod p) ≠ 0) :
    fc F k = 0 := by
  refine sum_mul_e_eq_zero_of_periodic F (nn N p) k hF ?_
  rw [Ne, e_eq_one_iff, mul_comm]
  exact nn_mul_ne_zero hp hk

/-- Splitting a function supported on `∪_{p ∈ T} {p ∣ x}` along `T` (least prime). -/
lemma split_support (T : Finset ℕ) (E : ZMod N → ℂ)
    (hE : ∀ x, (∀ p ∈ T, (𝒜         x : ZMod p) ≠ 0) → E x = 0) :
    ∃ Es : ℕ → ZMod N → ℂ, (∀ p ∈ T, ∀ x, (𝒜         x : ZMod p) ≠ 0 → Es p x = 0) ∧
      ∀ x, E x = ∑ p ∈ T, Es p x := by
  classical
  refine ⟨fun p x ↦ if p = ((T.filter fun q ↦ (𝒜         x : ZMod q) = 0).min.getD 0) ∧
      (𝒜         x : ZMod p) = 0 then E x else 0, ?_, ?_⟩
  · intro p _ x hx
    simp [hx]
  · intro x
    by_cases h : ∃ p ∈ T, (𝒜         x : ZMod p) = 0
    · have hSne : (T.filter fun q ↦ (𝒜         x : ZMod q) = 0).Nonempty := by
        obtain ⟨p, hp, hpx⟩ := h; exact ⟨p, 𝒩.2                 ⟨hp, hpx⟩⟩
      obtain ⟨m, hm⟩ := 𝔏                      hSne
      have hmS := 𝒩.1                 (𝔥                 hm)
      have hgd : (T.filter fun q ↦ (𝒜         x : ZMod q) = 0).min.getD 0 = m := by rw [hm]; rfl
      rw [𝕩                    m]
      · simp [hgd, hmS.2]
      · intro b _ hb; simp [hgd, hb]
      · intro h; exact absurd hmS.1 h
    · push_neg at h
      rw [hE x h]
      symm
      refine 𝒵                  fun p hp ↦ ?_
      simp [h p hp]

lemma inv_tau {A : ZMod N → ℂ} {s : ZMod N} (hA : ∀ x, A (s * x) = A x) (a : Fin 3) (x : ZMod N) :
    A (tau s a * x) = A x := by
  fin_cases a
  · simp [tau]
  · simpa [tau] using hA x
  · simp only [tau]; simp; rw [pow_two, mul_assoc, hA, hA]

/-- Lemma 3, `B`-half: `B̂` vanishes at units. -/
lemma lemma3_B (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (A B : ZMod N → ℂ)
    (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hB : ∀ p ∈ T, ∀ x, B (t p * x) = B x)
    (F : ℕ → ZMod N → ℂ) (hF : ∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x)
    (h : ∀ x, (∀ p ∈ T, (𝒜         x : ZMod p) ≠ 0) → A (x + 1) + B (x - 1) = ∑ p ∈ T, F p x) :
    ∀ k, Cop T k → fc B k = 0 := by
  set E : ZMod N → ℂ := fun x ↦ A (x + 1) + B (x - 1) - ∑ p ∈ T, F p x with hEdef
  have hE : ∀ x, (∀ p ∈ T, (𝒜         x : ZMod p) ≠ 0) → E x = 0 := by
    intro x hx; simp only [hEdef, h x hx, sub_self]
  obtain ⟨Es, hEs, hsum⟩ := split_support T E hE
  have hinvA : ∀ p ∈ T, ∀ a k, fc A (tau (t p) a * k) = fc A k := fun p hp a k ↦
    fc_invariant (tau_isUnit (ht p hp).isunit a) (inv_tau (hA p hp) a) k
  have hinvB : ∀ p ∈ T, ∀ a k, fc B (tau (t p) a * k) = fc B k := fun p hp a k ↦
    fc_invariant (tau_isUnit (ht p hp).isunit a) (inv_tau (hB p hp) a) k
  refine vanish_of_identity T hT hne t ht (fc A) (fc B) hinvA hinvB (fun p ↦ fc (Es p))
    (fun p hp ↦ fc_periodic_of_support (hT hp) (Es p) (hEs p hp)) ?_
  intro k hk
  have h1 : fc E k = ∑ p ∈ T, fc (Es p) k := by
    simp only [fc, hsum, 𝒹             ]; rw [𝒶              ]
  have h2 : fc E k = stdAddChar (-k) * fc A k + stdAddChar k * fc B k - ∑ p ∈ T, fc (F p) k := by
    simp only [fc, hEdef, sub_mul, add_mul, 𝓁                     , 𝒯                     ]
    rw [fc_shift_add, fc_shift_sub]
    simp only [fc, 𝒹             ]
    congr 1; rw [𝒶              ]
  have h3 : ∑ p ∈ T, fc (F p) k = 0 :=
    𝒵                  fun p hp ↦ fc_eq_zero_of_periodic (hT hp) (F p) (hF p hp) (hk p hp)
  rw [← h1, h2, h3, sub_zero]

/-- **Lemma 3.** -/
theorem lemma3 (hsq : Squarefree N) (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p)) (A B : ZMod N → ℂ)
    (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hB : ∀ p ∈ T, ∀ x, B (t p * x) = B x)
    (hAu : ∀ x, ¬ Cop T x → A x = 0) (hBu : ∀ x, ¬ Cop T x → B x = 0)
    (F : ℕ → ZMod N → ℂ) (hF : ∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x)
    (h : ∀ x, (∀ p ∈ T, (𝒜         x : ZMod p) ≠ 0) → A (x + 1) + B (x - 1) = ∑ p ∈ T, F p x) :
    A = 0 ∧ B = 0 := by
  have hB0 := lemma3_B T hT hne t ht A B hA hB F hF h
  have hA0 := lemma3_B T hT hne t ht (fun x ↦ B (-x)) (fun x ↦ A (-x))
    (fun p hp x ↦ by rw [← mul_neg, hB p hp])
    (fun p hp x ↦ by rw [← mul_neg, hA p hp])
    (fun p x ↦ F p (-x))
    (fun p hp x ↦ by
      have := hF p hp (-x - nn N p)
      rw [sub_add_cancel] at this
      rw [neg_add, ← sub_eq_add_neg, this])
    (fun x hx ↦ by
      have := h (-x) (cop_neg hT hx)
      rw [show -(x + 1) = -x - 1 by ring, show -(x - 1) = -x + 1 by ring, add_comm]
      exact this)
  have hG : GoodPrimes N T := fun p hp ↦ ⟨𝒢                             (hT hp),
    𝒞                           (hT hp), fun h ↦ (𝒢                             (hT hp)).one_lt.ne'
      (𝓯.1              (hsq p h))⟩
  refine ⟨eq_zero_of_dft_cop hG A hAu fun k hk ↦ ?_, eq_zero_of_dft_cop hG B hBu hB0⟩
  have := hA0 (-k) (cop_neg hT hk)
  simp only [fc] at this
  rw [← this]
  refine 𝒷                 (Equiv.neg _) _ _ (fun x ↦ ?_)
  simp only [Equiv.neg_apply, neg_neg]
  congr 2; ring

end MO503314

-- ===== CharDecomp =====

/-!
# Character decomposition (MO 503314)

If `c` on `ZMod N` (`N` squarefree) is orthogonal to every Dirichlet character whose conductor is
divisible by all primes of `T`, then on units `c = ∑_{p ∈ T} F p` with `F p` `N/p`-periodic.
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- The primitive character evaluated through the conductor level, as a function on `ZMod N`. -/
noncomputable def primFun (χ : DirichletCharacter ℂ N) (x : ZMod N) : ℂ :=
  χ.primitiveCharacter (𝒜         x : ZMod χ.conductor)

lemma primFun_unit (χ : DirichletCharacter ℂ N) (x : (ZMod N)ˣ) : primFun χ x = χ x := by
  conv_rhs => rw [← χ.changeLevel_primitiveCharacter]
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
  rfl

lemma primFun_periodic (χ : DirichletCharacter ℂ N) {p : ℕ} (h : χ.conductor ∣ N / p)
    (x : ZMod N) : primFun χ (x + nn N p) = primFun χ x := by
  have hd := χ.conductor_dvd_level
  simp only [primFun]
  rw [𝓅             hd, nn, 𝓀                 hd, (𝒰                        _ _).2 h, add_zero]

lemma inv_apply_eq {χ : DirichletCharacter ℂ N} {a : ZMod N} (ha : IsUnit a) :
    χ⁻¹ a = χ a⁻¹ := by
  have h1 : χ⁻¹ a * χ a = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel]; exact MulChar.one_apply ha
  have h2 : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, 𝖘                    a ha, map_one]
  have h3 : χ a ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

/-- Fourier inversion on units with characters. -/
lemma totient_mul_eq_sum (c : ZMod N → ℂ) {b : ZMod N} (hb : IsUnit b) :
    (N.totient : ℂ) * c b = ∑ χ : DirichletCharacter ℂ N, χ b * ∑ a, c a * χ⁻¹ a := by
  simp only [𝒱             ]
  rw [𝒶              ]
  have : ∀ a : ZMod N, ∑ χ : DirichletCharacter ℂ N, χ b * (c a * χ⁻¹ a)
      = c a * if a = b then (N.totient : ℂ) else 0 := by
    intro a
    by_cases ha : IsUnit a
    · rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b, 𝒱             ]
      refine 𝒥                rfl fun χ _ ↦ ?_
      rw [inv_apply_eq ha]; ring
    · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
      simp only [MulChar.map_nonunit _ ha, mul_zero, 𝔑                    , if_neg hab]
  simp only [this, mul_ite, mul_zero, 𝔞                 , 𝒿              , if_true]
  ring

lemma conductor_dvd_div {χ : DirichletCharacter ℂ N} {p : ℕ} (hp : p ∈ N.primeFactors)
    (h : ¬ p ∣ χ.conductor) : χ.conductor ∣ N / p := by
  have hd := χ.conductor_dvd_level
  have hpp := 𝒢                             hp
  have hpN := 𝒞                           hp
  have hcop : Nat.Coprime p χ.conductor := (𝓴                             hpp).2 h
  have := hcop.mul_dvd_of_dvd_of_dvd hpN hd
  obtain ⟨r, hr⟩ := this
  exact ⟨r, 𝔊                         hpp.pos (hr.trans (by ring))⟩

/-- **Character decomposition.** -/
theorem char_decomp (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (c : ZMod N → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ N, (∀ p ∈ T, p ∣ χ.conductor) → ∑ x, c x * χ x = 0) :
    ∃ F : ℕ → ZMod N → ℂ, (∀ p ∈ T, ∀ x, F p (x + nn N p) = F p x) ∧
      ∀ x, IsUnit x → c x = ∑ p ∈ T, F p x := by
  classical
  set coef : DirichletCharacter ℂ N → ℂ := fun χ ↦ ∑ a, c a * χ⁻¹ a with hcoef
  set pick : DirichletCharacter ℂ N → ℕ :=
    fun χ ↦ ((T.filter fun p ↦ ¬ p ∣ χ.conductor).min).getD 0 with hpick
  have hpick_spec : ∀ χ, (∃ p ∈ T, ¬ p ∣ χ.conductor) → pick χ ∈ T ∧ ¬ pick χ ∣ χ.conductor := by
    intro χ ⟨p, hp, hpc⟩
    have hne : (T.filter fun p ↦ ¬ p ∣ χ.conductor).Nonempty := ⟨p, 𝒩.2                 ⟨hp, hpc⟩⟩
    obtain ⟨m, hm⟩ := 𝔏                      hne
    have hmS := 𝒩.1                 (𝔥                 hm)
    simp only [hpick, hm, Option.getD_some]
    exact hmS
  have hpick_none : ∀ χ, pick χ ∈ T → ∃ p ∈ T, ¬ p ∣ χ.conductor := by
    intro χ hχ
    by_contra hcon
    push_neg at hcon
    have : (T.filter fun p ↦ ¬ p ∣ χ.conductor) = ∅ := by
      rw [𝔄                         ]; intro p hp; exact not_not.2 (hcon p hp)
    simp only [hpick, this, 𝕺               ] at hχ
    have h0 := 𝒢                             (hT hχ)
    exact Nat.not_prime_zero h0
  refine ⟨fun p x ↦ ((N.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, if pick χ = p then coef χ * primFun χ x else 0, ?_, ?_⟩
  · intro p hp x
    dsimp only
    congr 1
    refine 𝒥                rfl fun χ _ ↦ ?_
    split_ifs with hχ
    · have hs := hpick_spec χ (hpick_none χ (hχ ▸ hp))
      rw [hχ] at hs
      rw [primFun_periodic χ (conductor_dvd_div (hT hp) hs.2)]
    · rfl
  · intro x hx
    have htot : (N.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (𝓛                  (NeZero.ne N))).ne'
    rw [← 𝒱             , eq_inv_mul_iff_mul_eq₀ htot, totient_mul_eq_sum c hx, 𝒶              ]
    refine 𝒥                rfl fun χ _ ↦ ?_
    rw [𝔤                ]
    split_ifs with hχ
    · have hpu := primFun_unit χ hx.unit
      rw [IsUnit.unit_spec] at hpu
      rw [hpu]; simp only [hcoef]; ring
    · have : coef χ = 0 := by
        have hall : ∀ p ∈ T, p ∣ χ⁻¹.conductor := by
          intro p hp
          rw [DirichletCharacter.conductor_inv]
          by_contra hpc
          exact hχ (hpick_spec χ ⟨p, hp, hpc⟩).1
        exact h χ⁻¹ hall
      simp only [hcoef] at this
      rw [this, mul_zero]

end MO503314

-- ===== TwoC =====

/-!
# Hypothesis of MO 503314 and Lemma 2(c)

`ind d ρ x` counts `u < d` with `ρ^u = x` plus those with `-ρ^u = x` (the indicator of `G = ±⟨ρ⟩`),
`ff = ind ρ₁ - ind ρ₂`, `cc x = ff (x + 1) + ff (x - 1)`.  Lemma 2(c): `cc` is orthogonal to every
primitive character.
-/

open Complex Finset

namespace MO503314

/-- The hypothesis (*) of MO 503314 at level `m`. -/
def Hyp (m d : ℕ) (r₁ r₂ : ℤ) : Prop :=
  ∀ k : ℤ,
    (∏ u ∈ 𝔀          1 (d - 1),
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (k * r₁ ^ u) / m)) *
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (-(k * r₁ ^ u)) / m))) =
    ∏ u ∈ 𝔀          1 (d - 1),
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (k * r₂ ^ u) / m)) *
      (cexp (2 * Real.pi * I * k / m) - cexp (2 * Real.pi * I * (-(k * r₂ ^ u)) / m))

/-- The hypothesis descends to divisors. -/
lemma Hyp.descend {m n d : ℕ} {r₁ r₂ : ℤ} (h : Hyp m d r₁ r₂) (hn : n ∣ m) (hm : 0 < m) :
    Hyp n d r₁ r₂ := by
  obtain ⟨a, rfl⟩ := hn
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (𝓧                       hm).ne'
  intro k
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hm).ne'
  convert h (k * a) using 5 <;> push_cast <;> rw [div_eq_div_iff hn (mul_ne_zero hn ha)] <;> ring

/-- Count indicator of `±⟨ρ⟩`. -/
noncomputable def ind {N : ℕ} (d : ℕ) (ρ x : ZMod N) : ℂ :=
  ∑ u ∈ range d, ((if ρ ^ u = x then 1 else 0) + (if -ρ ^ u = x then 1 else 0))

noncomputable def ff {N : ℕ} (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ℂ := ind d ρ₁ x - ind d ρ₂ x

noncomputable def cc {N : ℕ} (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ℂ := ff d ρ₁ ρ₂ (x + 1) + ff d ρ₁ ρ₂ (x - 1)

variable {N : ℕ} [NeZero N]



lemma ind_neg (d : ℕ) (ρ x : ZMod N) : ind d ρ (-x) = ind d ρ x := by
  simp only [ind]
  refine 𝒥                rfl fun u _ ↦ ?_
  have h1 : (ρ ^ u = -x) ↔ (-ρ ^ u = x) := neg_eq_iff_eq_neg.symm
  have h2 : (-ρ ^ u = -x) ↔ (ρ ^ u = x) := neg_inj
  simp only [h1, h2]; ring

lemma ff_neg (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : ff d ρ₁ ρ₂ (-x) = ff d ρ₁ ρ₂ x := by
  simp only [ff, ind_neg]

lemma cc_neg (d : ℕ) (ρ₁ ρ₂ x : ZMod N) : cc d ρ₁ ρ₂ (-x) = cc d ρ₁ ρ₂ x := by
  simp only [cc]
  rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, ff_neg, ff_neg, add_comm]

lemma sum_ind_shift (d : ℕ) (ρ : ZMod N) (φ : ZMod N → ℂ) :
    ∑ x, ind d ρ (x + 1) * φ x = ∑ u ∈ range d, (φ (ρ ^ u - 1) + φ (-ρ ^ u - 1)) := by
  simp only [ind, 𝒹             ]
  rw [𝒶              ]
  refine 𝒥                rfl fun u _ ↦ ?_
  simp only [add_mul, 𝒯                     , ite_mul, one_mul, zero_mul]
  have h1 : ∀ a : ZMod N, (∑ x : ZMod N, if a = x + 1 then φ x else 0) = φ (a - 1) := fun a ↦ by
    simp [← sub_eq_iff_eq_add]
  rw [h1, h1]

/-! ## From (*) to equal log-sums -/

lemma cexp_int (j : ℤ) : cexp (2 * Real.pi * I * (j : ℂ) / N) = stdAddChar (j : ZMod N) :=
  (𝖔                   j).symm

lemma cexp_int_mul (k r : ℤ) (u : ℕ) :
    cexp (2 * Real.pi * I * ((k : ℂ) * (r : ℂ) ^ u) / N) = stdAddChar ((k : ZMod N) * (r : ZMod N) ^ u) := by
  have := cexp_int (N := N) (k * r ^ u)
  push_cast at this
  exact this

lemma cexp_int_neg_mul (k r : ℤ) (u : ℕ) :
    cexp (2 * Real.pi * I * (-((k : ℂ) * (r : ℂ) ^ u)) / N) =
      stdAddChar (-((k : ZMod N) * (r : ZMod N) ^ u)) := by
  have := cexp_int (N := N) (-(k * r ^ u))
  push_cast at this
  exact this

lemma norm_e_sub (k a : ZMod N) : ‖stdAddChar k - stdAddChar (k * a)‖ = ‖1 - stdAddChar (k * (a - 1))‖ := by
  have h : stdAddChar k - stdAddChar (k * a) = stdAddChar k * (1 - stdAddChar (k * (a - 1))) := by
    rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [h, norm_mul, norm_e, one_mul]

/-- The normalized product. -/
noncomputable def PP (d : ℕ) (ρ k : ZMod N) : ℝ :=
  ∏ u ∈ Icc 1 (d - 1), (‖1 - stdAddChar (k * (ρ ^ u - 1))‖ * ‖1 - stdAddChar (k * (-ρ ^ u - 1))‖)

lemma PP_eq_prod (d : ℕ) (ρ k : ZMod N) :
    PP d ρ k = ∏ u ∈ Icc 1 (d - 1), (‖stdAddChar k - stdAddChar (k * ρ ^ u)‖ * ‖stdAddChar k - stdAddChar (-(k * ρ ^ u))‖) := by
  refine 𝕶                 rfl fun u _ ↦ ?_
  rw [norm_e_sub k (ρ ^ u), show -(k * ρ ^ u) = k * -ρ ^ u by ring, norm_e_sub k (-ρ ^ u)]

lemma PP_eq {d : ℕ} {r₁ r₂ : ℤ} (h : Hyp N d r₁ r₂) (k : ZMod N) :
    PP d (r₁ : ZMod N) k = PP d (r₂ : ZMod N) k := by
  have hk := h (k.val : ℤ)
  simp only [cexp_int, cexp_int_mul, cexp_int_neg_mul] at hk
  have hkk : (((k.val : ℤ)) : ZMod N) = k := by simp
  rw [hkk] at hk
  have := congrArg norm hk
  simp only [norm_prod, norm_mul] at this
  rw [PP_eq_prod, PP_eq_prod]
  exact this

/-- `ρ^u ≠ -1` when `ρ^d = 1`, `d` odd. -/
lemma pow_ne_neg_one' {n : ℕ} {ρ : ZMod n} {d : ℕ} (hd : Odd d) (hρ : ρ ^ d = 1) (hn : 2 < n)
    (u : ℕ) : ρ ^ u ≠ -1 := by
  intro h
  have h1 : (ρ ^ u) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [h, hd.neg_one_pow] at h1
  haveI : Fact (2 < n) := ⟨hn⟩
  exact 𝔡                   h1

lemma one_sub_e_ne_zero {y : ZMod N} (hy : y ≠ 0) : ‖1 - stdAddChar y‖ ≠ 0 := by
  rw [norm_ne_zero_iff, sub_ne_zero, ne_comm, Ne, e_eq_one_iff]; exact hy

lemma log_PP {ρ : ZMod N} {d : ℕ} (hd : Odd d) (ho : orderOf ρ = d) (hN : 2 < N)
    {k : ZMod N} (hk : IsUnit k) :
    𝒲        (PP d ρ k) = ∑ u ∈ Icc 1 (d - 1),
      (𝒲        ‖1 - stdAddChar (k * (ρ ^ u - 1))‖ + 𝒲        ‖1 - stdAddChar (k * (-ρ ^ u - 1))‖) := by
  have hne : ∀ u ∈ Icc 1 (d - 1), ‖1 - stdAddChar (k * (ρ ^ u - 1))‖ ≠ 0 ∧ ‖1 - stdAddChar (k * (-ρ ^ u - 1))‖ ≠ 0 := by
    intro u hu
    rw [𝔂             ] at hu
    have hu1 : ρ ^ u ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf (by omega); rw [ho]; omega
    have hu2 := pow_ne_neg_one' hd (ho ▸ pow_orderOf_eq_one ρ) hN u
    refine ⟨one_sub_e_ne_zero ?_, one_sub_e_ne_zero ?_⟩
    · intro h; apply hu1
      have := (hk.mul_right_eq_zero).1 h
      exact sub_eq_zero.1 this
    · intro h; apply hu2
      have := (hk.mul_right_eq_zero).1 h
      rw [sub_eq_zero] at this
      rw [← neg_neg (ρ ^ u), this]
  rw [PP, 𝔉            ]
  · refine 𝒥                rfl fun u hu ↦ ?_
    rw [Ą            (hne u hu).1 (hne u hu).2]
  · intro u hu; exact mul_ne_zero (hne u hu).1 (hne u hu).2

/-! ## Lemma 2(c) -/

/-- Indexed version of `charsum_eq_of_logprod`. -/
theorem charsum_eq_of_logprod2 (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    (hev : ψ.Even) (s : Finset ℕ) (a₁ b₁ a₂ b₂ : ℕ → ZMod N)
    (h : ∀ u : (ZMod N)ˣ, ∑ i ∈ s, (𝒲        ‖1 - stdAddChar (N := N) (u * a₁ i)‖ + 𝒲        ‖1 - stdAddChar (N := N) (u * b₁ i)‖) =
      ∑ i ∈ s, (𝒲        ‖1 - stdAddChar (N := N) (u * a₂ i)‖ + 𝒲        ‖1 - stdAddChar (N := N) (u * b₂ i)‖)) :
    ∑ i ∈ s, (ψ (a₁ i) + ψ (b₁ i)) = ∑ i ∈ s, (ψ (a₂ i) + ψ (b₂ i)) := by
  set F : ZMod N → ℂ := fun y ↦ (𝒲        ‖1 - stdAddChar y‖ : ℂ) with hFdef
  set T : ℂ := ∑ u : ZMod N, ψ⁻¹ u * F u with hT
  have hT0 : T ≠ 0 := sum_inv_mul_log_ne_zero ψ hψ hprim hev
  have hprim' : (ψ⁻¹).IsPrimitive := isPrimitive_inv ψ hprim
  have key1 : ∀ a : ZMod N, ∑ u : ZMod N, ψ⁻¹ u * F (u * a) = T * ψ a := by
    intro a
    by_cases ha : IsUnit a
    · have := sum_char_mul_comp_mul_unit ψ⁻¹ F ha.unit
      simp only [IsUnit.unit_spec, inv_inv] at this
      rw [this, mul_comm]
    · rw [sum_char_mul_comp_mul_nonunit ψ⁻¹ hprim' F ha, MulChar.map_nonunit _ ha, mul_zero]
  have key : ∀ a b : ℕ → ZMod N, ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a i) + F (u * b i))
      = T * ∑ i ∈ s, (ψ (a i) + ψ (b i)) := by
    intro a b
    simp_rw [𝒱             , mul_add]
    rw [𝒶              ]
    refine 𝒥                rfl fun i _ ↦ ?_
    rw [𝒯                     , key1, key1]
  have hL : ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a₁ i) + F (u * b₁ i))
      = ∑ u : ZMod N, ψ⁻¹ u * ∑ i ∈ s, (F (u * a₂ i) + F (u * b₂ i)) := by
    refine 𝒥                rfl fun u _ ↦ ?_
    by_cases hu : IsUnit u
    · congr 1
      have := h hu.unit
      simp only [IsUnit.unit_spec] at this
      simp only [hFdef]
      exact_mod_cast this
    · rw [MulChar.map_nonunit _ hu, zero_mul, zero_mul]
  rw [key, key] at hL
  exact mul_left_cancel₀ hT0 hL

lemma Icc_eq_Ico {d : ℕ} (hd : 1 ≤ d) : Icc 1 (d - 1) = Ico 1 d := by
  ext u; simp only [𝔂             , 𝔁             ]; omega

lemma sum_range_split {d : ℕ} (hd : 1 ≤ d) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g u = g 0 + ∑ u ∈ Icc 1 (d - 1), g u := by
  rw [Icc_eq_Ico hd, 𝔘                  , 𝓺                              (by omega)]

/-- **Lemma 2(c).** Under (*), `cc` is orthogonal to every primitive character. -/
theorem lemma2c {d : ℕ} {r₁ r₂ : ℤ} (hd : Odd d) (h : Hyp N d r₁ r₂) (hN : 2 < N)
    (ho₁ : orderOf (r₁ : ZMod N) = d) (ho₂ : orderOf (r₂ : ZMod N) = d)
    (ψ : DirichletCharacter ℂ N) (hprim : ψ.IsPrimitive) :
    ∑ x, cc d (r₁ : ZMod N) (r₂ : ZMod N) x * ψ x = 0 := by
  set ρ₁ : ZMod N := ((r₁ : ℤ) : ZMod N)
  set ρ₂ : ZMod N := ((r₂ : ℤ) : ZMod N)
  have hψ1 : ψ ≠ 1 := by
    intro h1
    have := hprim
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at this
    omega
  have hd1 : 1 ≤ d := hd.pos
  have hsym : ∑ x, cc d ρ₁ ρ₂ x * ψ x = ψ (-1) * ∑ x, cc d ρ₁ ρ₂ x * ψ x := by
    rw [𝒱             ]
    refine 𝒷                 (Equiv.neg _) _ _ (fun x ↦ ?_)
    simp only [Equiv.neg_apply]
    have hm1 : ψ (-1) ^ 2 = 1 := by rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
    rw [cc_neg, show -x = -1 * x by ring, map_mul]
    linear_combination (-(cc d ρ₁ ρ₂ x * ψ x)) * hm1
  rcases ψ.even_or_odd with hev | hodd
  · -- even case
    have hA : ∑ x, ff d ρ₁ ρ₂ (x + 1) * ψ x = 0 := by
      simp only [ff, sub_mul, 𝓁                     , sum_ind_shift]
      have hcs := charsum_eq_of_logprod2 ψ hψ1 hprim hev (Icc 1 (d - 1))
        (fun u ↦ ρ₁ ^ u - 1) (fun u ↦ -ρ₁ ^ u - 1) (fun u ↦ ρ₂ ^ u - 1) (fun u ↦ -ρ₂ ^ u - 1)
        (fun u ↦ by rw [← log_PP hd ho₁ hN u.isUnit, ← log_PP hd ho₂ hN u.isUnit, PP_eq h])
      rw [sum_range_split hd1, sum_range_split hd1, hcs]
      simp
    have hB : ∑ x, ff d ρ₁ ρ₂ (x - 1) * ψ x = 0 := by
      rw [← hA]
      refine 𝒷                 (Equiv.neg _) _ _ (fun x ↦ ?_)
      simp only [Equiv.neg_apply]
      rw [← ff_neg, show -(x - 1) = -x + 1 by ring, hev.eval_neg]
    simp only [cc, add_mul, 𝒯                     , hA, hB, add_zero]
  · -- odd case
    rw [hodd] at hsym
    have : (2 : ℂ) * ∑ x, cc d ρ₁ ρ₂ x * ψ x = 0 := by linear_combination hsym
    simpa using this

end MO503314

-- ===== Kernels =====

/-!
# Lemma 2(b) for MO 503314: kernels

For a prime `q ∣ N` (`N` squarefree, not prime), the orders of `ρ₁, ρ₂` modulo `N/q` agree
(norm computation and unique factorization), and when they are `< d` the two kernels share an
element `t ≠ 1`, `t ≡ 1 (mod N/q)` (all `m`-th roots of unity in `ZMod q` are hit).
-/

open Complex Finset

namespace MO503314

/-! ## Reindexing sums over `range d` -/

lemma sum_range_comp_of_injOn {d : ℕ} (f : ℕ → ℕ) (hf : ∀ u < d, f u < d)
    (hinj : ∀ u < d, ∀ v < d, f u = f v → u = v) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g (f u) = ∑ u ∈ range d, g u := by
  have hinj' : 𝓾         f (range d) := fun u hu v hv ↦ hinj u (mem_range.1 hu) v (mem_range.1 hv)
  rw [← sum_image (f := g) hinj', eq_of_subset_of_card_le (fun x hx ↦ ?_) (card_image_of_injOn hinj').ge]
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
  exact mem_range.2 (hf u (mem_range.1 hu))

lemma sum_range_mul_mod {d c : ℕ} (hc : Nat.Coprime c d) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g ((c * u) % d) = ∑ u ∈ range d, g u := by
  rcases 𝓑                  d with rfl | hd
  · simp
  refine sum_range_comp_of_injOn (fun u ↦ (c * u) % d) (fun u _ ↦ 𝔫          _ hd) ?_ g
  intro u hu v hv huv
  have h1 : c * u ≡ c * v [MOD d] := huv
  have h2 := 𝕓                                (by rw [Nat.gcd_comm]; exact hc) h1
  exact 𝓘                        h2 hu hv

lemma sum_range_add_mod {d : ℕ} (j : ℕ) (g : ℕ → ℂ) :
    ∑ u ∈ range d, g ((u + j) % d) = ∑ u ∈ range d, g u := by
  rcases 𝓑                  d with rfl | hd
  · simp
  refine sum_range_comp_of_injOn (fun u ↦ (u + j) % d) (fun u _ ↦ 𝔫          _ hd) ?_ g
  intro u hu v hv huv
  have h1 : u + j ≡ v + j [MOD d] := huv
  exact 𝓘                        (𝕔                           j h1) hu hv

variable {N : ℕ} [NeZero N]

lemma pow_mod_ord {M : Type*} [Monoid M] {ρ : M} {d : ℕ} (ho : orderOf ρ = d) (n : ℕ) :
    ρ ^ (n % d) = ρ ^ n := by
  rw [← ho, _root_.pow_mod_orderOf]

/-- `ind` is invariant under multiplication by powers of `ρ`. -/
lemma ind_mul_pow {ρ : ZMod N} {d : ℕ} (ho : orderOf ρ = d) (hu : IsUnit ρ) (j : ℕ) (x : ZMod N) :
    ind d ρ (ρ ^ j * x) = ind d ρ x := by
  simp only [ind]
  rw [← sum_range_add_mod (d := d) j]
  refine 𝒥                rfl fun u _ ↦ ?_
  rw [pow_mod_ord ho, pow_add]
  have hj : IsUnit (ρ ^ j) := hu.pow j
  have h1 : (ρ ^ u * ρ ^ j = ρ ^ j * x) ↔ (ρ ^ u = x) := by
    rw [mul_comm (ρ ^ u)]; exact hj.mul_right_inj
  have h2 : (-(ρ ^ u * ρ ^ j) = ρ ^ j * x) ↔ (-ρ ^ u = x) := by
    rw [show -(ρ ^ u * ρ ^ j) = ρ ^ j * -ρ ^ u by ring]; exact hj.mul_right_inj
  simp only [h1, h2]

lemma coprime_of_orderOf_pow {M : Type*} [Monoid M] {x : M} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf x = d) (ho₂ : orderOf (x ^ c) = d) : Nat.Coprime c d := by
  rw [(orderOf_pos_iff.1 (ho₁ ▸ hd)).orderOf_pow, ho₁, Nat.div_eq_self] at ho₂
  exact Nat.coprime_comm.1 (ho₂.resolve_left hd.ne')

/-- Counting with a divisibility filter is unchanged under `ρ ↦ ρ^c`, `c` prime to `d`. -/
lemma sum_filter_pow_eq {M : Type*} [Monoid M] {ρ₁ ρ₂ : M} {d c e : ℕ} (hd : 0 < d)
    (ho₁ : orderOf ρ₁ = d) (ho₂ : orderOf ρ₂ = d) (hc : ρ₁ ^ c = ρ₂) (he : e ∣ d) (Φ : M → ℂ) :
    ∑ u ∈ range d, (if e ∣ u then Φ (ρ₂ ^ u) else 0) =
      ∑ u ∈ range d, (if e ∣ u then Φ (ρ₁ ^ u) else 0) := by
  have hcop := coprime_of_orderOf_pow hd ho₁ (by rw [hc, ho₂])
  conv_rhs => rw [← sum_range_mul_mod hcop]
  refine 𝒥                rfl fun u _ ↦ ?_
  have hdiv : e ∣ (c * u) % d ↔ e ∣ u := by
    rw [Nat.dvd_mod_iff he]
    constructor
    · intro h
      exact 𝕃                               (𝓒                             he hcop).symm h
    · intro h; exact Dvd.dvd.mul_left h c
  rw [pow_mod_ord ho₁, pow_mul, hc]
  simp only [hdiv]


/-! ## CRT and additive orders -/

lemma eq_of_cast_eq {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) (hsq : ¬ q * q ∣ N) {x y : ZMod N}
    (h1 : (𝒜         x : ZMod q) = 𝒜         y) (h2 : (𝒜         x : ZMod (N / q)) = 𝒜         y) :
    x = y := by
  rw [← sub_eq_zero]
  have hd : N / q ∣ N := 𝒦                  hqN
  have a1 : (𝒜         (x - y) : ZMod q) = 0 := by rw [𝒸             hqN, h1, sub_self]
  have a2 : (𝒜         (x - y) : ZMod (N / q)) = 0 := by rw [𝒸             hd, h2, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at a1 a2
  have hcop : Nat.Coprime q (N / q) := by
    rw [𝓴                             hq]
    intro h; apply hsq
    have := 𝔢                    q h
    rwa [𝒻                   hqN] at this
  have h3 := hcop.mul_dvd_of_dvd_of_dvd a1 a2
  rw [𝒻                   hqN] at h3
  have := 𝓐                        h3 (𝓠           _)
  exact (𝓼                _).1 this

lemma addOrderOf_eq_iff {a : ZMod N} (ha : a ≠ 0) {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) :
    addOrderOf a = q ↔ (𝒜         a : ZMod (N / q)) = 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [addOrderOf_eq_prime_iff, cast_eq_zero_iff_dvd_val, nsmul_eq_mul]
  have hiff : (q : ZMod N) * a = 0 ↔ N / q ∣ a.val := by
    conv_lhs => rw [← 𝓃                     a, ← 𝓓           , 𝒰                       ]
    exact nat_dvd_mul_iff_div hq.pos hqN
  rw [hiff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ha⟩⟩

lemma addOrderOf_dvd_N (a : ZMod N) : addOrderOf a ∣ N :=
  addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, 𝓷                , zero_mul])

/-- Kernel sizes. -/
noncomputable def kap (N q : ℕ) [NeZero N] : ℕ :=
  if h : q ∣ N then 𝓱            (𝔈             h).ker else 0

/-- The unit-sum of `log ‖1 - e(k a)‖` for `a ≠ 0`. -/
lemma sum_units_log (hsq : Squarefree N) {a : ZMod N} (ha : a ≠ 0) :
    ∑ k : (ZMod N)ˣ, 𝒲        ‖1 - stdAddChar (N := N) (k * a)‖ =
      ∑ q ∈ N.primeFactors, if addOrderOf a = q then (kap N q : ℝ) * 𝒲        q else 0 := by
  have hdvd := addOrderOf_dvd_N a
  have ho1 : addOrderOf a ≠ 1 := fun h ↦ ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have ho0 : 0 < addOrderOf a := addOrderOf_pos a
  rw [sum_log_units a ha rfl hdvd, log_norm_cyclotomic_one (hsq.squarefree_of_dvd hdvd) (by omega)]
  rw [𝔤                ]
  split_ifs with hp hm hm
  · rw [kap, dif_pos hdvd]
  · exact absurd (𝓗.2                    ⟨hp, hdvd, NeZero.ne N⟩) hm
  · exact absurd (𝒢                             hm) hp
  · rw [mul_zero]

/-- The total norm: sum over units of `log PP`. -/
lemma sum_log_PP (hsq : Squarefree N) (hN2 : 2 < N) (hNp : ¬ N.Prime) (hodd : Odd N)
    {ρ : ZMod N} {d : ℕ} (hd : Odd d) (ho : orderOf ρ = d) :
    ∑ k : (ZMod N)ˣ, 𝒲        (PP d ρ k) = ∑ q ∈ N.primeFactors, ((kap N q *
      ((Icc 1 (d - 1)).filter fun u ↦ (𝒜         ρ : ZMod (N / q)) ^ u = 1).card : ℕ) : ℝ) * 𝒲        q := by
  simp only [log_PP hd ho hN2 (Units.isUnit _)]
  rw [𝒶              ]
  have hρ1 : ∀ u ∈ Icc 1 (d - 1), ρ ^ u - 1 ≠ 0 := by
    intro u hu
    rw [𝔂             ] at hu
    rw [sub_ne_zero]
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [ho]; omega)
  have hρ2 : ∀ u, -ρ ^ u - 1 ≠ 0 := by
    intro u h
    apply pow_ne_neg_one' hd (ho ▸ pow_orderOf_eq_one ρ) hN2 u
    rw [← neg_neg (ρ ^ u), sub_eq_zero.1 h]
  have hneg : ∀ u, ∑ q ∈ N.primeFactors,
      (if addOrderOf (-ρ ^ u - 1) = q then (kap N q : ℝ) * 𝒲        q else 0) = 0 := by
    intro u
    refine 𝒵                  fun q hq ↦ ?_
    rw [if_neg]
    intro hoq
    have hqp := 𝒢                             hq
    have hqN := 𝒞                           hq
    rw [addOrderOf_eq_iff (hρ2 u) hqp hqN] at hoq
    have hdN : N / q ∣ N := 𝒦                  hqN
    rw [𝒸             hdN, 𝒽             hdN, 𝒬             hdN, sub_eq_zero] at hoq
    have hn2 : 2 < N / q := by
      have h1 : N / q ≠ 1 := fun h1 ↦ hNp (by rwa [← Nat.div_mul_cancel hqN, h1, one_mul])
      obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdN
      omega
    have hpow : (𝒜         ρ : ZMod (N / q)) ^ d = 1 := by
      rw [← 𝒪             hdN, ← ho, pow_orderOf_eq_one, 𝒬             hdN]
    rw [𝒪             hdN, neg_eq_iff_eq_neg] at hoq
    exact pow_ne_neg_one' hd hpow hn2 u hoq
  calc ∑ u ∈ Icc 1 (d - 1), ∑ k : (ZMod N)ˣ,
        (𝒲        ‖1 - stdAddChar (N := N) (k * (ρ ^ u - 1))‖ + 𝒲        ‖1 - stdAddChar (N := N) (k * (-ρ ^ u - 1))‖)
      = ∑ u ∈ Icc 1 (d - 1), ∑ q ∈ N.primeFactors,
          (if addOrderOf (ρ ^ u - 1) = q then (kap N q : ℝ) * 𝒲        q else 0) := by
        refine 𝒥                rfl fun u hu ↦ ?_
        rw [𝒯                     , sum_units_log hsq (hρ1 u hu), sum_units_log hsq (hρ2 u),
          hneg u, add_zero]
    _ = ∑ q ∈ N.primeFactors, ∑ u ∈ Icc 1 (d - 1),
          (if addOrderOf (ρ ^ u - 1) = q then (kap N q : ℝ) * 𝒲        q else 0) := 𝒶              
    _ = _ := by
        refine 𝒥                rfl fun q hq ↦ ?_
        have hqp := 𝒢                             hq
        have hqN := 𝒞                           hq
        have hdN : N / q ∣ N := 𝒦                  hqN
        rw [card_filter, 𝓓           , Nat.cast_sum, mul_sum, sum_mul]
        refine 𝒥                rfl fun u hu ↦ ?_
        have hc : addOrderOf (ρ ^ u - 1) = q ↔ (𝒜         ρ : ZMod (N / q)) ^ u = 1 := by
          rw [addOrderOf_eq_iff (hρ1 u hu) hqp hqN, 𝒸             hdN, 𝒪             hdN,
            𝒬             hdN, sub_eq_zero]
        rw [if_congr hc rfl rfl]
        split_ifs <;> simp


/-! ## Unique factorization and equal orders -/

lemma eq_of_sum_mul_log_eq (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (a b : ℕ → ℕ)
    (h : ∑ q ∈ S, (a q : ℝ) * 𝒲        q = ∑ q ∈ S, (b q : ℝ) * 𝒲        q) :
    ∀ q ∈ S, a q = b q := by
  have hprod : ∀ c : ℕ → ℕ, ∑ q ∈ S, (c q : ℝ) * 𝒲        q = 𝒲        ((∏ q ∈ S, q ^ c q : ℕ) : ℝ) := by
    intro c
    rw [Nat.cast_prod, 𝔉            ]
    · refine 𝒥                rfl fun q _ ↦ ?_
      rw [𝔹           , Ă           ]
    · intro q hq
      exact_mod_cast pow_ne_zero _ (hS q hq).ne_zero
  rw [hprod, hprod] at h
  have hpos : ∀ c : ℕ → ℕ, (0 : ℝ) < ((∏ q ∈ S, q ^ c q : ℕ) : ℝ) := by
    intro c
    exact_mod_cast 𝕳               fun q hq ↦ pow_pos (hS q hq).pos _
  have h2 := ą                  (𝔾.2           (hpos a)) (𝔾.2           (hpos b)) h
  have h3 : (∏ q ∈ S, q ^ a q : ℕ) = ∏ q ∈ S, q ^ b q := by exact_mod_cast h2
  have hfact : ∀ c : ℕ → ℕ, ∀ q ∈ S, (∏ p ∈ S, p ^ c p).factorization q = c q := by
    intro c q hq
    rw [Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero), 𝕬                ]
    rw [𝒥                rfl (fun p hp ↦ by rw [(hS p hp).factorization_pow])]
    simp [Finsupp.single_apply, hq]
  intro q hq
  rw [← hfact a q hq, ← hfact b q hq, h3]

lemma div_sub_one_eq {d f : ℕ} (hf : f ∣ d) (hf0 : 0 < f) (hd : 0 < d) :
    (d - 1) / f = d / f - 1 := by
  obtain ⟨m, rfl⟩ := hf
  have hm : 0 < m := 𝓧                       hd
  rw [𝓈                       _ hf0]
  apply Nat.div_eq_of_lt_le
  · have : f * (m - 1) + f = f * m := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [mul_comm (m - 1) f]
    omega
  · have : (m - 1 + 1) * f = f * m := by rw [𝓵                  hm, mul_comm]
    omega

lemma card_filter_pow_eq_one {n : ℕ} {σ : ZMod n} {d : ℕ} (hd : 0 < d) (hσ : σ ^ d = 1) :
    ((Icc 1 (d - 1)).filter fun u ↦ σ ^ u = 1).card = d / orderOf σ - 1 := by
  have hdvd : orderOf σ ∣ d := orderOf_dvd_of_pow_eq_one hσ
  have hpos : 0 < orderOf σ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hσ⟩).orderOf_pos
  have hIcc : Icc 1 (d - 1) = Ioc 0 (d - 1) := by ext u; simp; omega
  rw [hIcc]
  simp only [← orderOf_dvd_iff_pow_eq_one]
  rw [Nat.Ioc_filter_dvd_card_eq_div, div_sub_one_eq hdvd hpos hd]

/-- **Lemma 2(b)**: equal orders modulo `N/q`. -/
theorem orderOf_cast_eq (hsq : Squarefree N) (hN2 : 2 < N) (hNp : ¬ N.Prime) (hodd : Odd N)
    {d : ℕ} {r₁ r₂ : ℤ} (hd : Odd d) (h : Hyp N d r₁ r₂)
    (ho₁ : orderOf (r₁ : ZMod N) = d) (ho₂ : orderOf (r₂ : ZMod N) = d)
    {q : ℕ} (hq : q ∈ N.primeFactors) :
    orderOf (𝒜         (r₁ : ZMod N) : ZMod (N / q)) = orderOf (𝒜         (r₂ : ZMod N) : ZMod (N / q)) := by
  have h1 := eq_of_sum_mul_log_eq _ (fun p hp ↦ 𝒢                             hp) _ _
    ((sum_log_PP hsq hN2 hNp hodd hd ho₁).symm.trans ((𝕗                 _ _ fun k : (ZMod N)ˣ ↦ congrArg 𝒲        (PP_eq h k)).trans
      (sum_log_PP hsq hN2 hNp hodd hd ho₂))) q hq
  have h2 := Nat.eq_of_mul_eq_mul_left (by rw [kap, dif_pos (𝒞                           hq)]; exact 𝕙               ) h1
  have hdN : N / q ∣ N := 𝒦                  (𝒞                           hq)
  have hp1 : (𝒜         (r₁ : ZMod N) : ZMod (N / q)) ^ d = 1 := by
    rw [← 𝒪             hdN, ← ho₁, pow_orderOf_eq_one, 𝒬             hdN]
  have hp2 : (𝒜         (r₂ : ZMod N) : ZMod (N / q)) ^ d = 1 := by
    rw [← 𝒪             hdN, ← ho₂, pow_orderOf_eq_one, 𝒬             hdN]
  rw [card_filter_pow_eq_one hd.pos hp1, card_filter_pow_eq_one hd.pos hp2] at h2
  have hd1 := orderOf_dvd_of_pow_eq_one hp1
  have hd2 := orderOf_dvd_of_pow_eq_one hp2
  have hm1 : 0 < d / orderOf (𝒜         (r₁ : ZMod N) : ZMod (N / q)) :=
    𝔟           (𝓖             hd.pos hd1) (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp1⟩).orderOf_pos
  have hm2 : 0 < d / orderOf (𝒜         (r₂ : ZMod N) : ZMod (N / q)) :=
    𝔟           (𝓖             hd.pos hd2) (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp2⟩).orderOf_pos
  have h3 : d / orderOf (𝒜         (r₁ : ZMod N) : ZMod (N / q))
      = d / orderOf (𝒜         (r₂ : ZMod N) : ZMod (N / q)) := by omega
  rw [← 𝔳                hd1 hd.pos.ne', h3, 𝔳                hd2 hd.pos.ne']


/-! ## A common kernel element -/

lemma card_nthRootsFinset_le (m : ℕ) {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    (𝒴                         m a).card ≤ m := by
  classical
  unfold 𝒴                        
  exact (Multiset.toFinset_card_le _).trans (𝕐                        _ _)

lemma sub_one_eq_nn_mul {q : ℕ} (hq : q ∣ N) {t : ZMod N}
    (ht : (𝒜         t : ZMod (N / q)) = 1) : ∃ a : ZMod N, t = 1 + nn N q * a := by
  have hdN : N / q ∣ N := 𝒦                  hq
  have h0 : (𝒜         (t - 1) : ZMod (N / q)) = 0 := by
    rw [𝒸             hdN, ht, 𝒬             hdN, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at h0
  obtain ⟨c, hc⟩ := h0
  refine ⟨(c : ZMod N), ?_⟩
  have : t - 1 = ((t - 1).val : ZMod N) := (𝓃                     _).symm
  rw [hc, 𝓓           ] at this
  rw [nn, ← this]; ring

theorem common_kernel_elt (hsq : Squarefree N) {d : ℕ} (hd : Odd d) {ρ₁ ρ₂ : ZMod N}
    (ho₁ : orderOf ρ₁ = d) (ho₂ : orderOf ρ₂ = d) (hu₁ : IsUnit ρ₁) {q : ℕ}
    (hq : q ∈ N.primeFactors)
    (he : orderOf (𝒜         ρ₁ : ZMod (N / q)) = orderOf (𝒜         ρ₂ : ZMod (N / q)))
    (hlt : orderOf (𝒜         ρ₁ : ZMod (N / q)) < d) :
    (∃ j, ρ₂ ^ j = ρ₁ ^ orderOf (𝒜         ρ₁ : ZMod (N / q))) ∧
      GoodMult q (ρ₁ ^ orderOf (𝒜         ρ₁ : ZMod (N / q))) := by
  have hqp := 𝒢                             hq
  have hqN := 𝒞                           hq
  have hqsq : ¬ q * q ∣ N := fun h ↦ hqp.one_lt.ne' (𝓯.1              (hsq q h))
  haveI : Fact q.Prime := ⟨hqp⟩
  have hdN : N / q ∣ N := 𝒦                  hqN
  set E := orderOf (𝒜         ρ₁ : ZMod (N / q)) with hE
  have hp1 : (𝒜         ρ₁ : ZMod (N / q)) ^ d = 1 := by
    rw [← 𝒪             hdN, ← ho₁, pow_orderOf_eq_one, 𝒬             hdN]
  have hEd : E ∣ d := orderOf_dvd_of_pow_eq_one hp1
  have hE0 : 0 < E := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hp1⟩).orderOf_pos
  obtain ⟨m, hm⟩ := hEd
  have hm0 : 0 < m := by
    rcases 𝓑                  m with h | h
    · rw [h, mul_zero] at hm; exact absurd hm hd.pos.ne'
    · exact h
  have hcast1 : (𝒜         (ρ₁ ^ E) : ZMod (N / q)) = 1 := by
    rw [𝒪             hdN, hE, pow_orderOf_eq_one]
  refine ⟨?_, ?_⟩
  · -- the roots argument in `ZMod q`
    have hcast2 : ∀ j, (𝒜         (ρ₂ ^ (E * j)) : ZMod (N / q)) = 1 := by
      intro j
      rw [𝒪             hdN, pow_mul, he, pow_orderOf_eq_one, one_pow]
    set S := (range m).image (fun j ↦ (𝒜         (ρ₂ ^ (E * j)) : ZMod q)) with hS
    have hsub : S ⊆ 𝒴                         m (1 : ZMod q) := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := 𝓌.1                hy
      rw [𝓆                             hm0, ← 𝒪             hqN, ← pow_mul,
        show E * j * m = d * j by rw [hm]; ring, pow_mul, ← ho₂, pow_orderOf_eq_one, one_pow,
        𝒬             hqN]
    have hinj : 𝓾         (fun j ↦ (𝒜         (ρ₂ ^ (E * j)) : ZMod q)) ↑(range m) := by
      intro j hj j' hj' hjj
      simp only [𝔩               , Set.mem_Iio] at hj hj'
      have h1 := eq_of_cast_eq hqp hqN hqsq hjj (by rw [hcast2, hcast2])
      have hfin : IsOfFinOrder ρ₂ := isOfFinOrder_iff_pow_eq_one.2
        ⟨d, hd.pos, by rw [← ho₂, pow_orderOf_eq_one]⟩
      rw [hfin.pow_inj_mod, ho₂, hm] at h1
      exact 𝓘                        (𝕒                          hE0.ne' h1) hj hj'
    have hcard : (𝒴                         m (1 : ZMod q)).card ≤ S.card := by
      rw [hS, 𝓋                          hinj, 𝓳                ]
      exact card_nthRootsFinset_le m 1
    have hSeq := 𝓇                              hsub hcard
    have hmem : (𝒜         (ρ₁ ^ E) : ZMod q) ∈ 𝒴                         m (1 : ZMod q) := by
      rw [𝓆                             hm0, ← 𝒪             hqN, ← pow_mul, ← hm, ← ho₁,
        pow_orderOf_eq_one, 𝒬             hqN]
    rw [← hSeq] at hmem
    obtain ⟨j, -, hj⟩ := 𝓌.1                hmem
    exact ⟨E * j, eq_of_cast_eq hqp hqN hqsq hj (by rw [hcast2, hcast1])⟩
  · refine ⟨hu₁.pow E, ?_, ?_, sub_one_eq_nn_mul hqN hcast1⟩
    · exact pow_ne_one_of_lt_orderOf hE0.ne' (by rw [ho₁]; exact hlt)
    · intro h
      rw [← pow_mul] at h
      have h1 := orderOf_dvd_of_pow_eq_one h
      rw [ho₁] at h1
      have h2 : d ∣ E := 𝕂                                (Nat.coprime_two_right.2 hd) h1
      exact absurd (𝓖             hE0 h2) (not_le.2 hlt)

end MO503314

-- ===== Lemma4 =====

/-!
# Lemma 4 for MO 503314: pairwise agreement of cyclic subgroups gives agreement

Generalized CRT for pairwise compatible congruences, then: if `ρ₂ ≡ ρ₁^c` modulo every pair of
primes of a squarefree `N` (with `c` depending on the pair), then `ρ₂ = ρ₁^K` in `ZMod N`.
-/

open Finset

namespace MO503314

lemma gcd_lcm_dvd {u v w : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    Nat.gcd (Nat.lcm u v) w ∣ Nat.lcm (Nat.gcd u w) (Nat.gcd v w) := by
  have h1 : Nat.lcm u v ≠ 0 := 𝔷               hu hv
  have g1 : Nat.gcd u w ≠ 0 := 𝓰                    hu
  have g2 : Nat.gcd v w ≠ 0 := 𝓰                    hv
  rw [← Nat.factorization_le_iff_dvd (𝓰                    h1) (𝔷               g1 g2),
    𝓭                     h1 hw, 𝔜                     hu hv, 𝔜                     g1 g2,
    𝓭                     hu hw, 𝓭                     hv hw]
  intro p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

lemma gcd_finsetLcm_dvd {ι : Type*} [DecidableEq ι] (S : Finset ι) (D : ι → ℕ)
    (hD : ∀ j ∈ S, D j ≠ 0) {w : ℕ} (hw : w ≠ 0) :
    Nat.gcd (S.lcm D) w ∣ S.lcm (fun j ↦ Nat.gcd (D j) w) := by
  induction S using 𝓮                   with
  | empty => simp
  | insert b S hb ih =>
    rw [𝔦                , 𝔦                ]
    have hS : S.lcm D ≠ 0 := by
      rw [Ne, 𝕼                     ]; push_neg
      intro j hj; exact hD j (𝒳                        hj)
    have hb0 := hD b (𝓉                      b S)
    refine (gcd_lcm_dvd hb0 hS hw).trans ?_
    exact lcm_dvd_lcm dvd_rfl (ih fun j hj ↦ hD j (𝒳                        hj))

/-- **Generalized CRT.** Pairwise compatible congruences have a common solution. -/
theorem exists_common_exponent {ι : Type*} [DecidableEq ι] (S : Finset ι) (D k : ι → ℕ)
    (hD : ∀ j ∈ S, D j ≠ 0)
    (h : ∀ a ∈ S, ∀ b ∈ S, ((Nat.gcd (D a) (D b) : ℕ) : ℤ) ∣ (k a : ℤ) - k b) :
    ∃ K : ℕ, ∀ j ∈ S, ((D j : ℕ) : ℤ) ∣ (K : ℤ) - k j := by
  induction S using 𝓮                   with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨K', hK'⟩ := ih (fun j hj ↦ hD j (𝒳                        hj))
      (fun x hx y hy ↦ h x (𝒳                        hx) y (𝒳                        hy))
    set L := S.lcm D with hL
    have hDa := hD a (𝓉                      a S)
    -- compatibility of K' with k a modulo gcd L (D a)
    have hcomp : ((Nat.gcd L (D a) : ℕ) : ℤ) ∣ (K' : ℤ) - k a := by
      have h1 := gcd_finsetLcm_dvd S D (fun j hj ↦ hD j (𝒳                        hj)) hDa
      refine 𝓨.2                       h1 |>.trans ?_
      rw [𝔸              ]
      apply 𝕽             
      intro j hj
      rw [← 𝔸              ]
      have h2 := hK' j hj
      have h3 := h j (𝒳                        hj) a (𝓉                      a S)
      have h4 : ((Nat.gcd (D j) (D a) : ℕ) : ℤ) ∣ (K' : ℤ) - k j :=
        (𝓨.2                       (𝓿                _ _)).trans h2
      have := dvd_add h4 h3
      rwa [sub_add_sub_cancel] at this
    have hmod : K' ≡ k a [MOD Nat.gcd L (D a)] := 𝓊.2                 (by
      rw [show ((k a : ℕ) : ℤ) - K' = -((K' : ℤ) - k a) by ring]; exact dvd_neg.2 hcomp)
    obtain ⟨K, hK1, hK2⟩ := Nat.chineseRemainder' hmod
    refine ⟨K, fun j hj ↦ ?_⟩
    rcases 𝕻.1                 hj with rfl | hj
    · exact 𝓊.1                 hK2.symm
    · have hDL : D j ∣ L := 𝖆              hj
      have h1 : ((D j : ℕ) : ℤ) ∣ (K : ℤ) - K' :=
        (𝓨.2                       hDL).trans (𝓊.1                 hK1.symm)
      have := dvd_add h1 (hK' j hj)
      rwa [sub_add_sub_cancel] at this

variable {N : ℕ} [NeZero N]

/-- In `ZMod N`, `N` squarefree, agreement modulo every prime factor gives equality. -/
lemma eq_of_cast_prime_eq (hsq : Squarefree N) {x y : ZMod N}
    (h : ∀ q ∈ N.primeFactors, (𝒜         x : ZMod q) = 𝒜         y) : x = y := by
  rw [← sub_eq_zero]
  have hdvd : ∀ q ∈ N.primeFactors, q ∣ (x - y).val := by
    intro q hq
    rw [← cast_eq_zero_iff_dvd_val, 𝒸             (𝒞                           hq), h q hq,
      sub_self]
  have hN : N ∣ (x - y).val := by
    conv_lhs => rw [← 𝓂                                   hsq]
    exact 𝔎                      _ (fun a ha ↦ (𝒢                             ha).prime) hdvd
  exact (𝓼                _).1 (𝓐                        hN (𝓠           _))

/-- **Lemma 4.** -/
theorem lemma4 (hsq : Squarefree N) {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : 0 < d) (ho : orderOf ρ₁ = d)
    (h : ∀ a ∈ N.primeFactors, ∀ b ∈ N.primeFactors, ∃ c : ℕ,
      (𝒜         ρ₁ : ZMod a) ^ c = 𝒜         ρ₂ ∧ (𝒜         ρ₁ : ZMod b) ^ c = 𝒜         ρ₂) :
    ∃ K : ℕ, ρ₁ ^ K = ρ₂ := by
  classical
  have hpow : ∀ q ∈ N.primeFactors, (𝒜         ρ₁ : ZMod q) ^ d = 1 := by
    intro q hq
    rw [← 𝒪             (𝒞                           hq), ← ho, pow_orderOf_eq_one,
      𝒬             (𝒞                           hq)]
  set D : ℕ → ℕ := fun q ↦ if hq : q ∈ N.primeFactors then
    orderOf (𝒜         ρ₁ : ZMod q) else 1 with hDdef
  have hDq : ∀ q ∈ N.primeFactors, D q = orderOf (𝒜         ρ₁ : ZMod q) := by
    intro q hq; simp only [hDdef, dif_pos hq]
  have hD0 : ∀ q ∈ N.primeFactors, D q ≠ 0 := by
    intro q hq
    rw [hDq q hq]
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow q hq⟩).orderOf_pos.ne'
  choose! k hk using fun q (hq : q ∈ N.primeFactors) ↦ h q hq q hq
  have hcompat : ∀ a ∈ N.primeFactors, ∀ b ∈ N.primeFactors,
      ((Nat.gcd (D a) (D b) : ℕ) : ℤ) ∣ (k a : ℤ) - k b := by
    intro a ha b hb
    obtain ⟨c, hca, hcb⟩ := h a ha b hb
    have e1 : c ≡ k a [MOD D a] := by
      rw [hDq a ha]
      exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow a ha⟩).pow_inj_mod).1
        (by rw [hca, (hk a ha).1])
    have e2 : c ≡ k b [MOD D b] := by
      rw [hDq b hb]
      exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow b hb⟩).pow_inj_mod).1
        (by rw [hcb, (hk b hb).1])
    have f1 := 𝓊.1                 (e1.of_dvd (𝓿                (D a) (D b)))
    have f2 := 𝓊.1                 (e2.of_dvd (𝔮                 (D a) (D b)))
    have := dvd_sub f1 f2
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨K, hK⟩ := exists_common_exponent N.primeFactors D k hD0 hcompat
  refine ⟨K, eq_of_cast_prime_eq hsq fun q hq ↦ ?_⟩
  rw [𝒪             (𝒞                           hq), ← (hk q hq).1]
  refine ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, hpow q hq⟩).pow_inj_mod).2 ?_
  rw [← hDq q hq]
  exact (𝓊.2                 (hK q hq)).symm

end MO503314

-- ===== Fibre =====

/-!
# Fibre sums for MO 503314 (the identity (‡) and orthogonality from fibres)

For a prime `p ∣ N` (`N` squarefree) and `n = N / p`, fibres of `ZMod N → ZMod n`.
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]

/-- The fibre of `ZMod N → ZMod (N/p)` over `xb`. -/
noncomputable def fib (p : ℕ) (xb : ZMod (N / p)) : Finset (ZMod N) :=
  univ.filter fun y ↦ (𝒜         y : ZMod (N / p)) = xb

noncomputable def uind (y : ZMod N) : ℂ := if IsUnit y then 1 else 0

lemma cast_cast_eq {a b : ℕ} (hab : a ∣ b) (hb : b ∣ N) (y : ZMod N) :
    (𝒜         (𝒜         y : ZMod b) : ZMod a) = (𝒜         y : ZMod a) := by
  have h : (𝓍            hab (ZMod a)).comp (𝓍            hb (ZMod b)) =
      𝓍            (hab.trans hb) (ZMod a) := Subsingleton.elim _ _
  exact RingHom.congr_fun h y

lemma isUnit_of_cast_ne_zero {y : ZMod N} (h : ∀ q ∈ N.primeFactors, (𝒜         y : ZMod q) ≠ 0) :
    IsUnit y := by
  rw [← 𝓃                     y, 𝓦                      , Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqN : q ∣ N := hqd.trans (𝔮                 _ _)
  apply h q (𝓗.2                    ⟨hq, hqN, NeZero.ne N⟩)
  rw [cast_eq_zero_iff_dvd_val]
  exact hqd.trans (𝓿                _ _)

lemma dvd_div_of_ne {a j : ℕ} (ha : a ∈ N.primeFactors) (hj : j ∈ N.primeFactors) (h : a ≠ j) :
    a ∣ N / j := by
  have hcop : Nat.Coprime a j :=
    (𝓶                  (𝒢                             ha) (𝒢                             hj)).2 h
  have hjN := 𝒞                           hj
  have haN := 𝒞                           ha
  exact hcop.dvd_of_dvd_mul_left (by rw [𝒻                   hjN]; exact haN)

lemma isUnit_iff_split {p : ℕ} (hp : p ∈ N.primeFactors) (y : ZMod N) :
    IsUnit y ↔ IsUnit (𝒜         y : ZMod (N / p)) ∧ (𝒜         y : ZMod p) ≠ 0 := by
  have hpN := 𝒞                           hp
  have hpp := 𝒢                             hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  refine ⟨fun hy ↦ ⟨isUnit_cast_of_isUnit hdN hy, cast_ne_zero_of_isUnit hp hy⟩, fun ⟨h1, h2⟩ ↦
    isUnit_of_cast_ne_zero fun q hq ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; exact h2
  have hqn := dvd_div_of_ne hq hp hqp
  haveI : NeZero (N / p) := ⟨(𝔟           (𝓖             (NeZero.pos N) hpN) hpp.pos).ne'⟩
  have := cast_ne_zero_of_isUnit (𝓗.2                    ⟨𝒢                             hq, hqn, NeZero.ne _⟩) h1
  rwa [cast_cast_eq hqn hdN] at this

/-- A single term of the fibre sum. -/
lemma fibre_single {p : ℕ} (hp : p ∈ N.primeFactors) {xb : ZMod (N / p)} (hxb : IsUnit xb)
    (g : ZMod N) :
    ∑ y ∈ fib p xb, uind y * (if g = y + 1 then 1 else 0) =
      if (𝒜         g : ZMod (N / p)) = xb + 1 ∧ (𝒜         g : ZMod p) ≠ 1 then 1 else 0 := by
  have hpN := 𝒞                           hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  have h1 : ∀ y, (g = y + 1) ↔ (y = g - 1) := fun y ↦ by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [h1, mul_ite, mul_one, mul_zero]
  rw [𝔞                 ]
  have hmem : g - 1 ∈ fib p xb ↔ (𝒜         g : ZMod (N / p)) = xb + 1 := by
    simp only [fib, 𝒩                , 𝒿              , true_and]
    rw [𝒸             hdN, 𝒬             hdN, sub_eq_iff_eq_add]
  by_cases hg : (𝒜         g : ZMod (N / p)) = xb + 1
  · rw [if_pos (hmem.2 hg)]
    have hc : (𝒜         (g - 1) : ZMod (N / p)) = xb := by
      rw [𝒸             hdN, 𝒬             hdN, hg, add_sub_cancel_right]
    have hu : IsUnit (g - 1) ↔ (𝒜         g : ZMod p) ≠ 1 := by
      rw [isUnit_iff_split hp, hc, 𝒸             hpN, 𝒬             hpN, Ne, sub_eq_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxb, h⟩⟩
    simp only [uind, hu, hg, true_and]
  · rw [if_neg (fun h ↦ hg (hmem.1 h)), if_neg (fun h ↦ hg h.1)]

/-- Level-`n` count of the kernel part. -/
noncomputable def Lc (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : ℂ :=
  ∑ u ∈ range d, if (𝒜         ρ : ZMod (N / p)) ^ u = zb ∧ (𝒜         ρ : ZMod p) ^ u = 1
    then 1 else 0

/-- The fibre sum of `uind · ind(· + 1)`. -/
lemma fibre_ind {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d)
    {ρ : ZMod N} (hρ : ρ ^ d = 1) {xb : ZMod (N / p)} (hxb : IsUnit xb) :
    ∑ y ∈ fib p xb, uind y * ind d ρ (y + 1) =
      ind d (𝒜         ρ : ZMod (N / p)) (xb + 1) - Lc p d ρ (xb + 1) := by
  have hpN := 𝒞                           hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  have hρp : (𝒜         ρ : ZMod p) ^ d = 1 := by
    rw [← 𝒪             hpN, hρ, 𝒬             hpN]
  simp only [ind, 𝒱             , mul_add]
  rw [𝒶              , Lc, ← 𝓁                     ]
  refine 𝒥                rfl fun u _ ↦ ?_
  rw [𝒯                     , fibre_single hp hxb, fibre_single hp hxb]
  have hneg : (𝒜         (-ρ ^ u) : ZMod p) ≠ 1 := by
    rw [𝒽             hpN, 𝒪             hpN]
    intro h
    exact pow_ne_neg_one' hd hρp hp2 u (by rw [← neg_neg ((𝒜         ρ : ZMod p) ^ u), h])
  simp only [𝒽             hdN, 𝒪             hdN, 𝒪             hpN, ne_eq, hneg,
    not_false_eq_true, and_true]
  rw [𝒽             hpN, 𝒪             hpN] at hneg
  by_cases h1 : (𝒜         ρ : ZMod (N / p)) ^ u = xb + 1 <;>
    by_cases h2 : (𝒜         ρ : ZMod p) ^ u = 1 <;> simp [h1, h2]


/-! ## Equal counts from the induction hypothesis -/

lemma ind_eq_of_pow {n : ℕ} [NeZero n] {σ₁ σ₂ : ZMod n} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf σ₁ = d) (ho₂ : orderOf σ₂ = d) (hc : σ₁ ^ c = σ₂) (z : ZMod n) :
    ind d σ₂ z = ind d σ₁ z := by
  have := sum_filter_pow_eq hd ho₁ ho₂ hc (one_dvd d)
    (fun g ↦ (if g = z then 1 else 0) + (if -g = z then 1 else 0))
  simpa [ind] using this

lemma Lc_eq_of_pow {p : ℕ} (hp : p ∈ N.primeFactors) {ρ₁ ρ₂ : ZMod N} {d c : ℕ} (hd : 0 < d)
    (ho₁ : orderOf (𝒜         ρ₁ : ZMod (N / p)) = d) (ho₂ : orderOf (𝒜         ρ₂ : ZMod (N / p)) = d)
    (hc : (𝒜         ρ₁ : ZMod (N / p)) ^ c = 𝒜         ρ₂)
    (hρ₁ : ρ₁ ^ d = 1)
    (hop : orderOf (𝒜         ρ₁ : ZMod p) = orderOf (𝒜         ρ₂ : ZMod p)) (z : ZMod (N / p)) :
    Lc p d ρ₂ z = Lc p d ρ₁ z := by
  have hpN := 𝒞                           hp
  have hρp : (𝒜         ρ₁ : ZMod p) ^ d = 1 := by
    rw [← 𝒪             hpN, hρ₁, 𝒬             hpN]
  have he : orderOf (𝒜         ρ₁ : ZMod p) ∣ d := orderOf_dvd_of_pow_eq_one hρp
  have := sum_filter_pow_eq hd ho₁ ho₂ hc he (fun g ↦ if g = z then (1 : ℂ) else 0)
  simp only [Lc]
  have h1 : ∀ (ρ : ZMod N) (u : ℕ), ((𝒜         ρ : ZMod p) ^ u = 1) ↔
      orderOf (𝒜         ρ : ZMod p) ∣ u := fun ρ u ↦ orderOf_dvd_iff_pow_eq_one.symm
  simp only [h1, ← hop]
  convert this using 2 <;> rename_i u _ <;> by_cases h : orderOf (𝒜         ρ₁ : ZMod p) ∣ u <;>
    simp [h, and_comm]

/-! ## Orthogonality from fibres and from periodicity -/

lemma primFun_factor (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (h : χ.conductor ∣ N / p) (x : ZMod N) :
    primFun χ x = χ.primitiveCharacter
      (𝒜         (𝒜         x : ZMod (N / p)) : ZMod χ.conductor) := by
  rw [primFun, cast_cast_eq h (𝒦                  (𝒞                           hp))]

/-- Orthogonality to characters factoring through `N/p`, from vanishing fibre sums. -/
theorem orth_of_fibre {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (φ : ZMod N → ℂ)
    (hφ : ∀ y, ¬ IsUnit y → φ y = 0)
    (hfib : ∀ xb : ZMod (N / p), IsUnit xb → ∑ y ∈ fib p xb, φ y = 0)
    (χ : DirichletCharacter ℂ N) (hχ : χ.conductor ∣ N / p) : ∑ x, φ x * χ x = 0 := by
  classical
  have hpN := 𝒞                           hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  have h1 : ∀ x, φ x * χ x = φ x * χ.primitiveCharacter
      (𝒜         (𝒜         x : ZMod (N / p)) : ZMod χ.conductor) := by
    intro x
    by_cases hx : IsUnit x
    · rw [← primFun_factor χ hp hχ, ← IsUnit.unit_spec hx, primFun_unit]
    · rw [hφ x hx, zero_mul, zero_mul]
  simp only [h1]
  rw [← 𝔖                    𝓏           (fun x ↦ (𝒜         x : ZMod (N / p)))]
  refine 𝒵                  fun xb _ ↦ ?_
  have h2 : ∀ x ∈ univ.filter (fun x ↦ (𝒜         x : ZMod (N / p)) = xb),
      φ x * χ.primitiveCharacter (𝒜         (𝒜         x : ZMod (N / p)) : ZMod χ.conductor)
      = φ x * χ.primitiveCharacter (𝒜         xb : ZMod χ.conductor) := by
    intro x hx; rw [(𝒩.1                 hx).2]
  rw [𝒥                rfl h2, ← 𝒹             ]
  by_cases hxb : IsUnit xb
  · have := hfib xb hxb
    simp only [fib] at this
    rw [this, zero_mul]
  · rw [𝒵                 , zero_mul]
    intro x hx
    rw [𝒩                ] at hx
    apply hφ
    intro hu
    apply hxb
    exact hx.2 ▸ isUnit_cast_of_isUnit hdN hu

/-- Orthogonality of `N/p`-periodic functions to characters not factoring through `N/p`. -/
theorem orth_of_periodic (hsq : Squarefree N) {p : ℕ} (hp : p ∈ N.primeFactors)
    (g : ZMod N → ℂ) (hg : Periodic' p g) (χ : DirichletCharacter ℂ N) (hχ : p ∣ χ.conductor) :
    ∑ x, g x * χ x = 0 := by
  have hpN := 𝒞                           hp
  have hpp := 𝒢                             hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  have hnot : ¬ χ.FactorsThrough (N / p) := by
    intro hf
    have h1 : χ.conductor ∣ N / p :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hdN).1 hf
    exact hpp.one_lt.ne' ((𝔃                             ((𝒻                   hpN).symm ▸ hsq)).eq_one_of_dvd (hχ.trans h1))
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdN, SetLike.not_le_iff_exists] at hnot
  obtain ⟨u, hu, hχu'⟩ := hnot
  have hχu : χ u ≠ 1 := by
    intro h1; apply hχu'
    rw [MonoidHom.mem_ker]
    exact Units.ext (by rw [MulChar.coe_toUnitHom, h1]; rfl)
  have hcast : (𝒜         (u : ZMod N) : ZMod (N / p)) = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    simpa [𝖑                ] using this
  obtain ⟨a, ha⟩ := sub_one_eq_nn_mul hpN hcast
  have hinv : ∀ x, g (u * x) = g x := by
    intro x
    rw [ha, add_mul, one_mul, mul_assoc, hg]
  have hS0 : ∑ x, g (u * x) * χ (u * x) = ∑ x, g x * χ x :=
    𝒷                 (Units.mulLeft u) _ _ (fun x ↦ rfl)
  have hS : ∑ x, g x * χ x = χ u * ∑ x, g x * χ x := by
    calc ∑ x, g x * χ x = ∑ x, g (u * x) * χ (u * x) := hS0.symm
      _ = χ u * ∑ x, g x * χ x := by
        rw [𝒱             ]
        refine 𝒥                rfl fun x _ ↦ ?_
        rw [hinv, map_mul]; ring
  exact (mul_eq_zero.1 (by rw [sub_mul, one_mul, ← hS, sub_self] : (1 - χ u) * _ = 0)).resolve_left
    (sub_ne_zero.2 (Ne.symm hχu))

end MO503314

-- ===== Main =====

/-!
# MO 503314: the induction (squarefree moduli) and the reduction to squarefree moduli
-/

open Complex Finset

namespace MO503314

variable {N : ℕ} [NeZero N]


/-! ## CRT counting in a fibre -/

lemma crt_exists {p : ℕ} (hsq : Squarefree N) (hp : p ∈ N.primeFactors) (a : ZMod p)
    (b : ZMod (N / p)) : ∃ y : ZMod N, (𝒜         y : ZMod p) = a ∧ (𝒜         y : ZMod (N / p)) = b := by
  have hpN := 𝒞                           hp
  have hpp := 𝒢                             hp
  have hN : p * (N / p) = N := 𝒻                   hpN
  set E : ZMod N ≃+* ZMod p × ZMod (N / p) := (𝖕                   hN).symm.trans
    (𝖜                     (𝔃                             (by rwa [hN])))
  exact ⟨E.symm (a, b), by simpa using (RingHom.congr_fun (Subsingleton.elim ((RingHom.fst _ _).comp
    (E : ZMod N →+* ZMod p × ZMod (N / p))) (𝓍            hpN (ZMod p))) (E.symm (a, b))).symm, by simpa using
    (RingHom.congr_fun (Subsingleton.elim ((RingHom.snd _ _).comp (E : ZMod N →+* ZMod p × ZMod (N / p)))
      (𝓍            (𝒦                  hpN) (ZMod (N / p)))) (E.symm (a, b))).symm⟩

lemma sum_uind_fib {p : ℕ} (hsq : Squarefree N) (hp : p ∈ N.primeFactors) {xb : ZMod (N / p)}
    (hxb : IsUnit xb) : ∑ y ∈ fib p xb, uind y = ((p - 1 : ℕ) : ℂ) := by
  classical
  have hpN := 𝒞                           hp
  have hpp := 𝒢                             hp
  have hqsq : ¬ p * p ∣ N := fun h ↦ hpp.one_lt.ne' (𝓯.1              (hsq p h))
  haveI : Fact p.Prime := ⟨hpp⟩
  simp only [uind]
  rw [← 𝕨                , 𝓸               , nsmul_eq_mul, mul_one]
  congr 1
  have hset : (fib p xb).filter IsUnit =
      (fib p xb).filter (fun y ↦ (𝒜         y : ZMod p) ≠ 0) := by
    refine 𝖁                   fun y hy ↦ ?_
    simp only [fib, 𝒩                , 𝒿              , true_and] at hy
    rw [isUnit_iff_split hp, hy]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxb, h⟩⟩
  rw [hset]
  have hinj : 𝓾         (fun y : ZMod N ↦ (𝒜         y : ZMod p))
      ↑((fib p xb).filter (fun y ↦ (𝒜         y : ZMod p) ≠ 0)) := by
    intro y hy y' hy' h
    have hy1 := 𝒩.1                 (𝒩.1                 (𝔯.1              hy)).1
    have hy2 := 𝒩.1                 (𝒩.1                 (𝔯.1              hy')).1
    exact eq_of_cast_eq hpp hpN hqsq h (by rw [hy1.2, hy2.2])
  rw [← 𝓋                          hinj]
  have himg : ((fib p xb).filter (fun y ↦ (𝒜         y : ZMod p) ≠ 0)).image
      (fun y : ZMod N ↦ (𝒜         y : ZMod p)) = 𝓏.erase           0 := by
    ext a
    simp only [𝓌               , 𝒩                , fib, 𝒿              , true_and,
      𝔨               , and_true]
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
    · intro ha
      obtain ⟨y, hy1, hy2⟩ := crt_exists hsq hp a xb
      exact ⟨y, ⟨hy2, by rw [hy1]; exact ha⟩, hy1⟩
  rw [himg, 𝔇                        (𝒿               _), 𝔪               , 𝖟        ]

/-- Fibre sum of `uind · (A(·+1) + A(1-·))`. -/
lemma fibre_sym {p : ℕ} (A : ZMod N → ℂ) (xb : ZMod (N / p)) (hp : p ∣ N) :
    ∑ y ∈ fib p xb, uind y * (A (y + 1) + A (1 - y)) =
      ∑ y ∈ fib p xb, uind y * A (y + 1) + ∑ y ∈ fib p (-xb), uind y * A (y + 1) := by
  have hdN : N / p ∣ N := 𝒦                  hp
  simp only [mul_add, 𝒯                     ]
  congr 1
  refine 𝕦                (fun y ↦ -y) (fun y ↦ -y) ?_ ?_ (fun y _ ↦ neg_neg y)
    (fun y _ ↦ neg_neg y) ?_
  · intro y hy
    simp only [fib, 𝒩                , 𝒿              , true_and] at hy ⊢
    rw [𝒽             hdN, hy]
  · intro y hy
    simp only [fib, 𝒩                , 𝒿              , true_and] at hy ⊢
    rw [𝒽             hdN, hy, neg_neg]
  · intro y _
    simp only [uind, IsUnit.neg_iff]
    congr 2; ring


/-! ## Natural-number versions, integrality, conclusion -/

noncomputable def indN (d : ℕ) (ρ x : ZMod N) : ℕ :=
  ∑ u ∈ range d, ((if ρ ^ u = x then 1 else 0) + (if -ρ ^ u = x then 1 else 0))

lemma ind_eq_indN (d : ℕ) (ρ x : ZMod N) : ind d ρ x = (indN d ρ x : ℂ) := by
  simp only [ind, indN]; push_cast; rfl

lemma ind_eq_zero_of_not_unit {ρ : ZMod N} (hρ : IsUnit ρ) (d : ℕ) {x : ZMod N}
    (hx : ¬ IsUnit x) : ind d ρ x = 0 := by
  simp only [ind]
  refine 𝒵                  fun u _ ↦ ?_
  rw [if_neg (fun h ↦ hx (by rw [← h]; exact hρ.pow u)),
    if_neg (fun h ↦ hx (by rw [← h]; exact (hρ.pow u).neg)), add_zero]

lemma ff_eq_zero_of_not_unit {ρ₁ ρ₂ : ZMod N} (h₁ : IsUnit ρ₁) (h₂ : IsUnit ρ₂) (d : ℕ)
    {x : ZMod N} (hx : ¬ IsUnit x) : ff d ρ₁ ρ₂ x = 0 := by
  rw [ff, ind_eq_zero_of_not_unit h₁ d hx, ind_eq_zero_of_not_unit h₂ d hx, sub_zero]

/-- From `ff(-ρ₂) = 0` to the conclusion. -/
theorem conclude {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : Odd d) (hd1 : 1 < d) (ho₁ : orderOf ρ₁ = d)
    (ho₂ : orderOf ρ₂ = d) (hN : 2 < N) (h : ff d ρ₁ ρ₂ (-ρ₂) = 0) : ∃ c : ℕ, ρ₁ ^ c = ρ₂ := by
  rw [ff, sub_eq_zero, ind_eq_indN, ind_eq_indN] at h
  have h1 : indN d ρ₁ (-ρ₂) = indN d ρ₂ (-ρ₂) := by exact_mod_cast h
  have h2 : 1 ≤ indN d ρ₂ (-ρ₂) := by
    unfold indN
    refine le_trans ?_ (𝕱                    (f := fun u ↦ (if ρ₂ ^ u = -ρ₂ then 1 else 0) +
      (if -ρ₂ ^ u = -ρ₂ then 1 else 0)) (fun _ _ ↦ 𝕀           _)
      (𝓔.2                hd1))
    simp
  rw [← h1] at h2
  have h3 : indN d ρ₁ (-ρ₂) ≠ 0 := by omega
  obtain ⟨u, hu, hne⟩ := 𝖂                                    h3
  by_cases ha : -ρ₁ ^ u = -ρ₂
  · exact ⟨u, neg_inj.1 ha⟩
  · by_cases hb : ρ₁ ^ u = -ρ₂
    · exfalso
      have hρ1d : ρ₁ ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
      have hneg : ρ₂ ^ d = -1 := by
        rw [show ρ₂ = -ρ₁ ^ u by rw [hb, neg_neg], hd.neg_pow, ← pow_mul, mul_comm, pow_mul,
          hρ1d, one_pow]
      have h4 : ρ₂ ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
      haveI : Fact (2 < N) := ⟨hN⟩
      exact 𝔡                   (hneg.symm.trans h4)
    · simp [ha, hb] at hne


/-! ## Lemma 3 with character input -/

lemma cast_goodMult {p q : ℕ} {t : ZMod N} (ht : GoodMult p t) (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hqp : q ≠ p) : (𝒜         t : ZMod q) = 1 := by
  obtain ⟨a, ha⟩ := ht.cong
  have hqN := 𝒞                           hq
  rw [ha, 𝓅             hqN, 𝒬             hqN, 𝒾             hqN, nn, 𝓀                 hqN,
    (𝒰                        _ _).2 (dvd_div_of_ne hq hp hqp), zero_mul, add_zero]

lemma cast_add_nn {p q : ℕ} (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (hqp : q ≠ p)
    (x y : ZMod N) : (𝒜         (x + nn N p * y) : ZMod q) = 𝒜         x := by
  have hqN := 𝒞                           hq
  rw [𝓅             hqN, 𝒾             hqN, nn, 𝓀                 hqN,
    (𝒰                        _ _).2 (dvd_div_of_ne hq hp hqp), zero_mul, add_zero]

/-- **Lemma 3, full form.** -/
theorem lemma3full (hsq : Squarefree N) (T R : Finset ℕ) (hTR : T ∪ R = N.primeFactors)
    (hdisj : Disjoint T R) (hne : T.Nonempty) (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p))
    (A : ZMod N → ℂ) (hA : ∀ p ∈ T, ∀ x, A (t p * x) = A x) (hAs : ∀ x, ¬ Cop T x → A x = 0)
    (horth : ∀ χ : DirichletCharacter ℂ N, (∀ p ∈ T, p ∣ χ.conductor) →
      ∑ x, (A (x + 1) + A (1 - x)) * χ x = 0) :
    ∀ y, (∀ q ∈ R, (𝒜         (y - 1) : ZMod q) ≠ 0) → A y = 0 := by
  classical
  have hT : T ⊆ N.primeFactors := hTR ▸ 𝓜                       
  have hR : R ⊆ N.primeFactors := hTR ▸ 𝕭                        
  have hTRne : ∀ p ∈ T, ∀ q ∈ R, q ≠ p := fun p hp q hq h ↦
    𝔗.1                    hdisj hp (h ▸ hq)
  obtain ⟨F, hFp, hFu⟩ := char_decomp T hT (fun x ↦ A (x + 1) + A (1 - x)) horth
  set Ind : ZMod N → ℂ := fun y ↦ if ∀ q ∈ R, (𝒜         y : ZMod q) ≠ 0 then 1 else 0 with hInd
  have hIndc : ∀ y y', (∀ q ∈ R, (𝒜         y : ZMod q) = 𝒜         y') → Ind y = Ind y' := by
    intro y y' h
    simp only [hInd]
    congr 1
    exact propext ⟨fun h1 q hq ↦ h q hq ▸ h1 q hq, fun h1 q hq ↦ (h q hq).symm ▸ h1 q hq⟩
  have hIndneg : ∀ y, Ind (-y) = Ind y := by
    intro y
    simp only [hInd]
    congr 1
    refine propext ⟨fun h1 q hq ↦ ?_, fun h1 q hq ↦ ?_⟩
    · have := h1 q hq
      rwa [𝒽             (𝒞                           (hR hq)), neg_ne_zero] at this
    · rw [𝒽             (𝒞                           (hR hq)), neg_ne_zero]; exact h1 q hq
  set A' : ZMod N → ℂ := fun y ↦ A y * Ind (y - 1) with hA'
  set B' : ZMod N → ℂ := fun y ↦ A' (-y) with hB'
  set F' : ℕ → ZMod N → ℂ := fun p x ↦ F p x * Ind x with hF'
  have hinvA : ∀ p ∈ T, ∀ x, A' (t p * x) = A' x := by
    intro p hp x
    simp only [hA']
    rw [hA p hp x]
    congr 1
    apply hIndc
    intro q hq
    have hqN := 𝒞                           (hR hq)
    rw [𝒸             hqN, 𝒸             hqN, 𝒾             hqN,
      cast_goodMult (ht p hp) (hT hp) (hR hq) (hTRne p hp q hq), one_mul]
  have hL := lemma3 hsq T hT hne t ht A' B' hinvA
    (fun p hp x ↦ by simp only [hB']; rw [← mul_neg, hinvA p hp])
    (fun x hx ↦ by simp only [hA']; rw [hAs x hx, zero_mul])
    (fun x hx ↦ by
      simp only [hB', hA']
      rw [hAs (-x) (fun h ↦ hx (by
        have := cop_neg hT h; rwa [neg_neg] at this)), zero_mul])
    F'
    (fun p hp x ↦ by
      simp only [hF']
      rw [hFp p hp x]
      congr 1
      apply hIndc
      intro q hq
      have := cast_add_nn (hT hp) (hR hq) (hTRne p hp q hq) x 1
      rwa [mul_one] at this)
    (fun x hx ↦ by
      simp only [hA', hB', hF']
      rw [show x + 1 - 1 = x by ring, show -(x - 1) - 1 = -x by ring, hIndneg,
        show -(x - 1) = 1 - x by ring, ← 𝒹             , ← add_mul]
      by_cases hx' : ∀ q ∈ R, (𝒜         x : ZMod q) ≠ 0
      · exact congrArg (· * _) (hFu x (isUnit_of_cast_ne_zero fun q hq ↦
          (𝓹.1                (hTR ▸ hq)).elim (hx q) (hx' q)))
      · simp only [hInd, if_neg hx', mul_zero])
  intro y hy
  simpa [hA', hInd, if_pos hy] using congrFun hL.1 y


/-! ## Helpers for the case analysis -/

lemma pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {d : ℕ} (hx : x ^ d = 1) (n : ℕ) :
    x ^ (n % d) = x ^ n := by
  conv_rhs => rw [← 𝔶               n d, pow_add, pow_mul, hx, one_pow, mul_one]

lemma prime_gt_two {q : ℕ} (hodd : Odd N) (hq : q ∈ N.primeFactors) : 2 < q := by
  have hqp := 𝒢                             hq
  have hqN := 𝒞                           hq
  have h2 : q ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hqN)
  have := hqp.two_le
  omega

lemma pf_dvd_of_all {c : ℕ} (hsq : Squarefree N) (hc : c ∣ N)
    (h : ∀ q ∈ N.primeFactors, q ∣ c) : c = N := by
  apply 𝔲                hc
  conv_lhs => rw [← 𝓂                                   hsq]
  exact 𝔎                      _ (fun a ha ↦ (𝒢                             ha).prime) h

lemma exists_not_dvd_conductor (hsq : Squarefree N) (χ : DirichletCharacter ℂ N)
    (hχ : ¬ χ.IsPrimitive) : ∃ q ∈ N.primeFactors, ¬ q ∣ χ.conductor := by
  by_contra h
  push_neg at h
  exact hχ (pf_dvd_of_all hsq χ.conductor_dvd_level h)

lemma sum_eq_sum_uind (c : ZMod N → ℂ) (χ : DirichletCharacter ℂ N) :
    ∑ x, c x * χ x = ∑ x, uind x * c x * χ x := by
  refine 𝒥                rfl fun x _ ↦ ?_
  by_cases hx : IsUnit x
  · simp [uind, hx]
  · simp [uind, hx, MulChar.map_nonunit _ hx]

/-- The fibre sum of `uind · ff(· + 1)` when the level-`N/p` counts agree. -/
lemma fibre_ff {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d) {ρ₁ ρ₂ : ZMod N} (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (hind : ∀ z, ind d (𝒜         ρ₂ : ZMod (N / p)) z = ind d (𝒜         ρ₁ : ZMod (N / p)) z)
    {xb : ZMod (N / p)} (hxb : IsUnit xb) :
    ∑ y ∈ fib p xb, uind y * ff d ρ₁ ρ₂ (y + 1) = Lc p d ρ₂ (xb + 1) - Lc p d ρ₁ (xb + 1) := by
  simp only [ff, mul_sub, 𝓁                     ]
  rw [fibre_ind hp hp2 hd hρ₁ hxb, fibre_ind hp hp2 hd hρ₂ hxb, hind]
  ring

lemma cc_eq (d : ℕ) (ρ₁ ρ₂ x : ZMod N) :
    cc d ρ₁ ρ₂ x = ff d ρ₁ ρ₂ (x + 1) + ff d ρ₁ ρ₂ (1 - x) := by
  rw [cc, ← ff_neg d ρ₁ ρ₂ (x - 1), neg_sub]

/-- Orthogonality of `cc` to characters factoring through `N/p`, when the counts agree. -/
lemma orth_cc_fibre {p : ℕ} [NeZero (N / p)] (hp : p ∈ N.primeFactors) (hp2 : 2 < p) {d : ℕ}
    (hd : Odd d) {ρ₁ ρ₂ : ZMod N} (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (hind : ∀ z, ind d (𝒜         ρ₂ : ZMod (N / p)) z = ind d (𝒜         ρ₁ : ZMod (N / p)) z)
    (hLc : ∀ z, Lc p d ρ₂ z = Lc p d ρ₁ z)
    (χ : DirichletCharacter ℂ N) (hχ : χ.conductor ∣ N / p) :
    ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 := by
  rw [sum_eq_sum_uind]
  have := orth_of_fibre hp (fun y ↦ uind y * cc d ρ₁ ρ₂ y)
    (fun y hy ↦ by simp [uind, hy]) ?_ χ hχ
  · simpa using this
  intro xb hxb
  simp only [cc_eq]
  rw [fibre_sym _ xb (𝒞                           hp), fibre_ff hp hp2 hd hρ₁ hρ₂ hind hxb,
    fibre_ff hp hp2 hd hρ₁ hρ₂ hind hxb.neg, hLc, hLc]
  ring


/-! ## Case: `T ≠ ∅`, every `q ∈ R` has the fibre identity -/

lemma neg_sub_one_cast_ne_zero (hodd : Odd N) {ρ : ZMod N} {d : ℕ} (hd : Odd d) (hρ : ρ ^ d = 1)
    {q : ℕ} (hq : q ∈ N.primeFactors) : (𝒜         (-ρ - 1) : ZMod q) ≠ 0 := by
  have hqN := 𝒞                           hq
  have hq2 := prime_gt_two hodd hq
  have hρq : (𝒜         ρ : ZMod q) ^ d = 1 := by
    rw [← 𝒪             hqN, hρ, 𝒬             hqN]
  rw [𝒸             hqN, 𝒽             hqN, 𝒬             hqN]
  intro h
  apply pow_ne_neg_one' hd hρq hq2 1
  rw [pow_one]
  linear_combination -h

theorem caseA (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂) (hρ₂ : ρ₂ ^ d = 1)
    (h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (T R : Finset ℕ) (hTR : T ∪ R = N.primeFactors) (hdisj : Disjoint T R) (hne : T.Nonempty)
    (t : ℕ → ZMod N) (ht : ∀ p ∈ T, GoodMult p (t p))
    (hinv₁ : ∀ p ∈ T, ∀ x, ind d ρ₁ (t p * x) = ind d ρ₁ x)
    (hinv₂ : ∀ p ∈ T, ∀ x, ind d ρ₂ (t p * x) = ind d ρ₂ x)
    (horthR : ∀ q ∈ R, ∀ χ : DirichletCharacter ℂ N, χ.conductor ∣ N / q →
      ∑ x, cc d ρ₁ ρ₂ x * χ x = 0) :
    ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
  have hT : T ⊆ N.primeFactors := hTR ▸ 𝓜                       
  refine lemma3full hsq T R hTR hdisj hne t ht (ff d ρ₁ ρ₂) ?_ ?_ ?_ (-ρ₂) ?_
  · intro p hp x; simp only [ff, hinv₁ p hp, hinv₂ p hp]
  · intro x hx
    apply ff_eq_zero_of_not_unit hu₁ hu₂
    intro hu; exact hx (fun q hq ↦ cast_ne_zero_of_isUnit (hT hq) hu)
  · intro χ hχ
    simp only [← cc_eq]
    by_cases hprim : χ.IsPrimitive
    · exact h2c χ hprim
    · obtain ⟨q, hq, hqc⟩ := exists_not_dvd_conductor hsq χ hprim
      have hqR : q ∈ R := by
        rw [← hTR, 𝓹               ] at hq
        rcases hq with hq | hq
        · exact absurd (hχ q hq) hqc
        · exact hq
      exact horthR q hqR χ (conductor_dvd_div hq hqc)
  · intro q hq
    exact neg_sub_one_cast_ne_zero hodd hd hρ₂ (hTR ▸ 𝔐                      T hq)


/-! ## Case: `R = {p}` (the correction term) -/

noncomputable def LcN (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : ℕ :=
  ∑ u ∈ range d, if (𝒜         ρ : ZMod (N / p)) ^ u = zb ∧ (𝒜         ρ : ZMod p) ^ u = 1
    then 1 else 0

lemma Lc_eq_LcN (p d : ℕ) (ρ : ZMod N) (zb : ZMod (N / p)) : Lc p d ρ zb = (LcN p d ρ zb : ℂ) := by
  simp only [Lc, LcN]; push_cast; rfl

lemma LcN_le_one {p d : ℕ} {ρ : ZMod N} (hσ : orderOf (𝒜         ρ : ZMod (N / p)) = d)
    (zb : ZMod (N / p)) : LcN p d ρ zb ≤ 1 := by
  classical
  unfold LcN
  rw [𝕪               ]
  apply 𝖊.2                 
  intro a ha b hb
  simp only [𝒩                , 𝓔               ] at ha hb
  apply pow_injOn_Iio_orderOf (x := (𝒜         ρ : ZMod (N / p)))
  · rw [hσ]; exact ha.1
  · rw [hσ]; exact hb.1
  · simp only; rw [ha.2.1, hb.2.1]

lemma Lc_eq_zero_of_not_unit {p d : ℕ} (hpN : p ∣ N) {ρ : ZMod N} (hu : IsUnit ρ)
    {zb : ZMod (N / p)} (hz : ¬ IsUnit zb) : Lc p d ρ zb = 0 := by
  simp only [Lc]
  refine 𝒵                  fun u _ ↦ ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  apply hz
  rw [← h]
  exact (isUnit_cast_of_isUnit (𝒦                  hpN) hu).pow u

lemma Lc_mul_pow {p : ℕ} (hp : p ∈ N.primeFactors) {ρ : ZMod N} {d : ℕ} (hd : 0 < d)
    (hσ : orderOf (𝒜         ρ : ZMod (N / p)) = d) (hρ : ρ ^ d = 1) {j : ℕ}
    (hj : (𝒜         ρ : ZMod p) ^ j = 1) (z : ZMod (N / p)) :
    Lc p d ρ ((𝒜         ρ : ZMod (N / p)) ^ j * z) = Lc p d ρ z := by
  have hpN := 𝒞                           hp
  simp only [Lc]
  set σ : ZMod (N / p) := 𝒜         ρ with hσdef
  set τ : ZMod p := 𝒜         ρ with hτdef
  have hτ : τ ^ d = 1 := by rw [hτdef, ← 𝒪             hpN, hρ, 𝒬             hpN]
  have hσu : IsUnit σ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, by rw [← hσ, pow_orderOf_eq_one]⟩).isUnit
  conv_lhs => rw [← sum_range_add_mod (d := d) j]
  refine 𝒥                rfl fun u _ ↦ ?_
  rw [pow_mod_ord hσ, pow_mod_of_pow_eq_one hτ, pow_add, pow_add, hj, mul_one]
  have h1 : (σ ^ u * σ ^ j = σ ^ j * z) ↔ (σ ^ u = z) := by
    rw [mul_comm (σ ^ u)]; exact (hσu.pow j).mul_right_inj
  simp only [h1]


theorem caseB (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂) (hρ₁ : ρ₁ ^ d = 1) (hρ₂ : ρ₂ ^ d = 1)
    (h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (T : Finset ℕ) {p : ℕ} (hTR : T ∪ {p} = N.primeFactors) (hdisj : Disjoint T {p})
    (hne : T.Nonempty) (t : ℕ → ZMod N) (ht : ∀ q ∈ T, GoodMult q (t q))
    (hinv₁ : ∀ q ∈ T, ∀ x, ind d ρ₁ (t q * x) = ind d ρ₁ x)
    (hinv₂ : ∀ q ∈ T, ∀ x, ind d ρ₂ (t q * x) = ind d ρ₂ x)
    (htpow : ∀ q ∈ T, ∃ j₁ j₂ : ℕ, t q = ρ₁ ^ j₁ ∧ t q = ρ₂ ^ j₂)
    [NeZero (N / p)]
    (hσ₁ : orderOf (𝒜         ρ₁ : ZMod (N / p)) = d) (hσ₂ : orderOf (𝒜         ρ₂ : ZMod (N / p)) = d)
    (hind : ∀ z, ind d (𝒜         ρ₂ : ZMod (N / p)) z = ind d (𝒜         ρ₁ : ZMod (N / p)) z) :
    ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
  classical
  have hp : p ∈ N.primeFactors := hTR ▸ 𝔐                      T (𝓚                         p)
  have hT : T ⊆ N.primeFactors := hTR ▸ 𝓜                       
  have hpN := 𝒞                           hp
  have hdN : N / p ∣ N := 𝒦                  hpN
  have hp2 := prime_gt_two hodd hp
  have hqp : ∀ q ∈ T, q ≠ p := fun q hq h ↦
    𝔗.1                    hdisj hq (by rw [h]; exact 𝓚                         p)
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : p ≠ 1)
  set Λ : ZMod (N / p) → ℂ := fun z ↦ Lc p d ρ₂ z - Lc p d ρ₁ z with hΛ
  set lam : ZMod N → ℂ := fun y ↦ Λ (𝒜         y : ZMod (N / p)) / ((p : ℂ) - 1) with hlam
  set A : ZMod N → ℂ := fun y ↦ ff d ρ₁ ρ₂ y - lam y with hA
  have hlamper : ∀ (k y : ZMod N),
      (𝒜         (k + nn N p * y) : ZMod (N / p)) = 𝒜         k := by
    intro k y
    rw [𝓅             hdN, 𝒾             hdN, nn, 𝓀                 hdN, 𝓷                ,
      zero_mul, add_zero]
  have key := lemma3full hsq T {p} hTR hdisj hne t ht A ?_ ?_ ?_ (-ρ₂) ?_
  · -- integrality
    simp only [hA, hlam, hΛ, sub_eq_zero] at key
    rw [ff, ind_eq_indN, ind_eq_indN, Lc_eq_LcN, Lc_eq_LcN, eq_div_iff hp1] at key
    have hl₁ := LcN_le_one hσ₁ (𝒜         (-ρ₂) : ZMod (N / p))
    have hl₂ := LcN_le_one hσ₂ (𝒜         (-ρ₂) : ZMod (N / p))
    have hz : ((indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂)) * ((p : ℤ) - 1)
        = (LcN p d ρ₂ (𝒜         (-ρ₂)) : ℤ) - LcN p d ρ₁ (𝒜         (-ρ₂)) := by
      exact_mod_cast key
    have hz2 : (indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂) = 0 := by
      have hp3 : (2 : ℤ) ≤ (p : ℤ) - 1 := by omega
      rcases lt_trichotomy ((indN d ρ₁ (-ρ₂) : ℤ) - indN d ρ₂ (-ρ₂)) 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [ff, ind_eq_indN, ind_eq_indN, sub_eq_zero]
    exact_mod_cast (sub_eq_zero.1 hz2)
  · -- invariance
    intro q hq x
    simp only [hA, hlam, hΛ, ff, hinv₁ q hq, hinv₂ q hq]
    obtain ⟨j₁, j₂, h₁, h₂⟩ := htpow q hq
    have hcp : (𝒜         (t q) : ZMod p) = 1 :=
      cast_goodMult (ht q hq) (hT hq) hp (hqp q hq).symm
    have e₁ : (𝒜         ρ₁ : ZMod p) ^ j₁ = 1 := by
      rw [← 𝒪             hpN, ← h₁, hcp]
    have e₂ : (𝒜         ρ₂ : ZMod p) ^ j₂ = 1 := by
      rw [← 𝒪             hpN, ← h₂, hcp]
    have c₁ : (𝒜         (t q * x) : ZMod (N / p)) = (𝒜         ρ₁ : ZMod (N / p)) ^ j₁ * 𝒜         x := by
      rw [𝒾             hdN, h₁, 𝒪             hdN]
    have c₂ : (𝒜         (t q * x) : ZMod (N / p)) = (𝒜         ρ₂ : ZMod (N / p)) ^ j₂ * 𝒜         x := by
      rw [𝒾             hdN, h₂, 𝒪             hdN]
    have hL₁ : Lc p d ρ₁ (𝒜         (t q * x)) = Lc p d ρ₁ (𝒜         x) := by
      rw [c₁, Lc_mul_pow hp hd.pos hσ₁ hρ₁ e₁]
    have hL₂ : Lc p d ρ₂ (𝒜         (t q * x)) = Lc p d ρ₂ (𝒜         x) := by
      rw [c₂, Lc_mul_pow hp hd.pos hσ₂ hρ₂ e₂]
    rw [hL₁, hL₂]
  · -- support
    intro x hx
    have hxu : ¬ IsUnit x := fun hu ↦ hx (fun q hq ↦ cast_ne_zero_of_isUnit (hT hq) hu)
    simp only [hA, hlam, hΛ, ff_eq_zero_of_not_unit hu₁ hu₂ d hxu, zero_sub, neg_eq_zero,
      div_eq_zero_iff, hp1, or_false]
    have hzb : ¬ IsUnit (𝒜         x : ZMod (N / p)) := by
      intro hzu
      apply hx
      intro q hq
      have hqn : q ∣ N / p := dvd_div_of_ne (hT hq) hp (hqp q hq)
      have hq' : q ∈ (N / p).primeFactors := 𝓗.2                   
        ⟨𝒢                             (hT hq), hqn, NeZero.ne _⟩
      have := cast_ne_zero_of_isUnit hq' hzu
      rwa [cast_cast_eq hqn hdN] at this
    rw [Lc_eq_zero_of_not_unit hpN hu₂ hzb, Lc_eq_zero_of_not_unit hpN hu₁ hzb, sub_zero]
  · -- orthogonality
    intro χ hχ
    by_cases hpc : p ∣ χ.conductor
    · have hprim : χ.IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def]
        apply pf_dvd_of_all hsq χ.conductor_dvd_level
        intro q hq
        rw [← hTR, 𝓹               , 𝓬                   ] at hq
        rcases hq with hq | rfl
        · exact hχ q hq
        · exact hpc
      have hsplit : ∀ x, (A (x + 1) + A (1 - x)) * χ x =
          cc d ρ₁ ρ₂ x * χ x - (lam (x + 1) + lam (1 - x)) * χ x := by
        intro x; simp only [hA, cc_eq]; ring
      simp only [hsplit, 𝓁                     , h2c χ hprim, zero_sub, neg_eq_zero]
      refine orth_of_periodic hsq hp (fun x ↦ lam (x + 1) + lam (1 - x)) ?_ χ hpc
      intro k y
      simp only [hlam]
      rw [show k + nn N p * y + 1 = (k + 1) + nn N p * y by ring,
        show 1 - (k + nn N p * y) = (1 - k) + nn N p * (-y) by ring, hlamper, hlamper]
    · have hcd := conductor_dvd_div hp hpc
      rw [sum_eq_sum_uind]
      have := orth_of_fibre hp (fun y ↦ uind y * (A (y + 1) + A (1 - y)))
        (fun y hy ↦ by simp [uind, hy]) ?_ χ hcd
      · simpa using this
      intro xb hxb
      have hFS : ∀ zb : ZMod (N / p), IsUnit zb → ∑ y ∈ fib p zb, uind y * A (y + 1) = 0 := by
        intro zb hzb
        simp only [hA, mul_sub, 𝓁                     ]
        rw [fibre_ff hp hp2 hd hρ₁ hρ₂ hind hzb]
        have hl : ∀ y ∈ fib p zb, uind y * lam (y + 1) = uind y * (Λ (zb + 1) / ((p : ℂ) - 1)) := by
          intro y hy
          simp only [fib, 𝒩                , 𝒿              , true_and] at hy
          simp only [hlam]
          rw [𝓅             hdN, 𝒬             hdN, hy]
        rw [𝒥                rfl hl, ← 𝒹             , sum_uind_fib hsq hp hzb]
        simp only [hΛ]
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        field_simp
        ring
      rw [fibre_sym _ xb hpN, hFS xb hxb, hFS (-xb) hxb.neg, add_zero]
  · intro q hq
    rw [𝓬                   ] at hq
    subst hq
    exact neg_sub_one_cast_ne_zero hodd hd hρ₂ hp


/-! ## Case: two primes, `T = ∅` -/

lemma e_add_e_neg_ne_zero (hodd : Odd N) (k : ZMod N) : stdAddChar k + stdAddChar (-k) ≠ 0 := by
  intro h
  have h1 : stdAddChar k * stdAddChar k = -1 := by
    have : stdAddChar k * (stdAddChar k + stdAddChar (-k)) = 0 := by rw [h, mul_zero]
    rw [mul_add, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one] at this
    rw [← AddChar.map_add_eq_mul]; linear_combination this
  have h2 : stdAddChar (4 * k) = 1 := by
    rw [show 4 * k = (k + k) + (k + k) by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h1]
    norm_num
  rw [e_eq_one_iff] at h2
  have h4 : IsUnit (4 : ZMod N) := by
    have := (𝓦                       4 N).2 ((Nat.coprime_two_left.2 hodd).pow_left 2)
    simpa using this
  have hk : k = 0 := (h4.mul_right_eq_zero).1 h2
  rw [hk, neg_zero, AddChar.map_zero_eq_one] at h
  norm_num at h

/-- If `ρ` has order `d` modulo `q` and `q ∣ x`, then `ind d ρ (x + 1)` only sees `x = 0`. -/
lemma ind_add_one_of_dvd {ρ : ZMod N} {d : ℕ} (hd : Odd d) {q : ℕ} (hq : q ∈ N.primeFactors)
    (hq2 : 2 < q) (hoq : orderOf (𝒜         ρ : ZMod q) = d) {x : ZMod N}
    (hx : (𝒜         x : ZMod q) = 0) :
    ind d ρ (x + 1) = ∑ u ∈ range d, if u = 0 ∧ x = 0 then 1 else 0 := by
  have hqN := 𝒞                           hq
  have hρq : (𝒜         ρ : ZMod q) ^ d = 1 := by rw [← hoq, pow_orderOf_eq_one]
  simp only [ind]
  refine 𝒥                rfl fun u hu ↦ ?_
  rw [𝓔               ] at hu
  have hneg : ¬ (-ρ ^ u = x + 1) := by
    intro h
    have := congrArg (fun y : ZMod N ↦ (𝒜         y : ZMod q)) h
    simp only [𝒽             hqN, 𝒪             hqN, 𝓅             hqN, hx, 𝒬             hqN,
      zero_add] at this
    exact pow_ne_neg_one' hd hρq hq2 u (by rw [← neg_neg ((𝒜         ρ : ZMod q) ^ u), this])
  rw [if_neg hneg, add_zero]
  by_cases hpos : ρ ^ u = x + 1
  · have := congrArg (fun y : ZMod N ↦ (𝒜         y : ZMod q)) hpos
    simp only [𝒪             hqN, 𝓅             hqN, hx, 𝒬             hqN, zero_add] at this
    have hdu : d ∣ u := hoq ▸ orderOf_dvd_of_pow_eq_one this
    have hu0 : u = 0 := 𝓐                        hdu hu
    subst hu0
    rw [pow_zero] at hpos
    have hx0 : x = 0 := by linear_combination -hpos
    simp [hx0]
  · rw [if_neg hpos, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hpos (by simp)

theorem caseC (hsq : Squarefree N) (hodd : Odd N) {d : ℕ} (hd : Odd d)
    {ρ₁ ρ₂ : ZMod N} (hu₁ : IsUnit ρ₁) (hu₂ : IsUnit ρ₂)
    (horth : ∀ χ : DirichletCharacter ℂ N, ∑ x, cc d ρ₁ ρ₂ x * χ x = 0)
    (hoq : ∀ q ∈ N.primeFactors, orderOf (𝒜         ρ₁ : ZMod q) = d ∧
      orderOf (𝒜         ρ₂ : ZMod q) = d) :
    ff d ρ₁ ρ₂ = 0 := by
  obtain ⟨F, -, hFu⟩ := char_decomp ∅ (𝖅                   _) (cc d ρ₁ ρ₂)
    (fun χ _ ↦ horth χ)
  have hffnu : ∀ x, ¬ IsUnit x → ff d ρ₁ ρ₂ (x + 1) = 0 := by
    intro x hx
    have : ∃ q ∈ N.primeFactors, (𝒜         x : ZMod q) = 0 := by
      by_contra h; push_neg at h; exact hx (isUnit_of_cast_ne_zero h)
    obtain ⟨q, hq, hxq⟩ := this
    rw [ff, ind_add_one_of_dvd hd hq (prime_gt_two hodd hq) (hoq q hq).1 hxq,
      ind_add_one_of_dvd hd hq (prime_gt_two hodd hq) (hoq q hq).2 hxq, sub_self]
  have hcc : ∀ x, cc d ρ₁ ρ₂ x = 0 := by
    intro x
    by_cases hx : IsUnit x
    · rw [hFu x hx, 𝔧               ]
    · rw [cc_eq, hffnu x hx, show (1 : ZMod N) - x = -x + 1 by ring,
        hffnu (-x) (fun h ↦ hx (by simpa using h.neg)), add_zero]
  have hG : GoodPrimes N ∅ := fun p hp ↦ absurd hp (𝔙                   p)
  refine eq_zero_of_dft_cop hG _ (fun x hx ↦ absurd (fun p hp ↦ absurd hp
    (𝔙                   p)) hx) fun k _ ↦ ?_
  have h1 : ∑ x, cc d ρ₁ ρ₂ x * stdAddChar (k * x) = (stdAddChar (-k) + stdAddChar k) * fc (ff d ρ₁ ρ₂) k := by
    simp only [cc, add_mul, 𝒯                     , fc_shift_add, fc_shift_sub]
  simp only [hcc, zero_mul, 𝔑                    ] at h1
  have h2 := e_add_e_neg_ne_zero hodd k
  rw [add_comm] at h2
  have := (mul_eq_zero.1 h1.symm).resolve_left h2
  simpa [fc] using this

/-! ## The prime case -/

theorem prime_case (hp : N.Prime) {ρ₁ ρ₂ : ZMod N} {d : ℕ} (hd : 0 < d) (ho₁ : orderOf ρ₁ = d)
    (hρ₂ : ρ₂ ^ d = 1) : ∃ c : ℕ, ρ₁ ^ c = ρ₂ := by
  classical
  haveI : Fact N.Prime := ⟨hp⟩
  set S := (range d).image (fun u ↦ ρ₁ ^ u) with hS
  have hsub : S ⊆ 𝒴                         d (1 : ZMod N) := by
    intro y hy
    obtain ⟨u, -, rfl⟩ := 𝓌.1                hy
    rw [𝓆                             hd, ← pow_mul, mul_comm, pow_mul, ← ho₁,
      pow_orderOf_eq_one, one_pow]
  have hinj : 𝓾         (fun u ↦ ρ₁ ^ u) ↑(range d) := by
    intro u hu v hv h
    simp only [𝔩               ] at hu hv
    exact pow_injOn_Iio_orderOf (by rw [ho₁]; exact hu) (by rw [ho₁]; exact hv) h
  have hcard : (𝒴                         d (1 : ZMod N)).card ≤ S.card := by
    rw [hS, 𝓋                          hinj, 𝓳                ]
    exact card_nthRootsFinset_le d 1
  have hSeq := 𝓇                              hsub hcard
  have hmem : ρ₂ ∈ 𝒴                         d (1 : ZMod N) :=
    (𝓆                             hd 1).2 hρ₂
  rw [← hSeq] at hmem
  obtain ⟨u, -, hu⟩ := 𝓌.1                hmem
  exact ⟨u, hu⟩


/-! ## The composite step -/

lemma two_le_card_pf (hsq : Squarefree N) (hN1 : N ≠ 1) (hNp : ¬ N.Prime) :
    2 ≤ N.primeFactors.card := by
  have hprod := 𝓂                                   hsq
  by_contra h
  obtain ⟨p, hp⟩ := 𝖉.1                                       (by omega : N.primeFactors.card ≤ 1)
  rcases 𝕮.1                           hp with h0 | h0 <;> rw [h0] at hprod
  · exact hN1 (by simpa using hprod.symm)
  · exact hNp (by rw [← hprod, 𝕲                    ]
                  exact 𝒢                             (h0 ▸ 𝓚                         p))

lemma cast_pow_down {q k : ℕ} (hqk : q ∣ N / k) (hkN : N / k ∣ N) {ρ₁ ρ₂ : ZMod N} {c : ℕ}
    (hc : (𝒜         ρ₁ : ZMod (N / k)) ^ c = 𝒜         ρ₂) :
    (𝒜         ρ₁ : ZMod q) ^ c = 𝒜         ρ₂ := by
  have := congrArg (fun y : ZMod (N / k) ↦ (𝒜         y : ZMod q)) hc
  simp only [𝒪             hqk] at this
  rwa [cast_cast_eq hqk hkN, cast_cast_eq hqk hkN] at this

theorem step (hsq : Squarefree N) (hN2 : 2 < N) (hodd : Odd N) (hNp : ¬ N.Prime) {d : ℕ}
    (hd : Odd d) (hd1 : 1 < d) {r₁ r₂ : ℤ} (ho₁ : orderOf (r₁ : ZMod N) = d)
    (ho₂ : orderOf (r₂ : ZMod N) = d) (h : Hyp N d r₁ r₂)
    (IH : ∀ q ∈ N.primeFactors, orderOf (r₁ : ZMod (N / q)) = d → orderOf (r₂ : ZMod (N / q)) = d →
      ∃ c : ℕ, (r₁ : ZMod (N / q)) ^ c = r₂) :
    ∃ c : ℕ, (r₁ : ZMod N) ^ c = r₂ := by
  classical
  simp +contextual only [← 𝔬                 (𝒦                  (𝒞                           _))] at IH
  set ρ₁ : ZMod N := ((r₁ : ℤ) : ZMod N) with hρ₁def
  set ρ₂ : ZMod N := ((r₂ : ℤ) : ZMod N) with hρ₂def
  have hρ₁ : ρ₁ ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
  have hρ₂ : ρ₂ ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
  have hu₁ : IsUnit ρ₁ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hρ₁⟩).isUnit
  have hu₂ : IsUnit ρ₂ := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd.pos, hρ₂⟩).isUnit
  have h2c : ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 :=
    fun χ hχ ↦ lemma2c hd h hN2 ho₁ ho₂ χ hχ
  have hNeZ : ∀ q ∈ N.primeFactors, NeZero (N / q) := fun q hq ↦
    ⟨(𝔛                     (𝒦                  (𝒞                           hq)) (by omega)).ne'⟩
  have he : ∀ q ∈ N.primeFactors, orderOf (𝒜         ρ₂ : ZMod (N / q)) =
      orderOf (𝒜         ρ₁ : ZMod (N / q)) := fun q hq ↦
    (orderOf_cast_eq hsq hN2 hNp hodd hd h ho₁ ho₂ hq).symm
  set T := N.primeFactors.filter (fun q ↦ orderOf (𝒜         ρ₁ : ZMod (N / q)) < d) with hT
  set R := N.primeFactors.filter (fun q ↦ ¬ orderOf (𝒜         ρ₁ : ZMod (N / q)) < d) with hR
  have hTR : T ∪ R = N.primeFactors := 𝕿                                 _ _
  have hRsub : R ⊆ N.primeFactors := 𝖀                    _ _
  have hRord : ∀ q ∈ R, orderOf (𝒜         ρ₁ : ZMod (N / q)) = d ∧
      orderOf (𝒜         ρ₂ : ZMod (N / q)) = d := by
    intro q hq
    rw [hR, 𝒩                ] at hq
    have h1 : orderOf (𝒜         ρ₁ : ZMod (N / q)) = d :=
      le_antisymm (𝓖             hd.pos (orderOf_dvd_of_pow_eq_one (by
        rw [← 𝒪             (𝒦                  (𝒞                           hq.1)), hρ₁,
          𝒬             (𝒦                  (𝒞                           hq.1))]))) (not_lt.1 hq.2)
    exact ⟨h1, (he q hq.1).trans h1⟩
  have hIH : ∀ q ∈ R, ∃ c : ℕ, (𝒜         ρ₁ : ZMod (N / q)) ^ c = 𝒜         ρ₂ :=
    fun q hq ↦ IH q (hRsub hq) (hRord q hq).1 (hRord q hq).2
  have hind : ∀ q ∈ R, ∀ z, ind d (𝒜         ρ₂ : ZMod (N / q)) z =
      ind d (𝒜         ρ₁ : ZMod (N / q)) z := by
    intro q hq z
    haveI := hNeZ q (hRsub hq)
    obtain ⟨c, hc⟩ := hIH q hq
    exact ind_eq_of_pow hd.pos (hRord q hq).1 (hRord q hq).2 hc z
  have horthR : ∀ q ∈ R, (∃ k ∈ R, k ≠ q) → ∀ χ : DirichletCharacter ℂ N,
      χ.conductor ∣ N / q → ∑ x, cc d ρ₁ ρ₂ x * χ x = 0 := by
    intro q hq ⟨k, hk, hkq⟩ χ hχ
    have hq' := hRsub hq
    have hk' := hRsub hk
    haveI := hNeZ q hq'
    obtain ⟨c, hc⟩ := hIH k hk
    have hcq : (𝒜         ρ₁ : ZMod q) ^ c = 𝒜         ρ₂ :=
      cast_pow_down (dvd_div_of_ne hq' hk' hkq.symm) (𝒦                  (𝒞                           hk')) hc
    have hρq : (𝒜         ρ₁ : ZMod q) ^ d = 1 := by
      rw [← 𝒪             (𝒞                           hq'), hρ₁, 𝒬             (𝒞                           hq')]
    have hop : orderOf (𝒜         ρ₁ : ZMod q) = orderOf (𝒜         ρ₂ : ZMod q) := by
      rw [← hcq, 𝕁                       ((coprime_of_orderOf_pow hd.pos (hRord k hk).1
        (by rw [hc]; exact (hRord k hk).2)).symm.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hρq))]
    obtain ⟨c', hc'⟩ := hIH q hq
    exact orth_cc_fibre hq' (prime_gt_two hodd hq') hd hρ₁ hρ₂ (hind q hq)
      (Lc_eq_of_pow hq' hd.pos (hRord q hq).1 (hRord q hq).2 hc' hρ₁ hop) χ hχ
  have hother : 2 ≤ R.card → ∀ q ∈ R, ∃ k ∈ R, k ≠ q := fun h2 q hq ↦ by
    obtain ⟨k, hk⟩ := 𝓽.1               (by rw [𝔇                        hq]; omega : 0 < (R.erase q).card)
    exact ⟨k, 𝓣                       hk, 𝕹                      hk⟩
  have hff : ff d ρ₁ ρ₂ (-ρ₂) = 0 := by
    by_cases hTe : T = ∅
    · have hReq : R = N.primeFactors := by rw [← hTR, hTe, 𝖄                 ]
      have hcard := two_le_card_pf hsq (by omega) hNp
      have hoth := hother (hReq ▸ hcard)
      by_cases h3 : 3 ≤ N.primeFactors.card
      · obtain ⟨K, hK⟩ := lemma4 hsq hd.pos ho₁ (fun a ha b hb ↦ by
          have hc1 := 𝓻                              (s := N.primeFactors) (a := a)
          have hc2 := 𝓻                              (s := N.primeFactors.erase a) (a := b)
          obtain ⟨j, hj⟩ := 𝓽.1               (by omega : 0 < ((N.primeFactors.erase a).erase b).card)
          simp only [𝔨               ] at hj
          obtain ⟨c, hc⟩ := hIH j (hReq ▸ hj.2.2)
          have hjN := 𝒦                  (𝒞                           hj.2.2)
          exact ⟨c, cast_pow_down (dvd_div_of_ne ha hj.2.2 (Ne.symm hj.2.1)) hjN hc,
            cast_pow_down (dvd_div_of_ne hb hj.2.2 (Ne.symm hj.1)) hjN hc⟩)
        rw [ff, ind_eq_of_pow hd.pos ho₁ ho₂ hK, sub_self]
      · refine congrFun (caseC hsq hodd hd hu₁ hu₂ (fun χ ↦ ?_) fun q hq ↦ ?_) _
        · by_cases hprim : χ.IsPrimitive
          · exact h2c χ hprim
          obtain ⟨q, hq, hqc⟩ := exists_not_dvd_conductor hsq χ hprim
          exact horthR q (hReq ▸ hq) (hoth q (hReq ▸ hq)) χ (conductor_dvd_div hq hqc)
        obtain ⟨k, hk, hkq⟩ := hoth q (hReq ▸ hq)
        have hk' := hRsub hk
        have e : N / k = q := 𝔊                         (Nat.pos_of_mem_primeFactors hk') (by
          rw [← 𝓂                                   hsq, ← (𝓇                             
            (by simp [𝕾                       , hq, hk']) (by rw [𝖇                hkq.symm]; omega) :
              {q, k} = N.primeFactors), 𝕴                hkq.symm])
        subst e
        exact hRord k hk
    · obtain ⟨q₀, hq₀⟩ := 𝕸.2                            hTe
      have hkern : ∀ q ∈ T, (∃ j, ρ₂ ^ j = ρ₁ ^ orderOf (𝒜         ρ₁ : ZMod (N / q))) ∧
          GoodMult q (ρ₁ ^ orderOf (𝒜         ρ₁ : ZMod (N / q))) := by
        intro q hq
        rw [hT, 𝒩                ] at hq
        exact common_kernel_elt hsq hd ho₁ ho₂ hu₁ hq.1 (he q hq.1).symm hq.2
      have hinv₂ : ∀ q ∈ T, ∀ x, ind d ρ₂ (ρ₁ ^ orderOf (𝒜         ρ₁ : ZMod (N / q)) * x) = ind d ρ₂ x := by
        intro q hq x
        obtain ⟨j, hj⟩ := (hkern q hq).1
        rw [← hj]; exact ind_mul_pow ho₂ hu₂ j x
      by_cases hR2 : ∀ q ∈ R, ∃ k ∈ R, k ≠ q
      · exact caseA hsq hodd hd hu₁ hu₂ hρ₂ h2c T R hTR (𝓲                                 _ _ _)
          ⟨q₀, hq₀⟩ _ (fun q hq ↦ (hkern q hq).2) (fun q _ x ↦ ind_mul_pow ho₁ hu₁ _ x) hinv₂
          (fun q hq ↦ horthR q hq (hR2 q hq))
      · push_neg at hR2
        obtain ⟨p, hp, hpk⟩ := hR2
        have hReq : R = {p} := by
          ext k; rw [𝓬                   ]
          exact ⟨fun hk ↦ by_contra fun h ↦ absurd (hpk k hk) h, fun h ↦ h ▸ hp⟩
        have hdisj := 𝓲                                 N.primeFactors N.primeFactors (fun q ↦ orderOf (𝒜         ρ₁ : ZMod (N / q)) < d)
        rw [← hT, ← hR, hReq] at hdisj
        rw [hReq] at hTR
        haveI := hNeZ p (hRsub hp)
        refine caseB hsq hodd hd hu₁ hu₂ hρ₁ hρ₂ h2c T hTR hdisj ⟨q₀, hq₀⟩ _ (fun q hq ↦ (hkern q hq).2)
          (fun q _ x ↦ ind_mul_pow ho₁ hu₁ _ x) hinv₂ ?_ (hRord p hp).1 (hRord p hp).2 (hind p hp)
        intro q hq
        obtain ⟨j, hj⟩ := (hkern q hq).1
        exact ⟨_, j, rfl, hj.symm⟩
  exact conclude hd hd1 ho₁ ho₂ hN2 hff

end MO503314

/-! ## The induction on squarefree moduli -/

namespace MO503314

lemma odd_of_gcd {N : ℕ} [NeZero N] {d : ℕ} (hd : 0 < d) {r : ℤ} (ho : orderOf (r : ZMod N) = d)
    (hg : Int.gcd (r - 1) N = 1) : Odd N := by
  by_contra h
  have f := 𝓍            (Nat.not_odd_iff_even.1 h).two_dvd (ZMod 2)
  have h1 := ((isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, by rw [← ho, pow_orderOf_eq_one]⟩).isUnit).map f
  have h2 := ((𝖛                                 (r - 1) N).2
    (Int.isCoprime_iff_gcd_eq_one.2 (by rwa [Int.gcd_comm]))).map f
  simp only [map_intCast, Int.cast_sub, Int.cast_one, map_sub, map_one, isUnit_iff_ne_zero] at h1 h2
  revert h1 h2; generalize (r : ZMod 2) = x; revert x; decide

theorem core : ∀ N : ℕ, Squarefree N → 0 < N → ∀ {d : ℕ}, Odd d → ∀ {r₁ r₂ : ℤ},
    orderOf (r₁ : ZMod N) = d → orderOf (r₂ : ZMod N) = d → Int.gcd (r₁ - 1) N = 1 →
    Hyp N d r₁ r₂ → ∃ c : ℕ, (r₁ : ZMod N) ^ c = r₂ := by
  intro N
  induction N using 𝔒                       with
  | _ N ih =>
    intro hsq hN0 d hd r₁ r₂ ho₁ ho₂ hg h
    haveI : NeZero N := ⟨hN0.ne'⟩
    by_cases hN1 : N = 1
    · subst hN1; exact ⟨0, Subsingleton.elim _ _⟩
    by_cases hd1 : d = 1
    · subst hd1; exact ⟨0, by rw [pow_zero, orderOf_eq_one_iff.1 ho₂]⟩
    have hodd := odd_of_gcd hd.pos ho₁ hg
    by_cases hNp : N.Prime
    · exact prime_case hNp hd.pos ho₁ (by rw [← ho₂, pow_orderOf_eq_one])
    refine step hsq (by obtain ⟨k, hk⟩ := hodd; omega) hodd hNp hd (by have := hd.pos; omega)
      ho₁ ho₂ h fun q hq hq₁ hq₂ ↦ ?_
    have hdN : N / q ∣ N := 𝒦                  (𝒞                           hq)
    exact ih (N / q) (Nat.div_lt_self hN0 (𝒢                             hq).one_lt)
      (hsq.squarefree_of_dvd hdN) (𝔛                     hdN hN0) hd hq₁ hq₂
      (𝓒                             hdN hg) (h.descend hdN hN0)

/-! ## Reduction to the radical -/

lemma unipotent_torsion {m m₀ d : ℕ} [NeZero m] (hm₀ : m₀ ∣ m) (hrad : m ∣ m₀ ^ m)
    (hcop : Nat.Coprime m d) {w : ZMod m} (hw : (𝒜         w : ZMod m₀) = 1) (hwd : w ^ d = 1) :
    w = 1 := by
  set y := w - 1 with hy
  have hy0 : (𝒜         y : ZMod m₀) = 0 := by
    rw [hy, 𝒸             hm₀, hw, 𝒬             hm₀, sub_self]
  rw [cast_eq_zero_iff_dvd_val] at hy0
  obtain ⟨z, hz⟩ := hy0
  have hyz : y = (m₀ : ZMod m) * (z : ZMod m) := by
    rw [← 𝓓           , ← hz, 𝓃                    ]
  have hnil : IsNilpotent y := by
    refine ⟨m, ?_⟩
    rw [hyz, mul_pow, ← 𝔹           , (𝒰                        _ _).2 hrad, zero_mul]
  have hw' : w = 1 + y := by rw [hy]; ring
  -- geometric sums
  have hgeom : (∑ i ∈ range d, w ^ i) * y = 0 := by
    rw [hy, geom_sum_mul, hwd, sub_self]
  have hS : ∃ Q, ∑ i ∈ range d, w ^ i = (d : ZMod m) + y * Q := by
    refine ⟨∑ i ∈ range d, ∑ j ∈ range i, w ^ j, ?_⟩
    rw [𝒱             ]
    have : ∀ i, w ^ i = 1 + y * ∑ j ∈ range i, w ^ j := by
      intro i
      rw [mul_comm, hy, geom_sum_mul]; ring
    rw [𝒥                rfl (fun i _ ↦ this i), 𝒯                     , 𝓸               ,
      𝓳                , nsmul_eq_mul, mul_one]
  obtain ⟨Q, hQ⟩ := hS
  have hdu : IsUnit (d : ZMod m) := (𝓦                       d m).2 hcop.symm
  have hunit : IsUnit (∑ i ∈ range d, w ^ i) := by
    rw [hQ]
    exact ((Commute.all y Q).isNilpotent_mul_right hnil).isUnit_add_left_of_commute hdu
      (Commute.all _ _)
  have : y = 0 := by
    have := congrArg (fun t ↦ (hunit.unit⁻¹ : (ZMod m)ˣ).1 * t) hgeom
    simpa [← mul_assoc] using this
  rw [hw', this, add_zero]

end MO503314

open MO503314 Complex Real in
/-- **MathOverflow 503314.** -/
theorem mo503314 (m d : ℕ) (hm : 0 < m) (hd : Odd d) (hmd : Nat.Coprime m d) (r₁ r₂ : ℤ)
    (ho₁ : orderOf (r₁ : ZMod m) = d) (ho₂ : orderOf (r₂ : ZMod m) = d)
    (hg₁ : Int.gcd (r₁ - 1) m = 1) (hg₂ : Int.gcd (r₂ - 1) m = 1)
    (hstar : ∀ k : ℤ,
      (∏ u ∈ 𝔀          1 (d - 1),
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (k * r₁ ^ u) / m)) *
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (-(k * r₁ ^ u)) / m))) =
      ∏ u ∈ 𝔀          1 (d - 1),
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (k * r₂ ^ u) / m)) *
        (cexp (2 * π * I * k / m) - cexp (2 * π * I * (-(k * r₂ ^ u)) / m))) :
    ∃ c : ℕ, (r₁ : ZMod m) ^ c = (r₂ : ZMod m) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  set m₀ := UniqueFactorizationMonoid.radical m
  have hm₀d : m₀ ∣ m := UniqueFactorizationMonoid.radical_dvd_self
  haveI : NeZero m₀ := ⟨(𝔵               m).ne'⟩
  have hrad : m ∣ m₀ ^ m := Nat.dvd_radical_pow_self hm.ne'
  have hρ₁ : (r₁ : ZMod m) ^ d = 1 := by rw [← ho₁, pow_orderOf_eq_one]
  have hρ₂ : (r₂ : ZMod m) ^ d = 1 := by rw [← ho₂, pow_orderOf_eq_one]
  have hcast : ∀ r : ℤ, (r : ZMod m₀) = 𝒜         (r : ZMod m) :=
    fun r ↦ (𝔬                 hm₀d r).symm
  have hord : ∀ r : ℤ, orderOf (r : ZMod m) = d → orderOf (r : ZMod m₀) = d := by
    intro r ho
    have hρ : (r : ZMod m) ^ d = 1 := by rw [← ho, pow_orderOf_eq_one]
    rw [← ho]
    refine 𝔲                (by simpa using orderOf_map_dvd (𝓍            hm₀d (ZMod m₀)).toMonoidHom (r : ZMod m))
      (orderOf_dvd_of_pow_eq_one (unipotent_torsion hm₀d hrad hmd ?_ ?_))
    · rw [𝒪             hm₀d, ← hcast, pow_orderOf_eq_one]
    · rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  obtain ⟨c, hc⟩ := core m₀ UniqueFactorizationMonoid.squarefree_radical (𝔵               m) hd
    (hord r₁ ho₁) (hord r₂ ho₂) (𝓒                             hm₀d hg₁)
    ((show Hyp m d r₁ r₂ from hstar).descend hm₀d hm)
  have hw1 := unipotent_torsion hm₀d hrad hmd (w := (r₁ : ZMod m) ^ c * (r₂ : ZMod m) ^ (d - 1))
    (by rw [𝒾             hm₀d, 𝒪             hm₀d, 𝒪             hm₀d, ← hcast, ← hcast, hc,
      ← pow_succ', 𝓵                  hd.pos, ← hord r₂ ho₂, pow_orderOf_eq_one])
    (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm c, mul_comm (d - 1), pow_mul, pow_mul, hρ₁, hρ₂,
      one_pow, one_pow, one_mul])
  refine ⟨c, ?_⟩
  calc (r₁ : ZMod m) ^ c = (r₁ : ZMod m) ^ c * (r₂ : ZMod m) ^ (d - 1) * r₂ := by
        rw [mul_assoc, ← pow_succ, 𝓵                  hd.pos, hρ₂, mul_one]
    _ = r₂ := by rw [hw1, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_503314.main :=
  fun m d hm hd hmd r₁ r₂ ho₁ ho₂ hg₁ hg₂ hstar ↦ mo503314 m d hm hd hmd r₁ r₂ ho₁ ho₂ hg₁ hg₂ hstar
