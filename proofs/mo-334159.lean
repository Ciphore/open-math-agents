import OMAStatements.S_mo_334159
open ArithmeticFunction renaming moebius → 𝒪,moebius_apply_prime → 𝔀,abs_moebius_le_one → 𝔂,one_apply → 𝕓,moebius_mul_coe_zeta → 𝕔,coe_mul_zeta_apply → 𝕕
open ENNReal renaming ofReal → 𝒩,toReal_mono → 𝓔,one_ne_top → 𝓘,ofReal_le_ofReal → 𝓨,ofReal_mul → 𝓽,ofReal_add → 𝓾,ofReal_natCast → 𝔊,toReal_ofReal → 𝔐,toReal_add → 𝔚,ofReal_ne_top → 𝔰,add_ne_top → 𝔶,toReal_one → 𝕫,toReal → 𝕬,ofReal_toReal → 𝕭,ofReal_sum_of_nonneg → 𝕮,ofReal_prod_of_nonneg → 𝕯
open Finset renaming mem_filter → 𝒞,Iio → 𝒢,Icc → 𝒥,univ → 𝒯,mem_univ → 𝒳,sum_le_sum → 𝒶,mem_Icc → 𝒸,prod_nonneg → 𝒻,mem_Iio → 𝒽,sum_congr → 𝓃,mem_insert → 𝓆,prod_pos → 𝓇,sum_insert → 𝓉,sum_eq_zero → 𝓎,sum_le_sum_of_subset_of_nonneg → 𝓐,range → 𝓒,sum_empty → 𝓖,sum_const → 𝓗,prod_insert → 𝓙,dvd_prod_of_mem → 𝓚,prod_congr → 𝓠,mul_sum → 𝓣,mem_image → 𝓥,mem_map → 𝓬,sum_sub_distrib → 𝓭,prod_dvd_prod_of_subset → 𝓳,card_le_card → 𝓺,mem_insert_of_mem → 𝔄,mem_insert_self → 𝔍,measurable_prod → 𝔎,sum_range_succ → 𝔑,sum_map → 𝔔,sum_div → 𝔖,sum_eq_single → 𝔗,disjoint_left → 𝔘,prod_le_prod → 𝔙,subset_univ → 𝔛,prod_le_one → 𝔜,sum_nonneg → 𝔞,sum_filter → 𝔟,sum_fiberwise_of_maps_to → 𝔡,sum_apply → 𝔢,mem_union → 𝔣,mem_range → 𝔤,card_image_of_injective → 𝔥,card_union_of_disjoint → 𝔩,sum_comm → 𝔫,sum_mul → 𝔮,abs_sum_le_sum_abs → 𝔯,prod_eq_single → 𝔲,induction_on → 𝔵,mem_biUnion → 𝔸,prod_empty → 𝕂,sum_image → 𝕄,card_univ → 𝕆,prod_map → 𝕎,mem_coe → 𝕐,mem_Ico → 𝕒,Ico → 𝕞,univ_unique → 𝕰,univ_eq_empty → 𝕱,sum_subset → 𝕲,sum_singleton → 𝕳,sum_sdiff_eq_sub → 𝕴,sum_range_eq_add_Ico → 𝕵,sum_pair → 𝕶,sum_boole → 𝕷,sum_biUnion → 𝕸,sum_add_distrib → 𝕹,single_le_sum → 𝕺,prod_singleton → 𝕻,prod_sdiff → 𝕼,prod_ne_zero_iff → 𝕽,prod_image → 𝕾,prod_eq_zero → 𝕿,prod_eq_one → 𝖀,nonempty_iff_ne_empty → 𝖁,mem_singleton → 𝖂,mem_sdiff → 𝖃,filter_false → 𝖄,eq_empty_iff_forall_notMem → 𝖅,card_union_le → 𝖆,card_le_univ → 𝖇,card_le_one → 𝖈,card_insert_of_notMem → 𝖉,card_image_of_injOn → 𝖊,card_filter_le → 𝖋,card_biUnion_le → 𝖌,Icc_self → 𝖍
open Fintype renaming mem_piFinset → 𝒱,piFinset → 𝓱,card_fin → 𝕁,card → 𝕪
open Function renaming Injective → 𝒾,comp_apply → 𝔱,onFun → 𝕩
open Function.Embedding renaming coeFn_mk → 𝓈
open MeasureTheory renaming volume_preserving_piFinSuccAbove → 𝓻,integral_Icc_eq_integral_Ioc → 𝕡
open Nat renaming mem_primeFactors → 𝒬,mem_primesLE → 𝒰,primesLE → 𝒲,prime_of_mem_primeFactors → 𝒴,support_factorization → 𝒵,factorial → 𝒷,cast_pos → 𝒹,cast_nonneg → 𝓀,ceil → 𝓂,le_floor_iff → 𝓊,le_of_dvd → 𝓋,eq_of_mul_eq_mul_left → 𝓓,factorization_le_iff_dvd → 𝓢,div_mul_le_self → 𝓩,cast_prod → 𝓫,one_le_iff_ne_zero → 𝓲,le_div_iff_mul_le → 𝓴,cast_ne_zero → 𝓶,add_one_sub_one → 𝓿,le_ceil → 𝔇,le_induction → 𝔏,factorization_prod → 𝔓,ceil_pos → 𝔦,cast_mul → 𝔧,le_of_succ_le → 𝔨,div_add_mod' → 𝔭,cast_sub → 𝔴,factorization_pow → 𝔷,ceil_le → 𝔹,lt_floor_add_one → 𝕀,mul_div_cancel' → 𝕃,mod_lt → 𝕊,squarefree_mul → 𝕌,div_mul_cancel → 𝕍,le_self_pow → 𝕘,floor_le → 𝕟,cast_one → 𝕠,div_pos → 𝕢,sub_le → 𝕣
open Real renaming log → 𝒜,sqrt → 𝒦,log_nonneg → 𝒿,log_le_log → 𝓁,tendsto_log_atTop → 𝓌,tendsto_pow_log_div_mul_add_atTop → 𝓏,log_pos → 𝓑,mul_self_sqrt → 𝓛,volume_Icc → 𝓜,log_div → 𝓦,exp_log → 𝓧,log_prod → 𝓪,dist_eq → 𝓮,rpow_le_rpow_of_exponent_le → 𝓯,sqrt_pos → 𝓵,rpow_pos_of_pos → 𝓷,rpow_def_of_pos → 𝓸,summable_one_div_nat_pow → 𝓹,exp_le_exp → 𝓼,log_le_sub_one_of_pos → 𝔃,sqrt_le_sqrt → 𝔅,rpow_one → 𝔈,log_rpow → 𝔉,rpow_nonneg → 𝔪,one_le_rpow → 𝕏,log_lt_log → 𝕖,log_pow → 𝕛,log_mul → 𝕜,le_sqrt → 𝕝,exp → 𝕧,volume_Ioo → 𝖏,volume_Ioc → 𝖐,tsum_le_of_sum_range_le → 𝖑,tendsto_sqrt_atTop → 𝖒,sqrt_one → 𝖓,sqrt_nonneg → 𝖔,sqrt_le_left → 𝖕,rpow_two → 𝖖,rpow_mul → 𝖗,norm_eq_abs → 𝖘,log_sqrt → 𝖙,log_exp → 𝖚,exp_pos → 𝖛,exp_lt_exp → 𝖜
open Set renaming mem_ofPred_eq → 𝓅,mem_iUnion → 𝓍,univ → 𝓰,mem_univ → 𝔁,mem_pi → 𝔒,mem_preimage → 𝔬,indicator_of_notMem → 𝔳,indicator_of_mem → 𝔾,mem_union → 𝕙,mem_image → 𝕚,InjOn → 𝕦


open OMA.S_mo_334159
open Filter Topology MeasureTheory Finset

namespace OMA.P_mo_334159

open Classical

private lemma fin_Iio_zero {k : ℕ} : 𝒢          (0 : Fin (k + 1)) = ∅ := by
  ext x; simp

/-! ### Section 1: Mertens First Theorem -/

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * 𝒜        n - n ≤ 𝒜        (𝒷             n) := by
  induction n, hn using 𝔏                with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, 𝔧           , 𝕜            (by positivity) (by positivity)]
    have hk_pos : (0 : ℝ) < k := 𝒹.mpr            hk
    have hlog_step : (k : ℝ) * (𝒜        ((k + 1 : ℕ) : ℝ) - 𝒜        k) ≤ 1 := by
      have h1 : 𝒜        ((k + 1 : ℕ) : ℝ) - 𝒜        k = 𝒜        (((k + 1 : ℕ) : ℝ) / k) :=
        (𝓦            (by positivity) (by positivity)).symm
      rw [h1]
      have h2 := 𝔃                          (div_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)) hk_pos)
      have h3 : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by
        push_cast; field_simp; ring
      rw [h3] at h2
      calc (k : ℝ) * 𝒜        (((k + 1 : ℕ) : ℝ) / k)
          ≤ (k : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left h2 hk_pos.le
        _ = 1 := by field_simp
    push_cast at hlog_step ⊢
    linarith

private lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    𝒜        (𝒷             n) ≤ (n : ℝ) * 𝒜        n := by
  have h1 : (𝒷             n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  calc 𝒜        (𝒷             n)
      ≤ 𝒜        ((n : ℝ) ^ n) := 𝓁               (by positivity) h1
    _ = (n : ℝ) * 𝒜        n := by rw [𝕛           ]

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    𝒜        (𝒷             n) =
      ∑ p ∈ 𝒲            n, ((𝒷             n).factorization p : ℝ) * 𝒜        p := by
  have hne : 𝒷             n ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (𝒷             n : ℝ) =
      ∏ p ∈ (𝒷             n).primeFactors, ((p : ℝ) ^ ((𝒷             n).factorization p)) := by
    have h := Nat.factorization_prod_pow_eq_self hne
    rw [Finsupp.prod] at h
    have h' : ((∏ p ∈ (𝒷             n).factorization.support,
        p ^ (𝒷             n).factorization p : ℕ) : ℝ) = (𝒷             n : ℝ) := by
      exact_mod_cast h
    rw [← h', 𝒵                        , 𝓫            ]
    exact 𝓠                 rfl fun p _ => by simp
  rw [hprod, 𝓪            ]
  · simp_rw [𝕛           ]
    refine 𝕲                 ?_ ?_
    · intro p hp
      rw [𝒬                   ] at hp
      rw [𝒰               ]
      refine ⟨?_, hp.1⟩
      exact hp.1.dvd_factorial.mp hp.2.1
    · intro p _ hp
      rw [𝒬                   , not_and_or] at hp
      have : (𝒷             n).factorization p = 0 := by
        by_contra h0
        have hmem : p ∈ (𝒷             n).primeFactors := by
          rw [← 𝒵                        , Finsupp.mem_support_iff]
          exact h0
        rw [𝒬                   ] at hmem
        exact hp.elim (fun h => h hmem.1) (fun h => h hmem.2)
      simp [this]
  · intro p hp
    have hp' := (𝒬.mp                    hp).1
    exact pow_ne_zero _ (𝓶.mpr                hp'.ne_zero)

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ 𝒲            n, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hterm : ∀ p ∈ 𝒲            n,
      𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        8 * (1 / 𝒦         (p - 1 : ℕ) - 1 / 𝒦         p) := by
    intro p hp
    have hp_prime : p.Prime := (𝒰.mp                hp).2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have hpm1_pos : (0 : ℝ) < (p - 1 : ℕ) := by
      have : 1 ≤ p - 1 := by omega
      positivity
    have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [𝔴            (by omega)]; simp
    have hlog : 𝒜        p ≤ 2 * 𝒦         p := by
      have hsq : 𝒜        p = 2 * 𝒜        (𝒦         p) := by
        rw [𝖙             hp_pos.le]; ring
      rw [hsq]
      have hle := 𝔃                          (𝓵.mpr             hp_pos)
      linarith
    have hpm1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have h1 : 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / ((p : ℝ) * 𝒦         p) := by
      have hden1 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hden2 : (0 : ℝ) < (p : ℝ) * 𝒦         p := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsqrt_sq : 𝒦         p * 𝒦         p = (p : ℝ) := 𝓛                  hp_pos.le
      nlinarith
    have h2 : 1 / ((p : ℝ) * 𝒦         p) ≤ 2 * (1 / 𝒦         (p - 1 : ℕ) - 1 / 𝒦         p) := by
      have hs1 : 0 < 𝒦         (p - 1 : ℕ) := 𝓵.mpr             hpm1_pos
      have hs2 : 0 < 𝒦         p := 𝓵.mpr             hp_pos
      have hs_le : 𝒦         (p - 1 : ℕ) ≤ 𝒦         p := by
        apply 𝔅                
        rw [hpm1_cast]; linarith
      have hsq1 : 𝒦         p * 𝒦         p = (p : ℝ) := 𝓛                  hp_pos.le
      have hsq2 : 𝒦         (p - 1 : ℕ) * 𝒦         (p - 1 : ℕ) = (p : ℝ) - 1 := by
        rw [𝓛                  hpm1_pos.le, hpm1_cast]
      have hdiff : (𝒦         p - 𝒦         (p - 1 : ℕ)) * (𝒦         p + 𝒦         (p - 1 : ℕ)) = 1 := by
        linear_combination hsq1 - hsq2
      have hsub : 1 / 𝒦         (p - 1 : ℕ) - 1 / 𝒦         p =
          (𝒦         p - 𝒦         (p - 1 : ℕ)) / (𝒦         (p - 1 : ℕ) * 𝒦         p) := by
        field_simp
      rw [hsub]
      have hprod_le : 𝒦         (p - 1 : ℕ) * 𝒦         p * (𝒦         p + 𝒦         (p - 1 : ℕ)) ≤
          2 * (p : ℝ) * 𝒦         p := by
        have : 𝒦         (p - 1 : ℕ) * 𝒦         p ≤ p := by nlinarith
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod_le
        (show 0 ≤ 𝒦         p - 𝒦         (p - 1 : ℕ) by linarith)
      have h3 : (𝒦         p - 𝒦         (p - 1 : ℕ)) *
          (𝒦         (p - 1 : ℕ) * 𝒦         p * (𝒦         p + 𝒦         (p - 1 : ℕ))) =
          𝒦         (p - 1 : ℕ) * 𝒦         p := by
        linear_combination (𝒦         (p - 1 : ℕ) * 𝒦         p) * hdiff
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hp_pos hs2) (mul_pos hs1 hs2)]
      linarith
    have h4 : 4 / ((p : ℝ) * 𝒦         p) = 4 * (1 / ((p : ℝ) * 𝒦         p)) := by ring
    linarith
  calc ∑ p ∈ 𝒲            n, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ 𝒲            n, 8 * (1 / 𝒦         (p - 1 : ℕ) - 1 / 𝒦         p) :=
        𝒶                 hterm
    _ ≤ ∑ m ∈ 𝒥          2 n, 8 * (1 / 𝒦         (m - 1 : ℕ) - 1 / 𝒦         m) := by
        apply 𝓐                                    
        · intro p hp
          rw [𝒰               ] at hp
          rw [𝒸             ]
          exact ⟨hp.2.two_le, hp.1⟩
        · intro m hm _
          rw [𝒸             ] at hm
          have h1 : 0 < 𝒦         (m - 1 : ℕ) := 𝓵.mpr             (by
            have : 1 ≤ m - 1 := by omega
            positivity)
          have h2 : 𝒦         (m - 1 : ℕ) ≤ 𝒦         m := by
            apply 𝔅                
            exact_mod_cast 𝕣          m 1
          have : 1 / 𝒦         m ≤ 1 / 𝒦         (m - 1 : ℕ) :=
            one_div_le_one_div_of_le h1 h2
          linarith
    _ = 8 * ∑ m ∈ 𝒥          2 n, (1 / 𝒦         (m - 1 : ℕ) - 1 / 𝒦         m) := by
        rw [𝓣             ]
    _ ≤ 8 := by
        have htel : ∀ k : ℕ, ∑ m ∈ 𝒥          2 k, (1 / 𝒦         (m - 1 : ℕ) - 1 / 𝒦         m) ≤ 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; simp
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [Nat.reduceAdd, 𝖍              , 𝕳                   ,
                  𝓿                  , 𝕠           , 𝖓            , div_one]
                have : 0 ≤ 1 / 𝒦         2 := by positivity
                linarith
              · have hk2 : 2 ≤ k := by omega
                have hIcc : 𝒥          2 (k + 1) = insert (k + 1) (𝒥          2 k) := by
                  ext x; simp only [𝒸             , 𝓆                ]; omega
                rw [hIcc, 𝓉                 (by simp)]
                have htel_eq : ∀ j : ℕ, 2 ≤ j →
                    ∑ m ∈ 𝒥          2 j, (1 / 𝒦         (m - 1 : ℕ) - 1 / 𝒦         m) =
                      1 - 1 / 𝒦         j := by
                  intro j hj
                  induction j, hj using 𝔏                with
                  | base => simp
                  | succ r hr ihr =>
                    have hI : 𝒥          2 (r + 1) = insert (r + 1) (𝒥          2 r) := by
                      ext x; simp only [𝒸             , 𝓆                ]; omega
                    rw [hI, 𝓉                 (by simp), ihr]
                    simp only [𝓿                  ]
                    ring
                rw [htel_eq k hk2]
                simp only [𝓿                  ]
                have : 0 ≤ 1 / 𝒦         (k + 1 : ℕ) := by positivity
                linarith
        nlinarith [htel n]

private lemma mertens_first_nat (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ 𝒲            n, 𝒜        p / p - 𝒜        n| ≤ 10 + 𝒜        4 := by
  have hn_pos : (0 : ℝ) < n := 𝒹.mpr            hn
  have hlow_fac : ∀ p ∈ 𝒲            n,
      ((n : ℝ) / p - 1) * 𝒜        p ≤ ((𝒷             n).factorization p : ℝ) * 𝒜        p := by
    intro p hp
    have hp_le : p ≤ n := (𝒰.mp                hp).1
    have hp_prime : p.Prime := (𝒰.mp                hp).2
    have hlog_nonneg : 0 ≤ 𝒜        p := 𝒿               (by exact_mod_cast hp_prime.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    have hge_div : n / p ≤ (𝒷             n).factorization p := by
      rw [Nat.factorization_factorial hp_prime (Nat.lt_add_one (Nat.log p n))]
      have h1_mem : 1 ∈ 𝕞          1 (Nat.log p n + 1) := by
        rw [𝕒             ]
        exact ⟨le_rfl, Nat.lt_add_one_iff.mpr (Nat.log_pos hp_prime.one_lt hp_le)⟩
      calc n / p = n / p ^ 1 := by simp
        _ ≤ ∑ i ∈ 𝕞          1 (Nat.log p n + 1), n / p ^ i :=
          𝕺                    (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1_mem
    have hdiv_real : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp_pos : (0 : ℝ) < p := 𝒹.mpr            hp_prime.pos
      have hmod : (n : ℝ) = ((n / p : ℕ) : ℝ) * p + ((n % p : ℕ) : ℝ) := by
        exact_mod_cast (𝔭                n p).symm
      have hrem : ((n % p : ℕ) : ℝ) < p := by
        exact_mod_cast 𝕊          n hp_prime.pos
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    exact hdiv_real.trans (by exact_mod_cast hge_div)
  have hhigh_fac : ∀ p ∈ 𝒲            n,
      ((𝒷             n).factorization p : ℝ) * 𝒜        p ≤
        ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * 𝒜        p := by
    intro p hp
    have hp_prime : p.Prime := (𝒰.mp                hp).2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hlog_nonneg : 0 ≤ 𝒜        p := 𝒿               (by exact_mod_cast hp_prime.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    have hsub := Nat.sub_one_mul_factorization_factorial (n := n) hp_prime
    have hle : (p - 1) * (𝒷             n).factorization p ≤ n := by
      rw [hsub]; exact 𝕣          _ _
    have hle_r : ((p : ℝ) - 1) * ((𝒷             n).factorization p : ℝ) ≤ n := by
      have : (((p - 1) * (𝒷             n).factorization p : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
      rw [𝔧           , 𝔴            (by omega), 𝕠           ] at this
      exact this
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have hdiv_le : ((𝒷             n).factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      (le_div_iff₀ hp1_pos).mpr (by linarith)
    have hsplit : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
      field_simp; ring
    linarith
  have hsum_low : (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p) - Chebyshev.theta n ≤
      𝒜        (𝒷             n) := by
    rw [log_factorial_eq_sum_factorization, Chebyshev.theta_eq_sum_primesLE_log]
    have h1 := 𝒶                 hlow_fac
    have h2 : ∑ p ∈ 𝒲            n, ((n : ℝ) / p - 1) * 𝒜        p =
        (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p) - ∑ p ∈ 𝒲            n, 𝒜        p := by
      rw [𝓣             , ← 𝓭                     ]
      refine 𝓃                rfl fun p _ => ?_
      ring
    linarith
  have hsum_high : 𝒜        (𝒷             n) ≤
      (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p) + 8 * n := by
    rw [log_factorial_eq_sum_factorization]
    have h1 := 𝒶                 hhigh_fac
    have h2 : ∑ p ∈ 𝒲            n,
        ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * 𝒜        p =
        (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p) +
        (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [𝓣             , 𝓣             , ← 𝕹                     ]
      refine 𝓃                rfl fun p _ => ?_
      ring
    have h3 := sum_log_div_mul_pred_le n
    nlinarith
  have htheta : Chebyshev.theta n ≤ 𝒜        4 * n := Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hfac_ge := log_factorial_ge n hn
  have hfac_le := log_factorial_le n hn
  have hupper : (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p - 𝒜        n) ≤
      (10 + 𝒜        4) * n := by
    nlinarith
  have hlower : -(10 + 𝒜        4) * n ≤
      (n : ℝ) * (∑ p ∈ 𝒲            n, 𝒜        p / p - 𝒜        n) := by
    have : 0 ≤ 𝒜        4 := 𝒿               (by norm_num)
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private lemma mertens_first :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ 𝒲            ⌊x⌋₊, 𝒜        p / p - 𝒜        x| ≤ C := by
  refine ⟨12 + 𝒜        4, by positivity, fun x hx => ?_⟩
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hnat := mertens_first_nat ⌊x⌋₊ hfl
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := 𝒹.mpr            hfl
  have hlog_diff : |𝒜        x - 𝒜        ⌊x⌋₊| ≤ 1 := by
    have hle : (⌊x⌋₊ : ℝ) ≤ x := 𝕟            (by linarith)
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := 𝕀                    x
    have hge0 : 0 ≤ 𝒜        x - 𝒜        ⌊x⌋₊ :=
      sub_nonneg.mpr (𝓁               hfl_pos hle)
    rw [abs_of_nonneg hge0, ← 𝓦            (by linarith) hfl_pos.ne']
    have h1 := 𝔃                          (div_pos (by linarith : 0 < x) hfl_pos)
    have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hfl_pos]
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl
      linarith
    linarith
  have htri := abs_sub_le (∑ p ∈ 𝒲            ⌊x⌋₊, 𝒜        p / p) (𝒜        ⌊x⌋₊) (𝒜        x)
  rw [abs_sub_comm (𝒜        ⌊x⌋₊) (𝒜        x)] at htri
  linarith

private lemma mertens_interval {C : ℝ}
    (hC : ∀ x : ℝ, 1 ≤ x → |∑ p ∈ 𝒲            ⌊x⌋₊, 𝒜        p / p - 𝒜        x| ≤ C)
    {Y a b : ℝ} (hY : 1 < Y) (ha : 0 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (𝒲            ⌊Y ^ b⌋₊).filter (fun p : ℕ => Y ^ a < (p : ℝ)),
        𝒜        p / ((p : ℝ) * 𝒜        Y) - (b - a)| ≤ 2 * C / 𝒜        Y := by
  have hlogY : 0 < 𝒜        Y := 𝓑            hY
  have hYa : 1 ≤ Y ^ a := 𝕏                hY.le ha
  have hYb : 1 ≤ Y ^ b := 𝕏                hY.le (ha.trans hab)
  have hYa_le_Yb : Y ^ a ≤ Y ^ b := 𝓯                                hY.le hab
  have hsub : 𝒲            ⌊Y ^ a⌋₊ ⊆ 𝒲            ⌊Y ^ b⌋₊ := by
    intro p hp
    rw [𝒰               ] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hYa_le_Yb), hp.2⟩
  have hfilt : (𝒲            ⌊Y ^ b⌋₊).filter (fun p : ℕ => Y ^ a < (p : ℝ)) =
      𝒲            ⌊Y ^ b⌋₊ \ 𝒲            ⌊Y ^ a⌋₊ := by
    ext p
    simp only [𝒞                , 𝖃               , 𝒰               ]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hpa⟩
      refine ⟨⟨hpb, hp⟩, fun ⟨hpa', _⟩ => ?_⟩
      have : (p : ℝ) ≤ Y ^ a := (𝓊                (by linarith)).mp hpa'
      linarith
    · rintro ⟨⟨hpb, hp⟩, hnot⟩
      refine ⟨⟨hpb, hp⟩, ?_⟩
      by_contra hle
      push Not at hle
      exact hnot ⟨(𝓊                (by linarith)).mpr hle, hp⟩
  rw [hfilt]
  have hsum_eq : ∑ p ∈ 𝒲            ⌊Y ^ b⌋₊ \ 𝒲            ⌊Y ^ a⌋₊,
      𝒜        p / ((p : ℝ) * 𝒜        Y) =
      (∑ p ∈ 𝒲            ⌊Y ^ b⌋₊, 𝒜        p / p -
        ∑ p ∈ 𝒲            ⌊Y ^ a⌋₊, 𝒜        p / p) / 𝒜        Y := by
    rw [𝕴                       hsub, sub_div, 𝔖             , 𝔖             ]
    simp only [div_div]
  rw [hsum_eq]
  have hba : b - a = (𝒜        (Y ^ b) - 𝒜        (Y ^ a)) / 𝒜        Y := by
    rw [𝔉             (by linarith), 𝔉             (by linarith)]
    field_simp
  rw [hba, ← sub_div, abs_div, abs_of_pos hlogY]
  apply div_le_div_of_nonneg_right _ hlogY.le
  have h1 := hC (Y ^ b) hYb
  have h2 := hC (Y ^ a) hYa
  have hrew : (∑ p ∈ 𝒲            ⌊Y ^ b⌋₊, 𝒜        p / p -
      ∑ p ∈ 𝒲            ⌊Y ^ a⌋₊, 𝒜        p / p) - (𝒜        (Y ^ b) - 𝒜        (Y ^ a)) =
      (∑ p ∈ 𝒲            ⌊Y ^ b⌋₊, 𝒜        p / p - 𝒜        (Y ^ b)) -
      (∑ p ∈ 𝒲            ⌊Y ^ a⌋₊, 𝒜        p / p - 𝒜        (Y ^ a)) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

/-! ### Section 2: Squarefree Counting and Cofactor Counting -/

private lemma sum_moebius_sq_dvd (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ (𝒥          1 n).filter (fun d => d ^ 2 ∣ n),
      (𝒪                          d : ℝ)) = if Squarefree n then 1 else 0 := by
  have hne : n ≠ 0 := by omega
  let m := n.factorization.prod (fun p e => p ^ (e / 2))
  have hm_pos : 1 ≤ m := by
    have : m ≠ 0 := by
      dsimp only [m]
      rw [Finsupp.prod]
      exact 𝕽.mpr                       fun p hp =>
        pow_ne_zero _ (𝒴                             (by rwa [← 𝒵                        ])).ne_zero
    omega
  have hd_iff : ∀ d : ℕ, d ∈ (𝒥          1 n).filter (fun d => d ^ 2 ∣ n) ↔ d ∈ m.divisors := by
    intro d
    simp only [𝒞                , 𝒸             , Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      refine ⟨?_, by omega⟩
      have hd_ne : d ≠ 0 := by omega
      rw [← 𝓢                            hd_ne (by omega)]
      intro p
      have hfac_m : m.factorization p = n.factorization p / 2 := by
        dsimp only [m]
        rw [Finsupp.prod]
        rw [𝔓                      (fun q hq =>
          pow_ne_zero _ (𝒴                             (by rwa [← 𝒵                        ])).ne_zero)]
        simp only [Finsupp.coe_finset_sum, 𝔢               ]
        by_cases hp : p ∈ n.factorization.support
        · rw [𝔗                    p]
          · have hp_prime : p.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
          · intro q hq hqp
            have hq_prime : q.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hp h
        · rw [𝓎                 ]
          · rw [Finsupp.notMem_support_iff.mp hp]; simp
          · intro q hq
            have hq_prime : q.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      rw [hfac_m]
      have h2 := (𝓢                            (pow_ne_zero 2 hd_ne) hne).mpr hd2 p
      rw [𝔷                    ] at h2
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      omega
    · rintro ⟨hdm, _⟩
      have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdm
      have hd2 : d ^ 2 ∣ n := by
        rw [← 𝓢                            (pow_ne_zero 2 hd_ne) hne]
        intro p
        have hfac_m : m.factorization p = n.factorization p / 2 := by
          dsimp only [m]
          rw [Finsupp.prod]
          rw [𝔓                      (fun q hq =>
            pow_ne_zero _ (𝒴                             (by rwa [← 𝒵                        ])).ne_zero)]
          simp only [Finsupp.coe_finset_sum, 𝔢               ]
          by_cases hp : p ∈ n.factorization.support
          · rw [𝔗                    p]
            · have hp_prime : p.Prime :=
                𝒴                             (by rwa [← 𝒵                        ])
              rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
            · intro q hq hqp
              have hq_prime : q.Prime :=
                𝒴                             (by rwa [← 𝒵                        ])
              rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
            · intro h; exact absurd hp h
          · rw [𝓎                 ]
            · rw [Finsupp.notMem_support_iff.mp hp]; simp
            · intro q hq
              have hq_prime : q.Prime :=
                𝒴                             (by rwa [← 𝒵                        ])
              have hqp : q ≠ p := fun h => hp (h ▸ hq)
              rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
        have hle := (𝓢                            hd_ne (by omega)).mpr hdm p
        rw [hfac_m] at hle
        rw [𝔷                    ]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        omega
      refine ⟨⟨by omega, ?_⟩, hd2⟩
      exact (𝕘               (by norm_num : 2 ≠ 0) d).trans (𝓋             (by omega) hd2)
  have hset : (𝒥          1 n).filter (fun d => d ^ 2 ∣ n) = m.divisors := by
    ext d; exact hd_iff d
  rw [hset]
  have hm_one : m = 1 ↔ Squarefree n := by
    rw [Nat.squarefree_iff_factorization_le_one hne]
    constructor
    · intro hm1 p
      have hfac_m : m.factorization p = n.factorization p / 2 := by
        dsimp only [m]
        rw [Finsupp.prod]
        rw [𝔓                      (fun q hq =>
          pow_ne_zero _ (𝒴                             (by rwa [← 𝒵                        ])).ne_zero)]
        simp only [Finsupp.coe_finset_sum, 𝔢               ]
        by_cases hp : p ∈ n.factorization.support
        · rw [𝔗                    p]
          · have hp_prime : p.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
          · intro q hq hqp
            have hq_prime : q.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
          · intro h; exact absurd hp h
        · rw [𝓎                 ]
          · rw [Finsupp.notMem_support_iff.mp hp]; simp
          · intro q hq
            have hq_prime : q.Prime :=
              𝒴                             (by rwa [← 𝒵                        ])
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      rw [hm1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at hfac_m
      omega
    · intro hle
      dsimp only [m]
      rw [Finsupp.prod]
      apply 𝖀                 
      intro p _
      have := hle p
      have : n.factorization p / 2 = 0 := by omega
      rw [this, pow_zero]
  have hmu_int : (∑ d ∈ m.divisors, 𝒪                          d) = if m = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f m) 𝕔                                      
    simp only [𝕕                                    , 𝕓                           ] at h
    exact h
  have hcast : (∑ d ∈ m.divisors, (𝒪                          d : ℝ)) =
      ((∑ d ∈ m.divisors, 𝒪                          d : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmu_int]
  by_cases hsq : Squarefree n
  · rw [if_pos (hm_one.mpr hsq), if_pos hsq]; simp
  · rw [if_neg (mt hm_one.mp hsq), if_neg hsq]; simp

private lemma tsum_split_gt {f : ℕ → ℝ} (hf : Summable f) (K : ℕ) :
    Summable (fun d : ℕ => if K < d then f d else 0) ∧
    ∑' d : ℕ, f d = ∑ d ∈ 𝓒            (K + 1), f d + ∑' d : ℕ, (if K < d then f d else 0) := by
  have hs : Summable (fun d : ℕ => if K < d then f d else 0) :=
    Summable.of_norm_bounded hf.norm (fun d => by split_ifs <;> simp)
  refine ⟨hs, ?_⟩
  have h1 := hf.sum_add_tsum_nat_add (K + 1)
  have h2 := hs.sum_add_tsum_nat_add (K + 1)
  have hz : ∑ i ∈ 𝓒            (K + 1), (if K < i then f i else 0) = 0 := by
    apply 𝓎                 ; intro i hi; rw [𝔤               ] at hi; rw [if_neg (by omega)]
  have hT : ∑' i : ℕ, f (i + (K + 1)) =
      ∑' i : ℕ, (if K < i + (K + 1) then f (i + (K + 1)) else 0) :=
    tsum_congr (fun d => by rw [if_pos (by omega)])
  linarith

private lemma sum_inv_sq_tail (K : ℕ) (hK : 1 ≤ K) :
    ∑' d : ℕ, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) ≤ 1 / (K : ℝ) := by
  have hsumm : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) := by
    apply Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun d => by split_ifs; exact le_rfl; positivity)
    exact 𝓹.mpr                             (by norm_num)
  apply 𝖑                            (fun _ => by split_ifs <;> positivity)
  intro N
  have hterm : ∀ d ∈ 𝓒            N,
      (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) ≤
        if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0 := by
    intro d _
    split_ifs with hd
    · have hd2 : 2 ≤ d := by omega
      have hdm1_pos : (0 : ℝ) < (d - 1 : ℕ) := by
        have : 1 ≤ d - 1 := by omega
        positivity
      have hd_pos : (0 : ℝ) < d := by positivity
      have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [𝔴            (by omega)]; simp
      rw [hdm1_eq] at hdm1_pos ⊢
      have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * d) := by
        field_simp; ring
      rw [hsub]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · exact le_rfl
  calc ∑ d ∈ 𝓒            N, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0)
      ≤ ∑ d ∈ 𝓒            N, (if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0) :=
        𝒶                 hterm
    _ ≤ 1 / (K : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          by_cases hN : N ≤ K
          · rw [𝓎                 ]
            · positivity
            · intro d hd
              rw [𝔤               ] at hd
              rw [if_neg (by omega)]
          · have htel : ∀ M : ℕ, K < M →
                ∑ d ∈ 𝓒            (M + 1),
                  (if K < d then (1 : ℝ) / (d - 1 : ℕ) - 1 / (d : ℝ) else 0) =
                  1 / (K : ℝ) - 1 / (M : ℝ) := by
              intro M hM
              induction M, hM using 𝔏                with
              | base =>
                rw [𝔑                    , 𝓎                 ]
                · simp
                · intro d hd
                  rw [𝔤               ] at hd
                  rw [if_neg (by omega)]
              | succ r hr ihr =>
                rw [𝔑                    , ihr, if_pos (by omega)]
                simp only [𝓿                  ]
                ring
            by_cases hNK : K < N
            · rw [htel N hNK]
              have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
              linarith
            · omega

private lemma squarefree_count :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ,
      |(((𝒥          1 Y).filter Squarefree).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y := by
  let f : ℕ → ℝ := fun d => if d = 0 then 0 else (𝒪                          d : ℝ) / (d : ℝ) ^ 2
  have hf_bound : ∀ d : ℕ, ‖f d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    intro d
    dsimp only [f]
    split_ifs with hd
    · rw [norm_zero]; positivity
    · rw [𝖘               , abs_div, abs_pow, abs_of_nonneg (𝓀               d : (0 : ℝ) ≤ (d : ℝ))]
      have hmu : |(𝒪                          d : ℝ)| ≤ 1 := by
        exact_mod_cast 𝔂                                     (n := d)
      exact div_le_div_of_nonneg_right hmu (by positivity)
  have hf_summ : Summable f :=
    Summable.of_norm_bounded (𝓹.mpr                             (by norm_num : 1 < 2)) hf_bound
  have htail_bound : ∀ K : ℕ, 1 ≤ K →
      |∑' d : ℕ, (if K < d then f d else 0)| ≤ 1 / (K : ℝ) := by
    intro K hK
    have hsumm_t := (tsum_split_gt hf_summ K).1
    have hsumm_b : Summable (fun d : ℕ => if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) :=
      (𝓹.mpr                             (by norm_num : 1 < 2)).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs; exact le_rfl; positivity)
    calc |∑' d : ℕ, (if K < d then f d else 0)|
        ≤ ∑' d : ℕ, ‖if K < d then f d else 0‖ := norm_tsum_le_tsum_norm hsumm_t.norm
      _ ≤ ∑' d : ℕ, (if K < d then (1 : ℝ) / (d : ℝ) ^ 2 else 0) := by
          apply hsumm_t.norm.tsum_le_tsum _ hsumm_b
          intro d
          split_ifs with hd
          · exact hf_bound d
          · simp
      _ ≤ 1 / (K : ℝ) := sum_inv_sq_tail K hK
  let c : ℝ := ∑' d, f d
  have hc_pos : 0 < c := by
    have hc_eq : c = ∑ d ∈ 𝓒            (3 + 1), f d + ∑' d : ℕ, (if 3 < d then f d else 0) :=
      (tsum_split_gt hf_summ 3).2
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by simp [f]
    have hf2 : f 2 = -1 / 4 := by
      simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, 𝔀                                      Nat.prime_two]
      norm_num
    have hf3 : f 3 = -1 / 9 := by
      simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, 𝔀                                      Nat.prime_three]
      norm_num
    have hrange : ∑ d ∈ 𝓒            (3 + 1), f d = f 0 + f 1 + f 2 + f 3 := by
      simp [𝔑                    ]
    have htail := (abs_le.mp (htail_bound 3 (by norm_num))).1
    push_cast at htail
    rw [hc_eq, hrange, hf0, hf1, hf2, hf3]
    linarith
  refine ⟨c, hc_pos, 3, by norm_num, fun Y => ?_⟩
  by_cases hY0 : Y = 0
  · subst hY0; simp
  have hY1 : 1 ≤ Y := by omega
  let K := Nat.sqrt Y
  have hK1 : 1 ≤ K := Nat.sqrt_pos.mpr (by omega)
  have hcard : (((𝒥          1 Y).filter Squarefree).card : ℝ) =
      ∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) := by
    have h1 : (((𝒥          1 Y).filter Squarefree).card : ℝ) =
        ∑ n ∈ 𝒥          1 Y, (if Squarefree n then (1 : ℝ) else 0) := by
      rw [𝕷               ]
    rw [h1]
    have h2 : ∑ n ∈ 𝒥          1 Y, (if Squarefree n then (1 : ℝ) else 0) =
        ∑ n ∈ 𝒥          1 Y, ∑ d ∈ (𝒥          1 K).filter (fun d => d ^ 2 ∣ n),
          (𝒪                          d : ℝ) := by
      refine 𝓃                rfl fun n hn => ?_
      rw [𝒸             ] at hn
      rw [← sum_moebius_sq_dvd n hn.1]
      congr 1
      ext d
      simp only [𝒞                , 𝒸             ]
      constructor
      · rintro ⟨⟨hd1, hdn⟩, hd2⟩
        refine ⟨⟨hd1, ?_⟩, hd2⟩
        have hsq : d ^ 2 ≤ Y := (𝓋             (by omega) hd2).trans hn.2
        exact Nat.le_sqrt.mpr (by simpa [sq] using hsq)
      · rintro ⟨⟨hd1, hdK⟩, hd2⟩
        exact ⟨⟨hd1, (𝕘               (by norm_num : 2 ≠ 0) d).trans (𝓋             (by omega) hd2)⟩, hd2⟩
    rw [h2]
    simp_rw [𝔟                ]
    rw [𝔫              ]
    refine 𝓃                rfl fun d hd => ?_
    rw [𝒸             ] at hd
    rw [← 𝔟                , 𝓗               , nsmul_eq_mul, mul_comm]
    congr 1
    have hcnt : ((𝒥          1 Y).filter (fun n => d ^ 2 ∣ n)).card = Y / d ^ 2 := by
      have hbij : (𝒥          1 Y).filter (fun n => d ^ 2 ∣ n) =
          (𝒥          1 (Y / d ^ 2)).image (fun m => d ^ 2 * m) := by
        ext n
        simp only [𝒞                , 𝒸             , 𝓥               ]
        constructor
        · rintro ⟨⟨hn1, hnY⟩, ⟨m, rfl⟩⟩
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos m with hm0 | hm0
            · subst hm0; simp at hn1
            · exact hm0
          · exact (𝓴                     hd2_pos).mpr (by linarith)
        · rintro ⟨m, ⟨hm1, hmY⟩, rfl⟩
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          refine ⟨⟨by nlinarith, ?_⟩, ⟨m, rfl⟩⟩
          exact (𝓴                     hd2_pos).mp hmY |> fun h => by linarith
      rw [hbij, 𝔥                             ]
      · simp
      · intro a b hab
        exact 𝓓                         (pow_pos (by omega) 2 : 0 < d ^ 2) hab
    exact_mod_cast hcnt
  rw [hcard]
  have hc_split : c = (∑ d ∈ 𝒥          1 K, f d) + ∑' d : ℕ, (if K < d then f d else 0) := by
    have hK_sum : c = ∑ d ∈ 𝓒            (K + 1), f d + ∑' d : ℕ, (if K < d then f d else 0) :=
      (tsum_split_gt hf_summ K).2
    have hrange : ∑ d ∈ 𝓒            (K + 1), f d = ∑ d ∈ 𝒥          1 K, f d := by
      rw [𝕵                           _ (by omega : 0 < K + 1)]
      have : f 0 = 0 := by simp [f]
      rw [this, zero_add]
      congr 1 <;> (ext x; simp only [𝕒             , 𝒸             ]; omega)
    rw [← hrange]; exact hK_sum
  have hmain_err : |∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
      (∑ d ∈ 𝒥          1 K, f d) * (Y : ℝ)| ≤ K := by
    rw [𝔮             , ← 𝓭                     ]
    calc |∑ d ∈ 𝒥          1 K, ((𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) - f d * Y)|
        ≤ ∑ d ∈ 𝒥          1 K, |(𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) - f d * Y| :=
          𝔯                         _ _
      _ ≤ ∑ _d ∈ 𝒥          1 K, (1 : ℝ) := by
          apply 𝒶                
          intro d hd
          rw [𝒸             ] at hd
          have hd0 : d ≠ 0 := by omega
          simp only [f, hd0, ↓reduceIte]
          have hrew : (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
              (𝒪                          d : ℝ) / (d : ℝ) ^ 2 * Y =
              (𝒪                          d : ℝ) * (((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2) := by ring
          rw [hrew, abs_mul]
          have hmu : |(𝒪                          d : ℝ)| ≤ 1 := by
            exact_mod_cast 𝔂                                     (n := d)
          have hfl_err : |((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
            have hle1 : ((Y / d ^ 2 : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) ^ 2 := by
              rw [le_div_iff₀ hd2_pos]
              exact_mod_cast 𝓩                   Y (d ^ 2)
            have hle2 : (Y : ℝ) / (d : ℝ) ^ 2 - 1 ≤ ((Y / d ^ 2 : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hd2_pos]
              have hmod : (Y : ℝ) = ((Y / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + ((Y % d ^ 2 : ℕ) : ℝ) := by
                exact_mod_cast (𝔭                Y (d ^ 2)).symm
              have hrem : ((Y % d ^ 2 : ℕ) : ℝ) < (d : ℝ) ^ 2 := by
                exact_mod_cast 𝕊          Y (by positivity : 0 < d ^ 2)
              linarith
            rw [abs_le]; constructor <;> linarith
          calc |(𝒪                          d : ℝ)| * |((Y / d ^ 2 : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ) ^ 2|
              ≤ 1 * 1 := mul_le_mul hmu hfl_err (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = K := by simp
  have htail_err : |∑' d, if K < d then f d else 0| * (Y : ℝ) ≤ 2 * 𝒦         Y := by
    have ht1 : |∑' d, if K < d then f d else 0| ≤ 1 / (K : ℝ) := htail_bound K hK1
    have hK_ge : 𝒦         Y / 2 ≤ K := by
      have hlt : Y < (K + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt Y
      have hlt_r : (Y : ℝ) < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsq_le : 𝒦         Y ≤ (K : ℝ) + 1 := by
        rw [𝖕                 (by positivity)]
        exact hlt_r.le
      have hK_r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      linarith
    calc |∑' d, if K < d then f d else 0| * (Y : ℝ)
        ≤ (1 / (K : ℝ)) * (Y : ℝ) := mul_le_mul_of_nonneg_right ht1 (𝓀               Y)
      _ ≤ (1 / (𝒦         Y / 2)) * (Y : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (𝓀               Y)
          exact one_div_le_one_div_of_le (by positivity) hK_ge
      _ = 2 * 𝒦         Y := by
          have hsq : 𝒦         Y * 𝒦         Y = (Y : ℝ) := 𝓛                  (𝓀               Y)
          have hpos : 0 < 𝒦         Y := 𝓵.mpr             (by positivity)
          field_simp; linarith
  have hK_le : (K : ℝ) ≤ 𝒦         Y := by
    rw [𝕝            (𝓀               K) (𝓀               Y)]
    exact_mod_cast Nat.sqrt_le' Y
  have hrew : ∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
      c * (Y : ℝ) =
      (∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
        (∑ d ∈ 𝒥          1 K, f d) * (Y : ℝ)) -
      (∑' d, if K < d then f d else 0) * (Y : ℝ) := by
    rw [hc_split]; ring
  rw [hrew]
  calc |(∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
        (∑ d ∈ 𝒥          1 K, f d) * (Y : ℝ)) -
        (∑' d, if K < d then f d else 0) * (Y : ℝ)|
      ≤ |∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
          (∑ d ∈ 𝒥          1 K, f d) * (Y : ℝ)| +
        |(∑' d, if K < d then f d else 0) * (Y : ℝ)| := abs_sub _ _
    _ = |∑ d ∈ 𝒥          1 K, (𝒪                          d : ℝ) * ((Y / d ^ 2 : ℕ) : ℝ) -
          (∑ d ∈ 𝒥          1 K, f d) * (Y : ℝ)| +
        |∑' d, if K < d then f d else 0| * (Y : ℝ) := by
          rw [abs_mul, abs_of_nonneg (𝓀               Y : (0 : ℝ) ≤ (Y : ℝ))]
    _ ≤ K + 2 * 𝒦         Y := add_le_add hmain_err htail_err
    _ ≤ 3 * 𝒦         Y := by linarith

private lemma sample_count (sf : Bool) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ,
      |(((𝒥          1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y := by
  cases sf with
  | false =>
    refine ⟨1, zero_lt_one, 0, le_rfl, fun Y => ?_⟩
    have : (𝒥          1 Y).filter (sample false) = 𝒥          1 Y := by
      ext n; simp [sample]
    rw [this]; simp
  | true =>
    obtain ⟨c, hc, C, hC, h⟩ := squarefree_count
    refine ⟨c, hc, C, hC, fun Y => ?_⟩
    have : (𝒥          1 Y).filter (sample true) = (𝒥          1 Y).filter Squarefree := by
      ext n; simp [sample]
    rw [this]; exact h Y

private lemma prob_sample_tendsto (sf : Bool) {c C : ℝ}
    (hcnt : ∀ Y : ℕ, |(((𝒥          1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y) :
    Tendsto (fun X : ℕ => prob (sample sf) X / (X : ℝ)) atTop (𝓝 c) := by
  have hdiff : ∀ X : ℕ, 2 ≤ X →
      |prob (sample sf) X / (X : ℝ) - c| ≤ (C * 𝒦         X + 1) / (X : ℝ) := by
    intro X hX
    have hX_pos : (0 : ℝ) < X := by positivity
    have hIcc : (𝒥          1 X).filter (sample sf) =
        insert 1 ((𝒥          2 X).filter (sample sf)) := by
      ext n
      simp only [𝒞                , 𝒸             , 𝓆                ]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        by_cases hn1 : n = 1
        · exact Or.inl hn1
        · exact Or.inr ⟨⟨by omega, h2⟩, hs⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨le_rfl, by omega⟩, fun _ => squarefree_one⟩
        · exact ⟨⟨by omega, h2⟩, hs⟩
    have hcard_eq : (((𝒥          1 X).filter (sample sf)).card : ℝ) = prob (sample sf) X + 1 := by
      rw [hIcc, 𝖉                            (by simp), prob]
      push_cast; ring
    have h1 := hcnt X
    rw [hcard_eq] at h1
    have h2 : |prob (sample sf) X - c * X| ≤ C * 𝒦         X + 1 := by
      have : prob (sample sf) X - c * X = (prob (sample sf) X + 1 - c * X) - 1 := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
    have h3 : prob (sample sf) X / (X : ℝ) - c = (prob (sample sf) X - c * X) / (X : ℝ) := by
      field_simp
    rw [h3, abs_div, abs_of_pos hX_pos]
    exact div_le_div_of_nonneg_right h2 hX_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun X : ℕ => (C * 𝒦         X + 1) / (X : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => C / 𝒦         X + 1 / (X : ℝ)) atTop (𝓝 (0 + 0)) := by
      apply Tendsto.add
      · exact tendsto_const_nhds.div_atTop
          (𝖒.comp                       tendsto_natCast_atTop_atTop)
      · exact tendsto_one_div_atTop_nhds_zero_nat
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < X := by positivity
    have hsq : 𝒦         X * 𝒦         X = (X : ℝ) := 𝓛                  hX_pos.le
    have hsq_ne : 𝒦         X ≠ 0 := (𝓵.mpr             hX_pos).ne'
    field_simp
    linear_combination (-C) * hsq
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max N 2, fun X hX => ?_⟩
  rw [𝓮           ]
  have h1 := hdiff X (le_of_max_le_right hX)
  have h2 := hN X (le_of_max_le_left hX)
  rw [𝓮           , sub_zero] at h2
  exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) h2)

private lemma cofactor_sample_count_ge (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((𝒥          1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y)
    {k : ℕ} (p : Fin k → ℕ) (hp_prime : ∀ i, (p i).Prime) (hp_inj : 𝒾                  p)
    {Z : ℝ} (hZ : 0 < Z) (hp_ge : ∀ i, Z ≤ (p i : ℝ))
    (L U : ℕ) (hLU : L ≤ U) :
    c * ((U : ℝ) - (L : ℝ)) - 2 * C * 𝒦         U - (k : ℝ) * (U : ℝ) / Z - c ≤
      (((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) := by
  have hP_sf : Squarefree (∏ i, p i) := by
    have hprod : ∏ i, p i = ∏ q ∈ 𝒯.image           p, q := by
      rw [𝕾                 (fun a _ b _ h => hp_inj h)]
    rw [hprod]
    have hnd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) := by
      intro s hs
      induction s using 𝔵                   with
      | empty => simp [squarefree_one]
      | insert a s ha ih =>
        rw [𝓙                  ha]
        have ha_p : a.Prime := hs a (𝔍                      a s)
        have hs_p : ∀ q ∈ s, q.Prime := fun q hq => hs q (𝔄                        hq)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          rw [Nat.Prime.coprime_iff_not_dvd ha_p]
          intro hdvd
          obtain ⟨q, hqs, haq⟩ := ha_p.prime.exists_mem_finset_dvd hdvd
          have hq_p : q.Prime := hs_p q hqs
          have : a = q := (Nat.prime_dvd_prime_iff_eq ha_p hq_p).mp haq
          exact ha (this ▸ hqs)
        exact (𝕌                  hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩
    exact hnd _ (fun q hq => by
      obtain ⟨i, _, rfl⟩ := 𝓥.mp                hq; exact hp_prime i)
  have hbad_le : (((𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) ≤
      (k : ℝ) * (U : ℝ) / Z := by
    have hsub : (𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m)) ⊆
        𝒯.biUnion           (fun i : Fin k => (𝒥          1 U).filter (fun m => p i ∣ m)) := by
      intro m hm
      simp only [𝒞                , 𝒸             , 𝔸                 , 𝒳              , true_and] at hm ⊢
      rcases hm with ⟨⟨hmL, hmU⟩, hsm, hns⟩
      cases sf with
      | false => simp [sample] at hns
      | true =>
        simp only [sample, true_implies] at hsm hns
        have hnotcop : ¬ Nat.Coprime (∏ i, p i) m := fun hcop =>
          hns ((𝕌                  hcop).mpr ⟨hP_sf, hsm⟩)
        have hnot_all : ¬ ∀ i : Fin k, ¬ (p i ∣ m) := by
          intro hall
          apply hnotcop
          apply Nat.Coprime.prod_left
          intro i _
          exact (hp_prime i).coprime_iff_not_dvd.mpr (hall i)
        push Not at hnot_all
        obtain ⟨i, hi⟩ := hnot_all
        exact ⟨i, ⟨by omega, hmU⟩, hi⟩
    have hcard_le : ((𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card ≤
        ∑ i : Fin k, ((𝒥          1 U).filter (fun m => p i ∣ m)).card :=
      (𝓺                   hsub).trans 𝖌                     
    have hcard_r : (((𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) ≤
        ∑ i : Fin k, (((𝒥          1 U).filter (fun m => p i ∣ m)).card : ℝ) := by
      exact_mod_cast hcard_le
    refine hcard_r.trans ?_
    calc ∑ i : Fin k, (((𝒥          1 U).filter (fun m => p i ∣ m)).card : ℝ)
        ≤ ∑ _i : Fin k, (U : ℝ) / Z := by
          apply 𝒶                
          intro i _
          have hdiv_card : ((𝒥          1 U).filter (fun m => p i ∣ m)).card = U / p i := by
            have hbij : (𝒥          1 U).filter (fun m => p i ∣ m) =
                (𝒥          1 (U / p i)).image (fun r => p i * r) := by
              ext m
              simp only [𝒞                , 𝒸             , 𝓥               ]
              constructor
              · rintro ⟨⟨hm1, hmU⟩, ⟨r, rfl⟩⟩
                refine ⟨r, ⟨?_, (𝓴                     (hp_prime i).pos).mpr (by linarith)⟩, rfl⟩
                by_contra hr0; push Not at hr0
                have : r = 0 := by omega
                subst this; omega
              · rintro ⟨r, ⟨hr1, hrU⟩, rfl⟩
                have hp_pos := (hp_prime i).pos
                refine ⟨⟨by nlinarith, ?_⟩, ⟨r, rfl⟩⟩
                exact (𝓴                     hp_pos).mp hrU |> fun h => by linarith
            rw [hbij, 𝔥                              _ (fun a b hab =>
              𝓓                         (hp_prime i).pos hab)]
            simp
          rw [hdiv_card]
          have h1 : ((U / p i : ℕ) : ℝ) ≤ (U : ℝ) / (p i : ℝ) := by
            rw [le_div_iff₀ (𝒹.mpr            (hp_prime i).pos)]
            exact_mod_cast 𝓩                   U (p i)
          exact h1.trans (div_le_div_of_nonneg_left (𝓀               U) hZ (hp_ge i))
      _ = (k : ℝ) * (U : ℝ) / Z := by simp [mul_div_assoc]
  have hdiff_set : ((𝒥          (L + 1) U).filter (sample sf)).card ≤
      ((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card +
      ((𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card := by
    have hsub : (𝒥          (L + 1) U).filter (sample sf) ⊆
        (𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m)) ∪
        (𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m)) := by
      intro m hm
      simp only [𝒞                , 𝔣               ] at hm ⊢
      by_cases h : sample sf ((∏ i, p i) * m)
      · exact Or.inl ⟨hm.1, h⟩
      · exact Or.inr ⟨hm.1, hm.2, h⟩
    exact (𝓺                   hsub).trans (𝖆                    _ _)
  have hdiff_r : (((𝒥          (L + 1) U).filter (sample sf)).card : ℝ) ≤
      (((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) +
      (((𝒥          (L + 1) U).filter (fun m => sample sf m ∧ ¬ sample sf ((∏ i, p i) * m))).card : ℝ) := by
    exact_mod_cast hdiff_set
  have hIcc_split : (((𝒥          (L + 1) U).filter (sample sf)).card : ℝ) =
      (((𝒥          1 U).filter (sample sf)).card : ℝ) -
      (((𝒥          1 L).filter (sample sf)).card : ℝ) := by
    have hunion : (𝒥          1 U).filter (sample sf) =
        (𝒥          1 L).filter (sample sf) ∪ (𝒥          (L + 1) U).filter (sample sf) := by
      ext m
      simp only [𝒞                , 𝒸             , 𝔣               ]
      constructor
      · rintro ⟨⟨h1, h2⟩, hs⟩
        by_cases hL : m ≤ L
        · exact Or.inl ⟨⟨h1, hL⟩, hs⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hs⟩
      · rintro (⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩)
        · exact ⟨⟨h1, h2.trans hLU⟩, hs⟩
        · exact ⟨⟨by omega, h2⟩, hs⟩
    have hdisj : Disjoint ((𝒥          1 L).filter (sample sf))
        ((𝒥          (L + 1) U).filter (sample sf)) := by
      rw [𝔘                   ]
      intro m hm1 hm2
      simp only [𝒞                , 𝒸             ] at hm1 hm2
      omega
    have hcard_add := 𝔩                             hdisj
    rw [← hunion] at hcard_add
    have hcard_add_r : (((𝒥          1 U).filter (sample sf)).card : ℝ) =
        (((𝒥          1 L).filter (sample sf)).card : ℝ) +
        (((𝒥          (L + 1) U).filter (sample sf)).card : ℝ) := by
      exact_mod_cast hcard_add
    linarith
  have hU_err := (abs_le.mp (hcnt U)).1
  have hL_err := (abs_le.mp (hcnt L)).2
  have hsqL : 𝒦         L ≤ 𝒦         U := 𝔅                 (by exact_mod_cast hLU)
  nlinarith

/-! ### Section 3: Size-Biased Prime Weight Sum Bound -/

private noncomputable def pWeight {k : ℕ} (X : ℝ) (p : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, 𝒜        (p i) / (𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j))

private noncomputable def validTuples (k n : ℕ) : Finset (Fin k → ℕ) :=
  (𝓱                (fun _ : Fin k => n.primeFactors)).filter
    (fun p => 𝒾                  p ∧ (∏ i, p i) ∣ n)

private lemma sum_log_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, 𝒜        p ≤ 𝒜        n := by
  have hprod_dvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_le : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← 𝓫            ]
    exact_mod_cast 𝓋             (by omega) hprod_dvd
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    apply 𝓇              
    intro p hp
    exact 𝒹.mpr            (𝒬.mp                    hp).1.pos
  rw [← 𝓪             (fun p hp => 𝓶.mpr                (𝒬.mp                    hp).1.ne_zero)]
  exact 𝓁               hprod_pos hprod_le

private lemma sum_pWeight_le_one : ∀ (k n : ℕ), 2 ≤ n →
    ∑ p ∈ validTuples k n, pWeight (n : ℝ) p ≤ 1
  | 0, n, _ => by
    simp only [validTuples, pWeight, 𝕱                   , 𝕂                ]
    have hcard : ((𝓱                (fun _ : Fin 0 => n.primeFactors)).filter
        (fun p => 𝒾                  p ∧ (1 : ℕ) ∣ n)).card ≤ 1 := by
      have : 𝕪            (Fin 0 → ℕ) = 1 := by simp
      calc _ ≤ (𝓱                (fun _ : Fin 0 => n.primeFactors)).card := 𝖋                     _ _
        _ = 1 := by simp
    have : ∑ _p ∈ (𝓱                (fun _ : Fin 0 => n.primeFactors)).filter
        (fun p => 𝒾                  p ∧ (1 : ℕ) ∣ n), (1 : ℝ) ≤ 1 := by
      rw [𝓗               , nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    exact this
  | k + 1, n, hn => by
    have hlogn_pos : 0 < 𝒜        n := 𝓑            (by exact_mod_cast (by omega : 1 < n))
    have hsplit : ∑ p ∈ validTuples (k + 1) n, pWeight (n : ℝ) p ≤
        ∑ q ∈ n.primeFactors,
          (𝒜        q / 𝒜        n) *
            (if 2 ≤ n / q then ∑ p' ∈ validTuples k (n / q), pWeight ((n / q : ℕ) : ℝ) p' else 1) := by
      let f : (Fin (k + 1) → ℕ) → ℕ := fun p => p 0
      rw [← 𝔡                               (g := f) (t := n.primeFactors)
        (fun p hp => by
          simp only [validTuples, 𝒞                , 𝒱                   ] at hp
          exact hp.1 0)]
      apply 𝒶                
      intro q hq
      have hq_prime : q.Prime := (𝒬.mp                    hq).1
      have hq_dvd : q ∣ n := (𝒬.mp                    hq).2.1
      have hnq_pos : 1 ≤ n / q := 𝕢           (𝓋             (by omega) hq_dvd) hq_prime.pos
      have hlog_nq : 𝒜        ((n / q : ℕ) : ℝ) = 𝒜        n - 𝒜        q := by
        have hmul : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by
          exact_mod_cast 𝕍                  hq_dvd
        rw [← hmul, 𝕜            (𝓶.mpr                (by omega)) (𝓶.mpr                hq_prime.ne_zero)]
        ring
      by_cases hnq2 : 2 ≤ n / q
      · rw [if_pos hnq2, 𝓣             ]
        let e : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun p i => p i.succ
        have hinj : 𝕦         e ↑((validTuples (k + 1) n).filter (fun p => p 0 = q)) := by
          intro p1 hp1 p2 hp2 heq
          simp only [𝕐             , 𝒞                ] at hp1 hp2
          ext i
          refine Fin.cases ?_ (fun j => congr_fun heq j) i
          rw [hp1.2, hp2.2]
        have hmaps : ∀ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
            e p ∈ validTuples k (n / q) := by
          intro p hp
          simp only [𝒞                , validTuples, 𝒱                   ] at hp ⊢
          rcases hp with ⟨⟨hp_mem, hp_inj, hp_dvd⟩, hp0⟩
          have hprod_eq : ∏ i : Fin (k + 1), p i = q * ∏ j : Fin k, p j.succ := by
            rw [Fin.prod_univ_succ, hp0]
          rw [hprod_eq] at hp_dvd
          have hdvd' : (∏ j : Fin k, p j.succ) ∣ n / q := by
            obtain ⟨m, hm⟩ := hp_dvd
            refine ⟨m, ?_⟩
            have h1 : q * ((∏ j : Fin k, p j.succ) * m) = q * (n / q) := by
              rw [𝕃                   hq_dvd]; linarith
            exact 𝓓                         hq_prime.pos h1 |> Eq.symm
          refine ⟨fun j => ?_, fun a b hab => Fin.succ_injective _ (hp_inj hab), hdvd'⟩
          rw [𝒬                   ]
          have hjp : (p j.succ).Prime := (𝒬.mp                    (hp_mem j.succ)).1
          exact ⟨hjp, (𝓚                      _ (𝒳               j)).trans hdvd', by omega⟩
        have hval : ∀ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
            pWeight (n : ℝ) p = (𝒜        q / 𝒜        n) * pWeight ((n / q : ℕ) : ℝ) (e p) := by
          intro p hp
          simp only [𝒞                ] at hp
          simp only [pWeight, Fin.prod_univ_succ, hp.2, fin_Iio_zero, 𝓖               , sub_zero]
          congr 1
          refine 𝓠                 rfl fun i _ => ?_
          have hIio : ∑ j ∈ 𝒢          i.succ, 𝒜        (p j) =
              𝒜        q + ∑ j ∈ 𝒢          i, 𝒜        (p j.succ) := by
            have hset : 𝒢          i.succ = insert 0 ((𝒢          i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              ext x
              simp only [𝒽             , 𝓆                , 𝓬             , 𝓈                          ]
              refine Fin.cases ?_ (fun y => ?_) x
              · simp [Fin.succ_pos]
              · simp [Fin.succ_ne_zero]
            rw [hset, 𝓉                 (by simp), 𝔔             , hp.2]
            rfl
          rw [hIio, hlog_nq]
          dsimp only [e]
          ring
        calc ∑ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q), pWeight (n : ℝ) p
            = ∑ p ∈ (validTuples (k + 1) n).filter (fun p => p 0 = q),
                (𝒜        q / 𝒜        n) * pWeight ((n / q : ℕ) : ℝ) (e p) :=
              𝓃                rfl hval
          _ = ∑ p' ∈ ((validTuples (k + 1) n).filter (fun p => p 0 = q)).image e,
                (𝒜        q / 𝒜        n) * pWeight ((n / q : ℕ) : ℝ) p' := by
              rw [𝕄                (fun a ha b hb h => hinj ha hb h)]
          _ ≤ ∑ p' ∈ validTuples k (n / q),
                (𝒜        q / 𝒜        n) * pWeight ((n / q : ℕ) : ℝ) p' := by
              apply 𝓐                                    
              · intro p' hp'
                obtain ⟨p, hp, rfl⟩ := 𝓥.mp                hp'
                exact hmaps p hp
              · intro p' hp' _
                have hq_log : 0 ≤ 𝒜        q := 𝒿               (by exact_mod_cast hq_prime.one_lt.le)
                refine mul_nonneg (div_nonneg hq_log hlogn_pos.le) ?_
                simp only [validTuples, 𝒞                , 𝒱                   ] at hp'
                apply 𝒻                 
                intro i _
                have hip : (p' i).Prime := (𝒬.mp                    (hp'.1 i)).1
                have hlog_pi : 0 ≤ 𝒜        (p' i) := 𝒿               (by exact_mod_cast hip.one_lt.le)
                apply div_nonneg hlog_pi
                have hsub_dvd : (∏ j ∈ 𝒢          i, p' j) ∣ n / q :=
                  (𝓳                              _ 𝒯           _ (𝔛                  _)).trans hp'.2.2
                have hsub_le : (∏ j ∈ 𝒢          i, (p' j : ℝ)) ≤ ((n / q : ℕ) : ℝ) := by
                  rw [← 𝓫            ]
                  exact_mod_cast 𝓋             (by omega) hsub_dvd
                have hsub_pos : 0 < ∏ j ∈ 𝒢          i, (p' j : ℝ) := by
                  apply 𝓇              ; intro j _
                  exact 𝒹.mpr            (𝒬.mp                    (hp'.1 j)).1.pos
                have hlog_le : ∑ j ∈ 𝒢          i, 𝒜        (p' j) ≤ 𝒜        ((n / q : ℕ) : ℝ) := by
                  rw [← 𝓪             (fun j _ => 𝓶.mpr                (𝒬.mp                    (hp'.1 j)).1.ne_zero)]
                  exact 𝓁               hsub_pos hsub_le
                linarith
      · rw [if_neg hnq2, mul_one]
        have hnq1 : n / q = 1 := by omega
        have hqn : q = n := by
          have := 𝕍                  hq_dvd
          rw [hnq1, one_mul] at this
          exact this
        by_cases hk0 : k = 0
        · subst hk0
          have hcard : ((validTuples 1 n).filter (fun p => p 0 = q)).card ≤ 1 := by
            refine 𝖈.mpr                  fun p1 hp1 p2 hp2 => ?_
            simp only [𝒞                ] at hp1 hp2
            funext i
            rw [Fin.eq_zero i, hp1.2, hp2.2]
          have hI0 : 𝒢          (0 : Fin 1) = ∅ := fin_Iio_zero
          calc ∑ p ∈ (validTuples 1 n).filter (fun p => p 0 = q), pWeight (n : ℝ) p
              = ∑ _p ∈ (validTuples 1 n).filter (fun p => p 0 = q), (𝒜        q / 𝒜        n) := by
                refine 𝓃                rfl fun p hp => ?_
                simp only [𝒞                ] at hp
                simp [pWeight, hp.2, hI0]
            _ ≤ 𝒜        q / 𝒜        n := by
                rw [𝓗               , nsmul_eq_mul]
                have hq_log : 0 ≤ 𝒜        q := 𝒿               (by exact_mod_cast hq_prime.one_lt.le)
                have h1 : (((validTuples 1 n).filter (fun p => p 0 = q)).card : ℝ) ≤ 1 := by
                  exact_mod_cast hcard
                nlinarith [div_nonneg hq_log hlogn_pos.le]
        · have hempty : (validTuples (k + 1) n).filter (fun p => p 0 = q) = ∅ := by
            rw [𝖅                                ]
            intro p hp
            simp only [𝒞                , validTuples, 𝒱                   ] at hp
            rcases hp with ⟨⟨hp_mem, _, hp_dvd⟩, hp0⟩
            have hprod_eq : ∏ i : Fin (k + 1), p i = q * ∏ j : Fin k, p j.succ := by
              rw [Fin.prod_univ_succ, hp0]
            rw [hprod_eq, hqn] at hp_dvd
            have h1 : n * ∏ j : Fin k, p j.succ ≤ n := 𝓋             (by omega) hp_dvd
            have hge2 : 2 ≤ ∏ j : Fin k, p j.succ := by
              have h0 : (⟨0, by omega⟩ : Fin k) ∈ 𝒯           := 𝒳               _
              have hp0' : (p (Fin.succ ⟨0, by omega⟩)).Prime :=
                (𝒬.mp                    (hp_mem _)).1
              calc 2 ≤ p (Fin.succ ⟨0, by omega⟩) := hp0'.two_le
                _ ≤ ∏ j : Fin k, p j.succ := by
                  refine 𝓋             ?_ (𝓚                      _ h0)
                  exact 𝓇               fun j _ => (𝒬.mp                    (hp_mem j.succ)).1.pos
            nlinarith
          rw [hempty, 𝓖               ]
          exact div_nonneg (𝒿               (by exact_mod_cast hq_prime.one_lt.le)) hlogn_pos.le
    calc ∑ p ∈ validTuples (k + 1) n, pWeight (n : ℝ) p
        ≤ ∑ q ∈ n.primeFactors,
            (𝒜        q / 𝒜        n) *
              (if 2 ≤ n / q then ∑ p' ∈ validTuples k (n / q), pWeight ((n / q : ℕ) : ℝ) p' else 1) := hsplit
      _ ≤ ∑ q ∈ n.primeFactors, (𝒜        q / 𝒜        n) * 1 := by
          apply 𝒶                
          intro q hq
          have hq_prime : q.Prime := (𝒬.mp                    hq).1
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (𝒿               (by exact_mod_cast hq_prime.one_lt.le)) hlogn_pos.le)
          split_ifs with hnq2
          · exact sum_pWeight_le_one k (n / q) hnq2
          · exact le_rfl
      _ = (∑ q ∈ n.primeFactors, 𝒜        q) / 𝒜        n := by
          simp_rw [mul_one]; rw [𝔖             ]
      _ ≤ 1 := by
          rw [div_le_one hlogn_pos]
          exact sum_log_primeFactors_le n (by omega)

/-! ### Section 4: Box Lower Bound on the Discrete Side -/

private noncomputable def uCoord {k : ℕ} (X : ℝ) (p : Fin k → ℕ) (i : Fin k) : ℝ :=
  𝒜        (p i) / (𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j))

private lemma piece_uCoord {k : ℕ} {X : ℝ} (hX : 1 < X) (p : Fin k → ℕ)
    (hrem : ∀ i : Fin k, 0 < 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j)) (i : Fin k) :
    piece (uCoord X p) i = 𝒜        (p i) / 𝒜        X := by
  have hlogX : 0 < 𝒜        X := 𝓑            hX
  have hprod : ∀ m : ℕ, (hm : m ≤ k) →
      ∏ j ∈ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m), (1 - uCoord X p j) =
        (𝒜        X - ∑ j ∈ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m), 𝒜        (p j)) / 𝒜        X := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.not_lt_zero, 𝖄                  , 𝕂                , 𝓖               , sub_zero]
      exact (div_self hlogX.ne').symm
    | succ m ih =>
      let idx : Fin k := ⟨m, hm⟩
      have hfilt : 𝒯.filter           (fun j : Fin k => (j : ℕ) < m + 1) =
          insert idx (𝒯.filter           (fun j : Fin k => (j : ℕ) < m)) := by
        ext j; simp only [𝒞                , 𝒳              , true_and, 𝓆                ,
          Fin.ext_iff]
        show (j : ℕ) < m + 1 ↔ (j : ℕ) = m ∨ (j : ℕ) < m
        omega
      have hnotmem : idx ∉ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m) := by simp [idx]
      rw [hfilt, 𝓙                  hnotmem, 𝓉                 hnotmem, ih (𝔨                 hm)]
      have hIio_eq : 𝒢          idx = 𝒯.filter           (fun j : Fin k => (j : ℕ) < m) := by
        ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def, idx]
      have hden_pos : 0 < 𝒜        X - ∑ j ∈ 𝒢          idx, 𝒜        (p j) := hrem idx
      rw [← hIio_eq]
      dsimp only [uCoord]
      have hden_ne : 𝒜        X - ∑ j ∈ 𝒢          idx, 𝒜        (p j) ≠ 0 := hden_pos.ne'
      field_simp; ring
  have hIio_i : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < (i : ℕ)) := by
    ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
  have hpr := hprod i.val i.isLt.le
  rw [← hIio_i] at hpr
  have hden_ne : 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j) ≠ 0 := (hrem i).ne'
  have hlogX_ne : 𝒜        X ≠ 0 := hlogX.ne'
  rw [show piece (uCoord X p) i = uCoord X p i * ∏ j ∈ 𝒢          i, (1 - uCoord X p j) from rfl, hpr,
    show uCoord X p i = 𝒜        (p i) / (𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j)) from rfl]
  field_simp

private noncomputable def boxTuplesR {k : ℕ} (Y : ℝ) (a b : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  (𝓱                (fun _ : Fin k => 𝒲            ⌊Y⌋₊)).filter
    (fun p => ∀ i : Fin k, a i < uCoord Y p i ∧ uCoord Y p i ≤ b i)

private lemma boxTuplesR_rem_pos {k : ℕ} {Y : ℝ} {a b : Fin k → ℝ} {η : ℝ}
    (hY : 1 < Y) (hη : 0 < η) (hb : ∀ i, b i ≤ 1 - η)
    {p : Fin k → ℕ} (hp : p ∈ boxTuplesR Y a b) :
    ∀ m : ℕ, m ≤ k →
      η ^ m * 𝒜        Y ≤
        𝒜        Y - ∑ j ∈ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m), 𝒜        (p j) := by
  have hlogY : 0 < 𝒜        Y := 𝓑            hY
  simp only [boxTuplesR, 𝒞                , 𝒱                   ] at hp
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let idx : Fin k := ⟨m, hm⟩
    have hfilt : 𝒯.filter           (fun j : Fin k => (j : ℕ) < m + 1) =
        insert idx (𝒯.filter           (fun j : Fin k => (j : ℕ) < m)) := by
      ext j; simp only [𝒞                , 𝒳              , true_and, 𝓆                ,
        Fin.ext_iff]
      show (j : ℕ) < m + 1 ↔ (j : ℕ) = m ∨ (j : ℕ) < m
      omega
    have hnotmem : idx ∉ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m) := by simp [idx]
    have hIio_eq : 𝒢          idx = 𝒯.filter           (fun j : Fin k => (j : ℕ) < m) := by
      ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def, idx]
    rw [hfilt, 𝓉                 hnotmem, ← hIio_eq]
    have hprev := ih (𝔨                 hm)
    rw [← hIio_eq] at hprev
    have hprev_pos : 0 < 𝒜        Y - ∑ j ∈ 𝒢          idx, 𝒜        (p j) :=
      lt_of_lt_of_le (by positivity) hprev
    have hub : uCoord Y p idx ≤ 1 - η := (hp.2 idx).2.trans (hb idx)
    dsimp only [uCoord] at hub
    rw [div_le_iff₀ hprev_pos] at hub
    have hstep : η * (𝒜        Y - ∑ j ∈ 𝒢          idx, 𝒜        (p j)) ≤
        𝒜        Y - (𝒜        (p idx) + ∑ j ∈ 𝒢          idx, 𝒜        (p j)) := by linarith
    calc η ^ (m + 1) * 𝒜        Y = η * (η ^ m * 𝒜        Y) := by ring
      _ ≤ η * (𝒜        Y - ∑ j ∈ 𝒢          idx, 𝒜        (p j)) :=
          mul_le_mul_of_nonneg_left hprev hη.le
      _ ≤ _ := hstep

private lemma boxTuplesR_prime_ge {k : ℕ} {Y : ℝ} {a b : Fin k → ℝ} {η : ℝ}
    (hY : 1 < Y) (hη : 0 < η) (ha : ∀ i, η ≤ a i) (hb : ∀ i, b i ≤ 1 - η)
    {p : Fin k → ℕ} (hp : p ∈ boxTuplesR Y a b) (i : Fin k) :
    Y ^ (η ^ (k + 1)) ≤ (p i : ℝ) := by
  have hlogY : 0 < 𝒜        Y := 𝓑            hY
  have hη1 : η ≤ 1 := by
    have hp_mem := (𝒞.mp                 hp).2 i
    have := (ha i).trans ((hp_mem.1.le.trans hp_mem.2).trans (hb i))
    linarith
  have hrem := boxTuplesR_rem_pos hY hη hb hp i.val i.isLt.le
  have hIio : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < i.val) := by
    ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
  rw [← hIio] at hrem
  have hrem_pos : 0 < 𝒜        Y - ∑ j ∈ 𝒢          i, 𝒜        (p j) :=
    lt_of_lt_of_le (by positivity) hrem
  have hlb : η < uCoord Y p i := lt_of_le_of_lt (ha i) ((𝒞.mp                 hp).2 i).1
  dsimp only [uCoord] at hlb
  rw [lt_div_iff₀ hrem_pos] at hlb
  have hpow_le : η ^ (k + 1) ≤ η ^ (i.val + 1) :=
    pow_le_pow_of_le_one hη.le hη1 (Nat.succ_le_succ i.isLt.le)
  have hlogp : η ^ (k + 1) * 𝒜        Y ≤ 𝒜        (p i) := by
    calc η ^ (k + 1) * 𝒜        Y ≤ η ^ (i.val + 1) * 𝒜        Y :=
          mul_le_mul_of_nonneg_right hpow_le hlogY.le
      _ = η * (η ^ i.val * 𝒜        Y) := by ring
      _ ≤ η * (𝒜        Y - ∑ j ∈ 𝒢          i, 𝒜        (p j)) :=
          mul_le_mul_of_nonneg_left hrem hη.le
      _ ≤ 𝒜        (p i) := hlb.le
  have hp_pos : (0 : ℝ) < p i := by
    have := (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).2
    exact 𝒹.mpr            this.pos
  rw [← 𝓧            hp_pos, 𝓸                    (by linarith : 0 < Y)]
  exact 𝓼.mpr               (by linarith)

private lemma boxSumR_bound : ∀ (k : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∃ Y0 : ℝ, 2 ≤ Y0 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b : Fin k → ℝ),
      (∀ i, η ≤ a i ∧ a i < b i ∧ b i ≤ 1 - η) →
      ∀ Y : ℝ, Y0 ≤ Y →
        |∑ p ∈ boxTuplesR Y a b, (1 / ∏ i, (p i : ℝ)) * pWeight Y p - ∏ i, (b i - a i)| ≤
          M / 𝒜        Y := by
  intro k
  induction k with
  | zero =>
    intro η _ _
    refine ⟨2, le_rfl, 0, le_rfl, fun a b _ Y _ => ?_⟩
    have huniv : boxTuplesR Y a b = 𝒯           := by
      ext p; simp [boxTuplesR, 𝒱                   ]
    rw [huniv]
    simp [pWeight]
  | succ k ih =>
    intro η hη hη1
    obtain ⟨C, hC_nonneg, hC⟩ := mertens_first
    obtain ⟨Y0k, hY0k2, Mk, hMk_nonneg, hMk⟩ := ih η hη hη1
    let Y0 := max 2 (𝕧        (𝒜        Y0k / η))
    have hY0_ge2 : 2 ≤ Y0 := le_max_left _ _
    refine ⟨Y0, hY0_ge2, 2 * C + Mk / η + 2 * C * Mk / (η * 𝒜        2), by positivity,
      fun a b hab Y hY => ?_⟩
    have hY2 : 2 ≤ Y := hY0_ge2.trans hY
    have hY1 : 1 < Y := by linarith
    have hlogY : 0 < 𝒜        Y := 𝓑            hY1
    have hlog2 : 𝒜        2 ≤ 𝒜        Y := 𝓁               (by norm_num) hY2
    have hlog2_pos : 0 < 𝒜        2 := 𝓑            (by norm_num)
    let a' : Fin k → ℝ := fun i => a i.succ
    let b' : Fin k → ℝ := fun i => b i.succ
    have hab' : ∀ i : Fin k, η ≤ a' i ∧ a' i < b' i ∧ b' i ≤ 1 - η := fun i => hab i.succ
    let S0 := (𝒲            ⌊Y ^ (b 0)⌋₊).filter (fun q : ℕ => Y ^ (a 0) < (q : ℝ))
    have hsplit : ∑ p ∈ boxTuplesR Y a b, (1 / ∏ i, (p i : ℝ)) * pWeight Y p =
        ∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y)) *
          ∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' := by
      let f : (Fin (k + 1) → ℕ) → ℕ := fun p => p 0
      rw [← 𝔡                               (g := f) (t := S0)]
      · refine 𝓃                rfl fun q hq => ?_
        simp only [S0, 𝒞                , 𝒰               ] at hq
        have hq_prime : q.Prime := hq.1.2
        have hq_pos : (0 : ℝ) < q := 𝒹.mpr            hq_prime.pos
        have hq_le : (q : ℝ) ≤ Y ^ (b 0) :=
          (𝓊                (𝔪                (by linarith) _)).mp hq.1.1
        have hYq_pos : 0 < Y / q := div_pos (by linarith) hq_pos
        have hlog_Yq : 𝒜        (Y / q) = 𝒜        Y - 𝒜        q :=
          𝓦            (by linarith) hq_pos.ne'
        rw [𝓣             ]
        let e : (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun p i => p i.succ
        have hbij : ((boxTuplesR Y a b).filter (fun p => p 0 = q)).image e =
            boxTuplesR (Y / q) a' b' := by
          ext p'
          simp only [𝓥               , 𝒞                , boxTuplesR, 𝒱                   ]
          constructor
          · rintro ⟨p, ⟨⟨hp_le, hp_box⟩, hp0⟩, rfl⟩
            refine ⟨fun i => ?_, fun i => ?_⟩
            · have hi_prime : (p i.succ).Prime := (𝒰.mp                (hp_le i.succ)).2
              rw [𝒰               ]
              refine ⟨?_, hi_prime⟩
              apply (𝓊                hYq_pos.le).mpr
              have hrem_i := boxTuplesR_rem_pos hY1 hη (fun j => (hab j).2.2)
                (𝒞.mpr                 ⟨𝒱.mpr                    hp_le, hp_box⟩) (i.succ.val + 1) i.succ.isLt
              have hlog_pi_le : 𝒜        (p i.succ) ≤ 𝒜        Y - 𝒜        q := by
                have h0_mem : (0 : Fin (k + 1)) ∈ 𝒯.filter           (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                  simp
                have his_mem : i.succ ∈ 𝒯.filter           (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                  simp
                have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                have hsum_ge : 𝒜        q + 𝒜        (p i.succ) ≤
                    ∑ j ∈ 𝒯.filter           (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1), 𝒜        (p j) := by
                  have hsub : ({0, i.succ} : Finset (Fin (k + 1))) ⊆
                      𝒯.filter           (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1) := by
                    intro x hx
                    simp only [𝓆                , 𝖂                   ] at hx
                    rcases hx with rfl | rfl <;> assumption
                  have hnonneg : ∀ j ∈ 𝒯.filter           (fun j : Fin (k + 1) => (j : ℕ) < i.succ.val + 1),
                      0 ≤ 𝒜        (p j) := fun j _ =>
                    𝒿               (by exact_mod_cast (𝒰.mp                (hp_le j)).2.one_lt.le)
                  calc 𝒜        q + 𝒜        (p i.succ)
                      = ∑ j ∈ ({0, i.succ} : Finset (Fin (k + 1))), 𝒜        (p j) := by
                        rw [𝕶               hne, hp0]
                    _ ≤ _ := 𝓐                                     hsub (fun j hj _ => hnonneg j hj)
                have hrem_nn : 0 ≤ η ^ (i.succ.val + 1) * 𝒜        Y := by positivity
                linarith
              rw [← hlog_Yq] at hlog_pi_le
              rw [← 𝓧            (𝒹.mpr            hi_prime.pos : (0 : ℝ) < p i.succ), ← 𝓧            hYq_pos]
              exact 𝓼.mpr               hlog_pi_le
            · have hu := hp_box i.succ
              have hu_eq : uCoord Y p i.succ = uCoord (Y / q) (e p) i := by
                dsimp only [uCoord, e]
                have hIio : ∑ j ∈ 𝒢          i.succ, 𝒜        (p j) =
                    𝒜        q + ∑ j ∈ 𝒢          i, 𝒜        (p j.succ) := by
                  have hset : 𝒢          i.succ =
                      insert 0 ((𝒢          i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                    ext x
                    simp only [𝒽             , 𝓆                , 𝓬             , 𝓈                          ]
                    refine Fin.cases ?_ (fun y => ?_) x
                    · simp [Fin.succ_pos]
                    · simp [Fin.succ_ne_zero]
                  rw [hset, 𝓉                 (by simp), 𝔔             , hp0]; rfl
                rw [hIio, hlog_Yq]; ring
              rw [← hu_eq]; exact hu
          · rintro ⟨hp'_le, hp'_box⟩
            let p : Fin (k + 1) → ℕ := Fin.cons q p'
            refine ⟨p, ⟨⟨fun i => ?_, fun i => ?_⟩, by simp [p]⟩, by ext i; simp [e, p]⟩
            · refine Fin.cases ?_ (fun j => ?_) i
              · simp only [p, Fin.cons_zero, 𝒰               ]
                refine ⟨?_, hq_prime⟩
                apply (𝓊                (by linarith)).mpr
                calc (q : ℝ) ≤ Y ^ (b 0) := hq_le
                  _ ≤ Y ^ (1 : ℝ) := 𝓯                                hY1.le (by linarith [(hab 0).2.2])
                  _ = Y := 𝔈             Y
              · simp only [p, Fin.cons_succ, 𝒰               ]
                have hj := 𝒰.mp                (hp'_le j)
                refine ⟨?_, hj.2⟩
                apply (𝓊                (by linarith)).mpr
                have hj_le : (p' j : ℝ) ≤ Y / q := (𝓊                hYq_pos.le).mp hj.1
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_prime.one_lt.le
                exact hj_le.trans (div_le_self (by linarith) hq1)
            · refine Fin.cases ?_ (fun j => ?_) i
              · simp only [p, uCoord, Fin.cons_zero, fin_Iio_zero, 𝓖               , sub_zero]
                constructor
                · rw [lt_div_iff₀ hlogY]
                  have := 𝕖               (𝓷                    (by linarith) _) hq.2
                  rw [𝔉             (by linarith)] at this
                  linarith
                · rw [div_le_iff₀ hlogY]
                  have := 𝓁               hq_pos hq_le
                  rw [𝔉             (by linarith)] at this
                  linarith
              · have hu_eq : uCoord Y p j.succ = uCoord (Y / q) p' j := by
                  dsimp only [uCoord]
                  have hIio : ∑ l ∈ 𝒢          j.succ, 𝒜        (p l) =
                      𝒜        q + ∑ l ∈ 𝒢          j, 𝒜        (p' l) := by
                    have hset : 𝒢          j.succ =
                        insert 0 ((𝒢          j).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                      ext x
                      simp only [𝒽             , 𝓆                , 𝓬             , 𝓈                          ]
                      refine Fin.cases ?_ (fun y => ?_) x
                      · simp [Fin.succ_pos]
                      · simp [Fin.succ_ne_zero]
                    rw [hset, 𝓉                 (by simp), 𝔔             ]
                    simp [p]
                  rw [hIio, hlog_Yq]; simp [p]; ring
                rw [hu_eq]; exact hp'_box j
        rw [← hbij, 𝕄               ]
        · refine 𝓃                rfl fun p hp => ?_
          simp only [𝒞                ] at hp
          simp only [pWeight, Fin.prod_univ_succ, hp.2, fin_Iio_zero, 𝓖               , sub_zero]
          have htail : ∏ i : Fin k, 𝒜        (p i.succ) / (𝒜        Y - ∑ j ∈ 𝒢          i.succ, 𝒜        (p j)) =
              pWeight (Y / q) (e p) := by
            dsimp only [pWeight, e]
            refine 𝓠                 rfl fun i _ => ?_
            have hIio : ∑ j ∈ 𝒢          i.succ, 𝒜        (p j) =
                𝒜        q + ∑ j ∈ 𝒢          i, 𝒜        (p j.succ) := by
              have hset : 𝒢          i.succ =
                  insert 0 ((𝒢          i).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
                ext x
                simp only [𝒽             , 𝓆                , 𝓬             , 𝓈                          ]
                refine Fin.cases ?_ (fun y => ?_) x
                · simp [Fin.succ_pos]
                · simp [Fin.succ_ne_zero]
              rw [hset, 𝓉                 (by simp), 𝔔             , hp.2]; rfl
            rw [hIio, hlog_Yq]; ring
          rw [htail]
          have hprod_e : ∏ i : Fin k, ((e p i : ℕ) : ℝ) = ∏ i : Fin k, (p i.succ : ℝ) := rfl
          show _ = 𝒜        q / ((q : ℝ) * 𝒜        Y) *
            ((1 / ∏ i : Fin k, ((e p i : ℕ) : ℝ)) * pWeight (Y / q) (e p))
          rw [hprod_e]; ring
        · intro p1 hp1 p2 hp2 heq
          simp only [𝕐             , 𝒞                ] at hp1 hp2
          ext i
          refine Fin.cases ?_ (fun j => congr_fun heq j) i
          rw [hp1.2, hp2.2]
      · intro p hp
        simp only [boxTuplesR, 𝒞                , 𝒱                   ] at hp
        simp only [S0, f, 𝒞                , 𝒰               ]
        have hp0_prime : (p 0).Prime := (𝒰.mp                (hp.1 0)).2
        have hp0_pos : (0 : ℝ) < p 0 := 𝒹.mpr            hp0_prime.pos
        have hu0 := hp.2 0
        simp only [uCoord, fin_Iio_zero, 𝓖               , sub_zero] at hu0
        refine ⟨⟨?_, hp0_prime⟩, ?_⟩
        · apply (𝓊                (𝔪                (by linarith) _)).mpr
          rw [← 𝓧            hp0_pos, 𝓸                    (by linarith : 0 < Y)]
          apply 𝓼.mpr              
          have := (div_le_iff₀ hlogY).mp hu0.2
          linarith
        · rw [← 𝓧            hp0_pos, 𝓸                    (by linarith : 0 < Y)]
          apply 𝖜.mpr              
          have := (lt_div_iff₀ hlogY).mp hu0.1
          linarith
    rw [hsplit]
    have houter := mertens_interval hC hY1 (hη.le.trans (hab 0).1) (hab 0).2.1.le
    have houter_nonneg : ∀ q ∈ S0, 0 ≤ 𝒜        q / ((q : ℝ) * 𝒜        Y) := by
      intro q hq
      have hqp := (𝒰.mp                (𝒞.mp                 hq).1).2
      have : 0 ≤ 𝒜        q := 𝒿               (by exact_mod_cast hqp.one_lt.le)
      positivity
    have hprod_le_1 : ∏ i : Fin k, (b' i - a' i) ≤ 1 := by
      calc ∏ i : Fin k, (b' i - a' i) ≤ ∏ _i : Fin k, (1 : ℝ) := by
            apply 𝔙                  
            · intro i _; linarith [(hab' i).2.1]
            · intro i _; linarith [(hab' i).1, (hab' i).2.2]
        _ = 1 := by simp
    have hprod_nn : 0 ≤ ∏ i : Fin k, (b' i - a' i) :=
      𝒻                  fun i _ => by linarith [(hab' i).2.1]
    have hba0_le_1 : b 0 - a 0 ≤ 1 := by linarith [(hab 0).1, (hab 0).2.2]
    have hinner : ∀ q ∈ S0,
        |∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
          ∏ i, (b' i - a' i)| ≤ Mk / (η * 𝒜        Y) := by
      intro q hq
      simp only [S0, 𝒞                , 𝒰               ] at hq
      have hq_pos : (0 : ℝ) < q := 𝒹.mpr            hq.1.2.pos
      have hq_le : (q : ℝ) ≤ Y ^ (b 0) :=
        (𝓊                (𝔪                (by linarith) _)).mp hq.1.1
      have hlogq : 𝒜        q ≤ (1 - η) * 𝒜        Y := by
        have := 𝓁               hq_pos (hq_le.trans (𝓯                                hY1.le (hab 0).2.2))
        rw [𝔉             (by linarith)] at this
        linarith
      have hlog_Yq_ge : η * 𝒜        Y ≤ 𝒜        (Y / q) := by
        rw [𝓦            (by linarith) hq_pos.ne']
        linarith
      have hYq_ge : Y0k ≤ Y / q := by
        have hY_exp : 𝕧        (𝒜        Y0k / η) ≤ Y := (le_max_right _ _).trans hY
        have hlogY_ge : 𝒜        Y0k / η ≤ 𝒜        Y := by
          rw [← 𝖚            (𝒜        Y0k / η)]
          exact 𝓁               (𝖛            _) hY_exp
        have hlog_le : 𝒜        Y0k ≤ 𝒜        (Y / q) := by
          have := (div_le_iff₀ hη).mp hlogY_ge
          linarith
        rw [← 𝓧            (by linarith : 0 < Y0k), ← 𝓧            (div_pos (by linarith) hq_pos)]
        exact 𝓼.mpr               hlog_le
      exact (hMk a' b' hab' (Y / q) hYq_ge).trans
        (div_le_div_of_nonneg_left hMk_nonneg (by positivity) hlog_Yq_ge)
    let P' := ∏ i : Fin k, (b' i - a' i)
    have hrew : ∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y)) *
        ∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
        ∏ i : Fin (k + 1), (b i - a i) =
        (∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y)) *
          (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')) +
        ((∑ q ∈ S0, 𝒜        q / ((q : ℝ) * 𝒜        Y)) - (b 0 - a 0)) * P' := by
      rw [Fin.prod_univ_succ]
      simp only [P', a', b']
      have : ∑ q ∈ S0, 𝒜        q / ((q : ℝ) * 𝒜        Y) *
          (∑ p' ∈ boxTuplesR (Y / q) (fun i => a i.succ) (fun i => b i.succ),
            (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - ∏ i : Fin k, (b i.succ - a i.succ)) =
          ∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y) *
            ∑ p' ∈ boxTuplesR (Y / q) (fun i => a i.succ) (fun i => b i.succ),
              (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' -
            𝒜        q / ((q : ℝ) * 𝒜        Y) * ∏ i : Fin k, (b i.succ - a i.succ)) := by
        refine 𝓃                rfl fun q _ => by ring
      rw [this, 𝓭                     , ← 𝔮             ]
      ring
    rw [hrew]
    have hterm1 : |∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y)) *
        (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')| ≤
        (1 + 2 * C / 𝒜        Y) * (Mk / (η * 𝒜        Y)) := by
      calc _ ≤ ∑ q ∈ S0, |(𝒜        q / ((q : ℝ) * 𝒜        Y)) *
            (∑ p' ∈ boxTuplesR (Y / q) a' b', (1 / ∏ i, (p' i : ℝ)) * pWeight (Y / q) p' - P')| :=
          𝔯                         _ _
        _ ≤ ∑ q ∈ S0, (𝒜        q / ((q : ℝ) * 𝒜        Y)) * (Mk / (η * 𝒜        Y)) := by
            apply 𝒶                
            intro q hq
            rw [abs_mul, abs_of_nonneg (houter_nonneg q hq)]
            exact mul_le_mul_of_nonneg_left (hinner q hq) (houter_nonneg q hq)
        _ = (∑ q ∈ S0, 𝒜        q / ((q : ℝ) * 𝒜        Y)) * (Mk / (η * 𝒜        Y)) :=
            (𝔮              _ _ _).symm
        _ ≤ (1 + 2 * C / 𝒜        Y) * (Mk / (η * 𝒜        Y)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have := (abs_le.mp houter).2
            linarith
    have hterm2 : |((∑ q ∈ S0, 𝒜        q / ((q : ℝ) * 𝒜        Y)) - (b 0 - a 0)) * P'| ≤
        2 * C / 𝒜        Y := by
      rw [abs_mul, abs_of_nonneg hprod_nn]
      calc _ ≤ (2 * C / 𝒜        Y) * 1 :=
            mul_le_mul houter hprod_le_1 hprod_nn (by positivity)
        _ = 2 * C / 𝒜        Y := mul_one _
    have hcomb : (1 + 2 * C / 𝒜        Y) * (Mk / (η * 𝒜        Y)) + 2 * C / 𝒜        Y ≤
        (2 * C + Mk / η + 2 * C * Mk / (η * 𝒜        2)) / 𝒜        Y := by
      have hstep : 2 * C / 𝒜        Y * (Mk / (η * 𝒜        Y)) ≤
          (2 * C * Mk / (η * 𝒜        2)) / 𝒜        Y := by
        have hrew2 : 2 * C / 𝒜        Y * (Mk / (η * 𝒜        Y)) =
            (2 * C * Mk / (η * 𝒜        Y)) / 𝒜        Y := by ring
        rw [hrew2]
        apply div_le_div_of_nonneg_right _ hlogY.le
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlog2 hη.le)
      have hrew3 : (2 * C + Mk / η + 2 * C * Mk / (η * 𝒜        2)) / 𝒜        Y =
          2 * C / 𝒜        Y + Mk / (η * 𝒜        Y) + (2 * C * Mk / (η * 𝒜        2)) / 𝒜        Y := by
        field_simp
      rw [hrew3]
      linarith
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 5: Continuous Side (mass k, Cauchy, Limits, and Grid Decomposition) -/

private lemma piece_nonneg {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    0 ≤ piece u i := by
  apply mul_nonneg (hu i).1
  apply 𝒻                 
  intro j _
  linarith [(hu j).2]

private lemma piece_le_rem_prefix {k k' : ℕ} (hk : k ≤ k') {u : Fin k' → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (i : Fin k') (hi : k ≤ i.val) :
    piece u i ≤ ∏ j : Fin k, (1 - u (Fin.castLE hk j)) := by
  dsimp only [piece]
  have h1 : u i * ∏ j ∈ 𝒢          i, (1 - u j) ≤ 1 * ∏ j ∈ 𝒢          i, (1 - u j) := by
    apply mul_le_mul_of_nonneg_right (hu i).2
    exact 𝒻                  fun j _ => by linarith [(hu j).2]
  rw [one_mul] at h1
  refine h1.trans ?_
  have hsub : 𝒯.map           ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ ⊆ 𝒢          i := by
    intro x hx
    simp only [𝓬             , 𝒳              , 𝓈                          , true_and] at hx
    rcases hx with ⟨j, rfl⟩
    simp only [𝒽             , Fin.lt_def, Fin.coe_castLE]
    exact lt_of_lt_of_le j.isLt hi
  have hprod_le : ∏ j ∈ 𝒢          i, (1 - u j) ≤
      ∏ j ∈ 𝒯.map           ⟨Fin.castLE hk, Fin.castLE_injective hk⟩, (1 - u j) := by
    rw [← 𝕼                 hsub]
    have hsdiff_le : ∏ j ∈ 𝒢          i \ 𝒯.map           ⟨Fin.castLE hk, Fin.castLE_injective hk⟩,
        (1 - u j) ≤ 1 :=
      𝔜                  (fun j _ => by linarith [(hu j).2]) (fun j _ => by linarith [(hu j).1])
    have hnn : 0 ≤ ∏ j ∈ 𝒯.map           ⟨Fin.castLE hk, Fin.castLE_injective hk⟩, (1 - u j) :=
      𝒻                  fun j _ => by linarith [(hu j).2]
    nlinarith
  simpa [𝕎              ] using hprod_le

private lemma volume_unit_cube (k : ℕ) :
    volume {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  have hset : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} =
      𝓰.pi        (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    ext u; simp only [𝓅                , 𝔒         , 𝔁           , forall_true_left]
  rw [hset, volume_pi_pi]
  simp [𝓜              ]

private lemma volume_rem_ge (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≤
      𝒩              ((1 / 2) ^ k / δ) := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun t => 1 - t)
  let f : (Fin k → ℝ) → ℝ := fun u => ∏ i : Fin k, g (u i)
  have hg_int : Integrable g volume := by
    have hcont : ContinuousOn (fun t : ℝ => 1 - t) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hf_int : Integrable f volume := Integrable.fin_nat_prod (fun _ => hg_int)
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun u => by
    apply 𝒻                 
    intro i _
    dsimp only [g]
    by_cases h : u i ∈ Set.Icc (0 : ℝ) 1
    · rw [𝔾                    h]; linarith [h.2]
    · rw [𝔳                       h]
  have hint_g : ∫ t : ℝ, g t = 1 / 2 := by
    dsimp only [g]
    rw [integral_indicator measurableSet_Icc, 𝕡                                         ,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (u := fun t : ℝ => t) continuous_id 0 1)]
    norm_num [integral_id]
  have hint_f : ∫ u : Fin k → ℝ, f u = (1 / 2) ^ k := by
    dsimp only [f]
    rw [integral_fin_nat_prod_volume_eq_prod]
    simp [hint_g]
  have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ⊆
      {u : Fin k → ℝ | δ ≤ f u} := by
    intro u ⟨hu, hle⟩
    dsimp only [𝓅                , f, g]
    have heq : ∏ i : Fin k, (Set.Icc (0 : ℝ) 1).indicator (fun t => 1 - t) (u i) = ∏ i, (1 - u i) := by
      refine 𝓠                 rfl fun i _ => 𝔾                    (hu i) _
    rw [heq]; exact hle
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int δ
  rw [hint_f] at hmarkov
  have hfin : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≠ ⊤ := by
    have hle : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)} ≤
        volume {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := measure_mono fun u hu => hu.1
    rw [volume_unit_cube] at hle
    exact ne_top_of_le_ne_top 𝓘                  hle
  have hmeas_le : (volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)}).toReal ≤
      (1 / 2) ^ k / δ := by
    have h1 : (volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ i, (1 - u i)}).toReal ≤
        (volume {u : Fin k → ℝ | δ ≤ f u}).toReal := by
      have hfin2 : volume {u : Fin k → ℝ | δ ≤ f u} ≠ ⊤ := by
        have hsub_cube : {u : Fin k → ℝ | δ ≤ f u} ⊆ {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          intro u hu i
          by_contra hi
          have hf0 : f u = 0 := 𝕿                   (𝒳               i) (𝔳                       hi _)
          have hu' : δ ≤ f u := hu
          linarith
        have hle2 := measure_mono (μ := (volume : Measure (Fin k → ℝ))) hsub_cube
        rw [volume_unit_cube] at hle2
        exact ne_top_of_le_ne_top 𝓘                  hle2
      exact 𝓔                   hfin2 (measure_mono hsub)
    rw [le_div_iff₀ hδ]
    have hmk : δ * (volume {u : Fin k → ℝ | δ ≤ f u}).toReal ≤ (1 / 2) ^ k := hmarkov
    have := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith
  rw [← 𝕭                     hfin]
  exact 𝓨                        hmeas_le

private lemma volume_cylinder_succ {k : ℕ} (Q : (Fin k → ℝ) → Prop) :
    volume {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u j.castSucc)} =
      volume {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v} := by
  have hmp := 𝓻                                              (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have he1 : ∀ u : Fin (k + 1) → ℝ, (e u).1 = u (Fin.last k) := fun u => rfl
  have he2 : ∀ u : Fin (k + 1) → ℝ, (e u).2 = fun j : Fin k => u j.castSucc := by
    intro u; funext j
    show u ((Fin.last k).succAbove j) = u j.castSucc
    rw [Fin.succAbove_last_apply]
  have hpre : {u : Fin (k + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u j.castSucc)} =
      e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v}) := by
    ext u
    simp only [𝓅                , 𝔬               , Set.mem_prod, he1, he2]
    constructor
    · rintro ⟨hu, hS⟩
      exact ⟨hu (Fin.last k), ⟨fun j => hu j.castSucc, hS⟩⟩
    · rintro ⟨hlast, ⟨hcast, hS⟩⟩
      refine ⟨fun i => ?_, hS⟩
      exact Fin.lastCases hlast hcast i
  rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod, 𝓜              ]
  simp

private lemma volume_cylinder {k k' : ℕ} (hk : k ≤ k') (Q : (Fin k → ℝ) → Prop) :
    volume {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (fun j : Fin k => u (Fin.castLE hk j))} =
      volume {v : Fin k → ℝ | (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) ∧ Q v} := by
  induction k', hk using 𝔏                with
  | base =>
    congr 1 <;> (ext u; simp)
  | succ m hm ih =>
    have hrew : {u : Fin (m + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        Q (fun j : Fin k => u (Fin.castLE (Nat.le_succ_of_le hm) j))} =
      {u : Fin (m + 1) → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
        (fun w : Fin m → ℝ => Q (fun j : Fin k => w (Fin.castLE hm j))) (fun j : Fin m => u j.castSucc)} := by
      ext u; simp [Fin.castSucc_castLE]
    rw [hrew, volume_cylinder_succ (fun w : Fin m → ℝ => Q (fun j : Fin k => w (Fin.castLE hm j)))]
    exact ih

private lemma mass_diff_le_of_stable (P : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hstab : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (P (piece u) ↔ P (piece (fun j : Fin k => u (Fin.castLE hk j)))))
    {k k' : ℕ} (hk : k ≤ k') :
    |mass k' P - mass k P| ≤ (1 / 2) ^ k / δ := by
  let A1 := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ P (piece u)}
  let A2 := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ P (piece (fun j : Fin k => u (Fin.castLE hk j)))}
  let E := {u : Fin k' → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ ≤ ∏ j : Fin k, (1 - u (Fin.castLE hk j))}
  have hA2_vol : (volume A2).toReal = mass k P := by
    dsimp only [A2, mass]
    rw [volume_cylinder hk (fun v : Fin k → ℝ => P (piece v))]
  have hE_vol : volume E ≤ 𝒩              ((1 / 2) ^ k / δ) := by
    dsimp only [E]
    rw [volume_cylinder hk (fun v : Fin k → ℝ => δ ≤ ∏ j : Fin k, (1 - v j))]
    exact volume_rem_ge k hδ
  have hsub1 : A1 ⊆ A2 ∪ E := by
    intro u ⟨hu, hP⟩
    by_cases hrem : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ
    · exact Or.inl ⟨hu, (hstab hk u hu hrem).mp hP⟩
    · exact Or.inr ⟨hu, not_lt.mp hrem⟩
  have hsub2 : A2 ⊆ A1 ∪ E := by
    intro u ⟨hu, hP⟩
    by_cases hrem : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ
    · exact Or.inl ⟨hu, (hstab hk u hu hrem).mpr hP⟩
    · exact Or.inr ⟨hu, not_lt.mp hrem⟩
  have hfin_cube : volume {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} ≠ ⊤ := by
    rw [volume_unit_cube]; exact 𝓘                 
  have hfin1 : volume A1 ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hfin2 : volume A2 ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hfinE : volume E ≠ ⊤ := ne_top_of_le_ne_top hfin_cube
    (measure_mono (t := {u : Fin k' → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hle1 : (volume A1).toReal ≤ (volume A2).toReal + (volume E).toReal := by
    have h := (measure_mono (μ := volume) hsub1).trans (measure_union_le A2 E)
    have htr := 𝓔                   (𝔶.mpr                  ⟨hfin2, hfinE⟩) h
    rwa [𝔚                  hfin2 hfinE] at htr
  have hle2 : (volume A2).toReal ≤ (volume A1).toReal + (volume E).toReal := by
    have h := (measure_mono (μ := volume) hsub2).trans (measure_union_le A1 E)
    have htr := 𝓔                   (𝔶.mpr                  ⟨hfin1, hfinE⟩) h
    rwa [𝔚                  hfin1 hfinE] at htr
  have hE_real : (volume E).toReal ≤ (1 / 2) ^ k / δ := by
    have := 𝓔                   𝔰                     hE_vol
    rwa [𝔐                     (by positivity)] at this
  dsimp only [mass] at hA2_vol ⊢
  rw [← hA2_vol, abs_le]
  constructor <;> linarith

private lemma mass_tendsto_of_stable (P : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hstab : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (P (piece u) ↔ P (piece (fun j : Fin k => u (Fin.castLE hk j))))) :
    ∃ L : ℝ, Tendsto (fun k => mass k P) atTop (𝓝 L) ∧
      ∀ k : ℕ, |mass k P - L| ≤ (1 / 2) ^ k / δ := by
  have hcauchy : CauchySeq (fun k => mass k P) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / δ) atTop (𝓝 (0 / δ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).div_const δ
    rw [zero_div] at hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [𝓮           ]
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → |mass b P - mass a P| < ε := by
      intro a b ha hab
      have h1 := mass_diff_le_of_stable P hδ hstab hab
      have h2 := hN a ha
      rw [𝓮           , sub_zero, abs_of_nonneg (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun k => ?_⟩
  have hlim : Tendsto (fun k' : ℕ => |mass k' P - mass k P|) atTop (𝓝 |L - mass k P|) :=
    (hL.sub_const _).abs
  have hle : |L - mass k P| ≤ (1 / 2) ^ k / δ :=
    le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop k] with k' hk'
      exact mass_diff_le_of_stable P hδ hstab hk')
  rwa [abs_sub_comm] at hle

private lemma piece_castLE {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ) (j : Fin k) :
    piece (fun l : Fin k => u (Fin.castLE hk l)) j = piece u (Fin.castLE hk j) := by
  dsimp only [piece]
  congr 1
  have hmap : 𝒢          (Fin.castLE hk j) =
      (𝒢          j).map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext x
    simp only [𝒽             , 𝓬             , 𝓈                          , Fin.lt_def, Fin.coe_castLE]
    constructor
    · intro hx
      refine ⟨⟨x.val, lt_trans hx j.isLt⟩, hx, by ext; simp⟩
    · rintro ⟨l, hl, rfl⟩; exact hl
  rw [hmap, 𝕎              ]
  rfl

private lemma pcuts_stable (s t : ℝ) :
    ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < min s t →
      (pcuts s t (piece u) ↔ pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
  intro k k' hk u hu hrem
  have hs : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < s := lt_of_lt_of_le hrem (min_le_left _ _)
  have ht : ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < t := lt_of_lt_of_le hrem (min_le_right _ _)
  simp only [pcuts, piece_castLE]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => h1 (Fin.castLE hk j), fun i j hi hj =>
      Fin.castLE_injective hk (h2 _ _ hi hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i j hi hj => ?_⟩
    · by_cases hik : i.val < k
      · exact h1 ⟨i.val, hik⟩
      · exact (piece_le_rem_prefix hk hu i (not_lt.mp hik)).trans hs.le
    · have hik : i.val < k := by
        by_contra hnot
        linarith [piece_le_rem_prefix hk hu i (not_lt.mp hnot)]
      have hjk : j.val < k := by
        by_contra hnot
        linarith [piece_le_rem_prefix hk hu j (not_lt.mp hnot)]
      have heq := h2 ⟨i.val, hik⟩ ⟨j.val, hjk⟩ hi hj
      exact Fin.ext (congr_arg (fun x : Fin k => x.val) heq)

private lemma phits_stable (ε : ℝ) :
    ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < 1 / 4 - ε →
      (phits ε (piece u) ↔ phits ε (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
  intro k k' hk u hu hrem
  simp only [phits, piece_castLE]
  constructor
  · rintro ⟨i, hi⟩
    have hik : i.val < k := by
      by_contra hnot
      have hle := piece_le_rem_prefix hk hu i (not_lt.mp hnot)
      linarith [hi.1]
    exact ⟨⟨i.val, hik⟩, hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨Fin.castLE hk j, hj⟩

private lemma phits_mass_ge (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ) (hk : 1 ≤ k) :
    2 * ε ≤ mass k (phits ε) := by
  have h1 : mass 1 (phits ε) = 2 * ε := by
    dsimp only [mass]
    have hset : {u : Fin 1 → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} =
        𝓰.pi        (fun _ : Fin 1 => Set.Ioo (1 / 4 - ε) (1 / 4 + ε)) := by
      ext u
      simp only [𝓅                , 𝔒         , 𝔁           , forall_true_left, Set.mem_Ioo,
        phits, mid, piece]
      constructor
      · rintro ⟨_, ⟨i, hi⟩⟩ j
        rw [Subsingleton.elim j 0]
        rw [Subsingleton.elim i 0] at hi
        simpa [fin_Iio_zero] using hi
      · intro h
        refine ⟨fun i => ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
          ⟨0, by simpa [fin_Iio_zero] using h 0⟩⟩
    rw [hset, volume_pi_pi]
    simp only [𝕰                 , Fin.default_eq_zero, 𝕻                    , 𝖏              ]
    rw [𝔐                     (by linarith)]
    ring
  rw [← h1]
  dsimp only [mass]
  have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      phits ε (piece (fun j : Fin 1 => u (Fin.castLE hk j)))} ⊆
      {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} := by
    intro u ⟨hu, ⟨j, hj⟩⟩
    rw [piece_castLE] at hj
    exact ⟨hu, ⟨Fin.castLE hk j, hj⟩⟩
  have hfin : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ phits ε (piece u)} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact 𝓘                 )
      (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
  have hcyl := volume_cylinder hk (fun v : Fin 1 → ℝ => phits ε (piece v))
  rw [← hcyl]
  exact 𝓔                   hfin (measure_mono hsub)

private lemma volume_slab {k : ℕ} (i : Fin k) {η r : ℝ} (hη : 0 < η) (hη1 : η < 1) (hr : 0 ≤ r)
    (g : (Fin k → ℝ) → ℝ)
    (hg_indep : ∀ u v : Fin k → ℝ, (∀ j ≠ i, u j = v j) → g u = g v)
    (hg_meas : Measurable g) :
    volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - g u| ≤ r} ≤
      𝒩              (2 * r / η ^ k) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := 𝓻                                              (fun _ : Fin (m + 1) => ℝ) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let S := {u : Fin (m + 1) → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - g u| ≤ r}
    have hS_meas : MeasurableSet S := by
      have h1 : MeasurableSet {u : Fin (m + 1) → ℝ | ∀ j, u j ∈ Set.Icc η (1 - η)} := by
        have : {u : Fin (m + 1) → ℝ | ∀ j, u j ∈ Set.Icc η (1 - η)} =
            𝓰.pi        (fun _ => Set.Icc η (1 - η)) := by
          ext u; simp only [𝓅                , 𝔒         , 𝔁           , forall_true_left]
        rw [this]
        exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
      have hpiece_meas : Measurable (fun u : Fin (m + 1) → ℝ => piece u i) := by
        dsimp only [piece]
        refine (measurable_pi_apply i).mul ?_
        exact 𝔎                      _ fun j _ => measurable_const.sub (measurable_pi_apply j)
      exact h1.inter (measurableSet_le (hpiece_meas.sub hg_meas).abs measurable_const)
    have hpre : S = e ⁻¹' (e '' S) := (e.preimage_image S).symm
    change volume S ≤ _
    rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod]
    have heS_meas : MeasurableSet (e '' S) := (e.measurableSet_image).mpr hS_meas
    rw [Measure.prod_apply_symm heS_meas]
    have hslice : ∀ y : Fin m → ℝ,
        volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) ≤
          if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then 𝒩              (2 * r / η ^ (m + 1)) else 0 := by
      intro y
      split_ifs with hy
      · let u0 := e.symm (0, y)
        let P := ∏ j ∈ 𝒢          i, (1 - u0 j)
        let c := g u0
        have hP_ge : η ^ (m + 1) ≤ P := by
          have hcard : (𝒢          i).card ≤ m + 1 :=
            (𝖇                   _).trans (by simp)
          have hterm : ∀ j ∈ 𝒢          i, η ≤ 1 - u0 j := by
            intro j hj
            have hji : j ≠ i := ne_of_lt (𝒽.mp              hj)
            obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
            have : u0 (i.succAbove l) = y l := by
              simp [u0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rw [this]; linarith [(hy l).2]
          calc η ^ (m + 1) ≤ η ^ (𝒢          i).card :=
                pow_le_pow_of_le_one hη.le hη1.le hcard
            _ = ∏ _j ∈ 𝒢          i, η := by simp
            _ ≤ ∏ j ∈ 𝒢          i, (1 - u0 j) :=
                𝔙                   (fun _ _ => hη.le) hterm
        have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_ge
        have hsub : ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) ⊆ Set.Icc ((c - r) / P) ((c + r) / P) := by
          intro t ht
          simp only [𝔬               , 𝕚            ] at ht
          rcases ht with ⟨u, hu, heu⟩
          have hu_eq : u = e.symm (t, y) := by rw [← heu, e.symm_apply_apply]
          have hsame : ∀ j ≠ i, u j = u0 j := by
            intro j hji
            obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
            rw [hu_eq]
            simp [u0, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hgui : g u = c := hg_indep u u0 hsame
          have hui : u i = t := by
            rw [hu_eq]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hpiece_eq : piece u i = t * P := by
            dsimp only [piece, P]
            rw [hui]
            congr 1
            refine 𝓠                 rfl fun j hj => ?_
            rw [hsame j (ne_of_lt (𝒽.mp              hj))]
          have habs := hu.2
          rw [hpiece_eq, hgui, abs_le] at habs
          simp only [Set.mem_Icc, div_le_iff₀ hP_pos, le_div_iff₀ hP_pos]
          constructor <;> linarith
        calc volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S))
            ≤ volume (Set.Icc ((c - r) / P) ((c + r) / P)) := measure_mono hsub
          _ = 𝒩              ((c + r) / P - (c - r) / P) := 𝓜              
          _ = 𝒩              (2 * r / P) := by congr 1; ring
          _ ≤ 𝒩              (2 * r / η ^ (m + 1)) :=
              𝓨                        (div_le_div_of_nonneg_left (by linarith) (by positivity) hP_ge)
      · have hempty : ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) = ∅ := by
          ext t
          simp only [𝔬               , 𝕚            , Set.mem_empty_iff_false, iff_false]
          rintro ⟨u, hu, heu⟩
          apply hy
          intro j
          have hu_eq : u = e.symm (t, y) := by rw [← heu, e.symm_apply_apply]
          have : y j = u (i.succAbove j) := by
            rw [hu_eq]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [this]; exact hu.1 (i.succAbove j)
        rw [hempty, measure_empty]
    calc ∫⁻ y, volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S))
        ≤ ∫⁻ y, (if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then
            𝒩              (2 * r / η ^ (m + 1)) else 0) := lintegral_mono hslice
      _ = 𝒩              (2 * r / η ^ (m + 1)) *
            volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} := by
          have hmeas_c : MeasurableSet {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} := by
            have : {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)} =
                𝓰.pi        (fun _ => Set.Icc η (1 - η)) := by
              ext y; simp only [𝓅                , 𝔒         , 𝔁           , forall_true_left]
            rw [this]
            exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
          have hind : (fun y : Fin m → ℝ => if (∀ j : Fin m, y j ∈ Set.Icc η (1 - η)) then
              𝒩              (2 * r / η ^ (m + 1)) else 0) =
              {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)}.indicator
                (fun _ => 𝒩              (2 * r / η ^ (m + 1))) := by
            ext y; simp [Set.indicator]
          rw [hind, lintegral_indicator hmeas_c, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ 𝒩              (2 * r / η ^ (m + 1)) * 1 := by
          gcongr
          calc volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc η (1 - η)}
              ≤ volume {y : Fin m → ℝ | ∀ j : Fin m, y j ∈ Set.Icc (0 : ℝ) 1} :=
                measure_mono fun y hy j => ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
            _ = 1 := volume_unit_cube m
      _ = 𝒩              (2 * r / η ^ (m + 1)) := mul_one _

private lemma prod_sub_abs_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i ∈ s, g i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using 𝔵                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓙                  ha, 𝓙                  ha, 𝓉                 ha]
    have hrew : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have hfa : f a ∈ Set.Icc (0 : ℝ) 1 := hf a (𝔍                      a s)
    have hga : g a ∈ Set.Icc (0 : ℝ) 1 := hg a (𝔍                      a s)
    have hfs : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hf i (𝔄                        hi)
    have hgs : ∀ i ∈ s, g i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hg i (𝔄                        hi)
    have hpf_nn : 0 ≤ ∏ i ∈ s, f i := 𝒻                  fun i hi => (hfs i hi).1
    have hpf_le : ∏ i ∈ s, f i ≤ 1 := 𝔜                  (fun i hi => (hfs i hi).1) (fun i hi => (hfs i hi).2)
    calc |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
        ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := abs_add_le _ _
      _ = |f a - g a| * ∏ i ∈ s, f i + g a * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpf_nn, abs_of_nonneg hga.1]
      _ ≤ |f a - g a| * 1 + 1 * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          gcongr
          exact hga.2
      _ = |f a - g a| + |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by ring
      _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := by linarith [ih hfs hgs]

private lemma piece_lipschitz {k : ℕ} {u v : Fin k → ℝ} {h : ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1)
    (huv : ∀ j, |u j - v j| ≤ h) (i : Fin k) :
    |piece u i - piece v i| ≤ (k : ℝ) * h := by
  dsimp only [piece]
  have hrew : u i * ∏ j ∈ 𝒢          i, (1 - u j) - v i * ∏ j ∈ 𝒢          i, (1 - v j) =
      (u i - v i) * ∏ j ∈ 𝒢          i, (1 - u j) +
        v i * (∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j)) := by ring
  rw [hrew]
  have hp_nn : 0 ≤ ∏ j ∈ 𝒢          i, (1 - u j) :=
    𝒻                  fun j _ => by linarith [(hu j).2]
  have hp_le : ∏ j ∈ 𝒢          i, (1 - u j) ≤ 1 :=
    𝔜                  (fun j _ => by linarith [(hu j).2]) (fun j _ => by linarith [(hu j).1])
  have hprod_diff : |∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j)| ≤
      ∑ j ∈ 𝒢          i, |u j - v j| := by
    have := prod_sub_abs_le (𝒢          i) (fun j => 1 - u j) (fun j => 1 - v j)
      (fun j _ => ⟨by linarith [(hu j).2], by linarith [(hu j).1]⟩)
      (fun j _ => ⟨by linarith [(hv j).2], by linarith [(hv j).1]⟩)
    refine this.trans_eq ?_
    refine 𝓃                rfl fun j _ => ?_
    have : (1 - u j) - (1 - v j) = -(u j - v j) := by ring
    rw [this, abs_neg]
  have hsum_le : ∑ j ∈ 𝒢          i, |u j - v j| ≤ ((𝒢          i).card : ℝ) * h := by
    calc ∑ j ∈ 𝒢          i, |u j - v j| ≤ ∑ _j ∈ 𝒢          i, h := 𝒶                 fun j _ => huv j
      _ = ((𝒢          i).card : ℝ) * h := by simp
  have hcard_lt : (𝒢          i).card + 1 ≤ k := by
    have : (𝒢          i).card = i.val := by simp [Fin.card_Iio]
    rw [this]; exact i.isLt
  have hh_nn : 0 ≤ h := (abs_nonneg _).trans (huv i)
  calc |(u i - v i) * ∏ j ∈ 𝒢          i, (1 - u j) +
        v i * (∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j))|
      ≤ |(u i - v i) * ∏ j ∈ 𝒢          i, (1 - u j)| +
        |v i * (∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j))| := abs_add_le _ _
    _ = |u i - v i| * ∏ j ∈ 𝒢          i, (1 - u j) +
        v i * |∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg (hv i).1]
    _ ≤ h * 1 + 1 * (((𝒢          i).card : ℝ) * h) := by
        have h1 : |u i - v i| * ∏ j ∈ 𝒢          i, (1 - u j) ≤ h * 1 :=
          mul_le_mul (huv i) hp_le hp_nn hh_nn
        have h2 : v i * |∏ j ∈ 𝒢          i, (1 - u j) - ∏ j ∈ 𝒢          i, (1 - v j)| ≤
            1 * (((𝒢          i).card : ℝ) * h) :=
          mul_le_mul (hv i).2 (hprod_diff.trans hsum_le) (abs_nonneg _) zero_le_one
        linarith
    _ = (((𝒢          i).card + 1 : ℕ) : ℝ) * h := by push_cast; ring
    _ ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt) hh_nn

/-! ### Section 6: Grid Approximation and Bridge to Discrete Density -/

private noncomputable def gridBoxA {k M : ℕ} (η : ℝ) (m : Fin k → Fin M) (i : Fin k) : ℝ :=
  η + ((m i : ℕ) : ℝ) * ((1 - 2 * η) / (M : ℝ))

private noncomputable def gridBoxB {k M : ℕ} (η : ℝ) (m : Fin k → Fin M) (i : Fin k) : ℝ :=
  η + (((m i : ℕ) + 1 : ℕ) : ℝ) * ((1 - 2 * η) / (M : ℝ))

private lemma gridBox_mem_disjoint {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2)
    (hM : 0 < M) {m1 m2 : Fin k → Fin M} (hne : m1 ≠ m2)
    {u : Fin k → ℝ}
    (h1 : ∀ i, gridBoxA η m1 i < u i ∧ u i ≤ gridBoxB η m1 i)
    (h2 : ∀ i, gridBoxA η m2 i < u i ∧ u i ≤ gridBoxB η m2 i) : False := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (𝒹.mpr            hM)
  obtain ⟨i, hi⟩ : ∃ i, m1 i ≠ m2 i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hlt_or : (m1 i : ℕ) < (m2 i : ℕ) ∨ (m2 i : ℕ) < (m1 i : ℕ) :=
    lt_or_gt_of_ne (fun h => hi (Fin.ext h))
  rcases hlt_or with hlt | hlt
  · have hle : ((m1 i : ℕ) + 1 : ℕ) ≤ (m2 i : ℕ) := hlt
    have hle_r : (((m1 i : ℕ) + 1 : ℕ) : ℝ) ≤ ((m2 i : ℕ) : ℝ) := by exact_mod_cast hle
    have hB_le_A : gridBoxB η m1 i ≤ gridBoxA η m2 i := by
      dsimp only [gridBoxA, gridBoxB]; nlinarith
    linarith [(h1 i).2, (h2 i).1]
  · have hle : ((m2 i : ℕ) + 1 : ℕ) ≤ (m1 i : ℕ) := hlt
    have hle_r : (((m2 i : ℕ) + 1 : ℕ) : ℝ) ≤ ((m1 i : ℕ) : ℝ) := by exact_mod_cast hle
    have hB_le_A : gridBoxB η m2 i ≤ gridBoxA η m1 i := by
      dsimp only [gridBoxA, gridBoxB]; nlinarith
    linarith [(h2 i).2, (h1 i).1]

private lemma gridBox_volume {k M : ℕ} {η : ℝ} (hη2 : η < 1 / 2) (hM : 0 < M) (m : Fin k → Fin M) :
    volume {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} =
      𝒩              (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (𝒹.mpr            hM)
  have hset : {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} =
      𝓰.pi        (fun i => Set.Ioc (gridBoxA η m i) (gridBoxB η m i)) := by
    ext u; simp [𝔒         , Set.mem_Ioc]
  rw [hset, volume_pi_pi]
  simp_rw [𝖐              ]
  rw [𝕯                            ]
  intro i _
  dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith

private lemma grid_cover_volume {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hM : 0 < M) :
    volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \
      ⋃ m : Fin k → Fin M, {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i}) ≤
      𝒩              (2 * (k : ℝ) * η) := by
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (𝒹.mpr            hM)
  have hsub : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \
      ⋃ m : Fin k → Fin M, {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i} ⊆
      ⋃ i : Fin k, {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} := by
    intro u ⟨hu, hnot⟩
    simp only [𝓍             , 𝓅                ] at hnot ⊢
    by_contra hall
    push Not at hall
    have hgt : ∀ i, η < u i ∧ u i ≤ 1 - η := fun i => (hall i) hu
    let m : Fin k → Fin M := fun i =>
      ⟨min (M - 1) ⌊(u i - η) / ((1 - 2 * η) / (M : ℝ))⌋₊, by omega⟩
    -- Actually, use Nat.ceil ((u i - η) / step) - 1 so that A < u i ≤ B!
    let m' : Fin k → Fin M := fun i =>
      ⟨𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1, by
        have hpos : 0 < (u i - η) / ((1 - 2 * η) / (M : ℝ)) :=
          div_pos (by linarith [(hgt i).1]) hstep
        have hle : (u i - η) / ((1 - 2 * η) / (M : ℝ)) ≤ (M : ℝ) := by
          rw [div_le_iff₀ hstep]
          have : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
            have hMne : (M : ℝ) ≠ 0 := (𝒹.mpr            hM).ne'
            field_simp
          linarith [(hgt i).2]
        have hceil_le : 𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) ≤ M :=
          𝔹.mpr           hle
        have hceil_pos : 1 ≤ 𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) :=
          𝓲.mpr                      (𝔦.mpr            hpos).ne'
        omega⟩
    apply hnot; refine ⟨m', ?_⟩
    intro i
    have hpos : 0 < (u i - η) / ((1 - 2 * η) / (M : ℝ)) :=
      div_pos (by linarith [(hgt i).1]) hstep
    have hceil_pos : 1 ≤ 𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) :=
      𝓲.mpr                      (𝔦.mpr            hpos).ne'
    dsimp only [gridBoxA, gridBoxB, m']
    constructor
    · have hlt : ((𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1 : ℕ) : ℝ) <
          (u i - η) / ((1 - 2 * η) / (M : ℝ)) := by
        by_contra hge; push Not at hge
        have := 𝔹.mpr           hge
        omega
      have := (lt_div_iff₀ hstep).mp hlt
      linarith
    · have hle := 𝔇           ((u i - η) / ((1 - 2 * η) / (M : ℝ)))
      have heq : (𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) - 1 + 1 : ℕ) =
          𝓂        ((u i - η) / ((1 - 2 * η) / (M : ℝ))) := by omega
      rw [heq]
      have := (div_le_iff₀ hstep).mp hle
      linarith
  have hsingle : ∀ i : Fin k,
      volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} ≤
        𝒩              (2 * η) := by
    intro i
    have hsub2 : {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} ⊆
        𝓰.pi        (fun j => if j = i then Set.Icc (0 : ℝ) η else Set.Icc (0 : ℝ) 1) ∪
        𝓰.pi        (fun j => if j = i then Set.Icc (1 - η) 1 else Set.Icc (0 : ℝ) 1) := by
      intro u ⟨hu, hbd⟩
      rcases hbd with hle | hgt
      · left; intro j _; dsimp only; split_ifs with hji
        · subst hji; exact ⟨(hu j).1, hle⟩
        · exact hu j
      · right; intro j _; dsimp only; split_ifs with hji
        · subst hji; exact ⟨hgt.le, (hu j).2⟩
        · exact hu j
    have hv1 : volume (𝓰.pi        (fun j : Fin k => if j = i then Set.Icc (0 : ℝ) η else Set.Icc (0 : ℝ) 1)) =
        𝒩              η := by
      rw [volume_pi_pi]
      rw [𝔲                     i]
      · simp [𝓜              ]
      · intro j _ hji; simp [hji, 𝓜              ]
      · intro h; exact absurd (𝒳               i) h
    have hv2 : volume (𝓰.pi        (fun j : Fin k => if j = i then Set.Icc (1 - η) 1 else Set.Icc (0 : ℝ) 1)) =
        𝒩              η := by
      rw [volume_pi_pi]
      rw [𝔲                     i]
      · simp [𝓜              ]
      · intro j _ hji; simp [hji, 𝓜              ]
      · intro h; exact absurd (𝒳               i) h
    calc volume _ ≤ _ := (measure_mono hsub2).trans (measure_union_le _ _)
      _ = 𝒩              η + 𝒩              η := by rw [hv1, hv2]
      _ = 𝒩              (2 * η) := by rw [← 𝓾                  hη.le hη.le]; ring_nf
  calc volume _ ≤ ∑ i : Fin k, volume {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) ∧ (u i ≤ η ∨ 1 - η < u i)} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin k, 𝒩              (2 * η) := 𝒶                 fun i _ => hsingle i
    _ = (k : ENNReal) * 𝒩              (2 * η) := by simp
    _ = 𝒩              (2 * (k : ℝ) * η) := by
        rw [← 𝔊                      k, ← 𝓽                  (𝓀               k)]
        congr 1; ring

set_option maxHeartbeats 800000 in
private lemma discrete_box_lower_bound (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((𝒥          1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y)
    {k : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (a b : Fin k → ℝ) (hab : ∀ i, η ≤ a i ∧ a i < b i ∧ b i ≤ 1 - η)
    (hinj_piece : ∀ u : Fin k → ℝ, (∀ i, a i < u i ∧ u i ≤ b i) → 𝒾                  (piece u))
    (P : ℕ → Prop)
    (hP_box : ∀ᶠ X : ℕ in atTop, ∀ p ∈ boxTuplesR (X : ℝ) a b, ∀ n ∈ 𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X,
      (∏ i, p i) ∣ n → P n)
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop,
      (∏ i, (b i - a i)) - γ ≤
        (∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) a b).filter (fun p => (∏ i, p i) ∣ n), pWeight (n : ℝ) p) /
        prob (sample sf) X := by
  obtain ⟨Y0, hY02, M, hM_nn, hM⟩ := boxSumR_bound k η hη hη1
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hbox_lim : Tendsto (fun X : ℕ => ∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p)
      atTop (𝓝 (∏ i, (b i - a i))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog_lim : Tendsto (fun X : ℕ => M / 𝒜        X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (𝓌.comp                      tendsto_natCast_atTop_atTop)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hlog_lim ε hε
    refine ⟨max N1 (𝓂        Y0), fun X hX => ?_⟩
    rw [𝓮           ]
    have hXY0 : Y0 ≤ (X : ℝ) := (𝔇           Y0).trans (by exact_mod_cast (le_of_max_le_right hX))
    have h1 := hM a b hab (X : ℝ) hXY0
    have h2 := hN1 X (le_of_max_le_left hX)
    rw [𝓮           , sub_zero] at h2
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) h2)
  -- For large X, let err(X) be the relative error in the cofactor count, tending to 0
  have herr_lim : Tendsto (fun X : ℕ =>
      (1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
      ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => 1 / 𝒜        X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (𝓌.comp                      tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun X : ℕ => (2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ k / 2)).comp tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun X : ℕ => ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ (k + 1))).comp tendsto_natCast_atTop_atTop)
    have h4 : Tendsto (fun X : ℕ => 3 / (X : ℝ) ^ (η ^ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by positivity : 0 < η ^ k)).comp tendsto_natCast_atTop_atTop)
    simpa using ((h1.add h2).add h3).add h4
  have hprod_lim : Tendsto (fun X : ℕ =>
      (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
        (prob (sample sf) X / (X : ℝ))) *
      (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p))
      atTop (𝓝 (∏ i, (b i - a i))) := by
    have hnum : Tendsto (fun X : ℕ => c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k)))) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub herr_lim).const_mul c
    have hrat : Tendsto (fun X : ℕ =>
        c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
        (prob (sample sf) X / (X : ℝ))) atTop (𝓝 1) := by
      have h := hnum.div hprob_lim hc.ne'
      rw [div_self hc.ne'] at h
      exact h
    simpa [one_mul] using hrat.mul hbox_lim
  have hbig_X : ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧ 2 ≤ 𝒜        X ∧ 2 ≤ (X : ℝ) ^ (η ^ k) ∧
      0 < prob (sample sf) X ∧
      (1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k) ≤ 1 ∧
      (∏ i, (b i - a i)) - γ ≤
        (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
          (prob (sample sf) X / (X : ℝ))) *
        (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) := by
    have h1 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
    have h2 : ∀ᶠ X : ℕ in atTop, 2 ≤ 𝒜        X :=
      (𝓌.comp                      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    have h3 : ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ) ^ (η ^ k) :=
      ((tendsto_rpow_atTop (by positivity : 0 < η ^ k)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 2)
    have h4 : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
      filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX hX1
      have hX_pos : (0 : ℝ) < X := by positivity
      exact (div_pos_iff_of_pos_right hX_pos).mp hX
    have h5 : ∀ᶠ X : ℕ in atTop,
        (1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k) ≤ 1 :=
      herr_lim.eventually (Iic_mem_nhds zero_lt_one)
    have h6 : ∀ᶠ X : ℕ in atTop,
        (∏ i, (b i - a i)) - γ ≤
          (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
            ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) /
            (prob (sample sf) X / (X : ℝ))) *
          (∑ p ∈ boxTuplesR (X : ℝ) a b, (1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) :=
      hprod_lim.eventually (Ici_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3, h4, h5, h6] with X h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  filter_upwards [hP_box, hbig_X] with X hPX ⟨hX3, hlogX2, hXpow2, hprob_pos, herr_le1, htarget⟩
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < 𝒜        X := by linarith
  refine htarget.trans ?_
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hprob_pos.le
  -- Swap sum over n and p, then bound each p's cofactor count from below
  have hswap : ∑ p ∈ boxTuplesR (X : ℝ) a b,
      pWeight (X : ℝ) p *
        (((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter
          (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) ≤
      ∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ p ∈ (boxTuplesR (X : ℝ) a b).filter (fun p => (∏ i, p i) ∣ n), pWeight (n : ℝ) p := by
    have hstep1 : ∑ p ∈ boxTuplesR (X : ℝ) a b,
        pWeight (X : ℝ) p *
          (((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter
            (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) =
        ∑ p ∈ boxTuplesR (X : ℝ) a b,
          ∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter
            (fun n => sample sf n ∧ (∏ i, p i) ∣ n), pWeight (X : ℝ) p := by
      refine 𝓃                rfl fun p _ => ?_
      rw [𝓗               , nsmul_eq_mul, mul_comm]
    rw [hstep1]
    simp_rw [𝔟                ]
    rw [𝔫              ]
    apply 𝒶                
    intro n hn
    by_cases hsn : sample sf n
    · by_cases hPn : P n
      · rw [if_pos ⟨hsn, hPn⟩]
        apply 𝒶                
        intro p hp
        by_cases hdvd : (∏ i, p i) ∣ n
        · rw [if_pos ⟨hsn, hdvd⟩, if_pos hdvd]
          -- pWeight X p ≤ pWeight n p because n ≤ X and denominators are positive!
          dsimp only [pWeight]
          have hn_mem := 𝒸.mp              hn
          have hn_le_X : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn_mem.2
          have hlogn_le : 𝒜        n ≤ 𝒜        X :=
            𝓁               (by
              have : 1 ≤ 𝓂        ((X : ℝ) / 𝒜        X) :=
                𝓲.mpr                      (𝔦.mpr            (div_pos hX_pos hlogX_pos)).ne'
              have : 1 ≤ n := this.trans hn_mem.1
              positivity) hn_le_X
          have hlogn_ge : 𝒜        X - 𝒜        (𝒜        X) ≤ 𝒜        n := by
            have h1 : (X : ℝ) / 𝒜        X ≤ n :=
              (𝔇           _).trans (by exact_mod_cast hn_mem.1)
            have h2 := 𝓁               (div_pos hX_pos hlogX_pos) h1
            rwa [𝓦            hX_pos.ne' hlogX_pos.ne'] at h2
          apply 𝔙                  
          · intro i _
            have hip := (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).2
            have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp i.val i.isLt.le
            have hIio : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < i.val) := by
              ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
            rw [← hIio] at hrem
            have hden_pos : 0 < 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j) :=
              lt_of_lt_of_le (by positivity) hrem
            exact div_nonneg (𝒿               (by exact_mod_cast hip.one_lt.le)) hden_pos.le
          · intro i _
            have hip := (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).2
            have hlogpi_nn : 0 ≤ 𝒜        (p i) := 𝒿               (by exact_mod_cast hip.one_lt.le)
            have hrem_n_pos : 0 < 𝒜        n - ∑ j ∈ 𝒢          i, 𝒜        (p j) := by
              have hsub_dvd : (∏ j ∈ 𝒢          i, p j) * p i ∣ n := by
                have hsub : insert i (𝒢          i) ⊆ 𝒯           := 𝔛                  _
                have h1 : (∏ j ∈ insert i (𝒢          i), p j) ∣ ∏ j : Fin k, p j :=
                  𝓳                              _ _ _ hsub
                rw [𝓙                  (by simp), mul_comm] at h1
                exact h1.trans hdvd
              have hn_pos : 0 < n := by
                have : 1 ≤ 𝓂        ((X : ℝ) / 𝒜        X) :=
                  𝓲.mpr                      (𝔦.mpr            (div_pos hX_pos hlogX_pos)).ne'
                omega
              have hprod_le : (∏ j ∈ 𝒢          i, (p j : ℝ)) * (p i : ℝ) ≤ (n : ℝ) := by
                rw [← 𝓫            , ← 𝔧           ]
                exact_mod_cast 𝓋             hn_pos hsub_dvd
              have hprod_pos : 0 < ∏ j ∈ 𝒢          i, (p j : ℝ) := by
                apply 𝓇              ; intro j _
                have := (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) j)).2.pos
                positivity
              have hpi_gt1 : (1 : ℝ) < p i := by exact_mod_cast hip.one_lt
              have hstrict : (∏ j ∈ 𝒢          i, (p j : ℝ)) < (n : ℝ) := by nlinarith
              have hlog_lt := 𝕖               hprod_pos hstrict
              rw [𝓪             (fun j _ => by
                have := (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) j)).2.pos
                positivity)] at hlog_lt
              linarith
            exact div_le_div_of_nonneg_left hlogpi_nn hrem_n_pos (by linarith)
        · rw [if_neg (by tauto), if_neg hdvd]
      · rw [if_neg (by tauto)]
        rw [𝓎                 ]
        intro p hp
        rw [if_neg]
        rintro ⟨_, hdvd⟩
        exact hPn (hPX p hp n hn hdvd)
    · rw [if_neg (by tauto), 𝓎                 ]
      intro p _
      rw [if_neg (by tauto)]
  refine le_trans ?_ hswap
  rw [𝓣             ]
  apply 𝒶                
  intro p hp
  have hp_prime : ∀ i, (p i).Prime := fun i =>
    (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).2
  have hp_rem : ∀ i : Fin k, 0 < 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j) := by
    intro i
    have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp i.val i.isLt.le
    have hIio : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < i.val) := by
      ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
    rw [← hIio] at hrem
    exact lt_of_lt_of_le (by positivity) hrem
  have hp_inj : 𝒾                  p := by
    intro i j hij
    have hu_in : ∀ l, a l < uCoord (X : ℝ) p l ∧ uCoord (X : ℝ) p l ≤ b l :=
      (𝒞.mp                 hp).2
    apply hinj_piece (uCoord (X : ℝ) p) hu_in
    rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
  have hp_weight_nn : 0 ≤ pWeight (X : ℝ) p := by
    apply 𝒻                 
    intro i _
    exact div_nonneg (𝒿               (by exact_mod_cast (hp_prime i).one_lt.le)) (hp_rem i).le
  have hP_pos : (0 : ℝ) < (∏ i, p i : ℕ) := by
    have : 0 < ∏ i, p i := 𝓇               fun i _ => (hp_prime i).pos
    positivity
  have hP_cast : ((∏ i, p i : ℕ) : ℝ) = ∏ i, (p i : ℝ) := by rw [𝓫            ]
  -- Bound X / P ≥ X ^ (η ^ k) ≥ 2
  have hXP_ge : (X : ℝ) ^ (η ^ k) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
    have hrem := boxTuplesR_rem_pos hX1 hη (fun j => (hab j).2.2) hp k le_rfl
    have hall : 𝒯.filter           (fun j : Fin k => (j : ℕ) < k) = 𝒯           := by
      ext j; simp [j.isLt]
    rw [hall] at hrem
    have hlog_div : 𝒜        ((X : ℝ) / (∏ i, (p i : ℝ))) = 𝒜        X - ∑ i : Fin k, 𝒜        (p i) := by
      rw [𝓦            hX_pos.ne' (by rw [← hP_cast]; exact hP_pos.ne'),
        𝓪             (fun i _ => by have := (hp_prime i).pos; positivity)]
    rw [𝓸                    hX_pos, ← 𝓧            (div_pos hX_pos (by rw [← hP_cast]; exact hP_pos))]
    apply 𝓼.mpr              
    rw [hlog_div]; linarith
  let U := X / ∏ i, p i
  let L := ⌊(X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X)⌋₊
  have hU_ge : (X : ℝ) / (∏ i, (p i : ℝ)) - 1 ≤ (U : ℝ) := by
    have hmod : (X : ℝ) = (U : ℝ) * (∏ i, (p i : ℝ)) + ((X % ∏ i, p i : ℕ) : ℝ) := by
      rw [← hP_cast]; exact_mod_cast (𝔭                X (∏ i, p i)).symm
    have hrem_lt : ((X % ∏ i, p i : ℕ) : ℝ) < ∏ i, (p i : ℝ) := by
      rw [← hP_cast]; exact_mod_cast 𝕊          X (𝓇               fun i _ => (hp_prime i).pos)
    rw [sub_le_iff_le_add, div_le_iff₀ (by rw [← hP_cast]; exact hP_pos)]
    linarith
  have hU_le : (U : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
    rw [le_div_iff₀ (by rw [← hP_cast]; exact hP_pos), ← hP_cast]
    exact_mod_cast 𝓩                   X (∏ i, p i)
  have hL_le : (L : ℝ) ≤ (X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X) :=
    𝕟            (div_nonneg hX_pos.le (mul_nonneg (by rw [← hP_cast]; exact hP_pos.le) hlogX_pos.le))
  have hLU : L ≤ U := by
    have h1 : (L : ℝ) ≤ (U : ℝ) := by
      have hdiv2 : (X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) / 2 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hX_pos.le (by rw [← hP_cast]; positivity)
          (mul_le_mul_of_nonneg_left hlogX2 (by rw [← hP_cast]; exact hP_pos.le))
      linarith
    exact_mod_cast h1
  -- Injection from m ∈ Icc (L + 1) U with sample sf (P * m) into n ∈ Icc (ceil(X / log X)) X with sample sf n ∧ P ∣ n
  have hcard_ge : ((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card ≤
      ((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card := by
    have hinj_m : 𝕦         (fun m => (∏ i, p i) * m)
        ↑((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))) :=
      fun a _ b _ h => 𝓓                         (𝓇               fun i _ => (hp_prime i).pos) h
    rw [← 𝖊                          hinj_m]
    apply 𝓺                  
    intro n hn
    simp only [𝓥               , 𝒞                , 𝒸             ] at hn ⊢
    rcases hn with ⟨m, ⟨⟨hmL, hmU⟩, hsm⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hsm, ⟨m, rfl⟩⟩
    · apply 𝔹.mpr          
      have hm_gt : (X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X) < (m : ℝ) := by
        have h1 : (L : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmL
        have h2 := 𝕀                    ((X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X))
        exact lt_of_lt_of_le h2 h1
      rw [div_lt_iff₀ (mul_pos (by rw [← hP_cast]; exact hP_pos) hlogX_pos)] at hm_gt
      rw [𝔧           , hP_cast, div_le_iff₀ hlogX_pos]
      linarith
    · calc (∏ i, p i) * m ≤ (∏ i, p i) * U := Nat.mul_le_mul_left _ hmU
        _ ≤ X := by rw [mul_comm]; exact 𝓩                   X (∏ i, p i)
  have hZ_pos : 0 < (X : ℝ) ^ (η ^ (k + 1)) := 𝓷                    hX_pos _
  have hp_ge_Z : ∀ i, (X : ℝ) ^ (η ^ (k + 1)) ≤ (p i : ℝ) :=
    boxTuplesR_prime_ge hX1 hη (fun i => (hab i).1) (fun i => (hab i).2.2) hp
  have hcof := cofactor_sample_count_ge sf hc hC hcnt p hp_prime hp_inj hZ_pos hp_ge_Z L U hLU
  have hcard_ge_r : (((𝒥          (L + 1) U).filter (fun m => sample sf ((∏ i, p i) * m))).card : ℝ) ≤
      (((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter
        (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) := by exact_mod_cast hcard_ge
  let R := (X : ℝ) / (∏ i, (p i : ℝ))
  have hR_pos : 0 < R := div_pos hX_pos (by rw [← hP_cast]; exact hP_pos)
  have hR_ge : (X : ℝ) ^ (η ^ k) ≤ R := hXP_ge
  have hR_ge2 : 2 ≤ R := hXpow2.trans hR_ge
  have hsqrtU : 𝒦         U ≤ R / (X : ℝ) ^ (η ^ k / 2) := by
    have hsqR : 𝒦         U ≤ 𝒦         R := 𝔅                 hU_le
    have hR_half : (X : ℝ) ^ (η ^ k / 2) ≤ 𝒦         R := by
      rw [𝕝            (by positivity) hR_pos.le, ← 𝖖            , ← 𝖗             hX_pos.le]
      have : η ^ k / 2 * 2 = η ^ k := by ring
      rw [this]; exact hR_ge
    rw [le_div_iff₀ (𝓷                    hX_pos _)]
    calc 𝒦         U * (X : ℝ) ^ (η ^ k / 2) ≤ 𝒦         R * 𝒦         R :=
          mul_le_mul hsqR hR_half (by positivity) (𝖔                _)
      _ = R := 𝓛                  hR_pos.le
  have hlower_cof : c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R ≤
      c * ((U : ℝ) - (L : ℝ)) - 2 * C * 𝒦         U - (k : ℝ) * (U : ℝ) / (X : ℝ) ^ (η ^ (k + 1)) - c := by
    have h1 : R / 𝒜        X = (1 / 𝒜        X) * R := by ring
    have h2 : (L : ℝ) ≤ (1 / 𝒜        X) * R := by
      calc (L : ℝ) ≤ (X : ℝ) / ((∏ i, (p i : ℝ)) * 𝒜        X) := hL_le
        _ = (1 / 𝒜        X) * R := by dsimp only [R]; ring
    have h3 : 2 * C * 𝒦         U ≤ c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R := by
      have hrew : c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R =
          2 * C * (R / (X : ℝ) ^ (η ^ k / 2)) := by field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hsqrtU (by linarith)
    have h4 : (k : ℝ) * (U : ℝ) / (X : ℝ) ^ (η ^ (k + 1)) ≤
        c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R := by
      have hrew : c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R =
          (k : ℝ) * R / (X : ℝ) ^ (η ^ (k + 1)) := by field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le (𝓀               k)) hZ_pos.le
    have h5 : 2 * c ≤ c * (3 / (X : ℝ) ^ (η ^ k)) * R := by
      have hdiv : 1 ≤ R / (X : ℝ) ^ (η ^ k) :=
        (one_le_div (𝓷                    hX_pos _)).mpr hR_ge
      have hrew : c * (3 / (X : ℝ) ^ (η ^ k)) * R = 3 * c * (R / (X : ℝ) ^ (η ^ k)) := by ring
      rw [hrew]; nlinarith
    have h6 : c * (R - 1 - (L : ℝ)) ≤ c * ((U : ℝ) - (L : ℝ)) := by
      have hUR : R - 1 ≤ (U : ℝ) := hU_ge
      nlinarith
    have h7 : c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R =
        c * R - c * ((1 / 𝒜        X) * R) - c * ((2 * C / c) / (X : ℝ) ^ (η ^ k / 2)) * R -
        c * (((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1))) * R - c * (3 / (X : ℝ) ^ (η ^ k)) * R := by ring
    have h2c : c * (L : ℝ) ≤ c * ((1 / 𝒜        X) * R) := mul_le_mul_of_nonneg_left h2 hc.le
    linarith [h2c, h3, h4, h5, h6, h7]
  have hgoal_p : (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
        ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * (X : ℝ)) *
      ((1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) ≤
      pWeight (X : ℝ) p *
        (((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter
          (fun n => sample sf n ∧ (∏ i, p i) ∣ n)).card : ℝ) := by
    have hrew : (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * (X : ℝ)) *
        ((1 / ∏ i, (p i : ℝ)) * pWeight (X : ℝ) p) =
        pWeight (X : ℝ) p * (c * (1 - ((1 / 𝒜        X) + (2 * C / c) / (X : ℝ) ^ (η ^ k / 2) +
          ((k : ℝ) / c) / (X : ℝ) ^ (η ^ (k + 1)) + 3 / (X : ℝ) ^ (η ^ k))) * R) := by
      dsimp only [R]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (hlower_cof.trans (hcof.trans hcard_ge_r)) hp_weight_nn
  exact hgoal_p

private lemma discrete_liminf_ge_of_grid (sf : Bool) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hcnt : ∀ Y : ℕ, |(((𝒥          1 Y).filter (sample sf)).card : ℝ) - c * (Y : ℝ)| ≤ C * 𝒦         Y)
    {k M : ℕ} {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) (hM : 0 < M)
    (F : Finset (Fin k → Fin M))
    (hinj : ∀ m ∈ F, ∀ u : Fin k → ℝ, (∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i) →
      𝒾                  (piece u))
    (P : ℕ → Prop)
    (hP : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop, ∀ p ∈ boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m),
      ∀ n ∈ 𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X, (∏ i, p i) ∣ n → P n)
    (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ ≤
        prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X := by
  by_cases hF : F = ∅
  · subst hF
    filter_upwards [eventually_ge_atTop 2] with X _
    have hnn : 0 ≤ prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X := by
      unfold prob; exact div_nonneg (𝓀               _) (𝓀               _)
    simp only [𝓖               ]
    linarith
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := 𝒹.mpr            (𝖁.mpr                            hF).card_pos
  have hη1 : η < 1 := by linarith
  have hstep : 0 < (1 - 2 * η) / (M : ℝ) := div_pos (by linarith) (𝒹.mpr            hM)
  have hbox_each : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop,
      (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ / (F.card : ℝ) ≤
        (∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
            pWeight (n : ℝ) p) /
        prob (sample sf) X := by
    intro m hm
    apply discrete_box_lower_bound sf hc hC hcnt hη hη1 (gridBoxA η m) (gridBoxB η m)
    · intro i
      dsimp only [gridBoxA, gridBoxB]
      refine ⟨?_, ?_, ?_⟩
      · have : (0 : ℝ) ≤ (m i : ℕ) := 𝓀               _
        nlinarith
      · push_cast; nlinarith
      · have hle : ((m i : ℕ) + 1 : ℕ) ≤ M := (m i).isLt
        have hle_r : (((m i : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
          have hMne : (M : ℝ) ≠ 0 := (𝒹.mpr            hM).ne'
          field_simp
        nlinarith
    · exact hinj m hm
    · exact hP m hm
    · exact div_pos hγ hF_pos
  have hall : ∀ᶠ X : ℕ in atTop, ∀ m ∈ F,
      (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ / (F.card : ℝ) ≤
        (∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
          ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
            pWeight (n : ℝ) p) /
        prob (sample sf) X :=
    (Filter.eventually_all_finset F).mpr hbox_each
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX hX1
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  have hceil_ge2 : ∀ᶠ X : ℕ in atTop, 2 ≤ 𝓂        ((X : ℝ) / 𝒜        X) := by
    have hlim : Tendsto (fun X : ℕ => (X : ℝ) / 𝒜        X) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
        simpa [𝔈            ] using 𝓏                                      1 0 1 one_ne_zero
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun X : ℕ => (𝒜        X / (X : ℝ))⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 (by
          filter_upwards [eventually_ge_atTop 2] with X hX
          exact div_pos (𝓑            (by exact_mod_cast (by omega : 1 < X))) (by positivity)))
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with X _
      simp [inv_div]
    filter_upwards [hlim.eventually (eventually_ge_atTop 2)] with X hX
    exact_mod_cast hX.trans (𝔇           _)
  filter_upwards [hall, hprob_pos, hceil_ge2, eventually_ge_atTop 3] with X hX hprobX hceil2 hX3
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hsum_le : (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) - γ ≤
      (∑ m ∈ F, ∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
          pWeight (n : ℝ) p) /
      prob (sample sf) X := by
    have h1 := 𝒶                 hX
    rw [𝓭                     , 𝓗               , nsmul_eq_mul, mul_div_cancel₀ _ hF_pos.ne',
      ← 𝔖             ] at h1
    exact h1
  refine hsum_le.trans ?_
  apply div_le_div_of_nonneg_right _ hprobX.le
  rw [𝔫              ]
  calc ∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
        ∑ m ∈ F, ∑ p ∈ (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n),
          pWeight (n : ℝ) p
      ≤ ∑ n ∈ (𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n),
          (1 : ℝ) := by
        apply 𝒶                
        intro n hn
        have hn_mem := 𝒸.mp              (𝒞.mp                 hn).1
        have hn2 : 2 ≤ n := hceil2.trans hn_mem.1
        -- Pairwise disjointness of boxTuplesR for distinct m ∈ F, and inclusion into validTuples k n
        have hdisj : Set.PairwiseDisjoint (F : Set (Fin k → Fin M))
            (fun m => (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n)) := by
          intro m1 _ m2 _ hne
          simp only [𝕩             ]
          rw [𝔘                   ]
          intro p hp1 hp2
          simp only [𝒞                , boxTuplesR] at hp1 hp2
          exact gridBox_mem_disjoint hη hη2 hM hne hp1.1.2 hp2.1.2
        rw [← 𝕸                  hdisj]
        have hsub_valid : F.biUnion (fun m =>
            (boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m)).filter (fun p => (∏ i, p i) ∣ n)) ⊆
            validTuples k n := by
          intro p hp
          simp only [𝔸                 , 𝒞                , boxTuplesR, 𝒱                   ] at hp
          rcases hp with ⟨m, hmF, ⟨hp_le, hp_box⟩, hdvd⟩
          simp only [validTuples, 𝒞                , 𝒱                   ]
          have hp_prime : ∀ i, (p i).Prime := fun i => (𝒰.mp                (hp_le i)).2
          have hp_rem : ∀ i : Fin k, 0 < 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j) := by
            intro i
            have hrem := boxTuplesR_rem_pos hX1 hη (fun j => by
              dsimp only [gridBoxB]
              have hle : ((m j : ℕ) + 1 : ℕ) ≤ M := (m j).isLt
              have hle_r : (((m j : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
              have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
                have hMne : (M : ℝ) ≠ 0 := (𝒹.mpr            hM).ne'
                field_simp
              nlinarith) (𝒞.mpr                 ⟨𝒱.mpr                    hp_le, hp_box⟩) i.val i.isLt.le
            have hIio : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < i.val) := by
              ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
            rw [← hIio] at hrem
            have hlogX : 0 < 𝒜        X := 𝓑            hX1
            exact lt_of_lt_of_le (by positivity) hrem
          refine ⟨fun i => ?_, fun i j hij => ?_, hdvd⟩
          · rw [𝒬                   ]
            exact ⟨hp_prime i, (𝓚                      _ (𝒳               i)).trans hdvd, by omega⟩
          · apply hinj m hmF (uCoord (X : ℝ) p) hp_box
            rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
        have hnonneg : ∀ p ∈ validTuples k n, 0 ≤ pWeight (n : ℝ) p := by
          intro p hp
          simp only [validTuples, 𝒞                , 𝒱                   ] at hp
          apply 𝒻                 
          intro i _
          have hip := (𝒬.mp                    (hp.1 i)).1
          apply div_nonneg (𝒿               (by exact_mod_cast hip.one_lt.le))
          have hsub_dvd : (∏ j ∈ 𝒢          i, p j) ∣ n :=
            (𝓳                              _ 𝒯           _ (𝔛                  _)).trans hp.2.2
          have hprod_le : (∏ j ∈ 𝒢          i, (p j : ℝ)) ≤ (n : ℝ) := by
            rw [← 𝓫            ]; exact_mod_cast 𝓋             (by omega) hsub_dvd
          have hprod_pos : 0 < ∏ j ∈ 𝒢          i, (p j : ℝ) := by
            apply 𝓇              ; intro j _
            have := (𝒬.mp                    (hp.1 j)).1.pos; positivity
          have hlog_le : ∑ j ∈ 𝒢          i, 𝒜        (p j) ≤ 𝒜        n := by
            rw [← 𝓪             (fun j _ => by have := (𝒬.mp                    (hp.1 j)).1.pos; positivity)]
            exact 𝓁               hprod_pos hprod_le
          linarith
        exact (𝓐                                     hsub_valid (fun p hp _ => hnonneg p hp)).trans
          (sum_pWeight_le_one k n hn2)
    _ = (((𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X).filter (fun n => sample sf n ∧ P n)).card : ℝ) := by
        simp
    _ ≤ prob (fun n => sample sf n ∧ P n) X := by
        unfold prob
        exact_mod_cast 𝓺                   (fun n hn => by
          simp only [𝒞                , 𝒸             ] at hn ⊢
          exact ⟨⟨hceil2.trans hn.1.1, hn.1.2⟩, hn.2⟩)

/-! ### Section 7: Combining Everything for Our Three Predicates -/

set_option maxHeartbeats 1600000 in
private lemma transfer_predicate {ε s t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hs : 0 < s) (ht : 0 < t)
    (P : ℕ → Prop) (Q : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) (L : ℝ)
    (hQ_meas : ∀ k : ℕ, MeasurableSet {u : Fin k → ℝ | Q (piece u)})
    (hL : ∀ k : ℕ, |mass k Q - L| ≤ (1 / 2) ^ k / min s (min t (1 / 4 - ε)))
    (hQ_margin : ∀ (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ), 0 < ρ →
      (∀ i, |v i - w i| < ρ) →
      (∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) →
      (Q v ↔ Q w))
    (hP_from_Q : ∀ (k : ℕ) (n : ℕ) (p : Fin k → ℕ), 2 ≤ n →
      (∀ i, (p i).Prime) → 𝒾                  p → (∏ i, p i) ∣ n →
      (∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) →
      (P n ↔ Q (fun i => size n (p i))))
    (sf : Bool) :
    Tendsto (fun X : ℕ => prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X) atTop (𝓝 L) := by
  obtain ⟨c, hc, C, hC, hcnt⟩ := sample_count sf
  let δ := min s (min t (1 / 4 - ε))
  have hδ : 0 < δ := lt_min hs (lt_min ht (by linarith))
  have hliminf : ∀ (P' : ℕ → Prop) (Q' : ∀ {k : ℕ}, (Fin k → ℝ) → Prop) (L' : ℝ),
      (∀ k : ℕ, |mass k Q' - L'| ≤ (1 / 2) ^ k / δ) →
      (∀ (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ), 0 < ρ →
        (∀ i, |v i - w i| < ρ) →
        (∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) →
        (Q' v ↔ Q' w)) →
      (∀ (k : ℕ) (n : ℕ) (p : Fin k → ℕ), 2 ≤ n →
        (∀ i, (p i).Prime) → 𝒾                  p → (∏ i, p i) ∣ n →
        (∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < δ) →
        (P' n ↔ Q' (fun i => size n (p i)))) →
      ∀ γ : ℝ, 0 < γ → ∀ᶠ X : ℕ in atTop,
        L' - γ ≤ prob (fun n => sample sf n ∧ P' n) X / prob (sample sf) X := by
    intro P' Q' L' hL' hQ'_margin hP'_from_Q γ hγ
    -- Step 1: Choose k large enough that (1/2)^k / (δ/4) < γ / 10
    have hpow_lim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k / (δ / 4)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).div_const (δ / 4)
    obtain ⟨k, hk1, hk_tail⟩ : ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ) ^ k / (δ / 4) < γ / 10 := by
      have h1 := hpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < γ / 10))
      obtain ⟨k, hk⟩ := (h1.and (eventually_ge_atTop 1)).exists
      exact ⟨k, hk.2, hk.1⟩
    have hk_pos : (0 : ℝ) < k := 𝒹.mpr            hk1
    have hmass_err : |mass k Q' - L'| < γ / 10 := by
      have h1 := hL' k
      have h2 : (1 / 2 : ℝ) ^ k / δ ≤ (1 / 2 : ℝ) ^ k / (δ / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    -- Step 2: Choose η > 0 small enough that η < 1/4 and 2 * k * η < γ / 10
    let η : ℝ := min (1 / 8) (γ / (40 * (k : ℝ)))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη2 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη1 : η < 1 := by linarith
    have hη_bound : 2 * (k : ℝ) * η < γ / 10 := by
      have hle : η ≤ γ / (40 * (k : ℝ)) := min_le_right _ _
      have hmul : 2 * (k : ℝ) * η ≤ 2 * (k : ℝ) * (γ / (40 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hsimp : 2 * (k : ℝ) * (γ / (40 * (k : ℝ))) = γ / 20 := by field_simp; ring
      linarith
    -- Step 3: Choose M large enough that mesh h = (1 - 2*η)/M makes bad slabs < γ / 10 and k*h < δ/4
    have hM_exists : ∃ M : ℕ, 1 ≤ M ∧
        (k : ℝ) * ((1 - 2 * η) / (M : ℝ)) < δ / 4 ∧
        ((4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ((k : ℝ) * ((1 - 2 * η) / (M : ℝ))) / η ^ k)) < γ / 10 := by
      let A1 := (k : ℝ) * (1 - 2 * η)
      let A2 := (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * A1 / η ^ k)
      have hlim1 : Tendsto (fun M : ℕ => A1 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim2 : Tendsto (fun M : ℕ => A2 / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hev := ((hlim1.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4))).and
        (hlim2.eventually (Iio_mem_nhds (by positivity : 0 < γ / 10)))).and (eventually_ge_atTop 1)
      obtain ⟨M, ⟨h1, h2⟩, h3⟩ := hev.exists
      refine ⟨M, h3, ?_, ?_⟩
      · have hrew : (k : ℝ) * ((1 - 2 * η) / (M : ℝ)) = A1 / (M : ℝ) := by dsimp only [A1]; ring
        rw [hrew]; exact h1
      · have hrew : (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ((k : ℝ) * ((1 - 2 * η) / (M : ℝ))) / η ^ k) =
            A2 / (M : ℝ) := by dsimp only [A2, A1]; ring
        rw [hrew]; exact h2
    obtain ⟨M, hM1, hkh_lt, hslab_lt⟩ := hM_exists
    let h := (1 - 2 * η) / (M : ℝ)
    let ρ := (k : ℝ) * h
    have hh_pos : 0 < h := div_pos (by linarith) (𝒹.mpr            hM1)
    have hρ_pos : 0 < ρ := mul_pos hk_pos hh_pos
    -- Define the bad set in [η, 1 - η]^k
    let BadRem := {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ δ / 4 ≤ ∏ i, (1 - u i)}
    let BadVal (c0 : ℝ) (i : Fin k) :=
      {u : Fin k → ℝ | (∀ j, u j ∈ Set.Icc η (1 - η)) ∧ |piece u i - c0| ≤ 2 * ρ}
    let BadEq (i j : Fin k) :=
      {u : Fin k → ℝ | (∀ l, u l ∈ Set.Icc η (1 - η)) ∧ |piece u i - piece u j| ≤ 2 * ρ}
    let BadAll : Set (Fin k → ℝ) :=
      BadRem ∪
      (⋃ i : Fin k, BadVal s i) ∪ (⋃ i : Fin k, BadVal t i) ∪
      (⋃ i : Fin k, BadVal (1 / 4 - ε) i) ∪ (⋃ i : Fin k, BadVal (1 / 4 + ε) i) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅)
    have hBadAll_vol : volume BadAll ≤ 𝒩              (γ / 5) := by
      have hrem_v : volume BadRem ≤ 𝒩              ((1 / 2) ^ k / (δ / 4)) :=
        volume_rem_ge k (by positivity)
      have hval_v : ∀ c0 : ℝ, volume (⋃ i : Fin k, BadVal c0 i) ≤
          𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) := by
        intro c0
        calc volume (⋃ i : Fin k, BadVal c0 i)
            ≤ ∑ i : Fin k, volume (BadVal c0 i) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin k, 𝒩              (2 * (2 * ρ) / η ^ k) :=
              𝒶                 fun i _ =>
                volume_slab i hη hη1 (r := 2 * ρ) (by positivity) (fun _ => c0) (fun _ _ _ => rfl) measurable_const
          _ = 𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) := by
              rw [𝓗               , 𝕆               , 𝕁               , nsmul_eq_mul,
                ← 𝔊                     , ← 𝓽                  (𝓀               k)]
              congr 1; ring
      have heq_v : volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅) ≤
          𝒩              (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
        calc volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅)
            ≤ ∑ i : Fin k, volume (⋃ j : Fin k, if j < i then BadEq i j else ∅) :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, volume (if j < i then BadEq i j else ∅) :=
              𝒶                 fun i _ => measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, 𝒩              (4 * ρ / η ^ k) := by
              apply 𝒶                ; intro i _
              apply 𝒶                ; intro j _
              split_ifs with hji
              · have hindep : ∀ u v : Fin k → ℝ, (∀ l ≠ i, u l = v l) → piece u j = piece v j := by
                  intro u v huv
                  dsimp only [piece]
                  rw [huv j (ne_of_lt hji)]
                  congr 1
                  refine 𝓠                 rfl fun l hl => ?_
                  rw [huv l (ne_of_lt (lt_trans (𝒽.mp              hl) hji))]
                have hmeas : Measurable (fun u : Fin k → ℝ => piece u j) :=
                  (measurable_pi_apply j).mul (𝔎                      _ fun l _ =>
                    measurable_const.sub (measurable_pi_apply l))
                have hv := volume_slab i hη hη1 (r := 2 * ρ) (by positivity) (fun u => piece u j) hindep hmeas
                have h4 : 2 * (2 * ρ) / η ^ k = 4 * ρ / η ^ k := by ring
                rw [h4] at hv
                exact hv
              · simp
          _ = 𝒩              (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
              simp only [𝓗               , 𝕆               , 𝕁               , nsmul_eq_mul,
                ← mul_assoc]
              rw [← 𝔊                     , ← 𝓽                  (𝓀               k),
                ← 𝓽                  (by positivity)]
      have htot : volume BadAll ≤
          volume BadRem +
          volume (⋃ i : Fin k, BadVal s i) + volume (⋃ i : Fin k, BadVal t i) +
          volume (⋃ i : Fin k, BadVal (1 / 4 - ε) i) + volume (⋃ i : Fin k, BadVal (1 / 4 + ε) i) +
          volume (⋃ i : Fin k, ⋃ j : Fin k, if j < i then BadEq i j else ∅) := by
        dsimp only [BadAll]
        calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i) ∪
              (⋃ i, BadVal (1 / 4 - ε) i) ∪ (⋃ i, BadVal (1 / 4 + ε) i)) +
              volume (⋃ i, ⋃ j, if j < i then BadEq i j else ∅) := measure_union_le _ _
          _ ≤ _ := by
              gcongr
              calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i) ∪
                    (⋃ i, BadVal (1 / 4 - ε) i)) + volume (⋃ i, BadVal (1 / 4 + ε) i) := measure_union_le _ _
                _ ≤ _ := by
                    gcongr
                    calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i) ∪ (⋃ i, BadVal t i)) +
                          volume (⋃ i, BadVal (1 / 4 - ε) i) := measure_union_le _ _
                      _ ≤ _ := by
                          gcongr
                          calc volume _ ≤ volume (BadRem ∪ (⋃ i, BadVal s i)) +
                                volume (⋃ i, BadVal t i) := measure_union_le _ _
                            _ ≤ _ := by gcongr; exact measure_union_le _ _
      refine htot.trans ?_
      calc _ ≤ 𝒩              ((1 / 2) ^ k / (δ / 4)) +
            𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) + 𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) +
            𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) + 𝒩              ((k : ℝ) * (4 * ρ / η ^ k)) +
            𝒩              (((k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
            gcongr
            · exact hval_v s
            · exact hval_v t
            · exact hval_v (1 / 4 - ε)
            · exact hval_v (1 / 4 + ε)
        _ = 𝒩              ((1 / 2) ^ k / (δ / 4) +
            (4 * (k : ℝ) + (k : ℝ) * (k : ℝ)) * (4 * ρ / η ^ k)) := by
            repeat rw [← 𝓾                  (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ 𝒩              (γ / 5) := 𝓨                        (by dsimp only [ρ, h]; linarith)
    -- Step 4: Select the Finset F of grid boxes containing a good Q'-point
    let Box (m : Fin k → Fin M) : Set (Fin k → ℝ) :=
      {u : Fin k → ℝ | ∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i}
    classical
    let F : Finset (Fin k → Fin M) :=
      𝒯.filter           (fun m => ∃ u0 ∈ Box m, u0 ∉ BadAll ∧ Q' (piece u0))
    -- Bound ∑_{m ∈ F} vol(Box m) ≥ mass k Q' - γ / 2
    have hF_vol : mass k Q' - 3 * γ / 10 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) := by
      have hsub : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q' (piece u)} ⊆
          (⋃ m ∈ F, Box m) ∪ BadAll ∪
          ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) := by
        intro u ⟨hu, hQu⟩
        by_cases hbad : u ∈ BadAll
        · exact Or.inl (Or.inr hbad)
        · by_cases hcov : u ∈ ⋃ m : Fin k → Fin M, Box m
          · rw [𝓍             ] at hcov
            obtain ⟨m, hm⟩ := hcov
            left; left
            rw [Set.mem_iUnion₂]
            refine ⟨m, ?_, hm⟩
            simp only [F, 𝒞                , 𝒳              , true_and]
            exact ⟨u, hm, hbad, hQu⟩
          · exact Or.inr ⟨hu, hcov⟩
      have hvol_F : volume (⋃ m ∈ F, Box m) ≤
          𝒩              (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
        calc volume (⋃ m ∈ F, Box m)
            ≤ ∑ m ∈ F, volume (Box m) := measure_biUnion_finset_le F Box
          _ = ∑ m ∈ F, 𝒩              (∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
              refine 𝓃                rfl fun m _ => gridBox_volume hη2 hM1 m
          _ = 𝒩              (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) := by
              rw [𝕮                           ]
              intro m _
              apply 𝒻                 ; intro i _
              dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
      have hcov_vol : volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) ≤
          𝒩              (γ / 10) :=
        (grid_cover_volume hη hη2 hM1).trans (𝓨                        hη_bound.le)
      have hmeas_le : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q' (piece u)} ≤
          𝒩              ((∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) + 3 * γ / 10) := by
        calc volume _ ≤ volume ((⋃ m ∈ F, Box m) ∪ BadAll) +
              volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) :=
            (measure_mono hsub).trans (measure_union_le _ _)
          _ ≤ volume (⋃ m ∈ F, Box m) + volume BadAll +
              volume ({u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} \ ⋃ m : Fin k → Fin M, Box m) := by
            gcongr; exact measure_union_le _ _
          _ ≤ 𝒩              (∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) +
              𝒩              (γ / 5) + 𝒩              (γ / 10) := by
            gcongr
          _ = 𝒩              ((∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i)) + 3 * γ / 10) := by
            rw [← 𝓾                  (𝔞                 fun m _ => 𝒻                  fun i _ => by
                dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith) (by positivity),
              ← 𝓾                  (by
                have : 0 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) :=
                  𝔞                 fun m _ => 𝒻                  fun i _ => by
                    dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
                linarith) (by positivity)]
            congr 1; ring
      have htr := 𝓔                   𝔰                     hmeas_le
      rw [𝔐                     (by
        have : 0 ≤ ∑ m ∈ F, ∏ i : Fin k, (gridBoxB η m i - gridBoxA η m i) :=
          𝔞                 fun m _ => 𝒻                  fun i _ => by
            dsimp only [gridBoxA, gridBoxB]; push_cast; nlinarith
        linarith)] at htr
      dsimp only [mass]
      linarith
    -- Step 5: Verify injectivity and P' implication on every box m ∈ F
    have hbox_in_Icc : ∀ m : Fin k → Fin M, ∀ u ∈ Box m, ∀ i, u i ∈ Set.Icc η (1 - η) := by
      intro m u hu i
      have hi := hu i
      dsimp only [gridBoxA, gridBoxB] at hi
      have h1 : (0 : ℝ) ≤ (m i : ℕ) := 𝓀               _
      have h2 : (((m i : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (m i).isLt
      have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
        have hMne : (M : ℝ) ≠ 0 := (𝒹.mpr            hM1).ne'
        field_simp
      exact ⟨by nlinarith, by nlinarith⟩
    have hbox_close : ∀ m : Fin k → Fin M, ∀ u ∈ Box m, ∀ v ∈ Box m, ∀ i, |u i - v i| ≤ h := by
      intro m u hu v hv i
      have h1 := hu i; have h2 := hv i
      have hdiff : gridBoxB η m i - gridBoxA η m i = h := by
        dsimp only [gridBoxA, gridBoxB, h]; push_cast; ring
      rw [abs_le]; constructor <;> linarith
    have hinj_F : ∀ m ∈ F, ∀ u : Fin k → ℝ, (∀ i, gridBoxA η m i < u i ∧ u i ≤ gridBoxB η m i) →
        𝒾                  (piece u) := by
      intro m hm u hu i j hij
      simp only [F, 𝒞                , 𝒳              , true_and] at hm
      obtain ⟨u0, hu0, hu0_good, _⟩ := hm
      by_contra hne
      have hu_Icc : ∀ l, u l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
        ⟨by linarith [(hbox_in_Icc m u hu l).1], by linarith [(hbox_in_Icc m u hu l).2]⟩
      have hu0_Icc : ∀ l, u0 l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
        ⟨by linarith [(hbox_in_Icc m u0 hu0 l).1], by linarith [(hbox_in_Icc m u0 hu0 l).2]⟩
      have hli := piece_lipschitz hu_Icc hu0_Icc (hbox_close m u hu u0 hu0) i
      have hlj := piece_lipschitz hu_Icc hu0_Icc (hbox_close m u hu u0 hu0) j
      have hdist : |piece u0 i - piece u0 j| ≤ 2 * ρ := by
        have hrew : piece u0 i - piece u0 j = (piece u0 i - piece u i) + (piece u j - piece u0 j) := by
          rw [hij]; ring
        rw [hrew]
        have := abs_add_le (piece u0 i - piece u i) (piece u j - piece u0 j)
        rw [abs_sub_comm (piece u0 i) (piece u i)] at this
        dsimp only [ρ]; linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hu0_good
        right
        rw [𝓍             ]; refine ⟨j, ?_⟩
        rw [𝓍             ]; refine ⟨i, ?_⟩
        rw [if_pos hlt]
        refine ⟨hbox_in_Icc m u0 hu0, ?_⟩
        rw [abs_sub_comm]; exact hdist
      · apply hu0_good
        right
        rw [𝓍             ]; refine ⟨i, ?_⟩
        rw [𝓍             ]; refine ⟨j, ?_⟩
        rw [if_pos hgt]
        exact ⟨hbox_in_Icc m u0 hu0, hdist⟩
    have hP_F : ∀ m ∈ F, ∀ᶠ X : ℕ in atTop,
        ∀ p ∈ boxTuplesR (X : ℝ) (gridBoxA η m) (gridBoxB η m),
        ∀ n ∈ 𝒥          (𝓂        ((X : ℝ) / 𝒜        X)) X, (∏ i, p i) ∣ n → P' n := by
      intro m hm
      simp only [F, 𝒞                , 𝒳              , true_and] at hm
      obtain ⟨u0, hu0, hu0_good, hu0_Q⟩ := hm
      have hloglog_lim : Tendsto (fun X : ℕ => 𝒜        (𝒜        X) / (𝒜        X - 𝒜        (𝒜        X)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
          simpa [𝔈            ] using 𝓏                                      1 0 1 one_ne_zero
        have h2 := h1.comp (𝓌.comp                      tendsto_natCast_atTop_atTop)
        have h3 : Tendsto (fun X : ℕ => (𝒜        (𝒜        X) / 𝒜        X) /
            (1 - 𝒜        (𝒜        X) / 𝒜        X)) atTop (𝓝 (0 / (1 - 0))) :=
          h2.div (tendsto_const_nhds.sub h2) (by norm_num)
        simp only [sub_zero, div_one, zero_div] at h3
        refine h3.congr' ?_
        filter_upwards [(𝓌.comp                      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)] with X hX
        simp only [𝔱                  ] at hX
        have hlogX_ne : 𝒜        X ≠ 0 := by linarith
        field_simp
      have hbig : ∀ᶠ X : ℕ in atTop,
          3 ≤ X ∧ 2 ≤ 𝒜        X ∧ 2 ≤ 𝓂        ((X : ℝ) / 𝒜        X) ∧
          𝒜        (𝒜        X) ≤ 𝒜        X / 2 ∧
          𝒜        (𝒜        X) / (𝒜        X - 𝒜        (𝒜        X)) < ρ := by
        have h1 : ∀ᶠ X : ℕ in atTop, 3 ≤ X := eventually_ge_atTop 3
        have h2 : ∀ᶠ X : ℕ in atTop, 2 ≤ 𝒜        X :=
          (𝓌.comp                      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
        have h3 : ∀ᶠ X : ℕ in atTop, 2 ≤ 𝓂        ((X : ℝ) / 𝒜        X) := by
          have hlim : Tendsto (fun X : ℕ => (X : ℝ) / 𝒜        X) atTop atTop := by
            have ha : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
              simpa [𝔈            ] using 𝓏                                      1 0 1 one_ne_zero
            have hb := ha.comp tendsto_natCast_atTop_atTop
            have hc := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb (by
              filter_upwards [eventually_ge_atTop 2] with X hX
              exact div_pos (𝓑            (by exact_mod_cast (by omega : 1 < X))) (by positivity)))
            refine hc.congr' ?_
            filter_upwards [eventually_ge_atTop 2] with X _; simp [inv_div]
          filter_upwards [hlim.eventually (eventually_ge_atTop 2)] with X hX
          exact_mod_cast hX.trans (𝔇           _)
        have h4 : ∀ᶠ X : ℕ in atTop, 𝒜        (𝒜        X) ≤ 𝒜        X / 2 := by
          have ha : Tendsto (fun x : ℝ => 𝒜        x / x) atTop (𝓝 0) := by
            simpa [𝔈            ] using 𝓏                                      1 0 1 one_ne_zero
          have hb := ha.comp (𝓌.comp                      tendsto_natCast_atTop_atTop)
          filter_upwards [hb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), h2] with X hX hlog
          simp only [𝔱                  ] at hX
          have := (div_le_iff₀ (by linarith : 0 < 𝒜        X)).mp hX
          linarith
        have h5 := hloglog_lim.eventually (Iio_mem_nhds hρ_pos)
        filter_upwards [h1, h2, h3, h4, h5] with X h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      filter_upwards [hbig] with X ⟨hX3, hlogX2, hceil2, hll_half, hll_ρ⟩ p hp n hn hdvd
      have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
      have hX_pos : (0 : ℝ) < X := by linarith
      have hn_mem := 𝒸.mp              hn
      have hn2 : 2 ≤ n := hceil2.trans hn_mem.1
      have hlogn_pos : 0 < 𝒜        n := 𝓑            (by exact_mod_cast (by omega : 1 < n))
      have hlogn_le : 𝒜        n ≤ 𝒜        X :=
        𝓁               (by positivity) (by exact_mod_cast hn_mem.2)
      have hlogn_ge : 𝒜        X - 𝒜        (𝒜        X) ≤ 𝒜        n := by
        have h1 : (X : ℝ) / 𝒜        X ≤ n := (𝔇           _).trans (by exact_mod_cast hn_mem.1)
        have h2 := 𝓁               (div_pos hX_pos (by linarith)) h1
        rwa [𝓦            hX_pos.ne' (by linarith)] at h2
      have hu_box : uCoord (X : ℝ) p ∈ Box m := (𝒞.mp                 hp).2
      have hp_prime : ∀ i, (p i).Prime := fun i =>
        (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).2
      have hp_rem : ∀ i : Fin k, 0 < 𝒜        X - ∑ j ∈ 𝒢          i, 𝒜        (p j) := by
        intro i
        have hrem := boxTuplesR_rem_pos hX1 hη (fun j => by
          dsimp only [gridBoxB]
          have hle : (((m j : ℕ) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (m j).isLt
          have hmul : (M : ℝ) * ((1 - 2 * η) / (M : ℝ)) = 1 - 2 * η := by
            have hMne : (M : ℝ) ≠ 0 := (𝒹.mpr            hM1).ne'
            field_simp
          nlinarith) hp i.val i.isLt.le
        have hIio : 𝒢          i = 𝒯.filter           (fun j : Fin k => (j : ℕ) < i.val) := by
          ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def]
        rw [← hIio] at hrem
        exact lt_of_lt_of_le (by positivity) hrem
      have hp_inj : 𝒾                  p := by
        intro i j hij
        apply hinj_F m (by simp only [F, 𝒞                , 𝒳              , true_and]; exact ⟨u0, hu0, hu0_good, hu0_Q⟩)
          (uCoord (X : ℝ) p) hu_box
        rw [piece_uCoord hX1 p hp_rem i, piece_uCoord hX1 p hp_rem j, hij]
      -- Show remaining primes q ∉ range p have size n q < δ
      have hrem_primes : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < δ := by
        intro q hq hq_ne
        have hq_prime : q.Prime := (𝒬.mp                    hq).1
        have hq_dvd_n : q ∣ n := (𝒬.mp                    hq).2.1
        have hcop : Nat.Coprime q (∏ i, p i) := by
          apply Nat.Coprime.prod_right
          intro i _
          exact (Nat.coprime_primes hq_prime (hp_prime i)).mpr (hq_ne i)
        have hq_dvd_cof : q ∣ n / ∏ i, p i := by
          have hmul_dvd : q * ∏ i, p i ∣ n := hcop.mul_dvd_of_dvd_of_dvd hq_dvd_n hdvd
          obtain ⟨r, hr⟩ := hmul_dvd
          refine ⟨r, ?_⟩
          have hP_pos : 0 < ∏ i, p i := 𝓇               fun i _ => (hp_prime i).pos
          have h1 : (∏ i, p i) * (n / ∏ i, p i) = (∏ i, p i) * (q * r) := by
            rw [𝕃                   hdvd]; linarith
          exact 𝓓                         hP_pos h1
        have hcof_pos : 0 < n / ∏ i, p i :=
          𝕢           (𝓋             (by omega) hdvd) (𝓇               fun i _ => (hp_prime i).pos)
        have hq_le_cof : (q : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
          have h1 : q ≤ n / ∏ i, p i := 𝓋             hcof_pos hq_dvd_cof
          have h2 : (n / ∏ i, p i : ℕ) ≤ X / ∏ i, p i := Nat.div_le_div_right hn_mem.2
          have h3 : ((X / ∏ i, p i : ℕ) : ℝ) ≤ (X : ℝ) / (∏ i, (p i : ℝ)) := by
            have hP_pos : 0 < ∏ i, (p i : ℝ) := 𝓇               fun i _ => by have := (hp_prime i).pos; positivity
            rw [le_div_iff₀ hP_pos, ← 𝓫            ]
            exact_mod_cast 𝓩                   X (∏ i, p i)
          have h12 : (q : ℝ) ≤ ((X / ∏ i, p i : ℕ) : ℝ) := by exact_mod_cast (h1.trans h2)
          exact h12.trans h3
        have hlog_cof : 𝒜        ((X : ℝ) / (∏ i, (p i : ℝ))) =
            (∏ i : Fin k, (1 - uCoord (X : ℝ) p i)) * 𝒜        X := by
          have hprod_id : ∀ m' : ℕ, (hm' : m' ≤ k) →
              ∏ j ∈ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m'), (1 - uCoord (X : ℝ) p j) =
                (𝒜        X - ∑ j ∈ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m'), 𝒜        (p j)) / 𝒜        X := by
            intro m' hm'
            induction m' with
            | zero => simp; exact (div_self (by linarith)).symm
            | succ m' ih' =>
              let idx : Fin k := ⟨m', hm'⟩
              have hfilt : 𝒯.filter           (fun j : Fin k => (j : ℕ) < m' + 1) =
                  insert idx (𝒯.filter           (fun j : Fin k => (j : ℕ) < m')) := by
                ext j; simp only [𝒞                , 𝒳              , true_and, 𝓆                , Fin.ext_iff, idx]; omega
              have hnotmem : idx ∉ 𝒯.filter           (fun j : Fin k => (j : ℕ) < m') := by simp [idx]
              have hIio : 𝒢          idx = 𝒯.filter           (fun j : Fin k => (j : ℕ) < m') := by
                ext j; simp only [𝒽             , 𝒞                , 𝒳              , true_and, Fin.lt_def, idx]
              rw [hfilt, 𝓙                  hnotmem, 𝓉                 hnotmem, ih' (𝔨                 hm'), ← hIio]
              dsimp only [uCoord]
              have hden_ne : 𝒜        X - ∑ j ∈ 𝒢          idx, 𝒜        (p j) ≠ 0 := (hp_rem idx).ne'
              field_simp; ring
          have hall := hprod_id k le_rfl
          have huniv : 𝒯.filter           (fun j : Fin k => (j : ℕ) < k) = 𝒯           := by
            ext j; simp [j.isLt]
          rw [huniv] at hall
          have hP_pos : 0 < ∏ i, (p i : ℝ) := 𝓇               fun i _ => by have := (hp_prime i).pos; positivity
          rw [𝓦            hX_pos.ne' hP_pos.ne', 𝓪             (fun i _ => by have := (hp_prime i).pos; positivity),
            hall, div_mul_cancel₀ _ (by linarith)]
        have hrem_u0 : ∏ i : Fin k, (1 - u0 i) < δ / 4 := by
          by_contra hge; push Not at hge
          apply hu0_good
          left; left; left; left; left
          exact ⟨fun i => ⟨by linarith [(hbox_in_Icc m u0 hu0 i).1], by linarith [(hbox_in_Icc m u0 hu0 i).2]⟩, hge⟩
        have hrem_diff : |∏ i : Fin k, (1 - uCoord (X : ℝ) p i) - ∏ i : Fin k, (1 - u0 i)| ≤ ρ := by
          have h1 := prod_sub_abs_le 𝒯           (fun i => 1 - uCoord (X : ℝ) p i) (fun i => 1 - u0 i)
            (fun i _ => ⟨by linarith [(hbox_in_Icc m _ hu_box i).2], by linarith [(hbox_in_Icc m _ hu_box i).1]⟩)
            (fun i _ => ⟨by linarith [(hbox_in_Icc m u0 hu0 i).2], by linarith [(hbox_in_Icc m u0 hu0 i).1]⟩)
          refine h1.trans ?_
          calc ∑ i : Fin k, |(1 - uCoord (X : ℝ) p i) - (1 - u0 i)|
              = ∑ i : Fin k, |uCoord (X : ℝ) p i - u0 i| := by
                refine 𝓃                rfl fun i _ => ?_
                have : (1 - uCoord (X : ℝ) p i) - (1 - u0 i) = -(uCoord (X : ℝ) p i - u0 i) := by ring
                rw [this, abs_neg]
            _ ≤ ∑ _i : Fin k, h := 𝒶                 fun i _ => hbox_close m _ hu_box u0 hu0 i
            _ = ρ := by simp [ρ]
        have hrem_u : ∏ i : Fin k, (1 - uCoord (X : ℝ) p i) < δ / 2 := by
          have := (abs_le.mp hrem_diff).2
          dsimp only [ρ, h] at this hkh_lt; linarith
        dsimp only [size]
        rw [div_lt_iff₀ hlogn_pos]
        have hlogq_le : 𝒜        q ≤ (∏ i : Fin k, (1 - uCoord (X : ℝ) p i)) * 𝒜        X := by
          rw [← hlog_cof]
          have hq_pos : (0 : ℝ) < q := 𝒹.mpr            hq_prime.pos
          exact 𝓁               hq_pos hq_le_cof
        have hlogn_half : 𝒜        X / 2 ≤ 𝒜        n := by linarith
        nlinarith
      rw [hP'_from_Q k n p hn2 hp_prime hp_inj hdvd hrem_primes]
      -- Show Q' (fun i => size n (p i)) ↔ Q' (piece u0)
      have hclose_sz : ∀ i : Fin k, |piece u0 i - size n (p i)| < 2 * ρ := by
        intro i
        have hu_Icc : ∀ l, uCoord (X : ℝ) p l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
          ⟨by linarith [(hbox_in_Icc m _ hu_box l).1], by linarith [(hbox_in_Icc m _ hu_box l).2]⟩
        have hu0_Icc : ∀ l, u0 l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
          ⟨by linarith [(hbox_in_Icc m u0 hu0 l).1], by linarith [(hbox_in_Icc m u0 hu0 l).2]⟩
        have h1 : |piece u0 i - piece (uCoord (X : ℝ) p) i| ≤ ρ := by
          rw [abs_sub_comm]
          exact piece_lipschitz hu_Icc hu0_Icc (hbox_close m _ hu_box u0 hu0) i
        have h2 : |piece (uCoord (X : ℝ) p) i - size n (p i)| < ρ := by
          rw [piece_uCoord hX1 p hp_rem i]
          dsimp only [size]
          have hlogpi_nn : 0 ≤ 𝒜        (p i) := 𝒿               (by exact_mod_cast (hp_prime i).one_lt.le)
          have hlogpi_le : 𝒜        (p i) ≤ 𝒜        X :=
            𝓁               (by have := (hp_prime i).pos; positivity)
              ((𝓊                hX_pos.le).mp (𝒰.mp                ((𝒱.mp                    (𝒞.mp                 hp).1) i)).1)
          have hge0 : 0 ≤ 𝒜        (p i) / 𝒜        n - 𝒜        (p i) / 𝒜        X :=
            sub_nonneg.mpr (div_le_div_of_nonneg_left hlogpi_nn hlogn_pos hlogn_le)
          rw [abs_sub_comm, abs_of_nonneg hge0]
          have hrew : 𝒜        (p i) / 𝒜        n - 𝒜        (p i) / 𝒜        X =
              (𝒜        (p i) / 𝒜        X) * ((𝒜        X - 𝒜        n) / 𝒜        n) := by
            have h1 : 𝒜        n ≠ 0 := hlogn_pos.ne'
            have h2 : 𝒜        X ≠ 0 := by linarith
            field_simp
          rw [hrew]
          have hfrac_le1 : 𝒜        (p i) / 𝒜        X ≤ 1 := (div_le_one (by linarith)).mpr hlogpi_le
          have hdiff_le : (𝒜        X - 𝒜        n) / 𝒜        n ≤
              𝒜        (𝒜        X) / (𝒜        X - 𝒜        (𝒜        X)) := by
            calc (𝒜        X - 𝒜        n) / 𝒜        n
                ≤ 𝒜        (𝒜        X) / 𝒜        n :=
                  div_le_div_of_nonneg_right (by linarith) hlogn_pos.le
              _ ≤ 𝒜        (𝒜        X) / (𝒜        X - 𝒜        (𝒜        X)) :=
                  div_le_div_of_nonneg_left (𝒿               (by linarith)) (by linarith) hlogn_ge
          calc (𝒜        (p i) / 𝒜        X) * ((𝒜        X - 𝒜        n) / 𝒜        n)
              ≤ 1 * ((𝒜        X - 𝒜        n) / 𝒜        n) :=
                mul_le_mul_of_nonneg_right hfrac_le1 (div_nonneg (by linarith) hlogn_pos.le)
            _ = (𝒜        X - 𝒜        n) / 𝒜        n := one_mul _
            _ ≤ 𝒜        (𝒜        X) / (𝒜        X - 𝒜        (𝒜        X)) := hdiff_le
            _ < ρ := hll_ρ
        have htri := abs_sub_le (piece u0 i) (piece (uCoord (X : ℝ) p) i) (size n (p i))
        linarith
      have hu0_margin : ∀ i : Fin k,
          |piece u0 i - s| > 2 * ρ ∧ |piece u0 i - t| > 2 * ρ ∧
          |piece u0 i - (1 / 4 - ε)| > 2 * ρ ∧ |piece u0 i - (1 / 4 + ε)| > 2 * ρ := by
        intro i
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; left; left; right; rw [𝓍             ]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; left; right; rw [𝓍             ]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; left; right; rw [𝓍             ]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
        · by_contra hle; push Not at hle; apply hu0_good
          left; right; rw [𝓍             ]; exact ⟨i, hbox_in_Icc m u0 hu0, hle⟩
      exact (hQ'_margin k (piece u0) (fun i => size n (p i)) (2 * ρ) (by linarith) hclose_sz hu0_margin).mp hu0_Q
    -- Step 6: Apply discrete_liminf_ge_of_grid
    filter_upwards [discrete_liminf_ge_of_grid sf hc hC hcnt hη hη2 hM1 F hinj_F P' hP_F (γ / 2) (by positivity)] with X hX
    have h1 := (abs_lt.mp hmass_err).1
    linarith
  -- Now apply hliminf to both P and ¬P!
  rw [Metric.tendsto_atTop]
  intro γ hγ
  have hlow := hliminf P Q L hL hQ_margin hP_from_Q (γ / 2) (by positivity)
  have hhigh_neg : ∀ᶠ X : ℕ in atTop,
      (1 - L) - γ / 2 ≤ prob (fun n => sample sf n ∧ ¬ P n) X / prob (sample sf) X := by
    apply hliminf (fun n => ¬ P n) (fun v => ¬ Q v) (1 - L)
    · intro k
      have hcomp : mass k (fun v => ¬ Q v) = 1 - mass k Q := by
        dsimp only [mass]
        have hdisj : Disjoint {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)}
            {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} := by
          rw [Set.disjoint_left]; intro u h1 h2; exact h2.2 h1.2
        have hunion : {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)} ∪
            {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} =
            {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          ext u; simp only [𝕙            , 𝓅                ]; tauto
        have hcube_meas : MeasurableSet {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} := by
          have : {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} =
              𝓰.pi        (fun _ => Set.Icc (0 : ℝ) 1) := by
            ext u; simp only [𝓅                , 𝔒         , 𝔁           , forall_true_left]
          rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
        have hmeas_neg : MeasurableSet {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} :=
          hcube_meas.inter (hQ_meas k).compl
        have hadd := measure_union (μ := volume) hdisj hmeas_neg
        rw [hunion, volume_unit_cube] at hadd
        have hfin1 : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ Q (piece u)} ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact 𝓘                 )
            (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
        have hfin2 : volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ ¬ Q (piece u)} ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [volume_unit_cube]; exact 𝓘                 )
            (measure_mono (t := {u : Fin k → ℝ | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}) fun u hu => hu.1)
        have htr := congr_arg 𝕬              hadd
        rw [𝕫                 , 𝔚                  hfin1 hfin2] at htr
        linarith
      rw [hcomp]
      have : 1 - mass k Q - (1 - L) = -(mass k Q - L) := by ring
      rw [this, abs_neg]
      exact hL k
    · intro k v w ρ hρ hvw hmarg
      exact not_congr (hQ_margin k v w ρ hρ hvw hmarg)
    · intro k n p hn2 hp_p hp_inj hdvd hrem
      exact not_congr (hP_from_Q k n p hn2 hp_p hp_inj hdvd hrem)
    · positivity
  have hprob_lim := prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX _
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  have hev : ∀ᶠ X : ℕ in atTop, dist (prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X) L < γ := by
    filter_upwards [hlow, hhigh_neg, hprob_pos] with X h1 h2 hpos
    have hsum1 : prob (fun n => sample sf n ∧ P n) X / prob (sample sf) X +
        prob (fun n => sample sf n ∧ ¬ P n) X / prob (sample sf) X = 1 := by
      rw [← add_div, div_eq_one_iff_eq hpos.ne']
      unfold prob
      have hunion : (𝒥          2 X).filter (fun n => sample sf n ∧ P n) ∪
          (𝒥          2 X).filter (fun n => sample sf n ∧ ¬ P n) =
          (𝒥          2 X).filter (sample sf) := by
        ext n; simp only [𝔣               , 𝒞                ]; tauto
      have hdisj : Disjoint ((𝒥          2 X).filter (fun n => sample sf n ∧ P n))
          ((𝒥          2 X).filter (fun n => sample sf n ∧ ¬ P n)) := by
        rw [𝔘                   ]; intro n h1 h2
        simp only [𝒞                ] at h1 h2; exact h2.2.2 h1.2.2
      rw [← hunion, 𝔩                             hdisj, Nat.cast_add]
      congr 2 <;> congr 1 <;> ext n <;> simp
    rw [𝓮           , abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev

private lemma measurable_piece_apply {k : ℕ} (i : Fin k) :
    Measurable (fun u : Fin k → ℝ => piece u i) :=
  (measurable_pi_apply i).mul
    (𝔎                      _ fun j _ => measurable_const.sub (measurable_pi_apply j))

private lemma measurableSet_pcuts {k : ℕ} (s t : ℝ) :
    MeasurableSet {u : Fin k → ℝ | pcuts s t (piece u)} := by
  have h1 : {u : Fin k → ℝ | pcuts s t (piece u)} =
      (⋂ i : Fin k, {u | piece u i ≤ s}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, if i = j then 𝓰        else {u | piece u i ≤ t} ∪ {u | piece u j ≤ t}) := by
    ext u
    simp only [𝓅                , Set.mem_inter_iff, Set.mem_iInter, pcuts]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j => ?_⟩
      split_ifs with hij
      · exact 𝔁            u
      · simp only [𝕙            , 𝓅                ]
        by_contra hnot; push Not at hnot
        exact hij (h2 i j hnot.1 hnot.2)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i j hi hj => ?_⟩
      by_contra hij
      have h := h2 i j
      rw [if_neg hij] at h
      rcases h with hle | hle <;> (simp only [𝓅                ] at hle; linarith)
  rw [h1]
  refine (MeasurableSet.iInter fun i => measurableSet_le (measurable_piece_apply i) measurable_const).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_le (measurable_piece_apply i) measurable_const).union
      (measurableSet_le (measurable_piece_apply j) measurable_const)

private lemma measurableSet_phits {k : ℕ} (ε : ℝ) :
    MeasurableSet {u : Fin k → ℝ | phits ε (piece u)} := by
  have h1 : {u : Fin k → ℝ | phits ε (piece u)} =
      ⋃ i : Fin k, ({u | 1 / 4 - ε < piece u i} ∩ {u | piece u i < 1 / 4 + ε}) := by
    ext u; simp [phits, mid]
  rw [h1]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const (measurable_piece_apply i)).inter
      (measurableSet_lt (measurable_piece_apply i) measurable_const)

private lemma pcuts_margin {ε s t : ℝ} (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hvw : ∀ i, |v i - w i| < ρ)
    (hmarg : ∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) :
    pcuts s t v ↔ pcuts s t w := by
  have hle_s : ∀ i, v i ≤ s ↔ w i ≤ s := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).1
    constructor <;> intro h <;> rcases h2 with h2 | h2 <;> linarith
  have hlt_t : ∀ i, t < v i ↔ t < w i := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).2.1
    constructor <;> intro h <;> rcases h2 with h2 | h2 <;> linarith
  simp only [pcuts, hle_s, hlt_t]

private lemma phits_margin {ε s t : ℝ} (k : ℕ) (v w : Fin k → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hvw : ∀ i, |v i - w i| < ρ)
    (hmarg : ∀ i, |v i - s| > ρ ∧ |v i - t| > ρ ∧ |v i - (1 / 4 - ε)| > ρ ∧ |v i - (1 / 4 + ε)| > ρ) :
    phits ε v ↔ phits ε w := by
  have hmid : ∀ i, mid ε (v i) ↔ mid ε (w i) := fun i => by
    have h1 := abs_lt.mp (hvw i)
    have h2 := lt_abs.mp (hmarg i).2.2.1
    have h3 := lt_abs.mp (hmarg i).2.2.2
    simp only [mid]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;>
      (first | rcases h2 with h2 | h2; linarith; linarith | rcases h3 with h3 | h3; linarith; linarith)
  simp only [phits, hmid]

private lemma cutoff_from_pcuts {ε s t : ℝ} (k : ℕ) (n : ℕ) (p : Fin k → ℕ) (hn2 : 2 ≤ n)
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : 𝒾                  p) (hdvd : (∏ i, p i) ∣ n)
    (hrem : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) :
    cutoff s t n ↔ pcuts s t (fun i => size n (p i)) := by
  have hmem : ∀ i, p i ∈ n.primeFactors := fun i => by
    rw [𝒬                   ]
    exact ⟨hp_prime i, (𝓚                      _ (𝒳               i)).trans hdvd, by omega⟩
  simp only [cutoff, pcuts]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 (p i) (hmem i), fun i j hi hj => hp_inj (h2 (p i) (hmem i) (p j) (hmem j) hi hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 h1t h2t => ?_⟩
    · by_cases hex : ∃ i, q = p i
      · obtain ⟨i, rfl⟩ := hex; exact h1 i
      · push Not at hex
        exact (lt_of_lt_of_le (hrem q hq hex) (min_le_left _ _)).le
    · have hex1 : ∃ i, q1 = p i := by
        by_contra hnot; push Not at hnot
        have := lt_of_lt_of_le (hrem q1 hq1 hnot) ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hex2 : ∃ j, q2 = p j := by
        by_contra hnot; push Not at hnot
        have := lt_of_lt_of_le (hrem q2 hq2 hnot) ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      obtain ⟨i, rfl⟩ := hex1
      obtain ⟨j, rfl⟩ := hex2
      rw [h2 i j h1t h2t]

private lemma hits_from_phits {ε s t : ℝ} (k : ℕ) (n : ℕ) (p : Fin k → ℕ) (hn2 : 2 ≤ n)
    (hp_prime : ∀ i, (p i).Prime) (_hp_inj : 𝒾                  p) (hdvd : (∏ i, p i) ∣ n)
    (hrem : ∀ q ∈ n.primeFactors, (∀ i, q ≠ p i) → size n q < min s (min t (1 / 4 - ε))) :
    hits ε n ↔ phits ε (fun i => size n (p i)) := by
  have hmem : ∀ i, p i ∈ n.primeFactors := fun i => by
    rw [𝒬                   ]
    exact ⟨hp_prime i, (𝓚                      _ (𝒳               i)).trans hdvd, by omega⟩
  simp only [hits, phits]
  constructor
  · rintro ⟨q, hq, hmid⟩
    have hex : ∃ i, q = p i := by
      by_contra hnot; push Not at hnot
      have := lt_of_lt_of_le (hrem q hq hnot) ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hmid.1]
    obtain ⟨i, rfl⟩ := hex
    exact ⟨i, hmid⟩
  · rintro ⟨i, hi⟩
    exact ⟨p i, hmem i, hi⟩

end OMA.P_mo_334159

theorem OMA.solution : type_of% @OMA.S_mo_334159.main := by
  intro ε s t hε0 hε1 hs ht
  let δ := min s (min t (1 / 4 - ε))
  have hδ : 0 < δ := lt_min hs (lt_min ht (by linarith))
  have hstab_cuts : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (pcuts s t (piece u) ↔ pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
    intro k k' hk u hu hrem
    apply OMA.P_mo_334159.pcuts_stable s t hk u hu
    exact lt_of_lt_of_le hrem (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  have hstab_hits : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      (phits ε (piece u) ↔ phits ε (piece (fun j : Fin k => u (Fin.castLE hk j)))) := by
    intro k k' hk u hu hrem
    apply OMA.P_mo_334159.phits_stable ε hk u hu
    exact lt_of_lt_of_le hrem ((min_le_right _ _).trans (min_le_right _ _))
  have hstab_both : ∀ {k k' : ℕ} (hk : k ≤ k') (u : Fin k' → ℝ),
      (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      ∏ j : Fin k, (1 - u (Fin.castLE hk j)) < δ →
      ((pcuts s t (piece u) ∧ phits ε (piece u)) ↔
       (pcuts s t (piece (fun j : Fin k => u (Fin.castLE hk j))) ∧
        phits ε (piece (fun j : Fin k => u (Fin.castLE hk j))))) := fun hk u hu hrem =>
    and_congr (hstab_cuts hk u hu hrem) (hstab_hits hk u hu hrem)
  obtain ⟨A, hA_lim, hA_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (pcuts s t) hδ hstab_cuts
  obtain ⟨B, hB_lim, hB_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (fun v => pcuts s t v ∧ phits ε v) hδ hstab_both
  obtain ⟨D, hD_lim, hD_rate⟩ := OMA.P_mo_334159.mass_tendsto_of_stable (phits ε) hδ hstab_hits
  have hD_pos : 0 < D := by
    have hge : 2 * ε ≤ D :=
      ge_of_tendsto hD_lim (by
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact OMA.P_mo_334159.phits_mass_ge ε hε0 hε1 k hk)
    linarith
  refine ⟨A, B, D, hD_pos, hA_lim, hB_lim, hD_lim, fun sf => ?_⟩
  have hA_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (cutoff s t) (pcuts s t) A (fun k => OMA.P_mo_334159.measurableSet_pcuts s t)
    hA_rate (fun k v w ρ hρ hvw hm => OMA.P_mo_334159.pcuts_margin k v w ρ hρ hvw hm)
    (fun k n p hn2 hpp hpi hd hrem => OMA.P_mo_334159.cutoff_from_pcuts k n p hn2 hpp hpi hd hrem) sf
  have hB_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (fun n => cutoff s t n ∧ hits ε n) (fun v => pcuts s t v ∧ phits ε v) B
    (fun k => (OMA.P_mo_334159.measurableSet_pcuts s t).inter (OMA.P_mo_334159.measurableSet_phits ε))
    hB_rate
    (fun k v w ρ hρ hvw hm =>
      and_congr (OMA.P_mo_334159.pcuts_margin k v w ρ hρ hvw hm)
        (OMA.P_mo_334159.phits_margin k v w ρ hρ hvw hm))
    (fun k n p hn2 hpp hpi hd hrem =>
      and_congr (OMA.P_mo_334159.cutoff_from_pcuts k n p hn2 hpp hpi hd hrem)
        (OMA.P_mo_334159.hits_from_phits k n p hn2 hpp hpi hd hrem)) sf
  have hD_sf := OMA.P_mo_334159.transfer_predicate hε0 hε1 hs ht
    (hits ε) (phits ε) D (fun k => OMA.P_mo_334159.measurableSet_phits ε)
    hD_rate (fun k v w ρ hρ hvw hm => OMA.P_mo_334159.phits_margin k v w ρ hρ hvw hm)
    (fun k n p hn2 hpp hpi hd hrem => OMA.P_mo_334159.hits_from_phits k n p hn2 hpp hpi hd hrem) sf
  refine ⟨hA_sf, ?_⟩
  have hdiv := hB_sf.div hD_sf hD_pos.ne'
  obtain ⟨c, hc, C, hC, hcnt⟩ := OMA.P_mo_334159.sample_count sf
  have hprob_lim := OMA.P_mo_334159.prob_sample_tendsto sf hcnt
  have hprob_pos : ∀ᶠ X : ℕ in atTop, 0 < prob (sample sf) X := by
    filter_upwards [hprob_lim.eventually (Ioi_mem_nhds hc), eventually_ge_atTop 1] with X hX _
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < X)).mp hX
  refine hdiv.congr' ?_
  filter_upwards [hprob_pos] with X hpos
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hpos.ne' _ _

-- checker infrastructure retry marker; removed in the next commit
