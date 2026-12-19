import OMAReductions.R_Erdos999_erdos_999_R1
open ArithmeticFunction renaming vonMangoldt → 𝒦,vonMangoldt_sum → 𝔔,vonMangoldt_nonneg → 𝔖,vonMangoldt_ne_zero_iff → 𝔗
open ENNReal renaming toReal_mono → 𝒿,toReal_ofReal → 𝓛,sum_ne_top → 𝓦,ofReal → 𝓮,toReal_sum → 𝔀,toReal_natCast → 𝔯,toReal_mul → 𝔰,ofReal_pos → 𝔱,ofReal_ne_top → 𝔲,ofReal_le_iff_le_toReal → 𝔳,natCast_ne_top → 𝔴,mul_ne_top → 𝔵
open Filter renaming atTop → 𝓚,Tendsto → 𝓣,eventually_atTop → 𝕟,blimsup_eq_iInf_biSup_of_nat → 𝕠
open Finset renaming sum_congr → 𝒪,sum_le_sum → 𝒯,mul_sum → 𝒱,prod_nonneg → 𝒴,sum_filter → 𝒶,sum_range_succ → 𝒷,prod_mul_distrib → 𝒹,prod_le_prod → 𝒽,sum_le_sum_of_subset_of_nonneg → 𝓅,prod_filter → 𝓈,sum_add_distrib → 𝓊,sum_comm → 𝓌,prod_pos → 𝓍,sum_eq_zero → 𝓓,card_erase_of_mem → 𝓖,prod_le_prod_of_subset_of_one_le → 𝓠,card_le_card → 𝓥,sum_nonneg → 𝓨,prod_congr → 𝓩,coe_filter → 𝓪,dvd_prod_of_mem → 𝓵,prod_singleton → 𝓹,sum_singleton → 𝓽,filter_congr → 𝓿,sum_mul_sum → 𝔁,prod_insert → 𝔂,prod_union → 𝔅,prod_empty → 𝔇,card_range → 𝔈,sum_const → 𝔍,union_eq_right → 𝔶,sum_sub_distrib → 𝔷,sum_product → 𝔸,sum_mul → 𝔹,sum_ite_eq → 𝔾,sum_insert → 𝕀,sum_image_le_of_nonneg → 𝕁,sum_bij → 𝕂,singleton_subset_iff → 𝕃,single_le_sum → 𝕄,range → 𝕆,prod_pow → 𝕊,prod_ite_eq' → 𝕌,prod_div_distrib → 𝕍,prod_const → 𝕎,natCast_card_filter → 𝕏,measurableSet_biUnion → 𝕐,induction_on → 𝕒,forall_mem_insert → 𝕓,filter_union → 𝕔,filter_eq_empty_iff → 𝕕,filter_empty → 𝕖,disjoint_singleton_left → 𝕗,disjoint_left → 𝕘,disjoint_filter_filter → 𝕙,card_union_of_disjoint → 𝕚,card_product → 𝕛,card_le_two → 𝕜,card_le_card_of_injOn → 𝕝,card_bij → 𝕞
open Function renaming Periodic → 𝒾
open Int renaming natCast_dvd_natCast → 𝒵,toNat_of_nonneg → 𝓒,mul_ediv_cancel_left → 𝓙,emod_nonneg → 𝓢,natCast_dvd → 𝓱,eq_zero_of_abs_lt_dvd → 𝓴,natAbs_natCast → 𝔑,emod_lt_of_pos → 𝔒
open MeasureTheory renaming volume → 𝒢,measure_ne_top → 𝒳,measure_mono → 𝒻,Measure → 𝓔,measure_biUnion_finset_le → 𝓗,tendsto_measure_iInter_atTop → 𝔢,measure_eq_zero_iff_ae_notMem → 𝔣,measure_congr → 𝔤
open Nat renaming prime_of_mem_primeFactors → 𝒞,primesLE → 𝒥,totient → 𝒩,mul_pos → 𝒰,cast_nonneg → 𝒲,eq_zero_or_pos → 𝒸,div_mul_cancel → 𝓀,primesBelow → 𝓁,le_div_iff_mul_le → 𝓂,dvd_of_mem_primeFactors → 𝓃,chineseRemainder → 𝓆,prod_primeFactors_dvd → 𝓇,pos_of_ne_zero → 𝓉,le_of_dvd → 𝓋,mem_primeFactors → 𝓎,mul_le_mul_left → 𝓑,coprime_mul_iff_left → 𝓘,zero_mul → 𝓫,mul_zero → 𝓬,primeFactors_prime_pow → 𝓳,cast_zero → 𝓷,coprime_pow_left_iff → 𝓸,gcd_pos_of_pos_left → 𝓼,cast_sub → 𝓾,one_pos → 𝔃,factoredNumbers → 𝔉,mod_lt → 𝔎,mul_div_cancel → 𝔏,coprime_of_dvd → 𝔐,gcd_dvd_right → 𝔓,mod_eq_of_lt → 𝔘,gcd_dvd_left → 𝔙,totient_pos → 𝔚,cast_ofNat → 𝔛,cast_prod → 𝔟,cast_one → 𝔡,mul_one → 𝔥,dvd_one → 𝔦,dvd_gcd → 𝔧,cast_id → 𝔨
open Nat.Coprime renaming prod_right → 𝔪,mul_right → 𝔫,coprime_mul_left → 𝔬
open Real renaming log → 𝒜,exp → 𝒬,log_nonneg → 𝓏,log_pos → 𝓐,exp_pos → 𝓜,add_one_le_exp → 𝓧,log_le_log → 𝓯,exp_le_exp → 𝓰,sqrt → 𝓶,exp_sum → 𝓺,log_div → 𝔜,exp_add → 𝔞,sqrt_zero → 𝕡,sqrt_sq → 𝕢,sqrt_le_sqrt → 𝕣,one_sub_inv_le_log_of_pos → 𝕤,one_le_exp → 𝕥,log_two_lt_d9 → 𝕦,log_prod → 𝕧,log_pow → 𝕨,log_nonpos → 𝕩,log_le_sub_one_of_pos → 𝕪,exp_log → 𝕫,continuous_sqrt → 𝕬
open Set renaming mem_ofPred_eq → 𝓭,mem_iUnion → 𝓲,indicator_of_notMem → 𝓻,indicator_of_mem → 𝔄


-- Step H1 of the reduction Erdos999.erdos_999.R1: the Duffin and Schaeffer conjecture when every
-- nonzero value of the function is at least 1/2 (Pollington and Vaughan 1990, Theorem 2).
-- Contents: Mertens-type upper bounds from the Chebyshev bound, a sieve bound for integers
-- coprime to a modulus weighted by n / phi(n), a Chinese remainder count for pairs of reduced
-- fractions at a given distance, the resulting overlap estimate on the circle, and the second
-- moment argument with Gallagher's zero-one law.

namespace DSM

open Finset


-- Mertens, first theorem (upper bound): the sum of log p / p over primes up to n.
lemma sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ 𝒥            n, 𝒜        p / p ≤ 𝒜        n + 𝒜        4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ p ∈ 𝒥            n, p.Prime ∧ p ≤ n := by
    intro p hp
    simp only [𝒥           , 𝓁              , mem_filter, mem_range] at hp
    exact ⟨hp.2, by omega⟩
  have ha : ∑ k ∈ Ioc 0 n, 𝒜        k ≤ n * 𝒜        n := by
    calc ∑ k ∈ Ioc 0 n, 𝒜        k ≤ ∑ _k ∈ Ioc 0 n, 𝒜        n := by
          apply 𝒯                
          intro k hk
          have hk0 : 0 < k := (mem_Ioc.1 hk).1
          have hkn : k ≤ n := (mem_Ioc.1 hk).2
          exact 𝓯               (by exact_mod_cast hk0) (by exact_mod_cast hkn)
      _ = n * 𝒜        n := by simp
  have hb : ∀ k ∈ Ioc 0 n,
      ∑ p ∈ 𝒥            n, (if p ∣ k then 𝒜        p else 0) ≤ 𝒜        k := by
    intro k hk
    have hk0 : 0 < k := (mem_Ioc.1 hk).1
    have hkn : k ≤ n := (mem_Ioc.1 hk).2
    rw [← 𝒶                ]
    have hfe : (𝒥            n).filter (fun p => p ∣ k) = k.primeFactors := by
      ext p
      simp only [𝒥           , 𝓁              , mem_filter, mem_range, 𝓎                   ]
      constructor
      · rintro ⟨⟨_, hp⟩, hd⟩
        exact ⟨hp, hd, hk0.ne'⟩
      · rintro ⟨hp, hd, _⟩
        have := 𝓋             hk0 hd
        exact ⟨⟨by omega, hp⟩, hd⟩
    rw [hfe]
    have hd := 𝓋             hk0 (𝓇                         k)
    have hpos : (0 : ℝ) < ∏ p ∈ k.primeFactors, (p : ℝ) :=
      𝓍               (fun p hp => by exact_mod_cast (𝒞                             hp).pos)
    calc ∑ p ∈ k.primeFactors, 𝒜        p = 𝒜        (∏ p ∈ k.primeFactors, (p : ℝ)) := by
          rw [𝕧            ]
          intro p hp
          exact_mod_cast (𝒞                             hp).ne_zero
      _ ≤ 𝒜        k := by
          apply 𝓯               hpos
          have hcast : ((∏ p ∈ k.primeFactors, p : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
          push_cast at hcast
          exact hcast
  have hc : ∑ k ∈ Ioc 0 n, ∑ p ∈ 𝒥            n, (if p ∣ k then 𝒜        p else 0) =
      ∑ p ∈ 𝒥            n, 𝒜        p * ((n / p : ℕ) : ℝ) := by
    rw [𝓌              ]
    refine 𝒪                rfl (fun p _ => ?_)
    rw [← 𝒶                , 𝔍               , Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
      mul_comm]
  have hd : ∀ p ∈ 𝒥            n,
      𝒜        p * ((n : ℝ) / p - 1) ≤ 𝒜        p * ((n / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (hmem p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    apply mul_le_mul_of_nonneg_left _ (𝓏               (by exact_mod_cast hpp.one_lt.le))
    have h1 : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have h2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast 𝔎          n hpp.pos
    have h3 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]
      nlinarith
    linarith
  have hθ : ∑ p ∈ 𝒥            n, 𝒜        p ≤ 𝒜        4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (𝒲               n)
  have hmain : (n : ℝ) * ∑ p ∈ 𝒥            n, 𝒜        p / p - ∑ p ∈ 𝒥            n, 𝒜        p
      ≤ n * 𝒜        n := by
    calc (n : ℝ) * ∑ p ∈ 𝒥            n, 𝒜        p / p - ∑ p ∈ 𝒥            n, 𝒜        p
        = ∑ p ∈ 𝒥            n, 𝒜        p * ((n : ℝ) / p - 1) := by
          rw [𝒱             , ← 𝔷                     ]
          refine 𝒪                rfl (fun p _ => ?_)
          ring
      _ ≤ ∑ p ∈ 𝒥            n, 𝒜        p * ((n / p : ℕ) : ℝ) := 𝒯                 hd
      _ = ∑ k ∈ Ioc 0 n, ∑ p ∈ 𝒥            n, (if p ∣ k then 𝒜        p else 0) := hc.symm
      _ ≤ ∑ k ∈ Ioc 0 n, 𝒜        k := 𝒯                 hb
      _ ≤ n * 𝒜        n := ha
  have hfin : (n : ℝ) * ∑ p ∈ 𝒥            n, 𝒜        p / p ≤
      n * (𝒜        n + 𝒜        4) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left hfin hnR

-- Sums over primes up to N as sums over a range, convenient for induction.
lemma primesLE_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒥            N, f p = ∑ p ∈ range (N + 1), (if p.Prime then f p else 0) := by
  rw [𝒥           , 𝓁              , 𝒶                ]

-- Mertens, second theorem (upper bound), by discrete partial summation.
lemma sum_inv_primes_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ 𝒥            N, (1 : ℝ) / p ≤
      𝒜        (𝒜        N) + (3 - 𝒜        (𝒜        2)) := by
  have hlog2 : 0 < 𝒜        2 := 𝓐            (by norm_num)
  have key : ∀ M : ℕ, 2 ≤ M →
      ∑ p ∈ 𝒥            M, (1 : ℝ) / p - (∑ p ∈ 𝒥            M, 𝒜        p / p) / 𝒜        M ≤
        𝒜        (𝒜        M) - 𝒜        (𝒜        2) +
          𝒜        4 * (1 / 𝒜        2 - 1 / 𝒜        M) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h2 : 𝒥            2 = {2} := by decide
      rw [h2]
      simp only [𝓽                   , 𝔛             ]
      have : 𝒜        2 / 2 / 𝒜        2 = 1 / 2 := by field_simp
      rw [this]
      norm_num
    | succ M hM ih =>
      have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hL : 0 < 𝒜        M := 𝓐            (by linarith)
      have hL1 : 0 < 𝒜        ((M + 1 : ℕ) : ℝ) := 𝓐            (by push_cast; linarith)
      have hLL : 𝒜        M ≤ 𝒜        ((M + 1 : ℕ) : ℝ) :=
        𝓯               (by linarith) (by push_cast; linarith)
      have hA := sum_log_div_le M (by omega)
      have hS1 : ∑ p ∈ 𝒥            (M + 1), (1 : ℝ) / p =
          ∑ p ∈ 𝒥            M, (1 : ℝ) / p +
            (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) := by
        rw [primesLE_sum, primesLE_sum, 𝒷                    ]
      have hA1 : ∑ p ∈ 𝒥            (M + 1), 𝒜        p / p =
          ∑ p ∈ 𝒥            M, 𝒜        p / p +
            (if (M + 1).Prime then 𝒜        ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) := by
        rw [primesLE_sum, primesLE_sum, 𝒷                    ]
      have hcancel : (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (if (M + 1).Prime then 𝒜        ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) /
            𝒜        ((M + 1 : ℕ) : ℝ) = 0 := by
        split_ifs
        · field_simp
          ring
        · simp
      have hstep : (∑ p ∈ 𝒥            M, 𝒜        p / p) *
          (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) ≤
          (𝒜        (𝒜        ((M + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        M)) +
            𝒜        4 * (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) := by
        have hd0 : 0 ≤ 1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hL hLL
        have h1 : (∑ p ∈ 𝒥            M, 𝒜        p / p) *
            (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) ≤
            (𝒜        M + 𝒜        4) * (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hA hd0
        have h2 : 𝒜        M * (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) ≤
            𝒜        (𝒜        ((M + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        M) := by
          have hx : 0 < 𝒜        ((M + 1 : ℕ) : ℝ) / 𝒜        M := div_pos hL1 hL
          have h3 := 𝕤                              hx
          rw [𝔜            hL1.ne' hL.ne'] at h3
          have e : 𝒜        M * (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) =
              1 - (𝒜        ((M + 1 : ℕ) : ℝ) / 𝒜        M)⁻¹ := by
            field_simp
          rw [e]
          exact h3
        nlinarith
      rw [hS1, hA1]
      have e : ∑ p ∈ 𝒥            M, (1 : ℝ) / p +
            (if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (∑ p ∈ 𝒥            M, 𝒜        p / p +
            (if (M + 1).Prime then 𝒜        ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0)) /
            𝒜        ((M + 1 : ℕ) : ℝ) =
          (∑ p ∈ 𝒥            M, (1 : ℝ) / p -
            (∑ p ∈ 𝒥            M, 𝒜        p / p) / 𝒜        M) +
          (∑ p ∈ 𝒥            M, 𝒜        p / p) *
            (1 / 𝒜        M - 1 / 𝒜        ((M + 1 : ℕ) : ℝ)) +
          ((if (M + 1).Prime then (1 : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) -
          (if (M + 1).Prime then 𝒜        ((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) else 0) /
            𝒜        ((M + 1 : ℕ) : ℝ)) := by
        ring
      rw [e, hcancel]
      linarith
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 𝒜        N := 𝓐            (by linarith)
  have hA := sum_log_div_le N (by omega)
  have hk := key N hN
  have h4 : 𝒜        4 = 2 * 𝒜        2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕨           ]
    norm_num
  have h5 : (∑ p ∈ 𝒥            N, 𝒜        p / p) / 𝒜        N ≤ 1 + 𝒜        4 / 𝒜        N := by
    rw [div_le_iff₀ hL]
    have : (1 + 𝒜        4 / 𝒜        N) * 𝒜        N = 𝒜        N + 𝒜        4 := by
      field_simp
    rw [this]
    exact hA
  have h6 : 𝒜        4 * (1 / 𝒜        2 - 1 / 𝒜        N) = 2 - 𝒜        4 / 𝒜        N := by
    rw [h4]
    field_simp
  linarith

-- Mertens, third theorem (upper bound): the product of (1 - 1/p)^(-1) over primes up to N.
lemma prod_primes_le (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ 𝒥            N, (1 - 1 / (p : ℝ))⁻¹ ≤
      𝒬        (4 - 𝒜        (𝒜        2)) * 𝒜        N := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < 𝒜        N := 𝓐            (by linarith)
  have hmem : ∀ p ∈ 𝒥            N, p.Prime := by
    intro p hp
    simp only [𝒥           , 𝓁              , mem_filter, mem_range] at hp
    exact hp.2
  have hterm : ∀ p ∈ 𝒥            N, (1 - 1 / (p : ℝ))⁻¹ ≤
      𝒬        (1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).two_le
    have e : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have h : (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) - 1) + 1) = 1 := by
        rw [one_sub_div hp0, div_add_one hp1, div_mul_div_comm]
        rw [div_eq_one_iff_eq (mul_ne_zero hp0 hp1)]
        ring
      exact inv_eq_of_mul_eq_one_right h
    rw [e]
    have := 𝓧                   (1 / ((p : ℝ) - 1))
    calc 1 / ((p : ℝ) - 1) + 1 ≤ 𝒬        (1 / ((p : ℝ) - 1)) := this
      _ = 𝒬        (1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by ring_nf
  have htel : ∑ p ∈ 𝒥            N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
    rw [primesLE_sum]
    have h1 : ∀ M : ℕ, ∑ p ∈ range (M + 2),
        (if p.Prime then (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) else 0) ≤ 1 - 1 / ((M : ℝ) + 1) := by
      intro M
      induction M with
      | zero =>
        have : ∑ p ∈ range (0 + 2),
            (if p.Prime then (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) else 0) = 0 := by
          apply 𝓓                 
          intro p hp
          have hp2 : p < 2 := by simpa using hp
          rw [if_neg]
          intro hpr
          have := hpr.two_le
          omega
        rw [this]
        norm_num
      | succ M ih =>
        rw [𝒷                    ]
        have hM : (0 : ℝ) ≤ M := 𝒲               M
        have hle : (if (M + 2).Prime then (1 / (((M + 2 : ℕ) : ℝ) - 1) - 1 / ((M + 2 : ℕ) : ℝ))
            else 0) ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
          split_ifs
          · push_cast
            apply le_of_eq
            ring
          · rw [sub_nonneg]
            exact one_div_le_one_div_of_le (by linarith) (by linarith)
        push_cast at hle ⊢
        have e2 : (M : ℝ) + 1 + 1 = M + 2 := by ring
        rw [e2]
        linarith
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h2 := h1 M
    have hM : (0 : ℝ) ≤ M := 𝒲               M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith
  calc ∏ p ∈ 𝒥            N, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ 𝒥            N, 𝒬        (1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) := by
        apply 𝒽                  
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).two_le
          have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
            rw [sub_pos, div_lt_one (by linarith)]
            linarith
          positivity
        · exact hterm
    _ = 𝒬        (∑ p ∈ 𝒥            N, (1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)))) :=
        (𝓺            _ _).symm
    _ ≤ 𝒬        (𝒜        (𝒜        N) + (4 - 𝒜        (𝒜        2))) := by
        apply 𝓰.2              
        rw [𝓊                     ]
        linarith [sum_inv_primes_le N hN]
    _ = 𝒬        (4 - 𝒜        (𝒜        2)) * 𝒜        N := by
        rw [𝔞           , 𝕫            hL]
        ring


-- The weight n / phi(n), written as a product over the primes dividing n.
noncomputable def HH (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹

-- The sifted weight: n / phi(n) on integers coprime to m, zero elsewhere.
noncomputable def FF (m n : ℕ) : ℝ := if Nat.Coprime n m then HH n else 0

lemma inv_factor_bounds (p : ℕ) (hp : p.Prime) :
    1 ≤ (1 - 1 / (p : ℝ))⁻¹ ∧ (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h0 : 0 < 1 / (p : ℝ) := by positivity
  have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by linarith
  constructor
  · rw [← one_div, le_div_iff₀ hpos]
    linarith
  · rw [← one_div, div_le_iff₀ hpos]
    linarith

lemma HH_pos (n : ℕ) : 0 < HH n :=
  𝓍               (fun p hp => by
    have := (inv_factor_bounds p (𝒞                             hp)).1
    linarith)

lemma HH_one : HH 1 = 1 := by simp [HH]

lemma HH_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : HH (a * b) = HH a * HH b := by
  unfold HH
  rw [h.primeFactors_mul, 𝔅                 h.disjoint_primeFactors]

lemma HH_prime_pow_mul (p j k : ℕ) (hp : p.Prime) (hj : 0 < j) (hk : 0 < k) :
    HH (p ^ j * k) ≤ 2 * HH k := by
  have hk1 := HH_pos k
  unfold HH at hk1 ⊢
  rw [Nat.primeFactors_mul (pow_pos hp.pos j).ne' hk.ne', 𝓳                          hj.ne' hp]
  by_cases hpk : p ∈ k.primeFactors
  · rw [𝔶.2                     (𝕃.2                           hpk)]
    linarith
  · rw [𝔅                 (𝕗.2                              hpk), 𝓹                    ]
    exact mul_le_mul_of_nonneg_right (inv_factor_bounds p hp).2 hk1.le

lemma FF_nonneg (m n : ℕ) : 0 ≤ FF m n := by
  unfold FF
  split_ifs
  · exact (HH_pos n).le
  · exact le_rfl

lemma FF_prime_pow_mul (m p j k : ℕ) (hp : p.Prime) (hj : 0 < j) (hk : 0 < k) :
    FF m (p ^ j * k) ≤ 2 * FF m k := by
  unfold FF
  by_cases h : Nat.Coprime (p ^ j * k) m
  · have hk2 : Nat.Coprime k m := 𝔬                            h
    rw [if_pos h, if_pos hk2]
    exact HH_prime_pow_mul p j k hp hj hk
  · rw [if_neg h]
    have := FF_nonneg m k
    unfold FF at this
    linarith

-- The logarithm trick: the sum of the sifted weights times log x is controlled by the
-- logarithmic sum, through the Chebyshev bound for the von Mangoldt summatory function.
lemma log_trick (m x : ℕ) (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 x, FF m n) * 𝒜        x ≤
      (2 * (𝒜        4 + 4) + 1) * x * ∑ n ∈ Ioc 0 x, FF m n / n := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hc0 : (0 : ℝ) ≤ 𝒜        4 + 4 := add_nonneg (𝓏               (by norm_num)) (by norm_num)
  have h1 : ∀ n ∈ Ioc 0 x, FF m n * 𝒜        x ≤ FF m n * 𝒜        n + x * (FF m n / n) := by
    intro n hn
    obtain ⟨hn0, hnx⟩ := mem_Ioc.1 hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlog : 𝒜        x - 𝒜        n ≤ x / n := by
      rw [← 𝔜            hxR.ne' hnR.ne']
      have := 𝕪                          (div_pos hxR hnR)
      linarith
    have hF := FF_nonneg m n
    have h3 : FF m n * (𝒜        x - 𝒜        n) ≤ FF m n * (x / n) :=
      mul_le_mul_of_nonneg_left hlog hF
    have e : (x : ℝ) * (FF m n / n) = FF m n * ((x : ℝ) / n) := by ring
    rw [e]
    linarith
  have hlogn : ∀ n ∈ Ioc 0 x, 𝒜        n =
      ∑ d ∈ Ioc 0 x, (if d ∣ n then 𝒦                              d else 0) := by
    intro n hn
    obtain ⟨hn0, hnx⟩ := mem_Ioc.1 hn
    rw [← 𝔔                                 , ← 𝒶                ]
    apply 𝒪                _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, (𝓋             hn0 hd).trans hnx⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, hn0.ne'⟩
  have hswap : ∑ n ∈ Ioc 0 x, FF m n * 𝒜        n =
      ∑ d ∈ Ioc 0 x, 𝒦                              d *
        ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), FF m n := by
    calc ∑ n ∈ Ioc 0 x, FF m n * 𝒜        n
        = ∑ n ∈ Ioc 0 x, ∑ d ∈ Ioc 0 x,
            (if d ∣ n then 𝒦                              d * FF m n else 0) := by
          refine 𝒪                rfl (fun n hn => ?_)
          rw [hlogn n hn, 𝒱             ]
          refine 𝒪                rfl (fun d _ => ?_)
          split_ifs <;> ring
      _ = ∑ d ∈ Ioc 0 x, ∑ n ∈ Ioc 0 x,
            (if d ∣ n then 𝒦                              d * FF m n else 0) := 𝓌              
      _ = ∑ d ∈ Ioc 0 x, 𝒦                              d *
            ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), FF m n := by
          refine 𝒪                rfl (fun d _ => ?_)
          rw [𝒱             , 𝒶                ]
  have hmult : ∀ d ∈ Ioc 0 x, ∑ n ∈ (Ioc 0 x).filter (fun n => d ∣ n), FF m n =
      ∑ k ∈ Ioc 0 (x / d), FF m (d * k) := by
    intro d hd
    have hd0 : 0 < d := (mem_Ioc.1 hd).1
    symm
    apply 𝕂              (fun k _ => d * k)
    · intro k hk
      obtain ⟨hk0, hkx⟩ := mem_Ioc.1 hk
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨𝒰           hd0 hk0, ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (x / d) := 𝓑                   d hkx
        _ ≤ x := Nat.mul_div_le x d
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hd0 h
    · intro n hn
      simp only [mem_filter, mem_Ioc] at hn
      obtain ⟨⟨hn0, hnx⟩, k, rfl⟩ := hn
      refine ⟨k, ?_, rfl⟩
      rw [mem_Ioc]
      refine ⟨𝓉                  (fun h0 => ?_), (𝓂                     hd0).2 ?_⟩
      · rw [h0, 𝓬           ] at hn0
        exact lt_irrefl 0 hn0
      · rwa [mul_comm]
    · intro _ _
      rfl
  have hpp : ∀ d ∈ Ioc 0 x,
      𝒦                              d * ∑ k ∈ Ioc 0 (x / d), FF m (d * k) ≤
        𝒦                              d * (2 * ∑ k ∈ Ioc 0 (x / d), FF m k) := by
    intro d _
    by_cases hΛ : 𝒦                              d = 0
    · rw [hΛ]
      simp
    · obtain ⟨p, j, hp, hj, rfl⟩ :=
        (isPrimePow_nat_iff d).1 (𝔗.1                                          hΛ)
      apply mul_le_mul_of_nonneg_left _ 𝔖                                    
      rw [𝒱             ]
      apply 𝒯                
      intro k hk
      exact FF_prime_pow_mul m p j k hp hj (mem_Ioc.1 hk).1
  have e1 : ∀ d ∈ Ioc 0 x, ∑ k ∈ Ioc 0 (x / d), FF m k =
      ∑ k ∈ Ioc 0 x, (if d * k ≤ x then FF m k else 0) := by
    intro d hd
    have hd0 := (mem_Ioc.1 hd).1
    rw [← 𝒶                ]
    apply 𝒪                _ (fun _ _ => rfl)
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hk0, hk⟩
      have hdk : d * k ≤ x := by
        rw [mul_comm]
        exact (𝓂                     hd0).1 hk
      exact ⟨⟨hk0, le_trans (Nat.le_mul_of_pos_left k hd0) hdk⟩, hdk⟩
    · rintro ⟨⟨hk0, _⟩, h⟩
      exact ⟨hk0, (𝓂                     hd0).2 (by rwa [mul_comm])⟩
  have e2 : ∀ k ∈ Ioc 0 x, ∑ d ∈ Ioc 0 (x / k), 𝒦                              d =
      ∑ d ∈ Ioc 0 x, (if d * k ≤ x then 𝒦                              d else 0) := by
    intro k hk
    have hk0 := (mem_Ioc.1 hk).1
    rw [← 𝒶                ]
    apply 𝒪                _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd0, hd⟩
      have hdk : d * k ≤ x := (𝓂                     hk0).1 hd
      exact ⟨⟨hd0, le_trans (Nat.le_mul_of_pos_right d hk0) hdk⟩, hdk⟩
    · rintro ⟨⟨hd0, _⟩, h⟩
      exact ⟨hd0, (𝓂                     hk0).2 h⟩
  have hhyp : ∑ d ∈ Ioc 0 x, 𝒦                              d *
      (2 * ∑ k ∈ Ioc 0 (x / d), FF m k) =
      2 * ∑ k ∈ Ioc 0 x, FF m k * ∑ d ∈ Ioc 0 (x / k), 𝒦                              d := by
    calc ∑ d ∈ Ioc 0 x, 𝒦                              d * (2 * ∑ k ∈ Ioc 0 (x / d), FF m k)
        = ∑ d ∈ Ioc 0 x, ∑ k ∈ Ioc 0 x,
            (if d * k ≤ x then 2 * (𝒦                              d * FF m k) else 0) := by
          refine 𝒪                rfl (fun d hd => ?_)
          rw [e1 d hd, 𝒱             , 𝒱             ]
          refine 𝒪                rfl (fun k _ => ?_)
          split_ifs <;> ring
      _ = ∑ k ∈ Ioc 0 x, ∑ d ∈ Ioc 0 x,
            (if d * k ≤ x then 2 * (𝒦                              d * FF m k) else 0) :=
          𝓌              
      _ = 2 * ∑ k ∈ Ioc 0 x, FF m k * ∑ d ∈ Ioc 0 (x / k), 𝒦                              d := by
          rw [𝒱             ]
          refine 𝒪                rfl (fun k hk => ?_)
          rw [e2 k hk, 𝒱             , 𝒱             ]
          refine 𝒪                rfl (fun d _ => ?_)
          split_ifs <;> ring
  have hcheb : ∀ k ∈ Ioc 0 x, ∑ d ∈ Ioc 0 (x / k), 𝒦                              d ≤
      (𝒜        4 + 4) * ((x : ℝ) / k) := by
    intro k _
    have h := Chebyshev.psi_le_const_mul_self (x := ((x / k : ℕ) : ℝ)) (𝒲               _)
    rw [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le hc0)
  have h2 : ∑ n ∈ Ioc 0 x, FF m n * 𝒜        n ≤
      2 * (𝒜        4 + 4) * x * ∑ k ∈ Ioc 0 x, FF m k / k := by
    calc ∑ n ∈ Ioc 0 x, FF m n * 𝒜        n
        = ∑ d ∈ Ioc 0 x, 𝒦                              d *
            ∑ k ∈ Ioc 0 (x / d), FF m (d * k) := by
          rw [hswap]
          exact 𝒪                rfl (fun d hd => by rw [hmult d hd])
      _ ≤ ∑ d ∈ Ioc 0 x, 𝒦                              d *
            (2 * ∑ k ∈ Ioc 0 (x / d), FF m k) := 𝒯                 hpp
      _ = 2 * ∑ k ∈ Ioc 0 x, FF m k * ∑ d ∈ Ioc 0 (x / k), 𝒦                              d :=
          hhyp
      _ ≤ 2 * ∑ k ∈ Ioc 0 x, FF m k * ((𝒜        4 + 4) * ((x : ℝ) / k)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝒯                
          intro k hk
          exact mul_le_mul_of_nonneg_left (hcheb k hk) (FF_nonneg m k)
      _ = 2 * (𝒜        4 + 4) * x * ∑ k ∈ Ioc 0 x, FF m k / k := by
          rw [𝒱             , 𝒱             ]
          refine 𝒪                rfl (fun k _ => ?_)
          ring
  calc (∑ n ∈ Ioc 0 x, FF m n) * 𝒜        x = ∑ n ∈ Ioc 0 x, FF m n * 𝒜        x :=
        𝔹              ..
    _ ≤ ∑ n ∈ Ioc 0 x, (FF m n * 𝒜        n + x * (FF m n / n)) := 𝒯                 h1
    _ = ∑ n ∈ Ioc 0 x, FF m n * 𝒜        n + x * ∑ n ∈ Ioc 0 x, FF m n / n := by
        rw [𝓊                     , 𝒱             ]
    _ ≤ (2 * (𝒜        4 + 4) + 1) * x * ∑ n ∈ Ioc 0 x, FF m n / n := by
        have e : (2 * (𝒜        4 + 4) + 1) * x * ∑ n ∈ Ioc 0 x, FF m n / n =
            2 * (𝒜        4 + 4) * x * ∑ n ∈ Ioc 0 x, FF m n / n +
              x * ∑ n ∈ Ioc 0 x, FF m n / n := by ring
        rw [e]
        linarith


-- The local Euler factor of the function n -> FF m n / n at a prime p.
lemma GG_hasSum (m p : ℕ) (hp : p.Prime) :
    HasSum (fun k : ℕ => FF m (p ^ k) / ((p ^ k : ℕ) : ℝ))
      (if p ∣ m then 1 else ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  by_cases hpm : p ∣ m
  · rw [if_pos hpm]
    have hfun : (fun k : ℕ => FF m (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      rcases 𝒸                  k with rfl | hk
      · simp [FF, HH_one]
      · rw [if_neg hk.ne']
        have hnc : ¬ Nat.Coprime (p ^ k) m := by
          rw [𝓸                        hk]
          exact fun h => (hp.coprime_iff_not_dvd.1 h) hpm
        simp [FF, hnc]
    rw [hfun]
    exact hasSum_ite_eq 0 1
  · rw [if_neg hpm]
    have hfun : (fun k : ℕ => FF m (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
        fun k => (1 - 1 / (p : ℝ))⁻¹ * (1 / (p : ℝ)) ^ k +
          (if k = 0 then 1 - (1 - 1 / (p : ℝ))⁻¹ else 0) := by
      funext k
      rcases 𝒸                  k with rfl | hk
      · simp [FF, HH_one]
      · rw [if_neg hk.ne', add_zero]
        have hc : Nat.Coprime (p ^ k) m := by
          rw [𝓸                        hk]
          exact hp.coprime_iff_not_dvd.2 hpm
        have hH : HH (p ^ k) = (1 - 1 / (p : ℝ))⁻¹ := by
          unfold HH
          rw [𝓳                          hk.ne' hp, 𝓹                    ]
        rw [FF, if_pos hc, hH]
        push_cast
        rw [one_div_pow, div_eq_mul_one_div]
    rw [hfun]
    have h1 := hgeo.mul_left ((1 - 1 / (p : ℝ))⁻¹)
    have h2 := hasSum_ite_eq (0 : ℕ) (1 - (1 - 1 / (p : ℝ))⁻¹)
    have h3 := h1.add h2
    have e : ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1 =
        (1 - 1 / (p : ℝ))⁻¹ * (1 - 1 / (p : ℝ))⁻¹ + (1 - (1 - 1 / (p : ℝ))⁻¹) := by ring
    rw [e]
    exact h3

-- The logarithmic sum is bounded by the Euler product over the primes up to x.
lemma log_sum_le_prod (m x : ℕ) :
    ∑ n ∈ Ioc 0 x, FF m n / n ≤
      ∏ p ∈ 𝒥            x,
        (if p ∣ m then 1 else ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ n, g n = FF m n / n := ⟨_, fun _ => rfl⟩
  have hg1 : g 1 = 1 := by
    rw [hg]
    simp [FF, HH_one]
  have hgmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hab
    rw [hg, hg, hg]
    have hF : FF m (a * b) = FF m a * FF m b := by
      unfold FF
      by_cases ha : Nat.Coprime a m
      · by_cases hb : Nat.Coprime b m
        · rw [if_pos (𝓘.2                        ⟨ha, hb⟩), if_pos ha, if_pos hb,
            HH_mul_coprime hab]
        · rw [if_neg (fun h => hb (𝓘.1                        h).2), if_neg hb, mul_zero]
      · rw [if_neg (fun h => ha (𝓘.1                        h).1), if_neg ha, zero_mul]
    rw [hF]
    push_cast
    rw [mul_div_mul_comm]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖g (p ^ k)‖) := by
    intro p hp
    apply summable_norm_iff.2
    have hs := (GG_hasSum m p hp).summable
    simpa only [hg] using hs
  have hEP := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hg1 hgmul hsum (range (x + 1))).2
  have hind : HasSum ((𝔉                   (range (x + 1)) : Set ℕ).indicator g)
      (∏ p ∈ range (x + 1) with p.Prime, ∑' k : ℕ, g (p ^ k)) :=
    hasSum_subtype_iff_indicator.1 hEP
  have hnn : ∀ n : ℕ, 0 ≤ g n := fun n => by
    rw [hg]
    exact div_nonneg (FF_nonneg m n) (𝒲               n)
  have hle := sum_le_hasSum (Ioc 0 x)
    (fun n _ => Set.indicator_nonneg (fun n _ => hnn n) n) hind
  have hlhs : ∑ n ∈ Ioc 0 x, (𝔉                   (range (x + 1)) : Set ℕ).indicator g n =
      ∑ n ∈ Ioc 0 x, FF m n / n := by
    refine 𝒪                rfl (fun n hn => ?_)
    obtain ⟨hn0, hnx⟩ := mem_Ioc.1 hn
    rw [𝔄                   , hg]
    rw [Nat.mem_factoredNumbers']
    intro p _ hpn
    exact mem_range.2 (Nat.lt_succ_of_le ((𝓋             hn0 hpn).trans hnx))
  have hrhs : ∏ p ∈ range (x + 1) with p.Prime, ∑' k : ℕ, g (p ^ k) =
      ∏ p ∈ 𝒥            x,
        (if p ∣ m then 1 else ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1) := by
    apply 𝓩                 rfl
    intro p hp
    have hpp : p.Prime := (mem_filter.1 hp).2
    have hts := (GG_hasSum m p hpp).tsum_eq
    simpa only [hg] using hts
  rw [← hlhs, ← hrhs]
  exact hle

-- The sum of 1 / (p - 1)^2 over primes is at most 2.
lemma sum_inv_sq_le (N : ℕ) :
    ∑ p ∈ 𝒥            N, (1 / ((p : ℝ) - 1)) ^ 2 ≤ 2 := by
  rw [primesLE_sum]
  have h1 : ∀ M : ℕ, ∑ p ∈ range (M + 3),
      (if p.Prime then (1 / ((p : ℝ) - 1)) ^ 2 else 0) ≤ 2 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero =>
      rw [𝒷                    , 𝒷                    , 𝒷                    ]
      norm_num [Nat.prime_two]
    | succ M ih =>
      rw [𝒷                    ]
      have hM : (0 : ℝ) ≤ M := 𝒲               M
      have hle : (if (M + 3).Prime then (1 / (((M + 3 : ℕ) : ℝ) - 1)) ^ 2 else 0) ≤
          1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
        have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        split_ifs
        · push_cast
          have e : (M : ℝ) + 3 - 1 = M + 2 := by ring
          rw [e, div_sub_div _ _ (by linarith) (by linarith), div_pow,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · exact hpos
      push_cast at hle ⊢
      have e2 : (M : ℝ) + 1 + 1 = M + 2 := by ring
      rw [e2]
      linarith
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hz : ∑ p ∈ range (N + 1), (if p.Prime then (1 / ((p : ℝ) - 1)) ^ 2 else 0) = 0 := by
      apply 𝓓                 
      intro p hp
      have hp2 : p < N + 1 := mem_range.1 hp
      rw [if_neg]
      intro hpr
      have := hpr.two_le
      omega
    rw [hz]
    norm_num
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have h2 := h1 M
    have hM : (0 : ℝ) ≤ M := 𝒲               M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

-- The sieve bound: integers up to x coprime to m, weighted by n / phi(n).
lemma sieve_bound (m x : ℕ) (hm : 0 < m) (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 x, FF m n ≤
      ((2 * (𝒜        4 + 4) + 1) * (𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2)))) * x *
        ∏ p ∈ m.primeFactors.filter (fun p => p ≤ x), (1 - 1 / (p : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ 𝒜        4 + 4 := add_nonneg (𝓏               (by norm_num)) (by norm_num)
  have hPpos : (0 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ x), (1 - 1 / (p : ℝ)) := by
    apply 𝓍              
    intro p hp
    have hpp := 𝒞                             (mem_filter.1 hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rcases hx.eq_or_lt with hx1 | hx2
  · -- x = 1
    subst hx1
    have hI : Ioc 0 1 = {1} := by decide
    have hfil : m.primeFactors.filter (fun p => p ≤ 1) = ∅ := by
      apply 𝕕.2                         
      intro p hp
      have := (𝒞                             hp).two_le
      omega
    rw [hI, 𝓽                   , hfil, 𝔇                ]
    have hF1 : FF m 1 = 1 := by simp [FF, HH_one]
    rw [hF1]
    have h1 : (1 : ℝ) ≤ 2 * (𝒜        4 + 4) + 1 := by linarith
    have h2 : (1 : ℝ) ≤ 𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2)) := by
      rw [← 𝔞           ]
      apply 𝕥              
      have : 𝒜        (𝒜        2) ≤ 0 := by
        apply 𝕩               (𝓏               (by norm_num))
        have := 𝕦                 
        linarith
      linarith
    have h3 : (1 : ℝ) ≤ (2 * (𝒜        4 + 4) + 1) *
        (𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2))) := by nlinarith
    push_cast
    linarith
  · have hx2R : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    have hL : 0 < 𝒜        x := 𝓐            (by linarith)
    have hxR : (0 : ℝ) < x := by linarith
    have hmemP : ∀ p ∈ 𝒥            x, p.Prime ∧ p ≤ x := by
      intro p hp
      simp only [𝒥           , 𝓁              , mem_filter, mem_range] at hp
      exact ⟨hp.2, by omega⟩
    -- the Euler factors against the Mertens product
    have hfac : ∀ p ∈ 𝒥            x,
        (if p ∣ m then 1 else ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1) ≤
          ((1 - 1 / (p : ℝ))⁻¹ * (if p ∣ m then (1 - 1 / (p : ℝ)) else 1)) *
            𝒬        ((1 / ((p : ℝ) - 1)) ^ 2) := by
      intro p hp
      have hpp := (hmemP p hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hb := inv_factor_bounds p hpp
      have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hu : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have h : (1 - 1 / (p : ℝ)) * (1 / ((p : ℝ) - 1) + 1) = 1 := by
          rw [one_sub_div hp0, div_add_one hp1, div_mul_div_comm]
          rw [div_eq_one_iff_eq (mul_ne_zero hp0 hp1)]
          ring
        rw [inv_eq_of_mul_eq_one_right h]
        ring
      have hexp : 1 + (1 / ((p : ℝ) - 1)) ^ 2 ≤ 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2) := by
        linarith [𝓧                   ((1 / ((p : ℝ) - 1)) ^ 2)]
      split_ifs
      · rw [inv_mul_cancel₀ hpos.ne', one_mul]
        linarith [sq_nonneg (1 / ((p : ℝ) - 1))]
      · rw [mul_one]
        have h1 : ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1 ≤
            (1 - 1 / (p : ℝ))⁻¹ * (1 + (1 / ((p : ℝ) - 1)) ^ 2) := by
          rw [← hu]
          nlinarith [hb.1, sq_nonneg ((1 - 1 / (p : ℝ))⁻¹ - 1)]
        exact h1.trans (mul_le_mul_of_nonneg_left hexp (by linarith [hb.1]))
    have hprod1 : ∏ p ∈ 𝒥            x,
        (if p ∣ m then 1 else ((1 - 1 / (p : ℝ))⁻¹) ^ 2 - (1 - 1 / (p : ℝ))⁻¹ + 1) ≤
        ∏ p ∈ 𝒥            x, (((1 - 1 / (p : ℝ))⁻¹ *
          (if p ∣ m then (1 - 1 / (p : ℝ)) else 1)) * 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2)) := by
      apply 𝒽                  
      · intro p hp
        have hb := inv_factor_bounds p (hmemP p hp).1
        split_ifs
        · norm_num
        · nlinarith [hb.1]
      · exact hfac
    have hfilter : (𝒥            x).filter (fun p => p ∣ m) =
        m.primeFactors.filter (fun p => p ≤ x) := by
      ext p
      simp only [𝒥           , 𝓁              , mem_filter, mem_range, 𝓎                   ]
      constructor
      · rintro ⟨⟨hpx, hp⟩, hd⟩
        exact ⟨⟨hp, hd, hm.ne'⟩, by omega⟩
      · rintro ⟨⟨hp, hd, _⟩, hpx⟩
        exact ⟨⟨by omega, hp⟩, hd⟩
    have hprod2 : ∏ p ∈ 𝒥            x, (((1 - 1 / (p : ℝ))⁻¹ *
          (if p ∣ m then (1 - 1 / (p : ℝ)) else 1)) * 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2)) =
        (∏ p ∈ 𝒥            x, (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ m.primeFactors.filter (fun p => p ≤ x), (1 - 1 / (p : ℝ))) *
          𝒬        (∑ p ∈ 𝒥            x, (1 / ((p : ℝ) - 1)) ^ 2) := by
      rw [𝒹                      , 𝒹                      , ← 𝓺           , ← hfilter,
        𝓈                 ]
    have hM := prod_primes_le x hx2
    have hM0 : (0 : ℝ) ≤ ∏ p ∈ 𝒥            x, (1 - 1 / (p : ℝ))⁻¹ :=
      𝒴                  (fun p hp => by
        have hb := inv_factor_bounds p (hmemP p hp).1
        linarith [hb.1])
    have hE : 𝒬        (∑ p ∈ 𝒥            x, (1 / ((p : ℝ) - 1)) ^ 2) ≤ 𝒬        2 :=
      𝓰.2               (sum_inv_sq_le x)
    have hT : ∑ n ∈ Ioc 0 x, FF m n / n ≤
        (𝒬        (4 - 𝒜        (𝒜        2)) * 𝒜        x) *
          (∏ p ∈ m.primeFactors.filter (fun p => p ≤ x), (1 - 1 / (p : ℝ))) * 𝒬        2 := by
      refine (log_sum_le_prod m x).trans (hprod1.trans ?_)
      rw [hprod2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hM hPpos.le) hE (𝓜            _).le
        (mul_nonneg (mul_nonneg (𝓜            _).le hL.le) hPpos.le)
    have hlt := log_trick m x hx
    have hfin : (∑ n ∈ Ioc 0 x, FF m n) * 𝒜        x ≤
        (((2 * (𝒜        4 + 4) + 1) * (𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2)))) * x *
          ∏ p ∈ m.primeFactors.filter (fun p => p ≤ x), (1 - 1 / (p : ℝ))) * 𝒜        x := by
      refine hlt.trans ?_
      have hcx : (0 : ℝ) ≤ (2 * (𝒜        4 + 4) + 1) * x := by positivity
      have := mul_le_mul_of_nonneg_left hT hcx
      refine this.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_right hfin hL


-- Counting with a periodic predicate over a whole number of periods.
lemma card_filter_range_mul (P : ℕ → Prop) [DecidablePred P] (u : ℕ)
    (hP : 𝒾                 P u) (k : ℕ) :
    ((range (u * k)).filter P).card = k * ((range u).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : range (u * (k + 1)) = range (u * k) ∪ Ico (u * k) (u * k + u) := by
      ext s
      simp only [mem_range, mem_union, mem_Ico]
      rw [Nat.mul_succ]
      omega
    have hdisj : Disjoint (range (u * k)) (Ico (u * k) (u * k + u)) := by
      rw [𝕘                   ]
      intro s hs hs2
      simp only [mem_range, mem_Ico] at hs hs2
      omega
    rw [hsplit, 𝕔                  ,
      𝕚                             (𝕙                             hdisj), ih,
      Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, Nat.count_eq_card_filter_range]
    ring

-- Chinese remainder counting for two periodic predicates with coprime periods.
lemma card_filter_crt (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (huv : Nat.Coprime u v)
    (hP : 𝒾                 P u) (hQ : 𝒾                 Q v) :
    ((range (u * v)).filter (fun s => P s ∧ Q s)).card =
      ((range u).filter P).card * ((range v).filter Q).card := by
  rw [← 𝕛                  ]
  apply 𝕞               (fun s _ => (s % u, s % v))
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    simp only [mem_product, mem_filter, mem_range]
    refine ⟨⟨𝔎          _ hu, ?_⟩, ⟨𝔎          _ hv, ?_⟩⟩
    · rw [hP.map_mod_nat]
      exact hs.2.1
    · rw [hQ.map_mod_nat]
      exact hs.2.2
  · intro s hs t ht h
    simp only [mem_filter, mem_range] at hs ht
    have h1 : s % u = t % u := (Prod.mk.inj h).1
    have h2 : s % v = t % v := (Prod.mk.inj h).2
    have h3 : s ≡ t [MOD u * v] := (Nat.modEq_and_modEq_iff_modEq_mul huv).1 ⟨h1, h2⟩
    exact Nat.ModEq.eq_of_lt_of_lt h3 hs.1 ht.1
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_filter, mem_range] at hab
    obtain ⟨⟨ha, hPa⟩, ⟨hb, hQb⟩⟩ := hab
    have hk1 : ((𝓆                    huv a b : ℕ)) % u = a := by
      have h := (𝓆                    huv a b).prop.1
      unfold Nat.ModEq at h
      rw [h, 𝔘                ha]
    have hk2 : ((𝓆                    huv a b : ℕ)) % v = b := by
      have h := (𝓆                    huv a b).prop.2
      unfold Nat.ModEq at h
      rw [h, 𝔘                hb]
    have hklt := Nat.chineseRemainder_lt_mul huv a b hu.ne' hv.ne'
    refine ⟨(𝓆                    huv a b : ℕ), ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨hklt, ?_, ?_⟩
      · rw [← hP.map_mod_nat, hk1]
        exact hPa
      · rw [← hQ.map_mod_nat, hk2]
        exact hQb
    · rw [hk1, hk2]

-- A family of periodic conditions at distinct primes, counted over one full period.
lemma card_filter_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (P : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (P p)]
    (hP : ∀ p ∈ T, 𝒾                 (P p) p) (c : ℕ → ℕ)
    (hc : ∀ p ∈ T, ((range p).filter (P p)).card ≤ p - c p) :
    ((range (∏ p ∈ T, p)).filter (fun s => ∀ p ∈ T, P p s)).card ≤ ∏ p ∈ T, (p - c p) := by
  induction T using 𝕒                   with
  | empty => simp
  | insert p T hpT ih =>
    rw [𝔂                  hpT, 𝔂                  hpT]
    have hpp : p.Prime := hT p (mem_insert_self p T)
    have hTp : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hco : Nat.Coprime p (∏ q ∈ T, q) := by
      apply 𝔪                     
      intro q hq
      exact (Nat.coprime_primes hpp (hTp q hq)).2 (fun h => hpT (h ▸ hq))
    have hQ : 𝒾                 (fun s => ∀ q ∈ T, P q s) (∏ q ∈ T, q) := by
      intro s
      refine propext (forall₂_congr (fun q hq => ?_))
      have hper := (hP q (mem_insert_of_mem hq)).nat_mul ((∏ q ∈ T, q) / q) s
      rw [𝔨          , 𝓀                  (𝓵                      _ hq)] at hper
      rw [hper]
    have hfil : (range (p * ∏ q ∈ T, q)).filter (fun s => ∀ q ∈ insert p T, P q s) =
        (range (p * ∏ q ∈ T, q)).filter (fun s => P p s ∧ ∀ q ∈ T, P q s) := by
      apply 𝓿                  
      intro s _
      rw [𝕓                       ]
    have hpos : 0 < ∏ q ∈ T, q := 𝓍               (fun q hq => (hTp q hq).pos)
    rw [hfil, card_filter_crt (P p) (fun s => ∀ q ∈ T, P q s) p _ hpp.pos hpos hco
      (hP p (mem_insert_self p T)) hQ]
    exact Nat.mul_le_mul (hc p (mem_insert_self _ _))
      (ih hTp (fun q hq => hP q (mem_insert_of_mem hq)) (fun q hq => hc q (mem_insert_of_mem hq)))

-- The same count over any multiple of the product of the primes.
lemma card_filter_general (g : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hg : (∏ p ∈ T, p) ∣ g) (P : ℕ → ℕ → Prop) [∀ p, DecidablePred (P p)]
    (hP : ∀ p ∈ T, 𝒾                 (P p) p) (c : ℕ → ℕ)
    (hc : ∀ p ∈ T, ((range p).filter (P p)).card ≤ p - c p) :
    ((range g).filter (fun s => ∀ p ∈ T, P p s)).card ≤
      (g / ∏ p ∈ T, p) * ∏ p ∈ T, (p - c p) := by
  have hQ : 𝒾                 (fun s => ∀ q ∈ T, P q s) (∏ q ∈ T, q) := by
    intro s
    refine propext (forall₂_congr (fun q hq => ?_))
    have hper := (hP q hq).nat_mul ((∏ q ∈ T, q) / q) s
    rw [𝔨          , 𝓀                  (𝓵                      _ hq)] at hper
    rw [hper]
  have hgeq : g = (∏ p ∈ T, p) * (g / ∏ p ∈ T, p) := (Nat.mul_div_cancel' hg).symm
  have h1 := card_filter_range_mul (fun s => ∀ q ∈ T, P q s) (∏ q ∈ T, q) hQ (g / ∏ p ∈ T, p)
  rw [← hgeq] at h1
  rw [h1]
  exact 𝓑                   _ (card_filter_primes T hT P hP c hc)


lemma not_dvd_of_coprime (p a m : ℕ) (hp : p.Prime) (h : Nat.Coprime a m) (hm : p ∣ m) :
    ¬ p ∣ a := by
  intro ha
  have h1 := 𝔧           ha hm
  rw [h.gcd_eq_one] at h1
  exact hp.one_lt.ne' (𝔦.1           h1)

-- A linear congruence c t = -A modulo a prime not dividing c has a solution below p.
lemma exists_root (p : ℕ) (hp : p.Prime) (c : ℕ) (hc : ¬ p ∣ c) (A : ℤ) :
    ∃ t < p, (p : ℤ) ∣ A + c * t := by
  have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.2 hc).symm
  obtain ⟨y, hy⟩ := Int.mod_coprime hcop
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h0 := 𝓢               (-A * y) hp0
  have h1 := 𝔒                  (-A * y) hpos
  refine ⟨((-A * y) % p).toNat, ?_, ?_⟩
  · omega
  · have ht : ((((-A * y) % p).toNat : ℕ) : ℤ) = (-A * y) % p := 𝓒                   h0
    rw [ht, Int.emod_def]
    obtain ⟨k, hk⟩ := hy.dvd
    exact ⟨A * k - c * ((-A * y) / p), by linear_combination A * hk⟩

-- At a prime p, the residues s below p avoiding the zeros of two linear forms.
lemma bad_count (p : ℕ) (hp : p.Prime) (a0 b0 : ℤ) (qq rr : ℕ) (hco : Nat.Coprime qq rr)
    (c : ℕ) (hc : c = 1 ∨ (c = 2 ∧ ¬ p ∣ qq ∧ ¬ p ∣ rr ∧ ¬ (p : ℤ) ∣ a0 * rr - b0 * qq)) :
    ((range p).filter (fun s : ℕ => ¬ ((p : ℤ) ∣ a0 + qq * s) ∧ ¬ ((p : ℤ) ∣ b0 + rr * s))).card
      ≤ p - c := by
  rcases hc with rfl | ⟨rfl, hq, hr, hn⟩
  · have hone : ∃ t < p, (p : ℤ) ∣ a0 + qq * t ∨ (p : ℤ) ∣ b0 + rr * t := by
      by_cases hq : p ∣ qq
      · have hr : ¬ p ∣ rr := fun hr => by
          have h1 := 𝔧           hq hr
          rw [hco.gcd_eq_one] at h1
          exact hp.one_lt.ne' (𝔦.1           h1)
        obtain ⟨t, ht, hd⟩ := exists_root p hp rr hr b0
        exact ⟨t, ht, Or.inr hd⟩
      · obtain ⟨t, ht, hd⟩ := exists_root p hp qq hq a0
        exact ⟨t, ht, Or.inl hd⟩
    obtain ⟨t, ht, hd⟩ := hone
    have hsub : (range p).filter (fun s : ℕ => ¬ ((p : ℤ) ∣ a0 + qq * s) ∧
        ¬ ((p : ℤ) ∣ b0 + rr * s)) ⊆ (range p).erase t := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_erase]
      refine ⟨?_, hs.1⟩
      rintro rfl
      rcases hd with hd | hd
      · exact hs.2.1 hd
      · exact hs.2.2 hd
    have hcard := 𝓥                   hsub
    rw [𝓖                        (mem_range.2 ht), 𝔈                ] at hcard
    exact hcard
  · obtain ⟨t1, ht1, hd1⟩ := exists_root p hp qq hq a0
    obtain ⟨t2, ht2, hd2⟩ := exists_root p hp rr hr b0
    have hne : t1 ≠ t2 := by
      rintro rfl
      apply hn
      have e : a0 * rr - b0 * qq = rr * (a0 + qq * t1) - qq * (b0 + rr * t1) := by ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left hd1 _) (Dvd.dvd.mul_left hd2 _)
    have hsub : (range p).filter (fun s : ℕ => ¬ ((p : ℤ) ∣ a0 + qq * s) ∧
        ¬ ((p : ℤ) ∣ b0 + rr * s)) ⊆ ((range p).erase t1).erase t2 := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_erase, mem_erase]
      refine ⟨?_, ?_, hs.1⟩
      · rintro rfl
        exact hs.2.2 hd2
      · rintro rfl
        exact hs.2.1 hd1
    have hcard := 𝓥                   hsub
    rw [𝓖                        (mem_erase.2 ⟨hne.symm, mem_range.2 ht2⟩),
      𝓖                        (mem_range.2 ht1), 𝔈                ] at hcard
    omega

-- Pairs of residues (a mod q, b mod r), both units, with a r1 - b q1 congruent to n modulo
-- the least common multiple; here q = q1 g, r = r1 g with q1, r1 coprime.
def SolSet (qq rr g : ℕ) (n : ℤ) : Finset (ℕ × ℕ) :=
  (range (qq * g) ×ˢ range (rr * g)).filter (fun ab : ℕ × ℕ =>
    Nat.Coprime ab.1 (qq * g) ∧ Nat.Coprime ab.2 (rr * g) ∧
      ((qq * rr * g : ℕ) : ℤ) ∣ (ab.1 : ℤ) * rr - (ab.2 : ℤ) * qq - n)



-- A solution forces n to be coprime to q1 r1.
lemma sol_coprime (qq rr g : ℕ) (hco : Nat.Coprime qq rr) (n : ℤ) (ab : ℕ × ℕ)
    (h : ab ∈ SolSet qq rr g n) : Nat.Coprime n.natAbs (qq * rr) := by
  simp only [SolSet, mem_filter, mem_product, mem_range] at h
  obtain ⟨_, ha, hb, hd⟩ := h
  have hL1 : ∀ p : ℕ, p ∣ qq → (p : ℤ) ∣ ((qq * rr * g : ℕ) : ℤ) := fun p hq =>
    𝒵.2                       (Dvd.dvd.mul_right (Dvd.dvd.mul_right hq rr) g)
  have hL2 : ∀ p : ℕ, p ∣ rr → (p : ℤ) ∣ ((qq * rr * g : ℕ) : ℤ) := fun p hr =>
    𝒵.2                       (Dvd.dvd.mul_right (Dvd.dvd.mul_left hr qq) g)
  apply 𝔫                    
  · apply 𝔐                 
    intro p hp hpn hpq
    have hpn1 : (p : ℤ) ∣ n := 𝓱.2               hpn
    have h1 : (p : ℤ) ∣ (ab.1 : ℤ) * rr - (ab.2 : ℤ) * qq - n := dvd_trans (hL1 p hpq) hd
    have h2 : (p : ℤ) ∣ (ab.2 : ℤ) * qq := Dvd.dvd.mul_left (𝒵.2                       hpq) _
    have h3 : (p : ℤ) ∣ (ab.1 : ℤ) * rr := by
      have h := dvd_add (dvd_add h1 hpn1) h2
      have e : (ab.1 : ℤ) * rr - (ab.2 : ℤ) * qq - n + n + (ab.2 : ℤ) * qq = (ab.1 : ℤ) * rr := by
        ring
      rwa [e] at h
    have h4 : p ∣ ab.1 * rr := by exact_mod_cast h3
    rcases (hp.dvd_mul).1 h4 with h5 | h5
    · exact not_dvd_of_coprime p ab.1 (qq * g) hp ha (Dvd.dvd.mul_right hpq g) h5
    · exact not_dvd_of_coprime p qq rr hp hco h5 hpq
  · apply 𝔐                 
    intro p hp hpn hpr
    have hpn1 : (p : ℤ) ∣ n := 𝓱.2               hpn
    have h1 : (p : ℤ) ∣ (ab.1 : ℤ) * rr - (ab.2 : ℤ) * qq - n := dvd_trans (hL2 p hpr) hd
    have h2 : (p : ℤ) ∣ (ab.1 : ℤ) * rr := Dvd.dvd.mul_left (𝒵.2                       hpr) _
    have h3 : (p : ℤ) ∣ (ab.2 : ℤ) * qq := by
      have h := dvd_sub h2 (dvd_add h1 hpn1)
      have e : (ab.1 : ℤ) * rr - ((ab.1 : ℤ) * rr - (ab.2 : ℤ) * qq - n + n) = (ab.2 : ℤ) * qq := by
        ring
      rwa [e] at h
    have h4 : p ∣ ab.2 * qq := by exact_mod_cast h3
    rcases (hp.dvd_mul).1 h4 with h5 | h5
    · exact not_dvd_of_coprime p ab.2 (rr * g) hp hb (Dvd.dvd.mul_right hpr g) h5
    · exact not_dvd_of_coprime p qq rr hp hco hpr h5

-- Any two solutions differ by a multiple of (q1, r1), up to a common shift modulo g.
lemma sol_structure (qq rr g : ℕ) (hq : 0 < qq) (hr : 0 < rr) (hco : Nat.Coprime qq rr) (n : ℤ)
    (a0 b0 a b : ℕ) (h0 : (a0, b0) ∈ SolSet qq rr g n) (h : (a, b) ∈ SolSet qq rr g n) :
    ∃ σ τ : ℤ, (a : ℤ) - a0 = qq * σ ∧ (b : ℤ) - b0 = rr * τ ∧ (g : ℤ) ∣ σ - τ := by
  simp only [SolSet, mem_filter, mem_product, mem_range] at h0 h
  obtain ⟨_, _, _, hd0⟩ := h0
  obtain ⟨_, _, _, hd⟩ := h
  have hdiff : ((qq * rr * g : ℕ) : ℤ) ∣ ((a : ℤ) - a0) * rr - ((b : ℤ) - b0) * qq := by
    have h1 := dvd_sub hd hd0
    have e : (a : ℤ) * rr - (b : ℤ) * qq - n - ((a0 : ℤ) * rr - (b0 : ℤ) * qq - n) =
        ((a : ℤ) - a0) * rr - ((b : ℤ) - b0) * qq := by ring
    rwa [e] at h1
  have hcoZ : IsCoprime (qq : ℤ) (rr : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  have hqL : (qq : ℤ) ∣ ((qq * rr * g : ℕ) : ℤ) := ⟨(rr : ℤ) * g, by push_cast; ring⟩
  have hrL : (rr : ℤ) ∣ ((qq * rr * g : ℕ) : ℤ) := ⟨(qq : ℤ) * g, by push_cast; ring⟩
  have h1 : (qq : ℤ) ∣ ((a : ℤ) - a0) * rr := by
    have h := dvd_add (dvd_trans hqL hdiff)
      (Dvd.intro_left ((b : ℤ) - b0) rfl : (qq : ℤ) ∣ ((b : ℤ) - b0) * qq)
    have e : ((a : ℤ) - a0) * rr - ((b : ℤ) - b0) * qq + ((b : ℤ) - b0) * qq =
        ((a : ℤ) - a0) * rr := by ring
    rwa [e] at h
  obtain ⟨σ, hσ⟩ := hcoZ.dvd_of_dvd_mul_right h1
  have h2 : (rr : ℤ) ∣ ((b : ℤ) - b0) * qq := by
    have h := dvd_sub (Dvd.intro_left ((a : ℤ) - a0) rfl : (rr : ℤ) ∣ ((a : ℤ) - a0) * rr)
      (dvd_trans hrL hdiff)
    have e : ((a : ℤ) - a0) * rr - (((a : ℤ) - a0) * rr - ((b : ℤ) - b0) * qq) =
        ((b : ℤ) - b0) * qq := by ring
    rwa [e] at h
  obtain ⟨τ, hτ⟩ := hcoZ.symm.dvd_of_dvd_mul_right h2
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  rw [hσ, hτ] at hdiff
  have e : (qq : ℤ) * σ * rr - (rr : ℤ) * τ * qq = ((qq : ℤ) * rr) * (σ - τ) := by ring
  have e2 : ((qq * rr * g : ℕ) : ℤ) = ((qq : ℤ) * rr) * g := by push_cast; ring
  rw [e, e2] at hdiff
  have hne : ((qq : ℤ) * rr) ≠ 0 := by exact_mod_cast (𝒰           hq hr).ne'
  exact (mul_dvd_mul_iff_left hne).1 hdiff

-- The number of solutions is at most g times the product of the local densities.
lemma sol_card_le (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr)
    (hco : Nat.Coprime qq rr) (n : ℤ) :
    (SolSet qq rr g n).card ≤ (g / ∏ p ∈ g.primeFactors, p) *
      ∏ p ∈ g.primeFactors, (p - (if p ∣ qq * rr * n.natAbs then 1 else 2)) := by
  rcases (SolSet qq rr g n).eq_empty_or_nonempty with he | ⟨⟨a0, b0⟩, h0⟩
  · rw [he]
    simp
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hqZ : (qq : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmem0 := h0
  simp only [SolSet, mem_filter, mem_product, mem_range] at hmem0
  obtain ⟨_, _, _, hd0⟩ := hmem0
  have hinj : (SolSet qq rr g n).card ≤ ((range g).filter (fun s : ℕ => ∀ p ∈ g.primeFactors,
      (¬ ((p : ℤ) ∣ (a0 : ℤ) + qq * s) ∧ ¬ ((p : ℤ) ∣ (b0 : ℤ) + rr * s)))).card := by
    apply 𝕝                            (fun ab : ℕ × ℕ => ((((ab.1 : ℤ) - a0) / qq) % g).toNat)
    · rintro ⟨a, b⟩ hab
      obtain ⟨σ, τ, hσ, hτ, hgd⟩ := sol_structure qq rr g hq hr hco n a0 b0 a b h0 hab
      have hmem := hab
      simp only [SolSet, 𝓪                , 𝓭                , mem_product, mem_range] at hmem
      obtain ⟨_, hca, hcb, _⟩ := hmem
      have hdiv : ((a : ℤ) - a0) / qq = σ := by
        rw [hσ]
        exact 𝓙                        σ hqZ
      have hs0 := 𝓢               σ hgZ.ne'
      have hs1 := 𝔒                  σ hgZ
      have hcast : (((σ % g).toNat : ℕ) : ℤ) = σ % g := 𝓒                   hs0
      have hgs : (g : ℤ) ∣ σ - (((σ % g).toNat : ℕ) : ℤ) := by
        rw [hcast]
        exact Int.ModEq.dvd (Int.mod_modEq σ g)
      have hgt : (g : ℤ) ∣ τ - (((σ % g).toNat : ℕ) : ℤ) := by
        have h := dvd_sub hgs hgd
        have e : σ - (((σ % g).toNat : ℕ) : ℤ) - (σ - τ) = τ - (((σ % g).toNat : ℕ) : ℤ) := by ring
        rwa [e] at h
      simp only [𝓪                , 𝓭                , mem_range, hdiv]
      refine ⟨by omega, ?_⟩
      intro p hp
      have hpp := 𝒞                             hp
      have hpgN : p ∣ g := 𝓃                           hp
      have hpg : (p : ℤ) ∣ g := 𝒵.2                       hpgN
      constructor
      · intro hdvd
        have e : (a : ℤ) = (a0 : ℤ) + qq * (((σ % g).toNat : ℕ) : ℤ) +
            qq * (σ - (((σ % g).toNat : ℕ) : ℤ)) := by linear_combination hσ
        have hpa : (p : ℤ) ∣ (a : ℤ) := by
          rw [e]
          exact dvd_add hdvd (Dvd.dvd.mul_left (dvd_trans hpg hgs) _)
        exact not_dvd_of_coprime p a (qq * g) hpp hca (Dvd.dvd.mul_left hpgN qq)
          (𝒵.1                       hpa)
      · intro hdvd
        have e : (b : ℤ) = (b0 : ℤ) + rr * (((σ % g).toNat : ℕ) : ℤ) +
            rr * (τ - (((σ % g).toNat : ℕ) : ℤ)) := by linear_combination hτ
        have hpb : (p : ℤ) ∣ (b : ℤ) := by
          rw [e]
          exact dvd_add hdvd (Dvd.dvd.mul_left (dvd_trans hpg hgt) _)
        exact not_dvd_of_coprime p b (rr * g) hpp hcb (Dvd.dvd.mul_left hpgN rr)
          (𝒵.1                       hpb)
    · rintro ⟨a, b⟩ hab ⟨a2, b2⟩ hab2 heq
      obtain ⟨σ, τ, hσ, hτ, hgd⟩ := sol_structure qq rr g hq hr hco n a0 b0 a b h0 hab
      obtain ⟨σ2, τ2, hσ2, hτ2, hgd2⟩ := sol_structure qq rr g hq hr hco n a0 b0 a2 b2 h0 hab2
      have hmem := hab
      have hmem2 := hab2
      simp only [SolSet, 𝓪                , 𝓭                , mem_product, mem_range] at hmem hmem2
      have hdiv : ((a : ℤ) - a0) / qq = σ := by
        rw [hσ]
        exact 𝓙                        σ hqZ
      have hdiv2 : ((a2 : ℤ) - a0) / qq = σ2 := by
        rw [hσ2]
        exact 𝓙                        σ2 hqZ
      simp only [hdiv, hdiv2] at heq
      have hmod : σ % g = σ2 % g := by
        have h1 := 𝓒                   (𝓢               σ hgZ.ne')
        have h2 := 𝓒                   (𝓢               σ2 hgZ.ne')
        rw [← h1, ← h2, heq]
      have hgσ : (g : ℤ) ∣ σ2 - σ := Int.ModEq.dvd hmod
      have hgτ : (g : ℤ) ∣ τ2 - τ := by
        have h := dvd_add (dvd_sub hgσ hgd2) hgd
        have e : σ2 - σ - (σ2 - τ2) + (σ - τ) = τ2 - τ := by ring
        rwa [e] at h
      have ha : a = a2 := by
        have hd : ((qq * g : ℕ) : ℤ) ∣ (a2 : ℤ) - a := by
          obtain ⟨k, hk⟩ := hgσ
          exact ⟨k, by push_cast; linear_combination hσ2 - hσ + (qq : ℤ) * hk⟩
        have habs : |(a2 : ℤ) - a| < ((qq * g : ℕ) : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have hz := 𝓴                         hd habs
        omega
      have hb : b = b2 := by
        have hd : ((rr * g : ℕ) : ℤ) ∣ (b2 : ℤ) - b := by
          obtain ⟨k, hk⟩ := hgτ
          exact ⟨k, by push_cast; linear_combination hτ2 - hτ + (rr : ℤ) * hk⟩
        have habs : |(b2 : ℤ) - b| < ((rr * g : ℕ) : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have hz := 𝓴                         hd habs
        omega
      rw [ha, hb]
  refine hinj.trans ?_
  apply card_filter_general g g.primeFactors (fun p hp => 𝒞                             hp)
    (𝓇                         g)
    (fun p s => ¬ ((p : ℤ) ∣ (a0 : ℤ) + qq * s) ∧ ¬ ((p : ℤ) ∣ (b0 : ℤ) + rr * s))
  · intro p _ s
    have e1 : (a0 : ℤ) + qq * ((s + p : ℕ) : ℤ) = ((a0 : ℤ) + qq * s) + qq * p := by
      push_cast
      ring
    have e2 : (b0 : ℤ) + rr * ((s + p : ℕ) : ℤ) = ((b0 : ℤ) + rr * s) + rr * p := by
      push_cast
      ring
    show (¬ ((p : ℤ) ∣ (a0 : ℤ) + qq * ((s + p : ℕ) : ℤ)) ∧
      ¬ ((p : ℤ) ∣ (b0 : ℤ) + rr * ((s + p : ℕ) : ℤ))) =
      (¬ ((p : ℤ) ∣ (a0 : ℤ) + qq * s) ∧ ¬ ((p : ℤ) ∣ (b0 : ℤ) + rr * s))
    rw [e1, e2, dvd_add_left (Dvd.intro_left (qq : ℤ) rfl : (p : ℤ) ∣ (qq : ℤ) * p),
      dvd_add_left (Dvd.intro_left (rr : ℤ) rfl : (p : ℤ) ∣ (rr : ℤ) * p)]
  · intro p hp
    have hpp := 𝒞                             hp
    have hpgN : p ∣ g := 𝓃                           hp
    apply bad_count p hpp a0 b0 qq rr hco
    by_cases hdiv : p ∣ qq * rr * n.natAbs
    · exact Or.inl (if_pos hdiv)
    · refine Or.inr ⟨if_neg hdiv, ?_, ?_, ?_⟩
      · exact fun h => hdiv (Dvd.dvd.mul_right (Dvd.dvd.mul_right h rr) _)
      · exact fun h => hdiv (Dvd.dvd.mul_right (Dvd.dvd.mul_left h qq) _)
      · intro h
        apply hdiv
        apply Dvd.dvd.mul_left
        have hpL : (p : ℤ) ∣ ((qq * rr * g : ℕ) : ℤ) :=
          𝒵.2                       (Dvd.dvd.mul_left hpgN _)
        have h1 := dvd_sub h (dvd_trans hpL hd0)
        have e : (a0 : ℤ) * rr - (b0 : ℤ) * qq - ((a0 : ℤ) * rr - (b0 : ℤ) * qq - n) = n := by ring
        rw [e] at h1
        exact 𝓱.1               h1


-- A ball of radius d on the unit circle has measure at most 2 d.
lemma vol_ball_le (y : UnitAddCircle) (d : ℝ) (hd : 0 ≤ d) :
    (𝒢                    (Metric.ball y d)).toReal ≤ 2 * d := by
  calc (𝒢                    (Metric.ball y d)).toReal
      ≤ (𝒢                    (Metric.closedBall y d)).toReal :=
        𝒿                   (𝒳                            _ _)
          (𝒻                          Metric.ball_subset_closedBall)
    _ = (𝓮              (min 1 (2 * d))).toReal := by
        rw [AddCircle.volume_closedBall (T := 1) (x := y) d]
    _ ≤ 2 * d := by
        rw [𝓛                     (le_min zero_le_one (by linarith))]
        exact min_le_right _ _

-- Two balls overlap in measure at most twice the smaller radius, and not at all when far apart.
lemma ball_inter_le (y z : UnitAddCircle) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal ≤
      2 * min d e * (if dist y z < d + e then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]
    have h1 : (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal ≤ 2 * d :=
      (𝒿                   (𝒳                            _ _)
        (𝒻                          Set.inter_subset_left)).trans (vol_ball_le y d hd)
    have h2 : (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal ≤ 2 * e :=
      (𝒿                   (𝒳                            _ _)
        (𝒻                          Set.inter_subset_right)).trans (vol_ball_le z e he)
    rcases le_total d e with hle | hle
    · rw [min_eq_left hle]
      exact h1
    · rw [min_eq_right hle]
      exact h2
  · rw [mul_zero]
    have hdisj : Disjoint (Metric.ball y d) (Metric.ball z e) :=
      Metric.ball_disjoint_ball (not_lt.1 h)
    rw [Set.disjoint_iff_inter_eq_empty.1 hdisj]
    simp

-- Summing a nonnegative function over the points of order q is at most summing it over
-- the fractions a / q with a below q and coprime to q.
lemma sum_order_le (q : ℕ) (hq : 0 < q) (F : UnitAddCircle → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset, F y ≤
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        F ((((a : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) := by
  have hsub : (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset ⊆
      ((range q).filter (fun a => Nat.Coprime a q)).image
        (fun a : ℕ => ((((a : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    obtain ⟨m, hm, hg, rfl⟩ := (AddCircle.addOrderOf_eq_pos_iff hq).1 hy
    rw [mem_image]
    exact ⟨m, mem_filter.2 ⟨mem_range.2 hm, hg⟩, by rw [mul_one]⟩
  calc ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset, F y
      ≤ ∑ y ∈ ((range q).filter (fun a => Nat.Coprime a q)).image
          (fun a : ℕ => ((((a : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)), F y :=
        𝓅                                     hsub (fun y _ _ => hF y)
    _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          F ((((a : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) :=
        𝕁                             (fun y _ => hF y)

-- If two fractions are closer than eta on the circle, the numerator of their difference is
-- congruent modulo the least common multiple to an integer of absolute value below N.
lemma dist_lt_imp (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr) (a b : ℕ) (η : ℝ)
    (N : ℕ) (hN : η * ((qq * rr * g : ℕ) : ℝ) ≤ N)
    (hd : dist ((((a : ℝ) / ((qq * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle)
      ((((b : ℝ) / ((rr * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle) < η) :
    ∃ k ∈ range N, (((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ) ∨
      ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hqR : (0 : ℝ) < qq := by exact_mod_cast hq
  have hrR : (0 : ℝ) < rr := by exact_mod_cast hr
  have hLR : (0 : ℝ) < ((qq * rr * g : ℕ) : ℝ) := by
    push_cast
    positivity
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hd
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = round ((a : ℝ) / ((qq * g : ℕ) : ℝ) - (b : ℝ) / ((rr * g : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hK] at hd
  have hreal : ((a : ℝ) / ((qq * g : ℕ) : ℝ) - (b : ℝ) / ((rr * g : ℕ) : ℝ) - (K : ℝ)) *
      ((qq * rr * g : ℕ) : ℝ) =
      (((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
  have habs : |(((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ) : ℤ) : ℝ)| < N := by
    rw [← hreal, abs_mul, abs_of_pos hLR]
    calc |(a : ℝ) / ((qq * g : ℕ) : ℝ) - (b : ℝ) / ((rr * g : ℕ) : ℝ) - (K : ℝ)| *
          ((qq * rr * g : ℕ) : ℝ) < η * ((qq * rr * g : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hd hLR
      _ ≤ N := hN
  have habsZ : |(a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ)| < (N : ℤ) := by
    exact_mod_cast habs
  refine ⟨((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ)).natAbs, ?_, ?_⟩
  · rw [mem_range]
    have h1 := Int.natCast_natAbs ((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ))
    omega
  · rcases Int.natAbs_eq ((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ)) with h | h
    · left
      rw [← h]
      exact ⟨K, by ring⟩
    · right
      have h2 : -((((a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ)).natAbs : ℕ) : ℤ) =
          (a : ℤ) * rr - (b : ℤ) * qq - K * ((qq * rr * g : ℕ) : ℤ) := by
        rw [h]
        simp
      rw [h2]
      exact ⟨K, by ring⟩

-- The number of solutions as a double sum over units.
lemma sol_card_eq_sum (qq rr g : ℕ) (n : ℤ) :
    ((SolSet qq rr g n).card : ℝ) =
      ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
        ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
          (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - n then (1 : ℝ) else 0) := by
  unfold SolSet
  rw [𝕏                         , 𝔸                 , 𝒶                ]
  refine 𝒪                rfl (fun a _ => ?_)
  rw [𝒶                ]
  by_cases ha : Nat.Coprime a (qq * g)
  · rw [if_pos ha]
    refine 𝒪                rfl (fun b _ => ?_)
    by_cases hb : Nat.Coprime b (rr * g)
    · rw [if_pos hb]
      by_cases hdv : ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - n
      · rw [if_pos hdv, if_pos ⟨ha, hb, hdv⟩]
      · rw [if_neg hdv, if_neg (fun h => hdv h.2.2)]
    · rw [if_neg hb, if_neg (fun h => hb h.2.1)]
  · rw [if_neg ha]
    apply 𝓓                 
    intro b _
    rw [if_neg (fun h => ha h.1)]

-- Close pairs of points of orders q and r are counted by solutions of congruences.
lemma pairs_count_le (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr) (η : ℝ) (N : ℕ)
    (hN : η * ((qq * rr * g : ℕ) : ℝ) ≤ N) :
    ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hq hg)).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hr hg)).toFinset,
        (if dist y z < η then (1 : ℝ) else 0) ≤
      ∑ k ∈ range N, (((SolSet qq rr g (k : ℤ)).card : ℝ) + ((SolSet qq rr g (-(k : ℤ))).card : ℝ)) := by
  have hite : ∀ (y z : UnitAddCircle), (0 : ℝ) ≤ (if dist y z < η then (1 : ℝ) else 0) := by
    intro y z
    split_ifs <;> norm_num
  have h1 : ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ))
        (𝒰           hq hg)).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hr hg)).toFinset,
        (if dist y z < η then (1 : ℝ) else 0) ≤
      ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
        ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
          (if dist ((((a : ℝ) / ((qq * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle)
            ((((b : ℝ) / ((rr * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle) < η then (1 : ℝ) else 0) := by
    refine (sum_order_le (qq * g) (𝒰           hq hg) _
      (fun y => 𝓨                 (fun z _ => hite y z))).trans ?_
    apply 𝒯                
    intro a _
    exact sum_order_le (rr * g) (𝒰           hr hg) _ (fun z => hite _ z)
  have h2 : ∀ a b : ℕ,
      (if dist ((((a : ℝ) / ((qq * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle)
        ((((b : ℝ) / ((rr * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle) < η then (1 : ℝ) else 0) ≤
      ∑ k ∈ range N,
        ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ) then (1 : ℝ) else 0) +
          (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
            then (1 : ℝ) else 0)) := by
    intro a b
    have hnn : ∀ k ∈ range N, (0 : ℝ) ≤
        ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ) then (1 : ℝ) else 0) +
          (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
            then (1 : ℝ) else 0)) := by
      intro k _
      apply add_nonneg <;> split_ifs <;> norm_num
    split_ifs with hd
    · obtain ⟨k, hk, hdvd⟩ := dist_lt_imp qq rr g hg hq hr a b η N hN hd
      refine le_trans ?_ (𝕄                    hnn hk)
      rcases hdvd with h | h
      · rw [if_pos h]
        have : (0 : ℝ) ≤ (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · rw [if_pos h]
        have : (0 : ℝ) ≤ (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ)
            then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    · exact 𝓨                 hnn
  refine h1.trans ?_
  calc ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
        ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
          (if dist ((((a : ℝ) / ((qq * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle)
            ((((b : ℝ) / ((rr * g : ℕ) : ℝ) : ℝ)) : UnitAddCircle) < η then (1 : ℝ) else 0)
      ≤ ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
        ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
          ∑ k ∈ range N,
            ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ)
                then (1 : ℝ) else 0) +
              (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
                then (1 : ℝ) else 0)) :=
        𝒯                 (fun a _ => 𝒯                 (fun b _ => h2 a b))
    _ = ∑ k ∈ range N, (((SolSet qq rr g (k : ℤ)).card : ℝ) +
          ((SolSet qq rr g (-(k : ℤ))).card : ℝ)) := by
        simp only [sol_card_eq_sum]
        calc ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
              ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
                ∑ k ∈ range N,
                  ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ)
                      then (1 : ℝ) else 0) +
                    (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
                      then (1 : ℝ) else 0))
            = ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
              ∑ k ∈ range N,
                ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
                  ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ)
                      then (1 : ℝ) else 0) +
                    (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
                      then (1 : ℝ) else 0)) :=
              𝒪                rfl (fun a _ => 𝓌              )
          _ = ∑ k ∈ range N,
              ∑ a ∈ (range (qq * g)).filter (fun a => Nat.Coprime a (qq * g)),
                ∑ b ∈ (range (rr * g)).filter (fun b => Nat.Coprime b (rr * g)),
                  ((if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (k : ℤ)
                      then (1 : ℝ) else 0) +
                    (if ((qq * rr * g : ℕ) : ℤ) ∣ (a : ℤ) * rr - (b : ℤ) * qq - (-(k : ℤ))
                      then (1 : ℝ) else 0)) := 𝓌              
          _ = _ := by
              refine 𝒪                rfl (fun k _ => ?_)
              simp only [𝓊                     ]


lemma X_bounds (p : ℕ) (hp : p.Prime) :
    (0 : ℝ) < 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have h0 : 0 < 1 / (p : ℝ) := by positivity
  exact ⟨by linarith, by linarith, hp2⟩

-- The solution count in real form: g times a product of local densities.
lemma sol_card_real (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr)
    (hco : Nat.Coprime qq rr) (n : ℤ) :
    ((SolSet qq rr g n).card : ℝ) ≤ (if Nat.Coprime n.natAbs (qq * rr) then (1 : ℝ) else 0) *
      ((g : ℝ) * ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) *
        (if p ∣ qq * rr * n.natAbs then 1 else (1 - 1 / (p : ℝ))))) := by
  have hRnn : (0 : ℝ) ≤ (g : ℝ) * ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) *
      (if p ∣ qq * rr * n.natAbs then 1 else (1 - 1 / (p : ℝ)))) := by
    apply mul_nonneg (𝒲               g)
    apply 𝒴                 
    intro p hp
    obtain ⟨hpos, _, _⟩ := X_bounds p (𝒞                             hp)
    apply mul_nonneg hpos.le
    split_ifs
    · norm_num
    · exact hpos.le
  rcases (SolSet qq rr g n).eq_empty_or_nonempty with he | ⟨ab, hab⟩
  · rw [he]
    simp only [card_empty, 𝓷            ]
    apply mul_nonneg _ hRnn
    split_ifs <;> norm_num
  · rw [if_pos (sol_coprime qq rr g hco n ab hab), one_mul]
    have h := sol_card_le qq rr g hg hq hr hco n
    have hcast : ((SolSet qq rr g n).card : ℝ) ≤ (((g / ∏ p ∈ g.primeFactors, p) *
        ∏ p ∈ g.primeFactors, (p - (if p ∣ qq * rr * n.natAbs then 1 else 2)) : ℕ) : ℝ) := by
      exact_mod_cast h
    refine hcast.trans ?_
    have hrad : (∏ p ∈ g.primeFactors, p) ∣ g := 𝓇                         g
    have hradR : ((∏ p ∈ g.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (𝓍              
        (fun p hp => (𝒞                             hp).pos)).ne'
    rw [Nat.cast_mul, Nat.cast_div hrad hradR, 𝔟            , 𝔟            , div_mul_eq_mul_div,
      mul_div_assoc, ← 𝕍                      ]
    apply mul_le_mul_of_nonneg_left _ (𝒲               g)
    apply 𝒽                  
    · intro p _
      exact div_nonneg (𝒲               _) (𝒲               _)
    · intro p hp
      obtain ⟨hpos, hle1, hp2⟩ := X_bounds p (𝒞                             hp)
      have hp2N : 2 ≤ p := (𝒞                             hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      by_cases hdv : p ∣ qq * rr * n.natAbs
      · rw [if_pos hdv, if_pos hdv, mul_one, 𝓾            (by omega), 𝔡           , sub_div,
          div_self hp0]
      · rw [if_neg hdv, if_neg hdv, 𝓾            hp2N, 𝔛             , sub_div, div_self hp0]
        have e : (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 - 2 / p + (1 / (p : ℝ)) ^ 2 := by ring
        rw [e]
        nlinarith [sq_nonneg (1 / (p : ℝ))]

-- The local weight is controlled by the totient ratios of g and by k / phi(k).
lemma weight_le (qq rr g k : ℕ) (hk : 0 < k) :
    ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) *
        (if p ∣ qq * rr * k then 1 else (1 - 1 / (p : ℝ)))) ≤
      (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1)) * HH k := by
  have hstep : ∏ p ∈ g.primeFactors, (if p ∣ k then (1 - 1 / (p : ℝ))⁻¹ else 1) ≤ HH k := by
    rw [← 𝓈                 ]
    unfold HH
    apply 𝓠                                      
    · intro p hp
      rw [mem_filter] at hp
      exact 𝓎.2                    ⟨𝒞                             hp.1, hp.2, hk.ne'⟩
    · intro p hp
      have h1 := (inv_factor_bounds p (𝒞                             (mem_filter.1 hp).1)).1
      linarith
    · intro p hp _
      exact (inv_factor_bounds p (𝒞                             hp)).1
  have hG0 : (0 : ℝ) ≤ (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1)) := by
    have h1 : (0 : ℝ) ≤ ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)) :=
      𝒴                  (fun p hp => (X_bounds p (𝒞                             hp)).1.le)
    have h2 : (0 : ℝ) ≤ ∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
      apply 𝒴                 
      intro p hp
      have hb := (inv_factor_bounds p (𝒞                             hp)).1
      split_ifs
      · linarith
      · norm_num
    exact mul_nonneg (mul_nonneg h1 h1) h2
  calc ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) *
        (if p ∣ qq * rr * k then 1 else (1 - 1 / (p : ℝ))))
      ≤ ∏ p ∈ g.primeFactors, ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) *
          (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1) *
          (if p ∣ k then (1 - 1 / (p : ℝ))⁻¹ else 1)) := by
        apply 𝒽                  
        · intro p hp
          obtain ⟨hpos, _, _⟩ := X_bounds p (𝒞                             hp)
          apply mul_nonneg hpos.le
          split_ifs
          · norm_num
          · exact hpos.le
        · intro p hp
          have hpp := 𝒞                             hp
          obtain ⟨hpos, hle1, _⟩ := X_bounds p hpp
          have hxu : (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
          have hu := (inv_factor_bounds p hpp).1
          by_cases h1 : p ∣ qq * rr
          · have hd : p ∣ qq * rr * k := Dvd.dvd.mul_right h1 k
            rw [if_pos hd, if_pos h1, mul_one]
            by_cases h2 : p ∣ k
            · rw [if_pos h2]
              have e : (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ *
                  (1 - 1 / (p : ℝ))⁻¹ = 1 := by
                rw [mul_assoc, mul_assoc, ← mul_assoc (1 - 1 / (p : ℝ)) ((1 - 1 / (p : ℝ))⁻¹), hxu,
                  one_mul, hxu]
              rw [e]
              exact hle1
            · rw [if_neg h2, mul_one, mul_assoc, hxu, mul_one]
          · by_cases h2 : p ∣ k
            · have hd : p ∣ qq * rr * k := Dvd.dvd.mul_left h2 _
              rw [if_pos hd, if_neg h1, if_pos h2, mul_one, mul_one, mul_assoc, hxu, mul_one]
            · have hd : ¬ p ∣ qq * rr * k := fun h => by
                rcases (hpp.dvd_mul).1 h with h3 | h3
                · exact h1 h3
                · exact h2 h3
              rw [if_neg hd, if_neg h1, if_neg h2, mul_one, mul_one]
    _ = (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1)) *
          ∏ p ∈ g.primeFactors, (if p ∣ k then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
        simp only [𝒹                      ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep hG0

-- Summing the solution counts over the shifts k and -k below N.
lemma sol_sum_le (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr)
    (hco : Nat.Coprime qq rr) (N : ℕ) :
    ∑ k ∈ range N, (((SolSet qq rr g (k : ℤ)).card : ℝ) +
        ((SolSet qq rr g (-(k : ℤ))).card : ℝ)) ≤
      2 * ((if qq * rr = 1 then (1 : ℝ) else 0) *
        ((g : ℝ) * ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)))) +
      2 * ((g : ℝ) * ((∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1))) *
        ∑ k ∈ Ioc 0 (N - 1), FF (qq * rr) k) := by
  obtain ⟨GM, hGM⟩ : ∃ GM : ℝ, GM = (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1)) := ⟨_, rfl⟩
  rw [← hGM]
  have hGM0 : 0 ≤ GM := by
    rw [hGM]
    have h1 : (0 : ℝ) ≤ ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)) :=
      𝒴                  (fun p hp => (X_bounds p (𝒞                             hp)).1.le)
    have h2 : (0 : ℝ) ≤ ∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
      apply 𝒴                 
      intro p hp
      have hb := (inv_factor_bounds p (𝒞                             hp)).1
      split_ifs
      · linarith
      · norm_num
    exact mul_nonneg (mul_nonneg h1 h1) h2
  have hgR : (0 : ℝ) ≤ g := 𝒲               g
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ k, f k = ((SolSet qq rr g (k : ℤ)).card : ℝ) +
      ((SolSet qq rr g (-(k : ℤ))).card : ℝ) := ⟨_, fun _ => rfl⟩
  simp only [← hf]
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    rw [hf]
    positivity
  -- the term k = 0
  have hzero : f 0 ≤ 2 * ((if qq * rr = 1 then (1 : ℝ) else 0) *
      ((g : ℝ) * ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)))) := by
    rw [hf]
    have h1 := sol_card_real qq rr g hg hq hr hco 0
    simp only [Int.natAbs_zero, 𝓬           , dvd_zero, if_true, mul_one,
      Nat.coprime_zero_left] at h1
    simp only [𝓷            , neg_zero]
    linarith
  -- the terms k at least 1
  have hpos : ∀ k ∈ Ioc 0 (N - 1), f k ≤ 2 * ((g : ℝ) * GM * FF (qq * rr) k) := by
    intro k hk
    have hk0 : 0 < k := (mem_Ioc.1 hk).1
    have hW := weight_le qq rr g k hk0
    rw [← hGM] at hW
    have hbound : ∀ n : ℤ, n.natAbs = k →
        ((SolSet qq rr g n).card : ℝ) ≤ (g : ℝ) * GM * FF (qq * rr) k := by
      intro n hn
      have h1 := sol_card_real qq rr g hg hq hr hco n
      rw [hn] at h1
      refine h1.trans ?_
      unfold FF
      by_cases hc : Nat.Coprime k (qq * rr)
      · rw [if_pos hc, if_pos hc, one_mul]
        have e : (g : ℝ) * GM * HH k = (g : ℝ) * (GM * HH k) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hW hgR
      · rw [if_neg hc, if_neg hc, zero_mul, mul_zero]
    rw [hf]
    have h1 := hbound (k : ℤ) (𝔑                  k)
    have h2 := hbound (-(k : ℤ)) (by rw [Int.natAbs_neg, 𝔑                 ])
    linarith
  have hsub : range N ⊆ insert 0 (Ioc 0 (N - 1)) := by
    intro k hk
    rw [mem_range] at hk
    rw [mem_insert, mem_Ioc]
    omega
  calc ∑ k ∈ range N, f k ≤ ∑ k ∈ insert 0 (Ioc 0 (N - 1)), f k :=
        𝓅                                     hsub (fun k _ _ => hf0 k)
    _ = f 0 + ∑ k ∈ Ioc 0 (N - 1), f k := by
        rw [𝕀                 (by simp)]
    _ ≤ 2 * ((if qq * rr = 1 then (1 : ℝ) else 0) *
          ((g : ℝ) * ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)))) +
        ∑ k ∈ Ioc 0 (N - 1), 2 * ((g : ℝ) * GM * FF (qq * rr) k) :=
        add_le_add hzero (𝒯                 hpos)
    _ = _ := by
        rw [← 𝒱             , ← 𝒱             ]


-- A termwise identity between local factors, for a nonzero real x.
lemma term_id (x : ℝ) (hx : x ≠ 0) (A B C c : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable c] (hBC : ¬ (B ∧ C)) :
    (if A then x else 1) * (if A then x else 1) *
        (if A then (if B ∨ C then x⁻¹ else 1) else 1) *
        (if B ∨ C then (if c then x else 1) else 1) =
      (if B ∨ A then x else 1) * (if C ∨ A then x else 1) *
        (if B ∨ C then (if c then 1 else x⁻¹) else 1) := by
  by_cases hB : B
  · by_cases hC : C
    · exact absurd ⟨hB, hC⟩ hBC
    · by_cases hA : A <;> by_cases hc : c <;> simp [hA, hB, hC, hc] <;> try field_simp
  · by_cases hA : A <;> by_cases hC : C <;> by_cases hc : c <;> simp [hA, hB, hC, hc] <;>
      try field_simp

-- Prime factors of a divisor, as a filter of the prime factors of a multiple.
lemma pf_filter (n M : ℕ) (hM : M ≠ 0) (hn : n ∣ M) :
    n.primeFactors = M.primeFactors.filter (fun p => p ∣ n) := by
  ext p
  simp only [𝓎                   , mem_filter]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp, dvd_trans hd hn, hM⟩, hd⟩
  · rintro ⟨⟨hp, _, _⟩, hd⟩
    refine ⟨hp, hd, ?_⟩
    rintro rfl
    exact hM (Nat.eq_zero_of_zero_dvd hn)

-- The totient ratio as a product over prime factors.
lemma totient_ratio (n : ℕ) (hn : 0 < n) :
    (𝒩           n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h : ((𝒩           n : ℚ) : ℝ) =
      ((n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [Nat.totient_eq_mul_prod_factors n]
  push_cast at h
  rw [h]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel_left₀ _ hnR]
  exact 𝓩                 rfl (fun p _ => by rw [one_div])

-- The product identity matching the local densities with the totient ratios.
lemma prod_identity (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr)
    (hco : Nat.Coprime qq rr) (c : ℕ → Prop) [DecidablePred c] :
    (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) * (∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1)) *
        (∏ p ∈ (qq * rr).primeFactors.filter c, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ (qq * g).primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (rr * g).primeFactors, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (qq * rr).primeFactors.filter (fun p => ¬ c p), (1 - 1 / (p : ℝ))⁻¹) := by
  have hM : qq * rr * g ≠ 0 := (𝒰           (𝒰           hq hr) hg).ne'
  have d1 : g ∣ qq * rr * g := Dvd.intro_left _ rfl
  have d2 : qq * rr ∣ qq * rr * g := Dvd.intro _ rfl
  have d3 : qq * g ∣ qq * rr * g := ⟨rr, by ring⟩
  have d4 : rr * g ∣ qq * rr * g := ⟨qq, by ring⟩
  rw [𝓈                 , 𝓈                 , pf_filter g _ hM d1, pf_filter (qq * rr) _ hM d2,
    pf_filter (qq * g) _ hM d3, pf_filter (rr * g) _ hM d4]
  simp only [𝓈                 , ← 𝒹                      ]
  apply 𝓩                 rfl
  intro p hp
  have hpp := 𝒞                             hp
  have hx : (1 - 1 / (p : ℝ)) ≠ 0 := (X_bounds p hpp).1.ne'
  have hBC : ¬ (p ∣ qq ∧ p ∣ rr) := fun h => not_dvd_of_coprime p qq rr hpp hco h.2 h.1
  have key := term_id (1 - 1 / (p : ℝ)) hx (p ∣ g) (p ∣ qq) (p ∣ rr) (c p) hBC
  simp only [hpp.dvd_mul]
  by_cases hc : c p
  · simp only [hc, if_true, not_true_eq_false, if_false] at key ⊢
    exact key
  · simp only [hc, if_false, not_false_eq_true, if_true] at key ⊢
    exact key


-- The sieve constant.
noncomputable def CS : ℝ :=
  (2 * (𝒜        4 + 4) + 1) * (𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2)))

lemma CS_pos : 0 < CS := by
  unfold CS
  have h : (0 : ℝ) ≤ 𝒜        4 := 𝓏               (by norm_num)
  have h2 : (0 : ℝ) < 𝒬        2 * 𝒬        (4 - 𝒜        (𝒜        2)) :=
    mul_pos (𝓜            _) (𝓜            _)
  have h3 : (0 : ℝ) < 2 * (𝒜        4 + 4) + 1 := by linarith
  exact mul_pos h3 h2

-- The general overlap estimate: for q = q1 g and r = r1 g with q1, r1 coprime and any radii
-- d, e, the total measure of the pairwise intersections of the balls of radius d around the
-- points of order q with the balls of radius e around the points of order r.
theorem overlap_general (qq rr g : ℕ) (hg : 0 < g) (hq : 0 < qq) (hr : 0 < rr)
    (hco : Nat.Coprime qq rr) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hq hg)).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hr hg)).toFinset,
        (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal ≤
      2 * min d e * (2 * ((if qq * rr = 1 then (1 : ℝ) else 0) * (𝒩           g : ℝ)) +
        2 * (CS * ((d + e) * ((qq * rr * g : ℕ) : ℝ)) * (g : ℝ) *
          ((𝒩           (qq * g) : ℝ) / ((qq * g : ℕ) : ℝ)) *
          ((𝒩           (rr * g) : ℝ) / ((rr * g : ℕ) : ℝ)) *
          ∏ p ∈ (qq * rr).primeFactors.filter
            (fun p : ℕ => (d + e) * ((qq * rr * g : ℕ) : ℝ) ≤ p), (1 - 1 / (p : ℝ))⁻¹)) := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈(d + e) * ((qq * rr * g : ℕ) : ℝ)⌉₊ := ⟨_, rfl⟩
  have hx0 : 0 ≤ (d + e) * ((qq * rr * g : ℕ) : ℝ) := by positivity
  have hN : (d + e) * ((qq * rr * g : ℕ) : ℝ) ≤ N := by
    rw [hNdef]
    exact Nat.le_ceil _
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (d + e) * ((qq * rr * g : ℕ) : ℝ) := by
    rcases 𝒸                  N with h0 | hpos
    · rw [h0]
      simpa using hx0
    · have hlt := Nat.ceil_lt_add_one hx0
      rw [← hNdef] at hlt
      rw [𝓾            hpos, 𝔡           ]
      linarith
  have hmin0 : 0 ≤ 2 * min d e := mul_nonneg (by norm_num) (le_min hd he)
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  -- from measures to counts
  have s1 : ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ))
        (𝒰           hq hg)).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hr hg)).toFinset,
        (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal ≤
      2 * min d e * ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ))
        (𝒰           hq hg)).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) (𝒰           hr hg)).toFinset,
        (if dist y z < d + e then (1 : ℝ) else 0) := by
    rw [𝒱             ]
    apply 𝒯                
    intro y _
    rw [𝒱             ]
    apply 𝒯                
    intro z _
    exact ball_inter_le y z d e hd he
  have s2 := pairs_count_le qq rr g hg hq hr (d + e) N hN
  have s3 := sol_sum_le qq rr g hg hq hr hco N
  -- names for the products
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ)) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 =
      ∏ p ∈ g.primeFactors, (if p ∣ qq * rr then (1 - 1 / (p : ℝ))⁻¹ else 1) := ⟨_, rfl⟩
  obtain ⟨Tle, hTle⟩ : ∃ T : ℝ, T =
      ∏ p ∈ (qq * rr).primeFactors.filter (fun p => p ≤ N - 1), (1 - 1 / (p : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Tgt, hTgt⟩ : ∃ T : ℝ, T = ∏ p ∈ (qq * rr).primeFactors.filter
      (fun p : ℕ => (d + e) * ((qq * rr * g : ℕ) : ℝ) ≤ p), (1 - 1 / (p : ℝ))⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact 𝒴                  (fun p hp => (X_bounds p (𝒞                             hp)).1.le)
  have hM10 : 0 ≤ M1 := by
    rw [hM1]
    apply 𝒴                 
    intro p hp
    have hb := (inv_factor_bounds p (𝒞                             hp)).1
    split_ifs
    · linarith
    · norm_num
  have hTgt0 : 0 ≤ Tgt := by
    rw [hTgt]
    apply 𝒴                 
    intro p hp
    have hb := (inv_factor_bounds p (𝒞                             (mem_filter.1 hp).1)).1
    linarith
  -- the sieve
  have s4 : ∑ k ∈ Ioc 0 (N - 1), FF (qq * rr) k ≤ CS * ((N - 1 : ℕ) : ℝ) * Tle := by
    rcases 𝒸                  (N - 1) with h0 | hpos
    · rw [h0]
      simp
    · rw [hTle]
      unfold CS
      exact sieve_bound (qq * rr) (N - 1) (𝒰           hq hr) hpos
  -- the product identity
  have s5 := prod_identity qq rr g hg hq hr hco (fun p => p ≤ N - 1)
  have hfilt : (qq * rr).primeFactors.filter (fun p => ¬ (p ≤ N - 1)) =
      (qq * rr).primeFactors.filter
        (fun p : ℕ => (d + e) * ((qq * rr * g : ℕ) : ℝ) ≤ p) := by
    apply 𝓿                  
    intro p hp
    have hp1 : 1 ≤ p := (𝒞                             hp).one_lt.le
    constructor
    · intro h
      have hNp : N ≤ p := by omega
      exact hN.trans (by exact_mod_cast hNp)
    · intro h hle
      have hNp : N ≤ p := by
        rw [hNdef]
        exact Nat.ceil_le.2 h
      omega
  rw [hfilt, ← hG, ← hM1, ← hTle, ← hTgt, ← totient_ratio (qq * g) (𝒰           hq hg),
    ← totient_ratio (rr * g) (𝒰           hr hg)] at s5
  have hgG : (g : ℝ) * G = (𝒩           g : ℝ) := by
    rw [hG, ← totient_ratio g hg]
    field_simp
  rw [← hG, ← hM1] at s3
  -- assembling
  obtain ⟨Pq, hPq⟩ : ∃ P : ℝ, P = (𝒩           (qq * g) : ℝ) / ((qq * g : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Pr, hPr⟩ : ∃ P : ℝ, P = (𝒩           (rr * g) : ℝ) / ((rr * g : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hPq, ← hPr] at s5 ⊢
  rw [← hTgt]
  have hPq0 : 0 ≤ Pq := by
    rw [hPq]
    positivity
  have hPr0 : 0 ≤ Pr := by
    rw [hPr]
    positivity
  have hGM0 : 0 ≤ G * G * M1 := mul_nonneg (mul_nonneg hG0 hG0) hM10
  have key : (g : ℝ) * (G * G * M1) * ∑ k ∈ Ioc 0 (N - 1), FF (qq * rr) k ≤
      CS * ((d + e) * ((qq * rr * g : ℕ) : ℝ)) * (g : ℝ) * Pq * Pr * Tgt := by
    calc (g : ℝ) * (G * G * M1) * ∑ k ∈ Ioc 0 (N - 1), FF (qq * rr) k
        ≤ (g : ℝ) * (G * G * M1) * (CS * ((N - 1 : ℕ) : ℝ) * Tle) :=
          mul_le_mul_of_nonneg_left s4 (mul_nonneg hgR.le hGM0)
      _ = CS * ((N - 1 : ℕ) : ℝ) * (g : ℝ) * (G * G * M1 * Tle) := by ring
      _ = CS * ((N - 1 : ℕ) : ℝ) * (g : ℝ) * (Pq * Pr * Tgt) := by rw [s5]
      _ ≤ CS * ((d + e) * ((qq * rr * g : ℕ) : ℝ)) * (g : ℝ) * (Pq * Pr * Tgt) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hPq0 hPr0) hTgt0)
          apply mul_le_mul_of_nonneg_right _ hgR.le
          exact mul_le_mul_of_nonneg_left hN1 CS_pos.le
      _ = CS * ((d + e) * ((qq * rr * g : ℕ) : ℝ)) * (g : ℝ) * Pq * Pr * Tgt := by ring
  refine s1.trans (mul_le_mul_of_nonneg_left ?_ hmin0)
  refine s2.trans (s3.trans ?_)
  rw [hgG]
  linarith


-- The approximation set as a finite union of balls.
lemma approx_biUnion (q : ℕ) (hq : 0 < q) (d : ℝ) :
    approxAddOrderOf UnitAddCircle q d =
      ⋃ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        Metric.ball y d := by
  unfold approxAddOrderOf
  rw [Metric.thickening_eq_biUnion_ball]
  ext x
  simp

-- The measure of the intersection of two approximation sets is at most the sum over pairs.
lemma inter_le_sum (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (d e : ℝ) :
    (𝒢                    (approxAddOrderOf UnitAddCircle q d ∩
        approxAddOrderOf UnitAddCircle r e)).toReal ≤
      ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hr).toFinset,
          (𝒢                    (Metric.ball y d ∩ Metric.ball z e)).toReal := by
  have hsub : approxAddOrderOf UnitAddCircle q d ∩ approxAddOrderOf UnitAddCircle r e ⊆
      ⋃ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        ⋃ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hr).toFinset,
          (Metric.ball y d ∩ Metric.ball z e) := by
    rw [approx_biUnion q hq d, approx_biUnion r hr e]
    intro x hx
    simp only [Set.mem_inter_iff, 𝓲             , exists_prop] at hx ⊢
    obtain ⟨⟨y, hy, hxy⟩, ⟨z, hz, hxz⟩⟩ := hx
    exact ⟨y, hy, z, hz, hxy, hxz⟩
  have h1 : 𝒢                    (approxAddOrderOf UnitAddCircle q d ∩
      approxAddOrderOf UnitAddCircle r e) ≤
      ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hr).toFinset,
          𝒢                    (Metric.ball y d ∩ Metric.ball z e) := by
    refine (𝒻                          hsub).trans ?_
    refine (𝓗                                       _ _).trans ?_
    apply 𝒯                
    intro y _
    exact 𝓗                                       _ _
  have h2 := 𝒿                   (by
    apply 𝓦.2                 
    intro y _
    apply 𝓦.2                 
    intro z _
    exact 𝒳                            _ _) h1
  refine h2.trans (le_of_eq ?_)
  rw [𝔀                 ]
  · apply 𝒪                rfl
    intro y _
    rw [𝔀                 ]
    intro z _
    exact 𝒳                            _ _
  · intro y _
    apply 𝓦.2                 
    intro z _
    exact 𝒳                            _ _

-- One inverse factor against one factor 1 + 1/p, with a square-summable correction.
lemma inv_factor_le (p : ℕ) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ≤ (1 + 1 / (p : ℝ)) * 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2) := by
  obtain ⟨hpos, _, hp2⟩ := X_bounds p hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hexp : 1 + (1 / ((p : ℝ) - 1)) ^ 2 ≤ 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2) := by
    linarith [𝓧                   ((1 / ((p : ℝ) - 1)) ^ 2)]
  have hkey : 1 ≤ (1 + 1 / (p : ℝ)) * (1 + (1 / ((p : ℝ) - 1)) ^ 2) * (1 - 1 / (p : ℝ)) := by
    have e : (1 + 1 / (p : ℝ)) * (1 + (1 / ((p : ℝ) - 1)) ^ 2) * (1 - 1 / (p : ℝ)) =
        1 + (2 * (p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (2 * (p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have h1 : (1 - 1 / (p : ℝ))⁻¹ ≤ (1 + 1 / (p : ℝ)) * (1 + (1 / ((p : ℝ) - 1)) ^ 2) := by
    rw [← one_div, div_le_iff₀ hpos]
    exact hkey
  exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))



-- The overlap estimate in the coordinates q = q1 g, r = r1 g.
lemma overlap_core (qq rr g : ℕ) (hg : 0 < g) (hqq0 : 0 < qq) (hrr0 : 0 < rr)
    (hco : Nat.Coprime qq rr) (hm1 : qq * rr ≠ 1) (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    (𝒢                    (approxAddOrderOf UnitAddCircle (qq * g) (a / ((qq * g : ℕ) : ℝ)) ∩
        approxAddOrderOf UnitAddCircle (rr * g) (b / ((rr * g : ℕ) : ℝ)))).toReal ≤
      8 * CS * 𝒬        2 * (((𝒩           (qq * g) : ℝ) * a / ((qq * g : ℕ) : ℝ)) *
        ((𝒩           (rr * g) : ℝ) * b / ((rr * g : ℕ) : ℝ))) *
        ∏ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => max (((rr * g : ℕ) : ℝ) * a) (((qq * g : ℕ) : ℝ) * b) / (g : ℝ) < p),
          (1 + 1 / (p : ℝ)) := by
  have hCS := CS_pos
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hQ0 : (0 : ℝ) < ((qq * g : ℕ) : ℝ) := by exact_mod_cast 𝒰           hqq0 hg
  have hR0 : (0 : ℝ) < ((rr * g : ℕ) : ℝ) := by exact_mod_cast 𝒰           hrr0 hg
  have hL0 : (0 : ℝ) < ((qq * rr * g : ℕ) : ℝ) := by
    exact_mod_cast 𝒰           (𝒰           hqq0 hrr0) hg
  have hLg : ((qq * rr * g : ℕ) : ℝ) * (g : ℝ) = ((qq * g : ℕ) : ℝ) * ((rr * g : ℕ) : ℝ) := by
    push_cast
    ring
  have h1 := inter_le_sum (qq * g) (rr * g) (𝒰           hqq0 hg) (𝒰           hrr0 hg)
    (a / ((qq * g : ℕ) : ℝ)) (b / ((rr * g : ℕ) : ℝ))
  have hd0 : 0 ≤ a / ((qq * g : ℕ) : ℝ) := div_nonneg ha0 hQ0.le
  have he0 : 0 ≤ b / ((rr * g : ℕ) : ℝ) := div_nonneg hb0 hR0.le
  have h2 := overlap_general qq rr g hg hqq0 hrr0 hco (a / ((qq * g : ℕ) : ℝ))
    (b / ((rr * g : ℕ) : ℝ)) hd0 he0
  rw [if_neg hm1, zero_mul, mul_zero, zero_add] at h2
  have h12 := h1.trans h2
  -- abstract the real quantities
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((qq * g : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((rr * g : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((qq * rr * g : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨fq, hfq⟩ : ∃ fq : ℝ, fq = (𝒩           (qq * g) : ℝ) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ fr : ℝ, fr = (𝒩           (rr * g) : ℝ) := ⟨_, rfl⟩
  have hfq0 : 0 ≤ fq := by rw [hfq]; exact 𝒲               _
  have hfr0 : 0 ≤ fr := by rw [hfr]; exact 𝒲               _
  rw [← hQ, ← hR, ← hLr, ← hfq, ← hfr] at h12
  rw [← hQ, ← hR, ← hLr] at hLg
  rw [← hQ] at hQ0 hd0
  rw [← hR] at hR0 he0
  rw [← hLr] at hL0
  rw [← hQ, ← hR, ← hfq, ← hfr]
  have hP0 : (0 : ℝ) ≤ ∏ p ∈ (qq * rr).primeFactors.filter
      (fun p : ℕ => max (R * a) (Q * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ)) :=
    𝒴                  (fun p _ => by positivity)
  have hW0 : (0 : ℝ) ≤ (fq * a / Q) * (fr * b / R) := by positivity
  rcases (le_min hd0 he0).eq_or_lt with hmin | hmin
  · rw [← hmin, mul_zero, zero_mul] at h12
    exact h12.trans (mul_nonneg (mul_nonneg (by positivity) hW0) hP0)
  · have hdpos : 0 < a / Q := lt_of_lt_of_le hmin (min_le_left _ _)
    have hepos : 0 < b / R := lt_of_lt_of_le hmin (min_le_right _ _)
    have hD : max (R * a) (Q * b) / (g : ℝ) < (a / Q + b / R) * Lr := by
      have e1 : R * a / g = a / Q * Lr := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hgR.ne' hQ0.ne']
        linear_combination (-a) * hLg
      have e2 : Q * b / g = b / R * Lr := by
        rw [div_mul_eq_mul_div, div_eq_div_iff hgR.ne' hR0.ne']
        linear_combination (-b) * hLg
      rw [← max_div_div_right hgR.le, e1, e2, add_mul]
      have p1 : 0 < a / Q * Lr := mul_pos hdpos hL0
      have p2 : 0 < b / R * Lr := mul_pos hepos hL0
      rcases le_total (a / Q * Lr) (b / R * Lr) with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    have hT : ∏ p ∈ (qq * rr).primeFactors.filter (fun p : ℕ => (a / Q + b / R) * Lr ≤ p),
          (1 - 1 / (p : ℝ))⁻¹ ≤ 𝒬        2 * ∏ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => max (R * a) (Q * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ)) := by
      have hmemS : ∀ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => (a / Q + b / R) * Lr ≤ p), p.Prime :=
        fun p hp => 𝒞                             (mem_filter.1 hp).1
      calc ∏ p ∈ (qq * rr).primeFactors.filter (fun p : ℕ => (a / Q + b / R) * Lr ≤ p),
            (1 - 1 / (p : ℝ))⁻¹
          ≤ ∏ p ∈ (qq * rr).primeFactors.filter (fun p : ℕ => (a / Q + b / R) * Lr ≤ p),
            ((1 + 1 / (p : ℝ)) * 𝒬        ((1 / ((p : ℝ) - 1)) ^ 2)) := by
            apply 𝒽                  
            · intro p hp
              have hb := (inv_factor_bounds p (hmemS p hp)).1
              linarith
            · intro p hp
              exact inv_factor_le p (hmemS p hp)
        _ = (∏ p ∈ (qq * rr).primeFactors.filter (fun p : ℕ => (a / Q + b / R) * Lr ≤ p),
            (1 + 1 / (p : ℝ))) * 𝒬        (∑ p ∈ (qq * rr).primeFactors.filter
            (fun p : ℕ => (a / Q + b / R) * Lr ≤ p), (1 / ((p : ℝ) - 1)) ^ 2) := by
            rw [𝒹                      , 𝓺           ]
        _ ≤ (∏ p ∈ (qq * rr).primeFactors.filter
            (fun p : ℕ => max (R * a) (Q * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ))) *
            𝒬        2 := by
            apply mul_le_mul _ _ (𝓜            _).le hP0
            · apply 𝓠                                      
              · intro p hp
                rw [mem_filter] at hp ⊢
                exact ⟨hp.1, lt_of_lt_of_le hD hp.2⟩
              · intro p _
                positivity
              · intro p _ _
                have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
                linarith
            · apply 𝓰.2              
              refine le_trans ?_ (sum_inv_sq_le (qq * rr))
              apply 𝓅                                    
              · intro p hp
                have hpm := (mem_filter.1 hp).1
                have hpp := 𝒞                             hpm
                have hle := 𝓋             (𝒰           hqq0 hrr0) (𝓃                           hpm)
                simp only [𝒥           , 𝓁              , mem_filter, mem_range]
                exact ⟨by omega, hpp⟩
              · intro p _ _
                positivity
        _ = _ := by ring
    have hminmax : min (a / Q) (b / R) * (a / Q + b / R) ≤ 2 * (a / Q * (b / R)) := by
      rcases le_total (a / Q) (b / R) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    obtain ⟨Tgt, hTgt⟩ : ∃ T : ℝ, T = ∏ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => (a / Q + b / R) * Lr ≤ p), (1 - 1 / (p : ℝ))⁻¹ := ⟨_, rfl⟩
    obtain ⟨Pp, hPp⟩ : ∃ T : ℝ, T = ∏ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => max (R * a) (Q * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ)) := ⟨_, rfl⟩
    rw [← hTgt] at h12 hT
    rw [← hPp] at hT hP0 ⊢
    have hTgt0 : 0 ≤ Tgt := by
      rw [hTgt]
      apply 𝒴                 
      intro p hp
      have hb := (inv_factor_bounds p (𝒞                             (mem_filter.1 hp).1)).1
      linarith
    refine h12.trans ?_
    have e1 : 2 * min (a / Q) (b / R) * (2 * (CS * ((a / Q + b / R) * Lr) * (g : ℝ) *
        (fq / Q) * (fr / R) * Tgt)) =
        (min (a / Q) (b / R) * (a / Q + b / R)) *
          (4 * CS * (Lr * (g : ℝ)) * (fq / Q) * (fr / R) * Tgt) := by ring
    rw [e1]
    have hbig0 : 0 ≤ 4 * CS * (Lr * (g : ℝ)) * (fq / Q) * (fr / R) * Tgt := by positivity
    refine (mul_le_mul_of_nonneg_right hminmax hbig0).trans ?_
    have e2 : 2 * (a / Q * (b / R)) * (4 * CS * (Lr * (g : ℝ)) * (fq / Q) * (fr / R) * Tgt) =
        8 * CS * ((fq * a / Q) * (fr * b / R)) * Tgt := by
      have hQne : Q ≠ 0 := hQ0.ne'
      have hRne : R ≠ 0 := hR0.ne'
      rw [hLg]
      field_simp
      ring
    rw [e2]
    have e3 : 8 * CS * 𝒬        2 * ((fq * a / Q) * (fr * b / R)) * Pp =
        8 * CS * ((fq * a / Q) * (fr * b / R)) * (𝒬        2 * Pp) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left hT (by positivity)

-- The overlap estimate for arbitrary nonnegative values a, b, with an explicit constant.
lemma overlap_all (q r : ℕ) (a b : ℝ) (hq : 0 < q) (hr : 0 < r) (hqr : q ≠ r)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    (𝒢                    (approxAddOrderOf UnitAddCircle q (a / q) ∩
        approxAddOrderOf UnitAddCircle r (b / r))).toReal ≤
      8 * CS * 𝒬        2 * (((𝒩           q : ℝ) * a / q) * ((𝒩           r : ℝ) * b / r)) *
        ∏ p ∈ (q * r / (Nat.gcd q r) ^ 2).primeFactors.filter
          (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (Nat.gcd q r : ℝ) < p),
          (1 + 1 / (p : ℝ)) := by
  have hg : 0 < Nat.gcd q r := 𝓼                       r hq
  obtain ⟨qq, hqq⟩ : ∃ qq, q = qq * Nat.gcd q r := ⟨q / Nat.gcd q r,
    (𝓀                  (𝔙                q r)).symm⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, r = rr * Nat.gcd q r := ⟨r / Nat.gcd q r,
    (𝓀                  (𝔓                 q r)).symm⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd q r := ⟨_, rfl⟩
  rw [← hgdef] at hqq hrr hg ⊢
  have hqq0 : 0 < qq := 𝓉                  (fun h => by rw [h, 𝓫           ] at hqq; omega)
  have hrr0 : 0 < rr := 𝓉                  (fun h => by rw [h, 𝓫           ] at hrr; omega)
  have hco : Nat.Coprime qq rr := by
    have h1 : Nat.gcd (qq * g) (rr * g) = g := by rw [← hqq, ← hrr, hgdef]
    rw [Nat.gcd_mul_right] at h1
    have h2 : Nat.gcd qq rr * g = 1 * g := by rw [h1, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hg h2
  have hm1 : qq * rr ≠ 1 := by
    intro h
    have h1 : qq = 1 := Nat.eq_one_of_mul_eq_one_right h
    have h2 : rr = 1 := Nat.eq_one_of_mul_eq_one_left h
    apply hqr
    rw [hqq, hrr, h1, h2]
  have hdiv : q * r / g ^ 2 = qq * rr := by
    rw [hqq, hrr]
    have e : qq * g * (rr * g) = qq * rr * g ^ 2 := by ring
    rw [e]
    exact 𝔏                  _ (pow_pos hg 2)
  rw [hdiv]
  clear hgdef hdiv hqr
  subst hqq
  subst hrr
  exact overlap_core qq rr g hg hqq0 hrr0 hco hm1 a b ha0 hb0

-- The overlap estimate of Pollington and Vaughan in the form used by Koukoulopoulos and Maynard.
theorem overlap_PV : ∃ C : ℝ, ∀ (q r : ℕ) (a b : ℝ), 0 < q → 0 < r → q ≠ r →
    0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 →
    (𝒢                    (approxAddOrderOf UnitAddCircle q (a / q) ∩
        approxAddOrderOf UnitAddCircle r (b / r))).toReal ≤
      C * (((𝒩           q : ℝ) * a / q) * ((𝒩           r : ℝ) * b / r)) *
        ∏ p ∈ (q * r / (Nat.gcd q r) ^ 2).primeFactors.filter
          (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (Nat.gcd q r : ℝ) < p),
          (1 + 1 / (p : ℝ)) :=
  ⟨8 * CS * 𝒬        2, fun q r a b hq hr hqr ha0 _ hb0 _ => overlap_all q r a b hq hr hqr ha0 hb0⟩


section

open MeasureTheory

-- The second moment inequality for a family of sets with an arbitrary index type.
lemma union_lower_bound_gen {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Finset ι) (E : ι → Set α) (hE : ∀ q, MeasurableSet (E q)) (s : ℝ) :
    2 * s * (∑ q ∈ S, (μ (E q)).toReal) -
        s ^ 2 * (∑ q ∈ S, ∑ r ∈ S, (μ (E q ∩ E r)).toReal) ≤
      (μ (⋃ q ∈ S, E q)).toReal := by
  have hUm : MeasurableSet (⋃ q ∈ S, E q) := 𝕐                            _ (fun q _ => hE q)
  obtain ⟨g, hg⟩ : ∃ g : α → ℝ, ∀ x, g x = ∑ q ∈ S, (E q).indicator (fun _ => (1 : ℝ)) x :=
    ⟨_, fun _ => rfl⟩
  have hpt : ∀ x, 2 * s * g x - s ^ 2 * (g x * g x) ≤
      (⋃ q ∈ S, E q).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ ⋃ q ∈ S, E q
    · rw [𝔄                    hx]
      nlinarith [sq_nonneg (1 - s * g x)]
    · have hg0 : g x = 0 := by
        rw [hg]
        apply 𝓓                 
        intro q hq
        apply 𝓻                      
        intro hxq
        exact hx (Set.mem_biUnion hq hxq)
      rw [𝓻                       hx, hg0]
      simp
  have hint : ∀ q, Integrable ((E q).indicator (fun _ => (1 : ℝ))) μ :=
    fun q => (integrable_const 1).indicator (hE q)
  have hint2 : ∀ q r, Integrable ((E q ∩ E r).indicator (fun _ => (1 : ℝ))) μ :=
    fun q r => (integrable_const 1).indicator ((hE q).inter (hE r))
  have hgfun : g = fun x => ∑ q ∈ S, (E q).indicator (fun _ => (1 : ℝ)) x := funext hg
  have hgg : (fun x => g x * g x) =
      fun x => ∑ q ∈ S, ∑ r ∈ S, (E q ∩ E r).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    rw [hg, 𝔁                 ]
    refine 𝒪                rfl (fun q _ => 𝒪                rfl (fun r _ => ?_))
    by_cases h1 : x ∈ E q <;> by_cases h2 : x ∈ E r <;> simp [Set.indicator, h1, h2]
  have hg_int : Integrable g μ := by
    rw [hgfun]
    exact integrable_finsetSum _ (fun q _ => hint q)
  have hgg_int : Integrable (fun x => g x * g x) μ := by
    rw [hgg]
    exact integrable_finsetSum _ (fun q _ => integrable_finsetSum _ (fun r _ => hint2 q r))
  have hone : ∀ A : Set α, MeasurableSet A →
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ A).toReal := by
    intro A hA
    rw [integral_indicator_const _ hA]
    simp [measureReal_def]
  have h1 : ∫ x, g x ∂μ = ∑ q ∈ S, (μ (E q)).toReal := by
    rw [hgfun, integral_finsetSum _ (fun q _ => hint q)]
    exact 𝒪                rfl (fun q _ => hone _ (hE q))
  have h2 : ∫ x, g x * g x ∂μ = ∑ q ∈ S, ∑ r ∈ S, (μ (E q ∩ E r)).toReal := by
    rw [hgg, integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun r _ => hint2 q r))]
    refine 𝒪                rfl (fun q _ => ?_)
    rw [integral_finsetSum _ (fun r _ => hint2 q r)]
    exact 𝒪                rfl (fun r _ => hone _ ((hE q).inter (hE r)))
  have h3 : ∫ x, (2 * s * g x - s ^ 2 * (g x * g x)) ∂μ =
      2 * s * (∑ q ∈ S, (μ (E q)).toReal) -
        s ^ 2 * (∑ q ∈ S, ∑ r ∈ S, (μ (E q ∩ E r)).toReal) := by
    rw [integral_sub (hg_int.const_mul _) (hgg_int.const_mul _), integral_const_mul,
      integral_const_mul, h1, h2]
  rw [← h3, ← hone _ hUm]
  exact integral_mono ((hg_int.const_mul _).sub (hgg_int.const_mul _))
    ((integrable_const 1).indicator hUm) hpt

end


-- A lower bound for the totient: q is at most twice the square of phi(q).
lemma totient_sq_ge (q : ℕ) (hq : 0 < q) : (q : ℝ) ≤ 2 * (𝒩           q : ℝ) ^ 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio := totient_ratio q hq
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := ⟨_, rfl⟩
  rw [← hP] at hratio
  have hφ : (𝒩           q : ℝ) = q * P := by
    rw [← hratio]
    field_simp
  have hrad : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by
    exact_mod_cast 𝓋             hq (𝓇                         q)
  have hkey : (1 : ℝ) / 2 ≤ (∏ p ∈ q.primeFactors, (p : ℝ)) * P ^ 2 := by
    rw [hP, ← 𝕊              , ← 𝒹                      ]
    calc (1 : ℝ) / 2 ≤ ∏ p ∈ q.primeFactors, (if p = 2 then (1 : ℝ) / 2 else 1) := by
          rw [𝕌                  ]
          split_ifs <;> norm_num
      _ ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) * (1 - 1 / (p : ℝ)) ^ 2) := by
          apply 𝒽                  
          · intro p _
            split_ifs <;> norm_num
          · intro p hp
            have hpp := 𝒞                             hp
            obtain ⟨hpos, _, hp2⟩ := X_bounds p hpp
            split_ifs with h2
            · subst h2
              norm_num
            · have hp3 : (3 : ℝ) ≤ p := by
                have h3 : 3 ≤ p := by
                  have := hpp.two_le
                  omega
                exact_mod_cast h3
              have e : (p : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 = p - 2 + 1 / p := by
                field_simp
                ring
              rw [e]
              have : (0 : ℝ) < 1 / p := by positivity
              linarith
  push_cast at hrad
  rw [hφ]
  have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
  have h1 : (1 : ℝ) / 2 ≤ q * P ^ 2 := hkey.trans (mul_le_mul_of_nonneg_right hrad hP2)
  nlinarith

-- The exact measure of a ball on the unit circle.
lemma vol_ball_eq (y : UnitAddCircle) (d : ℝ) (hd : 0 ≤ d) :
    (𝒢                    (Metric.ball y d)).toReal = min 1 (2 * d) := by
  rw [← 𝔤                           (AddCircle.closedBall_ae_eq_ball (x := y) (ε := d)),
    AddCircle.volume_closedBall, 𝓛                     (le_min zero_le_one (by linarith))]

-- The balls around the points of order q have total measure at least phi(q) d when this is
-- at most 1.
lemma first_moment_ge (q : ℕ) (hq : 0 < q) (d : ℝ) (hd : 0 ≤ d)
    (hw : (𝒩           q : ℝ) * d ≤ 1) :
    (𝒩           q : ℝ) * d ≤
      ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        (𝒢                    (Metric.ball y d)).toReal := by
  rw [𝒪                rfl (fun y _ => vol_ball_eq y d hd), 𝔍               ,
    OMA.R_Erdos999_erdos_999_R1.card_order_eq q hq, nsmul_eq_mul]
  have hφ : (1 : ℝ) ≤ 𝒩           q := by exact_mod_cast 𝔚.2               hq
  rcases le_total 1 (2 * d) with h | h
  · rw [min_eq_left h, mul_one]
    linarith
  · rw [min_eq_right h]
    nlinarith

-- The diagonal second moment: pairs of points of the same order q.
lemma pair_diag (q : ℕ) (hq : 0 < q) (d : ℝ) (hd : 0 ≤ d) :
    ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        (𝒢                    (Metric.ball y d ∩ Metric.ball z d)).toReal ≤
      4 * ((𝒩           q : ℝ) * d) + 8 * CS * ((𝒩           q : ℝ) * d) ^ 2 := by
  have h := overlap_general 1 1 q hq 𝔃           𝔃           (Nat.coprime_one_left 1) d d hd hd
  have hO : (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ))
      (𝒰           𝔃           hq)).toFinset =
      (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset := by
    ext y
    simp
  rw [hO] at h
  refine h.trans (le_of_eq ?_)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [if_true, min_self, Nat.primeFactors_one,
    𝕖                  , 𝔇                , one_mul, mul_one]
  field_simp
  ring

-- Lower bound for the measure of one approximation set, by the second moment method.
lemma E_lower (q : ℕ) (hq : 0 < q) (d : ℝ) (hd : 0 ≤ d) (hw : (𝒩           q : ℝ) * d ≤ 1) :
    (1 / (4 + 8 * CS)) * ((𝒩           q : ℝ) * d) ≤
      (𝒢                    (approxAddOrderOf UnitAddCircle q d)).toReal := by
  have hCS := CS_pos
  have hK : (0 : ℝ) < 4 + 8 * CS := by linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (𝒩           q : ℝ) * d := ⟨_, rfl⟩
  rw [← hwdef] at hw ⊢
  have hw0 : 0 ≤ w := by
    rw [hwdef]
    positivity
  have hub := union_lower_bound_gen (𝒢                    : 𝓔                     UnitAddCircle)
    (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset
    (fun y => Metric.ball y d) (fun y => Metric.isOpen_ball.measurableSet) (1 / (4 + 8 * CS))
  rw [← approx_biUnion q hq d] at hub
  have h1 := first_moment_ge q hq d hd (by rw [← hwdef]; exact hw)
  have h2 := pair_diag q hq d hd
  rw [← hwdef] at h1 h2
  refine le_trans ?_ hub
  have hs : (0 : ℝ) < 1 / (4 + 8 * CS) := by positivity
  have hw2 : w ^ 2 ≤ w := by nlinarith
  have h3 : 4 * w + 8 * CS * w ^ 2 ≤ (4 + 8 * CS) * w := by
    have := mul_le_mul_of_nonneg_left hw2 hCS.le
    linarith
  have e : 1 / (4 + 8 * CS) * w = 2 * (1 / (4 + 8 * CS)) * w -
      (1 / (4 + 8 * CS)) ^ 2 * ((4 + 8 * CS) * w) := by
    field_simp
    ring
  rw [e]
  have t1 : 2 * (1 / (4 + 8 * CS)) * w ≤ 2 * (1 / (4 + 8 * CS)) *
      ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        (𝒢                    (Metric.ball y d)).toReal :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : (1 / (4 + 8 * CS)) ^ 2 *
      ∑ y ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
      ∑ z ∈ (AddCircle.finite_setOfPred_addOrderOf_eq (p := (1 : ℝ)) hq).toFinset,
        (𝒢                    (Metric.ball y d ∩ Metric.ball z d)).toReal ≤
      (1 / (4 + 8 * CS)) ^ 2 * ((4 + 8 * CS) * w) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  linarith

-- Upper bound for the measure of one approximation set.
lemma E_upper (q : ℕ) (hq : 0 < q) (d : ℝ) (hd : 0 ≤ d) :
    (𝒢                    (approxAddOrderOf UnitAddCircle q d)).toReal ≤
      2 * ((𝒩           q : ℝ) * d) := by
  have h := OMA.R_Erdos999_erdos_999_R1.volume_approx_le q hq d
  have h2 := 𝒿                   (by
    exact 𝔵                  (𝔴                      _) 𝔲                    ) h
  rw [𝔰                 , 𝔯                     , 𝓛                     (by linarith)] at h2
  linarith

-- Two distinct denominators carrying values at least 1/2: the intersection is controlled by
-- the product of the weights alone.
lemma E_pair (q r : ℕ) (a b : ℝ) (hq : 0 < q) (hr : 0 < r) (hqr : q ≠ r)
    (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    (𝒢                    (approxAddOrderOf UnitAddCircle q (a / q) ∩
        approxAddOrderOf UnitAddCircle r (b / r))).toReal ≤
      32 * CS * 𝒬        2 * (((𝒩           q : ℝ) * a / q) * ((𝒩           r : ℝ) * b / r)) := by
  have hCS := CS_pos
  have h := overlap_all q r a b hq hr hqr (by linarith) (by linarith)
  have hW0 : (0 : ℝ) ≤ ((𝒩           q : ℝ) * a / q) * ((𝒩           r : ℝ) * b / r) := by
    have ha0 : (0 : ℝ) ≤ a := by linarith
    have hb0 : (0 : ℝ) ≤ b := by linarith
    positivity
  have hg : 0 < Nat.gcd q r := 𝓼                       r hq
  obtain ⟨qq, hqq⟩ : ∃ qq, q = qq * Nat.gcd q r := ⟨q / Nat.gcd q r,
    (𝓀                  (𝔙                q r)).symm⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, r = rr * Nat.gcd q r := ⟨r / Nat.gcd q r,
    (𝓀                  (𝔓                 q r)).symm⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd q r := ⟨_, rfl⟩
  rw [← hgdef] at hqq hrr hg h
  have hqq0 : 0 < qq := 𝓉                  (fun h0 => by rw [h0, 𝓫           ] at hqq; omega)
  have hrr0 : 0 < rr := 𝓉                  (fun h0 => by rw [h0, 𝓫           ] at hrr; omega)
  have hdiv : q * r / g ^ 2 = qq * rr := by
    rw [hqq, hrr]
    have e : qq * g * (rr * g) = qq * rr * g ^ 2 := by ring
    rw [e]
    exact 𝔏                  _ (pow_pos hg 2)
  rw [hdiv] at h
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hqcast : (q : ℝ) = qq * g := by rw [hqq]; push_cast; ring
  have hrcast : (r : ℝ) = rr * g := by rw [hrr]; push_cast; ring
  -- the primes above the cutoff are among q1 and r1
  have hsub : (qq * rr).primeFactors.filter
      (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) < p) ⊆ {qq, rr} := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpm, hlt⟩ := hp
    have hpp := 𝒞                             hpm
    have hdvd := 𝓃                           hpm
    have e1 : (r : ℝ) * a / g = rr * a := by
      rw [hrcast]
      field_simp
    have e2 : (q : ℝ) * b / g = qq * b := by
      rw [hqcast]
      field_simp
    have hrrR : (0 : ℝ) < rr := by exact_mod_cast hrr0
    have hqqR : (0 : ℝ) < qq := by exact_mod_cast hqq0
    have l1 : (rr : ℝ) / 2 < p := by
      have h1 : (r : ℝ) * a / g ≤ max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hgR.le
      rw [e1] at h1
      nlinarith
    have l2 : (qq : ℝ) / 2 < p := by
      have h1 : (q : ℝ) * b / g ≤ max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) :=
        div_le_div_of_nonneg_right (le_max_right _ _) hgR.le
      rw [e2] at h1
      nlinarith
    have l1N : rr < 2 * p := by
      have : (rr : ℝ) < 2 * p := by linarith
      exact_mod_cast this
    have l2N : qq < 2 * p := by
      have : (qq : ℝ) < 2 * p := by linarith
      exact_mod_cast this
    rw [mem_insert, mem_singleton]
    rcases (hpp.dvd_mul).1 hdvd with hd | hd
    · left
      obtain ⟨k, hk⟩ := hd
      have hk1 : k < 2 := by
        by_contra hk2
        have hk2 : 2 ≤ k := not_lt.1 hk2
        have := 𝓑                   p hk2
        rw [hk] at l2N
        linarith
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [𝓬           ] at hk
        omega
      have hk1e : k = 1 := by omega
      rw [hk, hk1e, 𝔥          ]
    · right
      obtain ⟨k, hk⟩ := hd
      have hk1 : k < 2 := by
        by_contra hk2
        have hk2 : 2 ≤ k := not_lt.1 hk2
        have := 𝓑                   p hk2
        rw [hk] at l1N
        linarith
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [𝓬           ] at hk
        omega
      have hk1e : k = 1 := by omega
      rw [hk, hk1e, 𝔥          ]
  have hprod : ∏ p ∈ (qq * rr).primeFactors.filter
      (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ)) ≤ 4 := by
    calc ∏ p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) < p), (1 + 1 / (p : ℝ))
        ≤ ∏ _p ∈ (qq * rr).primeFactors.filter
          (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) < p), (2 : ℝ) := by
          apply 𝒽                  
          · intro p _
            positivity
          · intro p hp
            have hpp := 𝒞                             (mem_filter.1 hp).1
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
            have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith
      _ = 2 ^ ((qq * rr).primeFactors.filter
          (fun p : ℕ => max ((r : ℝ) * a) ((q : ℝ) * b) / (g : ℝ) < p)).card := by
          rw [𝕎                ]
      _ ≤ 2 ^ 2 := by
          apply pow_le_pow_right₀ (by norm_num)
          exact (𝓥                   hsub).trans 𝕜                 
      _ = 4 := by norm_num
  refine h.trans ?_
  have hc : (0 : ℝ) ≤ 8 * CS * 𝒬        2 *
      (((𝒩           q : ℝ) * a / q) * ((𝒩           r : ℝ) * b / r)) :=
    mul_nonneg (by positivity) hW0
  have := mul_le_mul_of_nonneg_left hprod hc
  linarith


-- Positive measure of the limsup set when every nonzero value is at least 1/2, the weights are
-- at most 1 and their series diverges.
lemma wellApprox_pos_large (g : ℕ → ℝ) (hg01 : ∀ q, g q = 0 ∨ 1 / 2 ≤ g q)
    (hw1 : ∀ q, (𝒩           q : ℝ) * g q / q ≤ 1)
    (hns : ¬ Summable fun q : ℕ ↦ (𝒩           q : ℝ) * g q / q) :
    𝒢                    (addWellApproximable UnitAddCircle (fun q => g q / q)) ≠ 0 := by
  have hCS := CS_pos
  have hg0 : ∀ q, 0 ≤ g q := fun q => by
    rcases hg01 q with h | h <;> linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → Set UnitAddCircle,
      ∀ n, E n = approxAddOrderOf UnitAddCircle n (g n / n) := ⟨_, fun _ => rfl⟩
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    rw [hEdef]
    exact Metric.isOpen_thickening.measurableSet
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set UnitAddCircle,
      ∀ i, B i = ⋃ j, ⋃ (_ : 0 < j ∧ i ≤ j), E j := ⟨_, fun _ => rfl⟩
  have hWA : addWellApproximable UnitAddCircle (fun q => g q / q) = ⋂ i, B i := by
    unfold addWellApproximable
    rw [𝕠                                  ]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, hBdef, hEdef]
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i
    rw [hBdef]
    exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hEm j))
  have hBanti : Antitone B := by
    intro i j hij x hx
    rw [hBdef] at hx ⊢
    simp only [𝓲             ] at hx ⊢
    obtain ⟨n, ⟨hn0, hjn⟩, hxn⟩ := hx
    exact ⟨n, ⟨hn0, le_trans hij hjn⟩, hxn⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 + 8 * CS := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = 32 * CS * 𝒬        2 := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    linarith
  have hccpos : 0 < cc := by
    rw [hcc]
    positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 4 + 4 * cc := ⟨_, rfl⟩
  have hC2pos : 0 < C2 := by
    rw [hC2]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / K) ^ 2 / C2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ n, w n = (𝒩           n : ℝ) * g n / n := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    rw [hw]
    exact div_nonneg (mul_nonneg (𝒲               _) (hg0 n)) (𝒲               _)
  have hwle : ∀ n, w n ≤ 1 := fun n => by
    rw [hw]
    exact hw1 n
  have hnsw : ¬ Summable w := by
    have e : w = fun q : ℕ ↦ (𝒩           q : ℝ) * g q / q := funext hw
    rw [e]
    exact hns
  have hBlow : ∀ i, 𝓮              c ≤ 𝒢                    (B i) := by
    intro i
    obtain ⟨S, hSN, hS1, hS2⟩ :=
      OMA.R_Erdos999_erdos_999_R1.exists_block w hw0 hwle hnsw (i + 1)
    have hSpos : ∀ q ∈ S, 0 < q := fun q hq => by
      have := hSN q hq
      omega
    have hwd : ∀ q ∈ S, (𝒩           q : ℝ) * (g q / q) = w q := by
      intro q _
      rw [hw]
      ring
    have hlow : ∀ q ∈ S, (1 / K) * w q ≤ (𝒢                    (E q)).toReal := by
      intro q hq
      have hq0 := hSpos q hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
      have h := E_lower q hq0 (g q / q) (div_nonneg (hg0 q) hqR.le)
        (by rw [hwd q hq]; exact hwle q)
      rw [hwd q hq, ← hK] at h
      rw [hEdef]
      exact h
    have hup : ∀ q ∈ S, (𝒢                    (E q)).toReal ≤ 2 * w q := by
      intro q hq
      have hq0 := hSpos q hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
      have h := E_upper q hq0 (g q / q) (div_nonneg (hg0 q) hqR.le)
      rw [hwd q hq] at h
      rw [hEdef]
      exact h
    have hpair : ∀ q ∈ S, ∀ r ∈ S, (𝒢                    (E q ∩ E r)).toReal ≤
        (if q = r then 2 * w q else 0) + cc * (w q * w r) := by
      intro q hq r hr
      have hrest : 0 ≤ cc * (w q * w r) :=
        mul_nonneg hccpos.le (mul_nonneg (hw0 q) (hw0 r))
      by_cases hqr : q = r
      · subst hqr
        rw [Set.inter_self, if_pos rfl]
        linarith [hup q hq]
      · rw [if_neg hqr, zero_add]
        have hempty : ∀ n, g n = 0 → E n = ∅ := by
          intro n hn
          rw [hEdef, hn, zero_div]
          unfold approxAddOrderOf
          exact Metric.thickening_of_nonpos le_rfl _
        rcases hg01 q with hq0 | hqh
        · rw [hempty q hq0, Set.empty_inter]
          simpa using hrest
        · rcases hg01 r with hr0 | hrh
          · rw [hempty r hr0, Set.inter_empty]
            simpa using hrest
          · have h := E_pair q r (g q) (g r) (hSpos q hq) (hSpos r hr) hqr hqh hrh
            rw [← hw q, ← hw r, ← hcc] at h
            rw [hEdef, hEdef]
            exact h
    have hsum2 : ∑ q ∈ S, ∑ r ∈ S, (𝒢                    (E q ∩ E r)).toReal ≤ C2 := by
      calc ∑ q ∈ S, ∑ r ∈ S, (𝒢                    (E q ∩ E r)).toReal
          ≤ ∑ q ∈ S, ∑ r ∈ S, ((if q = r then 2 * w q else 0) + cc * (w q * w r)) :=
            𝒯                 (fun q hq => 𝒯                 (fun r hr => hpair q hq r hr))
        _ = 2 * ∑ q ∈ S, w q + cc * ((∑ q ∈ S, w q) * ∑ r ∈ S, w r) := by
            simp only [𝓊                     ]
            congr 1
            · rw [𝒱             ]
              exact 𝒪                rfl (fun q hq => by rw [𝔾                , if_pos hq])
            · rw [𝔁                 , 𝒱             ]
              exact 𝒪                rfl (fun q _ => by rw [𝒱             ])
        _ ≤ C2 := by
            rw [hC2]
            have hW0 : 0 ≤ ∑ q ∈ S, w q := 𝓨                 (fun q _ => hw0 q)
            have hWW : (∑ q ∈ S, w q) * (∑ r ∈ S, w r) ≤ 4 := by nlinarith
            have hcW := mul_le_mul_of_nonneg_left hWW hccpos.le
            linarith
    have hsum1 : 1 / K ≤ ∑ q ∈ S, (𝒢                    (E q)).toReal := by
      calc 1 / K ≤ (1 / K) * ∑ q ∈ S, w q := by
            have h1K : 0 ≤ 1 / K := by positivity
            nlinarith
        _ = ∑ q ∈ S, (1 / K) * w q := 𝒱              _ _ _
        _ ≤ ∑ q ∈ S, (𝒢                    (E q)).toReal := 𝒯                 hlow
    have hlowb := OMA.R_Erdos999_erdos_999_R1.union_lower_bound
      (𝒢                    : 𝓔                     UnitAddCircle) S E hEm ((1 / K) / C2)
    have hnum : c ≤ (𝒢                    (⋃ q ∈ S, E q)).toReal := by
      refine le_trans ?_ hlowb
      have hs : (0 : ℝ) ≤ (1 / K) / C2 := by positivity
      have t1 : 2 * ((1 / K) / C2) * (1 / K) ≤
          2 * ((1 / K) / C2) * ∑ q ∈ S, (𝒢                    (E q)).toReal :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
      have t2 : ((1 / K) / C2) ^ 2 *
          (∑ q ∈ S, ∑ r ∈ S, (𝒢                    (E q ∩ E r)).toReal) ≤
          ((1 / K) / C2) ^ 2 * C2 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      have e : c = 2 * ((1 / K) / C2) * (1 / K) - ((1 / K) / C2) ^ 2 * C2 := by
        rw [hc]
        field_simp
        ring
      rw [e]
      linarith
    have hsub : (⋃ q ∈ S, E q) ⊆ B i := by
      intro x hx
      rw [hBdef]
      simp only [𝓲             ] at hx ⊢
      obtain ⟨q, hq, hxq⟩ := hx
      have := hSN q hq
      exact ⟨q, ⟨by omega, by omega⟩, hxq⟩
    rw [𝔳                               (𝒳                            _ _)]
    exact hnum.trans (𝒿                   (𝒳                            _ _)
      (𝒻                          hsub))
  have hlim := 𝔢                                         
    (μ := (𝒢                    : 𝓔                     UnitAddCircle))
    (fun i => (hBm i).nullMeasurableSet) hBanti ⟨0, 𝒳                            _ _⟩
  have hge : 𝓮              c ≤ 𝒢                    (⋂ i, B i) := ge_of_tendsto' hlim hBlow
  rw [hWA]
  intro hzero
  rw [hzero] at hge
  exact absurd (𝔱.2                  hcpos) (not_lt.2 hge)

-- Pollington and Vaughan: the conjecture when every nonzero value is at least 1/2.
theorem PV_large : OMA.R_Erdos999_erdos_999_R1.H1 := by
  unfold OMA.R_Erdos999_erdos_999_R1.H1
  intro f hf hns
  have hf0 : ∀ q, 0 ≤ f q := fun q => by
    rcases hf q with h | h <;> linarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ q, g q =
      if f q = 0 then 0 else min (f q) ((q : ℝ) / (𝒩           q : ℝ)) := ⟨_, fun _ => rfl⟩
  have hφpos : ∀ q, 0 < q → (0 : ℝ) < 𝒩           q := fun q hq => by
    exact_mod_cast 𝔚.2               hq
  have hg_le : ∀ q, g q ≤ f q := by
    intro q
    rw [hg]
    split_ifs with h
    · rw [h]
    · exact min_le_left _ _
  have hgcap : ∀ q, 0 < q → g q ≤ (q : ℝ) / (𝒩           q : ℝ) := by
    intro q hq
    have hφ := hφpos q hq
    rw [hg]
    split_ifs
    · positivity
    · exact min_le_right _ _
  have hg01 : ∀ q, g q = 0 ∨ 1 / 2 ≤ g q := by
    intro q
    rw [hg]
    split_ifs with h
    · exact Or.inl rfl
    · rcases 𝒸                  q with rfl | hq
      · left
        simp only [𝓷            , zero_div]
        exact min_eq_right (hf0 0)
      · right
        have h1 : 1 / 2 ≤ f q := by
          rcases hf q with h2 | h2
          · exact absurd h2 h
          · exact h2
        have h2 : (1 : ℝ) ≤ (q : ℝ) / 𝒩           q := by
          rw [le_div_iff₀ (hφpos q hq), one_mul]
          exact_mod_cast Nat.totient_le q
        exact le_min h1 (by linarith)
  have hg0 : ∀ q, 0 ≤ g q := fun q => by
    rcases hg01 q with h | h <;> linarith
  have hw1 : ∀ q, (𝒩           q : ℝ) * g q / q ≤ 1 := by
    intro q
    rcases 𝒸                  q with rfl | hq
    · simp
    · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hφ := hφpos q hq
      rw [div_le_one hqR]
      calc (𝒩           q : ℝ) * g q ≤ (𝒩           q : ℝ) * ((q : ℝ) / 𝒩           q) :=
            mul_le_mul_of_nonneg_left (hgcap q hq) hφ.le
        _ = q := mul_div_cancel₀ _ hφ.ne'
  have hns2 : ¬ Summable fun q : ℕ ↦ (𝒩           q : ℝ) * g q / q := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    have hev : ∀ᶠ q in 𝓚           , (𝒩           q : ℝ) * g q / q < 1 :=
      ht.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := 𝕟.1                       hev
    apply hns
    have hdiff : Summable (fun q : ℕ => (𝒩           q : ℝ) * f q / q -
        (𝒩           q : ℝ) * g q / q) := by
      apply summable_of_ne_finset_zero (s := 𝕆            N)
      intro q hq
      have hqN : N ≤ q := by simpa using hq
      have hlt := hN q hqN
      rcases 𝒸                  q with rfl | hq0
      · simp
      · have hgf : g q = f q := by
          rw [hg]
          split_ifs with h
          · exact h.symm
          · apply min_eq_left
            by_contra hcon
            have hcon2 : (q : ℝ) / 𝒩           q < f q := not_le.1 hcon
            have hgq : g q = (q : ℝ) / 𝒩           q := by
              rw [hg, if_neg h]
              exact min_eq_right hcon2.le
            rw [hgq, mul_div_cancel₀ _ (hφpos q hq0).ne'] at hlt
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
            rw [div_self hqR.ne'] at hlt
            exact lt_irrefl 1 hlt
        rw [hgf, sub_self]
    exact (hs.add hdiff).congr (fun q => by ring)
  have htend : 𝓣              (fun q : ℕ => g q / q) 𝓚            (nhds 0) := by
    have hsq : 𝓣              (fun q : ℕ => 𝓶         (2 / (q : ℝ))) 𝓚            (nhds 0) := by
      have h1 : 𝓣              (fun q : ℕ => (2 : ℝ) / (q : ℝ)) 𝓚            (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 2
      have h2 : 𝓣              (fun q : ℕ => 𝓶         (2 / (q : ℝ))) 𝓚           
          (nhds (𝓶         0)) := (𝕬.tendsto                    0).comp h1
      rw [𝕡             ] at h2
      exact h2
    apply squeeze_zero (fun q => div_nonneg (hg0 q) (𝒲               q)) _ hsq
    intro q
    rcases 𝒸                  q with rfl | hq
    · simp
    · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hφ := hφpos q hq
      have h1 : g q / q ≤ 1 / (𝒩           q : ℝ) := by
        rw [div_le_div_iff₀ hqR hφ]
        calc g q * (𝒩           q : ℝ) ≤ ((q : ℝ) / 𝒩           q) * (𝒩           q : ℝ) :=
              mul_le_mul_of_nonneg_right (hgcap q hq) hφ.le
          _ = 1 * q := by
              rw [div_mul_cancel₀ _ hφ.ne', one_mul]
      have h2 : 1 / (𝒩           q : ℝ) = 𝓶         ((1 / (𝒩           q : ℝ)) ^ 2) :=
        (𝕢            (by positivity)).symm
      rw [h2] at h1
      refine h1.trans (𝕣                 ?_)
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hqR]
      have := totient_sq_ge q hq
      linarith
  have hpos := wellApprox_pos_large g hg01 hw1 hns2
  rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := 1)
    (fun q : ℕ => g q / q) htend with hG | hG
  · exact absurd (𝔣.2                                           hG) hpos
  · have hc := OMA.R_Erdos999_erdos_999_R1.ae_real_of_ae_circle _ hG
    filter_upwards [hc] with x hx
    have hxg := (OMA.R_Erdos999_erdos_999_R1.approx_iff g x).2 hx
    refine Set.Infinite.mono ?_ hxg
    rintro q ⟨hq, p, hp, hlt⟩
    exact ⟨hq, p, hp, lt_of_lt_of_le hlt
      (div_le_div_of_nonneg_right (hg_le q) (𝒲               q))⟩

end DSM

theorem OMA.solution : OMA.R_Erdos999_erdos_999_R1.H1 := DSM.PV_large
