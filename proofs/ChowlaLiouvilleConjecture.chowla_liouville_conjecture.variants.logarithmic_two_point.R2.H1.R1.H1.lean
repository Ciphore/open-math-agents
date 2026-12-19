import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1
import Mathlib
open Finset renaming sum_congr → 𝒞,mem_Icc → 𝒢,single_le_sum → 𝒥,sum_le_sum → 𝒦,sum_sub_distrib → 𝒪,sum_nonneg → 𝒯,sum_comm → 𝒱,abs_sum_le_sum_abs → 𝒲,mem_univ → 𝒴,sum_mul → 𝒵,sum_const → 𝒷,mem_filter → 𝒹,mul_sum → 𝒻,sum_filter → 𝒽,sum_neg_distrib → 𝒾,sum_div → 𝒿,sum_add_distrib → 𝓂,disjoint_left → 𝓃,card_univ → 𝓅,sum_add_sum_compl → 𝓈,sum_bij → 𝓊,sum_union → 𝓋,mem_range → 𝓌,sum_eq_zero → 𝓐,mem_toList → 𝓑,mem_union → 𝓒,univ → 𝓗,mem_Ico → 𝓙,prod_le_prod' → 𝓚,prod_filter_mul_prod_filter_not → 𝓛,sum_le_sum_of_subset_of_nonneg → 𝓜,card_pos → 𝓨,sum_range_succ → 𝓮,sum_singleton → 𝓱,card_le_card → 𝓵,prod_const → 𝓼,mem_Ioc → 𝔁,sum_pos → 𝔖,sum_mul_sq_le_sq_mul_sq → 𝔗,sum_map_toList → 𝔘,sum_lt_sum_of_nonempty → 𝔙,sum_biUnion → 𝔚,range → 𝔛,prod_subset → 𝔜,prod_map_toList → 𝔞,prod_le_prod_of_subset_of_one_le' → 𝔟,prod_filter_of_ne → 𝔡,notMem_empty → 𝔢,nonempty_range_iff → 𝔣,nodup_toList → 𝔤,ne_of_mem_erase → 𝔥,mem_of_mem_erase → 𝔦,mem_insert_self → 𝔧,mem_insert_of_mem → 𝔨,mem_insert → 𝔩,mem_compl → 𝔪,mem_biUnion → 𝔫,induction → 𝔬,filter_subset → 𝔭,eventually_all → 𝔮,add_sum_erase → 𝔯,Icc_subset_Icc_right → 𝔰
open Fintype renaming sum_prod_type → 𝒩,card → 𝒳,card_fin → 𝓀,sum_equiv → 𝓸,card_pos_iff → 𝔑,card_pos → 𝔒,card_le_one_iff_subsingleton → 𝔓,bijective_iff_injective_and_card → 𝔔
open List renaming prod_pos → 𝓉,pairwise_cons → 𝓾,sum_nil → 𝕂,sum_cons → 𝕃,prod_nil → 𝕄,prod_cons → 𝕆,mem_cons_self → 𝕊,mem_cons_of_mem → 𝕌,map_nil → 𝕍,map_cons → 𝕎
open Nat renaming mod_lt → 𝒬,pow_le_pow_right → 𝒶,sqrt → 𝓁,mul_pos → 𝓍,add_mod → 𝓎,mod_eq_of_lt → 𝓓,card_Icc → 𝓖,div_add_mod → 𝓘,mul_le_mul → 𝓠,mul_le_mul_right → 𝓢,mul_le_mul_left → 𝓣,sub_le → 𝓥,factorization_choose_le_one → 𝓩,add_mul_mod_self_right → 𝓫,eq_zero_of_dvd_of_lt → 𝓭,succ_mul → 𝓲,cast_pos → 𝓳,zero_le → 𝓹,mod_mod → 𝓺,Coprime → 𝓻,mod_mod_of_dvd → 𝔀,Prime → 𝔂,le_add_right → 𝔃,cast_nonneg → 𝔄,sqrt_lt' → 𝔊,dvd_sub → 𝔍
open Real renaming log → 𝒜,negMulLog → 𝒰,sqrt → 𝒸,log_pow → 𝓆,log_div → 𝓇,self_sub_one_le_mul_log → 𝓏,log_mul → 𝓔,sqrt_le_sqrt → 𝓦,rpow_le_rpow → 𝓧,log_nonneg → 𝓪,rpow_add → 𝓬,sqrt_sq → 𝓯,tendsto_log_atTop → 𝓰,negMulLog_nonneg → 𝓴,rpow_pos_of_pos → 𝓶,log_le_rpow_div → 𝓷,log_two_lt_d9 → 𝓽,rpow_natCast → 𝓿,rpow_mul → 𝔅,sq_sqrt → 𝔇,log_one → 𝔈,dist_eq → 𝔉,sqrt_nonneg → 𝔱,sqrt_mul → 𝔲,sqrt_eq_rpow → 𝔳,nat_sqrt_le_real_sqrt → 𝔴,mul_self_sqrt → 𝔵,log_two_gt_d9 → 𝔶,log_prod → 𝔷,log_pos → 𝔸,log_lt_log → 𝔹,log_le_log → 𝔾,log_inv → 𝕀,continuous_negMulLog → 𝕁


/-!
# Dyadic prime isotopy for logarithmic Liouville correlations

Proves hypothesis H1 of the spectral reduction by formalizing Tao's dyadic-scale
entropy decrement argument on the logarithmic probability space {1, ..., N}.
-/

namespace OMA.LogTwoPointH1

open Filter Topology Finset Real ArithmeticFunction

private def dyadicPrimes (m : ℕ) : Finset ℕ :=
  (Ioc (2 ^ (m + 1)) (2 ^ (m + 2))).filter 𝔂        

private lemma dyadicPrimes_nonempty (m : ℕ) : (dyadicPrimes m).Nonempty := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (m + 1)) (by positivity)
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, ?_⟩, hp⟩⟩
  rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm]
  exact hhi

private lemma centralBinom_upper_dyadic (m : ℕ) (hm : 2 ≤ m) :
    let N := 2 ^ (m + 1)
    N.centralBinom ≤
      (2 * N) ^ 𝓁        (2 * N) * 4 ^ (2 * N / 3) * (2 * N) ^ (dyadicPrimes m).card := by
  intro N
  have hN2 : 2 < N := by
    have : 2 ^ 3 ≤ 2 ^ (m + 1) := 𝒶                    (by norm_num) (by omega)
    omega
  have hNpos : 0 < N := by omega
  have h2Npos : 1 ≤ 2 * N := by omega
  let R := range (2 * N + 1)
  let f (p : ℕ) := p ^ N.centralBinom.factorization p
  have hprod : N.centralBinom = ∏ p ∈ R.filter 𝔂        , f p := by
    rw [← N.prod_pow_factorization_centralBinom]
    symm
    refine 𝔡                        fun p _ hp => ?_
    contrapose hp
    dsimp [f]
    rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  rw [hprod]
  let S := R.filter 𝔂        
  let S1 := S.filter (· ≤ 𝓁        (2 * N))
  let S2 := (S.filter (fun p => 𝓁        (2 * N) < p)).filter (· ≤ 2 * N / 3)
  let S3 := (S.filter (fun p => 𝓁        (2 * N) < p)).filter (fun p => 2 * N / 3 < p)
  have hS123 : ∏ p ∈ S, f p = (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) * (∏ p ∈ S3, f p) := by
    rw [← 𝓛                                      S (· ≤ 𝓁        (2 * N))]
    have hnot : S.filter (fun p => ¬ p ≤ 𝓁        (2 * N)) = S.filter (fun p => 𝓁        (2 * N) < p) := by
      ext p; simp [not_le]
    rw [hnot, ← 𝓛                                      (S.filter (fun p => 𝓁        (2 * N) < p)) (· ≤ 2 * N / 3)]
    have hnot2 : (S.filter (fun p => 𝓁        (2 * N) < p)).filter (fun p => ¬ p ≤ 2 * N / 3) = S3 := by
      ext p; simp [S3, not_le]
    rw [hnot2, mul_assoc]
  rw [hS123]
  refine 𝓠              (𝓠              ?_ ?_) ?_
  · refine (𝓚                    fun p _ => Nat.pow_factorization_choose_le (by omega)).trans ?_
    have hcard : (Icc 1 (𝓁        (2 * N))).card = 𝓁        (2 * N) := by simp
    rw [𝓼                ]
    refine 𝒶                    h2Npos ?_
    rw [← hcard]
    refine 𝓵                   fun p hp => ?_
    simp only [S1, S, mem_filter, mem_Icc] at hp ⊢
    exact ⟨hp.1.2.one_lt.le, hp.2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * N / 3))
    refine (𝓚                    fun p hp => (?_ : f p ≤ p)).trans ?_
    · simp only [S2, S, mem_filter] at hp
      have hle1 : N.centralBinom.factorization p ≤ 1 :=
        𝓩                               (𝔊.mp            hp.1.2)
      exact (𝒶                    hp.1.1.2.one_lt.le hle1).trans (pow_one p).le
    unfold primorial
    refine 𝔟                                        (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [S2, S, R, mem_filter, mem_range] at hp ⊢
      exact ⟨Nat.lt_succ_of_le hp.2, hp.1.1.2⟩
    · simp only [mem_filter] at hp
      exact hp.2.one_lt.le
  · have hsub : S3.filter (fun p => N < p) ⊆ dyadicPrimes m := by
      intro p hp
      simp only [S3, S, R, mem_filter, mem_range, dyadicPrimes, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.2, ?_⟩, hp.1.1.1.2⟩
      have h2N : 2 ^ (m + 2) = 2 * N := by
        dsimp [N]
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have hkill : ∀ p ∈ S3, p ∉ S3.filter (fun p => N < p) → f p = 1 := by
      intro p hp1 hp2
      simp only [S3, S, mem_filter, not_and, not_lt] at hp1 hp2
      have hleN : p ≤ N := hp2 hp1
      have hzero : N.centralBinom.factorization p = 0 :=
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hN2 hleN (by omega)
      simp [f, hzero]
    rw [← 𝔜                  (𝔭                    (fun p => N < p) S3) hkill]
    refine (𝓚                    fun p hp => (?_ : f p ≤ 2 * N)).trans ?_
    · simp only [S3, S, R, mem_filter, mem_range] at hp
      have hle1 : N.centralBinom.factorization p ≤ 1 :=
        𝓩                               (𝔊.mp            hp.1.1.2)
      have hle2N : p ≤ 2 * N := by omega
      exact (𝒶                    hp.1.1.1.2.one_lt.le hle1).trans ((pow_one p).le.trans hle2N)
    · rw [𝓼                ]
      exact 𝒶                    h2Npos (𝓵                   hsub)

private lemma dyadicPrimes_card_lower (m : ℕ) (hm : 28 ≤ m) :
    (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ ((dyadicPrimes m).card : ℝ) := by
  let N : ℕ := 2 ^ (m + 1)
  have hN_ge : 2 ^ 29 ≤ N := 𝒶                    (by norm_num) (by omega)
  have hlt : 4 ^ N < N * N.centralBinom := by
    refine Nat.four_pow_lt_mul_centralBinom N ?_
    have : 4 ≤ 2 ^ 29 := by norm_num
    omega
  have hup := centralBinom_upper_dyadic m (by omega)
  have hcomb : (4 ^ N : ℝ) < (N : ℝ) * ((2 * N : ℝ) ^ (𝓁        (2 * N)) *
      (4 : ℝ) ^ (2 * N / 3) * (2 * N : ℝ) ^ (dyadicPrimes m).card) := by
    exact_mod_cast hlt.trans_le (𝓣                   N hup)
  have hNpos : (0 : ℝ) < N := by positivity
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog := 𝔹               (by positivity) hcomb
  rw [𝓆           , 𝓔            hNpos.ne' (by positivity),
      𝓔            (by positivity) (by positivity),
      𝓔            (by positivity) (by positivity),
      𝓆           , 𝓆           , 𝓆           ] at hlog
  have hdiv3 : ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (2 * N) 3
  have hlog4 : (1.38 : ℝ) < 𝒜        4 := by
    have h2 := 𝔶                 
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓆           ]
    norm_num at h2 ⊢
    linarith
  have hlog2N_bound : 𝒜        (2 * (N : ℝ)) ≤ 4 * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have := 𝓷                    (x := 2 * (N : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
    linarith
  have hlogN_bound : 𝒜        (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := 𝓷                    (x := (N : ℝ)) (ε := 1 / 4) (by positivity) (by norm_num)
    linarith
  have hsqrt_le : (𝓁        (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [← 𝔳                ]
    simpa using (𝔴                          : ((𝓁        (2 * N) : ℕ) : ℝ) ≤ √((2 * N : ℕ) : ℝ))
  have h2N_ge : (2 : ℝ) ^ 30 ≤ 2 * (N : ℝ) := by
    have : (2 ^ 30 : ℕ) ≤ 2 * N := by omega
    exact_mod_cast this
  have hN_ge_real : (2 : ℝ) ^ 29 ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hrpow1 : (128 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      𝓧                 (by positivity) (by linarith [show (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 29 by norm_num]) (by norm_num)
    have hval : ((2 : ℝ) ^ 28) ^ ((1 : ℝ) / 4) = 128 := by
      rw [← 𝓿                , ← 𝔅             (by norm_num)]
      norm_num
    linarith
  have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
    rw [← 𝓬             hNpos]
    norm_num
  have hlogN_small : 𝒜        (N : ℝ) ≤ (1 / 32 : ℝ) * (N : ℝ) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 128 : ℝ) * (N : ℝ) := by
      have : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := hN_rpow.symm
      nlinarith [𝓶                    hNpos (3 / 4 : ℝ),
        show (128 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) from by
          have : ((2 : ℝ) ^ 28) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            𝓧                 (by positivity) (by linarith [show (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 29 by norm_num]) (by norm_num)
          have hval : ((2 : ℝ) ^ 28) ^ ((3 : ℝ) / 4) = 2 ^ 21 := by
            rw [← 𝓿                , ← 𝔅             (by norm_num)]
            norm_num
          linarith [show (128 : ℝ) ≤ 2 ^ 21 by norm_num]]
    linarith
  have h2N_rpow_sum : (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) =
      (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
    rw [← 𝓬             h2Npos]
    norm_num
  have h2N_quarter : (128 : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) :=
      𝓧                 hNpos.le (by linarith) (by norm_num)
    linarith
  have h2N_prod : (2 * (N : ℝ)) ^ ((1 : ℝ) / 4) * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) = 2 * (N : ℝ) := by
    rw [← 𝓬             h2Npos]
    norm_num
  have hsqrt_log_small : (𝓁        (2 * N) : ℝ) * 𝒜        (2 * (N : ℝ)) ≤ (1 / 16 : ℝ) * (N : ℝ) := by
    have h1 : (𝓁        (2 * N) : ℝ) * 𝒜        (2 * (N : ℝ)) ≤
        4 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
      calc (𝓁        (2 * N) : ℝ) * 𝒜        (2 * (N : ℝ))
          ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 2) * (4 * (2 * (N : ℝ)) ^ ((1 : ℝ) / 4)) := by
            gcongr
            exact 𝓪               (by linarith)
        _ = 4 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) := by
            rw [← mul_assoc, mul_comm _ 4, mul_assoc, h2N_rpow_sum]
    have h2 : 128 * (2 * (N : ℝ)) ^ ((3 : ℝ) / 4) ≤ 2 * (N : ℝ) := by
      nlinarith [𝓶                    h2Npos (3 / 4 : ℝ), h2N_quarter, h2N_prod]
    linarith
  have hcard_log : (0.35 : ℝ) * (N : ℝ) ≤ ((dyadicPrimes m).card : ℝ) * 𝒜        (2 * (N : ℝ)) := by
    have hstep1 : ((2 * N / 3 : ℕ) : ℝ) * 𝒜        4 ≤ (2 * (N : ℝ) / 3) * 𝒜        4 :=
      mul_le_mul_of_nonneg_right hdiv3 (by linarith)
    nlinarith
  have hlog2N_le : 𝒜        (2 * (N : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) := by
    have h2N_eq : 2 * (N : ℝ) = (2 : ℝ) ^ (m + 2) := by
      dsimp [N]
      push_cast
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [h2N_eq, 𝓆           ]
    have hlog2_lt : 𝒜        2 < 1 := 𝓽.trans                  (by norm_num)
    have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
    push_cast
    nlinarith
  have hlog2N_pos : 0 < 𝒜        (2 * (N : ℝ)) := 𝔸            (by linarith)
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hm2_pos]
  calc (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ)
      = (0.30 : ℝ) * (N : ℝ) := by dsimp [N]; push_cast; ring
    _ ≤ (0.35 : ℝ) * (N : ℝ) := by linarith
    _ ≤ ((dyadicPrimes m).card : ℝ) * 𝒜        (2 * (N : ℝ)) := hcard_log
    _ ≤ ((dyadicPrimes m).card : ℝ) * ((m + 2 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog2N_le (𝔄               _)

-- Part 2: Finite Shannon entropy, KL divergence, Pinsker, and subadditivity

private def prob {α : Type*} [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (a : α) : ℝ :=
  ∑ n ∈ S with X n = a, w n

private lemma prob_nonneg {α : Type*} [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n) (X : ℕ → α) (a : α) : 0 ≤ prob S w X a :=
  𝒯                 fun n hn => hw n (𝒹.mp                 hn).1

private lemma sum_prob {α : Type*} [Fintype α] [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw1 : ∑ n ∈ S, w n = 1) (X : ℕ → α) : ∑ a : α, prob S w X a = 1 := by
  unfold prob
  simp_rw [𝒽                ]
  rw [𝒱              ]
  calc ∑ n ∈ S, ∑ a : α, (if X n = a then w n else 0)
      = ∑ n ∈ S, w n := by
        refine 𝒞                rfl fun n _ => ?_
        simp
    _ = 1 := hw1

private lemma prob_le_one {α : Type*} [Fintype α] [DecidableEq α] (S : Finset ℕ) (w : ℕ → ℝ)
    (hw0 : ∀ n ∈ S, 0 ≤ w n) (hw1 : ∑ n ∈ S, w n = 1) (X : ℕ → α) (a : α) :
    prob S w X a ≤ 1 := by
  calc prob S w X a ≤ ∑ b : α, prob S w X b :=
        𝒥                    (fun b _ => prob_nonneg S w hw0 X b) (𝒴               a)
    _ = 1 := sum_prob S w hw1 X

private noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, 𝒰              (p a)

private noncomputable def condEntropy {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy p - entropy (fun b => ∑ a : α, p (a, b))

private noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy (fun a => ∑ b : β, p (a, b)) + entropy (fun b => ∑ a : α, p (a, b)) - entropy p

private noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, if p a = 0 then 0 else p a * 𝒜        (p a / q a)

private lemma entropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : 0 ≤ entropy p :=
  𝒯                 fun a _ => 𝓴                     (hp0 a) (hp1 a)

private lemma entropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1) :
    entropy p ≤ 𝒜        (𝒳            α : ℝ) := by
  have hcard : (0 : ℝ) < (𝒳            α : ℝ) := 𝓳.mpr            𝔒               
  have hsum : ∑ a : α, (p a * (𝒳            α : ℝ) - 1) ≤
      ∑ a : α, (p a * (𝒳            α : ℝ)) * 𝒜        (p a * (𝒳            α : ℝ)) :=
    𝒦                 fun a _ => 𝓏                            (mul_nonneg (hp0 a) hcard.le)
  have hlhs : ∑ a : α, (p a * (𝒳            α : ℝ) - 1) = 0 := by
    rw [𝒪                     , ← 𝒵             , hp1, one_mul, 𝒷               ,
        𝓅               , nsmul_eq_mul, mul_one, sub_self]
  have hrhs : ∑ a : α, (p a * (𝒳            α : ℝ)) * 𝒜        (p a * (𝒳            α : ℝ)) =
      (𝒳            α : ℝ) * (-entropy p + 𝒜        (𝒳            α : ℝ)) := by
    have hterm (a : α) : (p a * (𝒳            α : ℝ)) * 𝒜        (p a * (𝒳            α : ℝ)) =
        (𝒳            α : ℝ) * (-𝒰              (p a) + p a * 𝒜        (𝒳            α : ℝ)) := by
      by_cases ha : p a = 0
      · simp [ha]
      · rw [𝓔            ha hcard.ne', 𝒰             ]
        ring
    simp_rw [hterm, ← 𝒻             , 𝓂                     , 𝒾                     ,
      ← 𝒵             , hp1, one_mul]
    rfl
  rw [hlhs, hrhs] at hsum
  nlinarith

private lemma entropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    entropy (fun a => p (e a)) = entropy p :=
  𝓸                 e (fun a => 𝒰              (p (e a))) (fun b => 𝒰              (p b))
    fun _ => rfl

private lemma klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1)
    (habs : ∀ a, q a = 0 → p a = 0) : 0 ≤ klDiv p q := by
  have hterm (a : α) : p a - q a ≤ if p a = 0 then 0 else p a * 𝒜        (p a / q a) := by
    by_cases hp : p a = 0
    · simp only [hp, ↓reduceIte, zero_sub, neg_nonpos]
      exact hq0 a
    · simp only [hp, ↓reduceIte]
      have hqne : q a ≠ 0 := fun h => hp (habs a h)
      have hqpos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm hqne)
      have hineq := 𝓏                            (div_nonneg (hp0 a) hqpos.le)
      have hmul := mul_le_mul_of_nonneg_right hineq hqpos.le
      have h1 : (p a / q a - 1) * q a = p a - q a := by field_simp
      have h2 : p a / q a * 𝒜        (p a / q a) * q a = p a * 𝒜        (p a / q a) := by field_simp
      linarith
  have hsum := 𝒦                 fun a (_ : a ∈ 𝓗          ) => hterm a
  rw [𝒪                     , hp1, hq1, sub_self] at hsum
  exact hsum

private lemma condEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) : 0 ≤ condEntropy p := by
  let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
  have hp2_nonneg : ∀ b, 0 ≤ p2 b := fun b => 𝒯                 fun a _ => hp0 (a, b)
  unfold condEntropy entropy
  rw [𝒩                    , 𝒱              , ← 𝒪                     ]
  refine 𝒯                 fun b _ => ?_
  by_cases hb : p2 b = 0
  · have ha0 : ∀ a, p (a, b) = 0 := fun a =>
      le_antisymm (le_trans (𝒥                    (fun x _ => hp0 (x, b)) (𝒴               a)) hb.le) (hp0 (a, b))
    simp [ha0]
  · have hbpos : 0 < p2 b := lt_of_le_of_ne (hp2_nonneg b) (Ne.symm hb)
    have hsum_le : 0 ≤ p2 b * ∑ a : α, 𝒰              (p (a, b) / p2 b) := by
      refine mul_nonneg hbpos.le (𝒯                 fun a _ =>
        𝓴                     (div_nonneg (hp0 _) hbpos.le) ?_)
      rw [div_le_one hbpos]
      exact 𝒥                    (fun x _ => hp0 (x, b)) (𝒴               a)
    have heq : p2 b * ∑ a : α, 𝒰              (p (a, b) / p2 b) =
        (∑ a : α, 𝒰              (p (a, b))) - 𝒰              (p2 b) := by
      rw [𝒻             ]
      have hterm (a : α) : p2 b * 𝒰              (p (a, b) / p2 b) =
          𝒰              (p (a, b)) + p (a, b) * 𝒜        (p2 b) := by
        by_cases ha : p (a, b) = 0
        · simp [ha]
        · simp only [𝒰             ]
          rw [𝓇            ha hbpos.ne']
          field_simp
          ring
      simp_rw [hterm, 𝓂                     , ← 𝒵             , 𝒰             ]
      change (∑ a : α, 𝒰              (p (a, b))) + p2 b * 𝒜        (p2 b) =
        (∑ a : α, 𝒰              (p (a, b))) - -p2 b * 𝒜        (p2 b)
      ring
    linarith

private lemma condEntropy_pair_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : (α × γ) × β → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : (α × γ) × β, p x = 1) :
    condEntropy p ≤
      condEntropy (fun (ab : α × β) => ∑ c : γ, p ((ab.1, c), ab.2)) +
      condEntropy (fun (cb : γ × β) => ∑ a : α, p ((a, cb.1), cb.2)) := by
  let p2 : β → ℝ := fun b => ∑ x : α × γ, p (x, b)
  let p12 : α × β → ℝ := fun ab => ∑ c : γ, p ((ab.1, c), ab.2)
  let p32 : γ × β → ℝ := fun cb => ∑ a : α, p ((a, cb.1), cb.2)
  let q : (α × γ) × β → ℝ := fun x =>
    if p2 x.2 = 0 then 0 else p12 (x.1.1, x.2) * p32 (x.1.2, x.2) / p2 x.2
  have hp2_nonneg (b : β) : 0 ≤ p2 b := 𝒯                 fun x _ => hp0 (x, b)
  have hp12_nonneg (ab : α × β) : 0 ≤ p12 ab := 𝒯                 fun c _ => hp0 ((ab.1, c), ab.2)
  have hp32_nonneg (cb : γ × β) : 0 ≤ p32 cb := 𝒯                 fun a _ => hp0 ((a, cb.1), cb.2)
  have hq0 (x : (α × γ) × β) : 0 ≤ q x := by
    dsimp [q]
    split_ifs with h
    · exact le_refl 0
    · exact div_nonneg (mul_nonneg (hp12_nonneg _) (hp32_nonneg _)) (hp2_nonneg _)
  have hq1 : ∑ x : (α × γ) × β, q x = 1 := by
    rw [𝒩                    , 𝒱              ]
    have hrow (b : β) : ∑ x : α × γ, q (x, b) = p2 b := by
      rw [𝒩                    ]
      dsimp [q]
      by_cases hb : p2 b = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte, div_eq_mul_inv, ← 𝒵             , ← 𝒻             ]
        have hsumA : ∑ a : α, p12 (a, b) = p2 b := by
          dsimp [p12, p2]
          rw [𝒩                    ]
        have hsumC : ∑ c : γ, p32 (c, b) = p2 b := by
          dsimp [p32, p2]
          rw [𝒩                    , 𝒱              ]
        rw [hsumA, hsumC]
        field_simp
    simp_rw [hrow, p2]
    rw [𝒱              , ← 𝒩                    ]
    exact hp1
  have habs (x : (α × γ) × β) (hx : q x = 0) : p x = 0 := by
    dsimp [q] at hx
    by_cases hb : p2 x.2 = 0
    · have hle : p x ≤ p2 x.2 := 𝒥                    (fun y _ => hp0 (y, x.2)) (𝒴               x.1)
      linarith [hp0 x]
    · simp only [hb, ↓reduceIte, div_eq_zero_iff, mul_eq_zero] at hx
      rcases hx with (h1 | h2) | h3
      · have hle : p x ≤ p12 (x.1.1, x.2) :=
          𝒥                    (fun c _ => hp0 ((x.1.1, c), x.2)) (𝒴               x.1.2)
        linarith [hp0 x]
      · have hle : p x ≤ p32 (x.1.2, x.2) :=
          𝒥                    (fun a _ => hp0 ((a, x.1.2), x.2)) (𝒴               x.1.1)
        linarith [hp0 x]
      · exact h3.elim
  have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp0 hq0 hp1 hq1 habs
  have hkl_eq : klDiv p q =
      entropy p12 + entropy p32 - entropy p2 - entropy p := by
    unfold klDiv
    have hterm (x : (α × γ) × β) :
        (if p x = 0 then 0 else p x * 𝒜        (p x / q x)) =
        (if p x = 0 then 0 else p x * 𝒜        (p x)) +
        (if p x = 0 then 0 else p x * 𝒜        (p2 x.2)) -
        (if p x = 0 then 0 else p x * 𝒜        (p12 (x.1.1, x.2))) -
        (if p x = 0 then 0 else p x * 𝒜        (p32 (x.1.2, x.2))) := by
      by_cases hp : p x = 0
      · simp [hp]
      · have hb : p2 x.2 ≠ 0 := by
          have hle : p x ≤ p2 x.2 := 𝒥                    (fun y _ => hp0 (y, x.2)) (𝒴               x.1)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hp12_ne : p12 (x.1.1, x.2) ≠ 0 := by
          have hle : p x ≤ p12 (x.1.1, x.2) :=
            𝒥                    (fun c _ => hp0 ((x.1.1, c), x.2)) (𝒴               x.1.2)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hp32_ne : p32 (x.1.2, x.2) ≠ 0 := by
          have hle : p x ≤ p32 (x.1.2, x.2) :=
            𝒥                    (fun a _ => hp0 ((a, x.1.2), x.2)) (𝒴               x.1.1)
          linarith [lt_of_le_of_ne (hp0 x) (Ne.symm hp)]
        have hqval : q x = p12 (x.1.1, x.2) * p32 (x.1.2, x.2) / p2 x.2 := if_neg hb
        simp only [hp, ↓reduceIte, hqval]
        rw [𝓇            hp (div_ne_zero (mul_ne_zero hp12_ne hp32_ne) hb),
            𝓇            (mul_ne_zero hp12_ne hp32_ne) hb,
            𝓔            hp12_ne hp32_ne]
        ring
    simp_rw [hterm, 𝒪                     , 𝓂                     ]
    have s1 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * 𝒜        (p x)) = -entropy p := by
      rw [entropy, ← 𝒾                     ]
      refine 𝒞                rfl fun x _ => ?_
      by_cases hp : p x = 0 <;> simp [hp, 𝒰             ]
    have s2 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * 𝒜        (p2 x.2)) = -entropy p2 := by
      rw [entropy, ← 𝒾                     , 𝒩                    , 𝒱              ]
      refine 𝒞                rfl fun b _ => ?_
      have heq : (∑ a : α × γ, if p (a, b) = 0 then 0 else p (a, b) * 𝒜        (p2 b)) =
          ∑ a : α × γ, p (a, b) * 𝒜        (p2 b) := by
        refine 𝒞                rfl fun a _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← 𝒵             ]
      simp [𝒰             , p2]
    have s3 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * 𝒜        (p12 (x.1.1, x.2))) = -entropy p12 := by
      rw [entropy, ← 𝒾                     , 𝒩                    ]
      rw [𝒩                    ]
      simp_rw [𝒩                    ]
      refine 𝒞                rfl fun a _ => ?_
      rw [𝒱              ]
      refine 𝒞                rfl fun b _ => ?_
      have heq : (∑ c : γ, if p ((a, c), b) = 0 then 0 else p ((a, c), b) * 𝒜        (p12 (a, b))) =
          ∑ c : γ, p ((a, c), b) * 𝒜        (p12 (a, b)) := by
        refine 𝒞                rfl fun c _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← 𝒵             ]
      simp [𝒰             , p12]
    have s4 : (∑ x : (α × γ) × β, if p x = 0 then 0 else p x * 𝒜        (p32 (x.1.2, x.2))) = -entropy p32 := by
      rw [entropy, ← 𝒾                     , 𝒩                    ]
      rw [𝒩                    ]
      simp_rw [𝒩                    ]
      rw [𝒱              ]
      refine 𝒞                rfl fun c _ => ?_
      rw [𝒱              ]
      refine 𝒞                rfl fun b _ => ?_
      have heq : (∑ a : α, if p ((a, c), b) = 0 then 0 else p ((a, c), b) * 𝒜        (p32 (c, b))) =
          ∑ a : α, p ((a, c), b) * 𝒜        (p32 (c, b)) := by
        refine 𝒞                rfl fun a _ => ?_
        split_ifs with h <;> simp [h]
      rw [heq, ← 𝒵             ]
      simp [𝒰             , p32]
    rw [s1, s2, s3, s4]
    ring
  have hm1 : (fun b => ∑ a : α, p12 (a, b)) = p2 := by
    ext b; dsimp [p12, p2]; rw [𝒩                    ]
  have hm2 : (fun b => ∑ c : γ, p32 (c, b)) = p2 := by
    ext b; dsimp [p32, p2]; rw [𝒩                    , 𝒱              ]
  unfold condEntropy
  change entropy p - entropy p2 ≤ (entropy p12 - entropy (fun b => ∑ a, p12 (a, b))) +
    (entropy p32 - entropy (fun b => ∑ c, p32 (c, b)))
  rw [hm1, hm2]
  linarith

private lemma log_sum_ineq {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) (habs : ∀ a, q a = 0 → p a = 0)
    (S : Finset α) :
    (if (∑ a ∈ S, p a) = 0 then 0 else (∑ a ∈ S, p a) * 𝒜        ((∑ a ∈ S, p a) / (∑ a ∈ S, q a))) ≤
      ∑ a ∈ S, (if p a = 0 then 0 else p a * 𝒜        (p a / q a)) := by
  let P := ∑ a ∈ S, p a
  let Q := ∑ a ∈ S, q a
  by_cases hP : P = 0
  · rw [if_pos hP]
    refine 𝒯                 fun a ha => ?_
    have hpa : p a = 0 :=
      le_antisymm (le_trans (𝒥                    (fun x _ => hp0 x) ha) hP.le) (hp0 a)
    simp [hpa]
  · rw [if_neg hP]
    have hPpos : 0 < P := lt_of_le_of_ne (𝒯                 fun a _ => hp0 a) (Ne.symm hP)
    have hQne : Q ≠ 0 := by
      intro hQ
      apply hP
      refine 𝓐                  fun a ha => habs a ?_
      exact le_antisymm (le_trans (𝒥                    (fun x _ => hq0 x) ha) hQ.le) (hq0 a)
    have hQpos : 0 < Q := lt_of_le_of_ne (𝒯                 fun a _ => hq0 a) (Ne.symm hQne)
    have hterm (a : α) (ha : a ∈ S) :
        p a - (P / Q) * q a ≤
          (if p a = 0 then 0 else p a * 𝒜        (p a / q a)) - p a * 𝒜        (P / Q) := by
      by_cases hpa : p a = 0
      · simp only [hpa, ↓reduceIte, zero_sub, zero_mul, sub_zero, neg_nonpos]
        exact mul_nonneg (div_nonneg hPpos.le hQpos.le) (hq0 a)
      · have hqa : q a ≠ 0 := fun h => hpa (habs a h)
        have hqapos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm hqa)
        have hc : 0 < (P / Q) * q a := mul_pos (div_pos hPpos hQpos) hqapos
        have hineq := 𝓏                            (div_nonneg (hp0 a) hc.le)
        have hmul := mul_le_mul_of_nonneg_right hineq hc.le
        have hdiv_eq : p a / ((P / Q) * q a) = (p a / q a) / (P / Q) := by field_simp
        rw [hdiv_eq, 𝓇            (div_ne_zero hpa hqa) (div_ne_zero hPpos.ne' hQpos.ne')] at hmul
        have hl : (p a / q a / (P / Q) - 1) * ((P / Q) * q a) = p a - (P / Q) * q a := by field_simp
        have hr : (p a / q a) / (P / Q) * (𝒜        (p a / q a) - 𝒜        (P / Q)) *
            ((P / Q) * q a) = p a * 𝒜        (p a / q a) - p a * 𝒜        (P / Q) := by
          field_simp
        simp only [hpa, ↓reduceIte]
        linarith
    have hsum := 𝒦                 hterm
    rw [𝒪                     , ← 𝒻             , 𝒪                     , ← 𝒵             ] at hsum
    change P - P / Q * Q ≤
      (∑ a ∈ S, if p a = 0 then 0 else p a * 𝒜        (p a / q a)) - P * 𝒜        (P / Q) at hsum
    have hPQ : P - P / Q * Q = 0 := by field_simp; ring
    linarith

private lemma binary_pinsker {u v : ℝ} (hv0 : 0 ≤ v) (hvu : v ≤ u) (hu1 : u ≤ 1)
    (h0 : v = 0 → u = 0) (h1 : v = 1 → u = 1) :
    2 * (u - v) ^ 2 ≤
      (if u = 0 then 0 else u * 𝒜        (u / v)) +
      (if 1 - u = 0 then 0 else (1 - u) * 𝒜        ((1 - u) / (1 - v))) := by
  by_cases huv : u = v
  · subst huv; simp
  have hvlt : v < u := lt_of_le_of_ne hvu (Ne.symm huv)
  by_cases hu0 : u = 0
  · linarith
  have hvpos : 0 < v := lt_of_le_of_ne hv0 (fun h => hu0 (h0 h.symm))
  have hv1 : v < 1 := lt_of_lt_of_le hvlt hu1
  let g : ℝ → ℝ := fun x =>
    u * 𝒜        (u / x) + (if 1 - u = 0 then 0 else (1 - u) * 𝒜        ((1 - u) / (1 - x))) -
      2 * (u - x) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc v u) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (by fun_prop)
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx => ?_)
      · exact ContinuousOn.div continuousOn_const continuousOn_id fun x hx =>
          (lt_of_lt_of_le hvpos hx.1).ne'
      · exact div_ne_zero hu0 (lt_of_lt_of_le hvpos hx.1).ne'
    · by_cases hu1eq : 1 - u = 0
      · simp [hu1eq, continuousOn_const]
      · simp only [hu1eq, ↓reduceIte]
        have hu_lt : u < 1 := lt_of_le_of_ne hu1 (fun h => hu1eq (by linarith))
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.log ?_ fun x hx => ?_)
        · exact ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id)
            fun x hx => sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 hu_lt))
        · exact div_ne_zero hu1eq
            (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 hu_lt)))
  have hg_deriv : ∀ x ∈ Set.Ioo v u, HasDerivAt g ((u - x) * (4 - (x * (1 - x))⁻¹)) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hvpos hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hu1
    have h1x : 1 - x ≠ 0 := by linarith
    have hu_pos : 0 < u := lt_of_le_of_lt hv0 hvlt
    have hd1 : HasDerivAt (fun t => u * 𝒜        (u / t)) (-u / x) x := by
      have hsub : HasDerivAt (fun t => u * 𝒜        u - u * 𝒜        t) (0 - u * x⁻¹) x :=
        (hasDerivAt_const x (u * 𝒜        u)).sub ((hasDerivAt_log hx0.ne').const_mul u)
      refine (hsub.congr_of_eventuallyEq ?_).congr_deriv (by ring_nf)
      filter_upwards [eventually_gt_nhds hx0] with t ht
      rw [𝓇            hu_pos.ne' ht.ne']
      ring
    have hd2 : HasDerivAt (fun t => if 1 - u = 0 then 0 else (1 - u) * 𝒜        ((1 - u) / (1 - t)))
        ((1 - u) / (1 - x)) x := by
      by_cases hu1eq : 1 - u = 0
      · simp [hu1eq, hasDerivAt_const]
      · simp only [hu1eq, ↓reduceIte]
        have h1u_pos : 0 < 1 - u := lt_of_le_of_ne (by linarith) (Ne.symm hu1eq)
        have h1t : HasDerivAt (fun t => 1 - t) (-1) x := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add 1
        have hlog1t := h1t.log h1x
        have hsub : HasDerivAt (fun t => (1 - u) * 𝒜        (1 - u) - (1 - u) * 𝒜        (1 - t))
            (0 - (1 - u) * (-1 / (1 - x))) x :=
          (hasDerivAt_const x ((1 - u) * 𝒜        (1 - u))).sub (hlog1t.const_mul (1 - u))
        refine (hsub.congr_of_eventuallyEq ?_).congr_deriv (by ring_nf)
        filter_upwards [eventually_lt_nhds (lt_of_lt_of_le hx.2 hu1)] with t ht
        have h1t_pos : 0 < 1 - t := by linarith
        rw [𝓇            h1u_pos.ne' h1t_pos.ne']
        ring
    have hd3 : HasDerivAt (fun t => 2 * (u - t) ^ 2) (-4 * (u - x)) x := by
      have hsub : HasDerivAt (fun t => u - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add u
      refine ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    field_simp [hx0.ne', h1x]
    ring
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc v u)) := by
    rw [interior_Icc]
    exact fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ x ∈ interior (Set.Icc v u), deriv g x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    rw [(hg_deriv x hx).deriv]
    have hx0 : 0 < x := lt_trans hvpos hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 hu1
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    have hquad : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * x)]
    have hinv : 4 ≤ (x * (1 - x))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hprod_pos]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) (by linarith)
  have hanti : AntitoneOn g (Set.Icc v u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc v u) hg_cont hg_diff hg_nonpos
  have hle := hanti (Set.left_mem_Icc.mpr hvlt.le) (Set.right_mem_Icc.mpr hvlt.le) hvlt.le
  have hgu : g u = 0 := by
    dsimp [g]
    rw [div_self hu0, 𝔈           , mul_zero, sub_self, sq, mul_zero, mul_zero, sub_zero, zero_add]
    split_ifs with h
    · rfl
    · rw [div_self h, 𝔈           , mul_zero]
  rw [hgu] at hle
  dsimp [g] at hle
  rw [if_neg hu0]
  linarith

private lemma pinsker_finite {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a : α, p a = 1) (hq1 : ∑ a : α, q a = 1)
    (habs : ∀ a, q a = 0 → p a = 0) :
    ∑ a : α, |p a - q a| ≤ 𝒸         (2 * klDiv p q) := by
  let A : Finset α := 𝓗.filter           (fun a => q a ≤ p a)
  let u : ℝ := ∑ a ∈ A, p a
  let v : ℝ := ∑ a ∈ A, q a
  have hAc_p : ∑ a ∈ Aᶜ, p a = 1 - u := by
    have := 𝓈                        A p
    rw [hp1] at this
    linarith
  have hAc_q : ∑ a ∈ Aᶜ, q a = 1 - v := by
    have := 𝓈                        A q
    rw [hq1] at this
    linarith
  have hvu : v ≤ u := 𝒦                 fun a ha => (𝒹.mp                 ha).2
  have hv0 : 0 ≤ v := 𝒯                 fun a _ => hq0 a
  have hu1 : u ≤ 1 := by
    have : 0 ≤ 1 - u := by rw [← hAc_p]; exact 𝒯                 fun a _ => hp0 a
    linarith
  have h0 : v = 0 → u = 0 := by
    intro hv
    refine 𝓐                  fun a ha => habs a ?_
    exact le_antisymm (le_trans (𝒥                    (fun x _ => hq0 x) ha) hv.le) (hq0 a)
  have h1 : v = 1 → u = 1 := by
    intro hv
    have hcq : ∑ a ∈ Aᶜ, q a = 0 := by linarith
    have hcp : ∑ a ∈ Aᶜ, p a = 0 := 𝓐                  fun a ha => habs a
      (le_antisymm (le_trans (𝒥                    (fun x _ => hq0 x) ha) hcq.le) (hq0 a))
    linarith
  have htv : ∑ a : α, |p a - q a| = 2 * (u - v) := by
    rw [← 𝓈                        A (fun a => |p a - q a|)]
    have s1 : ∑ a ∈ A, |p a - q a| = u - v := by
      rw [← 𝒪                     ]
      refine 𝒞                rfl fun a ha => abs_of_nonneg (sub_nonneg.mpr (𝒹.mp                 ha).2)
    have s2 : ∑ a ∈ Aᶜ, |p a - q a| = (1 - v) - (1 - u) := by
      rw [← hAc_q, ← hAc_p, ← 𝒪                     ]
      refine 𝒞                rfl fun a ha => ?_
      have hlt : p a < q a := by
        have := 𝔪.mp                ha
        simp only [A, 𝒹                , 𝒴              , true_and, not_le] at this
        exact this
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [s1, s2]
    ring
  have hkl1 := log_sum_ineq hp0 hq0 habs A
  have hkl2 := log_sum_ineq hp0 hq0 habs Aᶜ
  rw [hAc_p, hAc_q] at hkl2
  have hkl_split : klDiv p q =
      (∑ a ∈ A, if p a = 0 then 0 else p a * 𝒜        (p a / q a)) +
      (∑ a ∈ Aᶜ, if p a = 0 then 0 else p a * 𝒜        (p a / q a)) :=
    (𝓈                        A _).symm
  have hbin := binary_pinsker hv0 hvu hu1 h0 h1
  have hsq : (∑ a : α, |p a - q a|) ^ 2 ≤ 2 * klDiv p q := by
    rw [htv]
    nlinarith
  calc ∑ a : α, |p a - q a|
      = 𝒸         ((∑ a : α, |p a - q a|) ^ 2) := (𝓯            (𝒯                 fun _ _ => abs_nonneg _)).symm
    _ ≤ 𝒸         (2 * klDiv p q) := 𝓦                 hsq

private lemma klDiv_cond_eq_mutualInfo {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    let p1 : α → ℝ := fun a => ∑ b : β, p (a, b)
    let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
    ∑ b : β, p2 b * klDiv (fun a => p (a, b) / p2 b) p1 = mutualInfo p := by
  intro p1 p2
  have hrow (b : β) : p2 b * klDiv (fun a => p (a, b) / p2 b) p1 =
      ∑ a : α, (p (a, b) * 𝒜        (p (a, b)) - p (a, b) * 𝒜        (p2 b) - p (a, b) * 𝒜        (p1 a)) := by
    by_cases hb : p2 b = 0
    · have ha0 : ∀ a, p (a, b) = 0 := fun a =>
        le_antisymm (le_trans (𝒥                    (fun x _ => hp0 (x, b)) (𝒴               a)) hb.le) (hp0 (a, b))
      simp [hb, ha0]
    · unfold klDiv
      rw [𝒻             ]
      refine 𝒞                rfl fun a _ => ?_
      by_cases ha : p (a, b) = 0
      · simp [ha]
      · have hdiv0 : p (a, b) / p2 b ≠ 0 := div_ne_zero ha hb
        have hp1_pos : p1 a ≠ 0 := by
          have hle : p (a, b) ≤ p1 a := 𝒥                    (fun y _ => hp0 (a, y)) (𝒴               b)
          have hpos : 0 < p (a, b) := lt_of_le_of_ne (hp0 (a, b)) (Ne.symm ha)
          linarith
        simp only [hdiv0, ↓reduceIte]
        rw [𝓇            hdiv0 hp1_pos, 𝓇            ha hb]
        field_simp
  simp_rw [hrow, 𝒪                     ]
  have h1 : (∑ b : β, ∑ a : α, p (a, b) * 𝒜        (p (a, b))) = -entropy p := by
    rw [entropy, ← 𝒾                     , 𝒩                    , 𝒱              ]
    refine 𝒞                rfl fun b _ => 𝒞                rfl fun a _ => ?_
    simp [𝒰             ]
  have h2 : (∑ b : β, ∑ a : α, p (a, b) * 𝒜        (p2 b)) = -entropy p2 := by
    rw [entropy, ← 𝒾                     ]
    refine 𝒞                rfl fun b _ => ?_
    rw [← 𝒵             ]
    simp [𝒰             , p2]
  have h3 : (∑ b : β, ∑ a : α, p (a, b) * 𝒜        (p1 a)) = -entropy p1 := by
    rw [entropy, ← 𝒾                     , 𝒱              ]
    refine 𝒞                rfl fun a _ => ?_
    rw [← 𝒵             ]
    simp [𝒰             , p1]
  rw [h1, h2, h3]
  unfold mutualInfo
  dsimp [p1, p2]
  ring

-- Part 3: Logarithmic measure, shift invariance, continuity of entropy, and chain subadditivity

private noncomputable def logWeight (N n : ℕ) : ℝ := (n : ℝ)⁻¹ / (harmonic N : ℝ)

private noncomputable def logExp (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, logWeight N n * f n

private lemma harmonic_eq_sum_Icc (N : ℕ) :
    (harmonic N : ℝ) = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  refine 𝓊              (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [𝓌               ] at hk; exact 𝒢.mpr              ⟨by omega, by omega⟩
  · intro k1 _ k2 _ h; omega
  · intro n hn; simp only [𝒢             ] at hn; exact ⟨n - 1, 𝓌.mpr                (by omega), by omega⟩
  · intro k _; rfl

private lemma harmonic_pos {N : ℕ} (hN : 0 < N) : 0 < (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  refine 𝔖              (fun n hn => ?_) ⟨1, 𝒢.mpr              ⟨le_refl 1, hN⟩⟩
  have hn1 : 1 ≤ n := (𝒢.mp              hn).1
  positivity

private lemma harmonic_le_nat (N : ℕ) : (harmonic N : ℝ) ≤ (N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  calc ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹
      ≤ ∑ _ ∈ Icc 1 N, (1 : ℝ) := by
        refine 𝒦                 fun n hn => inv_le_one_of_one_le₀ ?_
        exact_mod_cast (𝒢.mp              hn).1
    _ = (N : ℝ) := by simp

private lemma logWeight_nonneg {N n : ℕ} (hN : 0 < N) : 0 ≤ logWeight N n := by
  unfold logWeight
  exact div_nonneg (inv_nonneg.mpr (𝔄               n)) (harmonic_pos hN).le

private lemma sum_logWeight {N : ℕ} (hN : 0 < N) : ∑ n ∈ Icc 1 N, logWeight N n = 1 := by
  unfold logWeight
  rw [← 𝒿             , ← harmonic_eq_sum_Icc]
  exact div_self (harmonic_pos hN).ne'

private lemma sum_inv_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Icc a b, (n : ℝ)⁻¹ ≤ ((b + 1 - a : ℕ) : ℝ) := by
  calc ∑ n ∈ Icc a b, (n : ℝ)⁻¹
      ≤ ∑ _ ∈ Icc a b, (1 : ℝ) := by
        refine 𝒦                 fun n hn => inv_le_one_of_one_le₀ ?_
        have : 1 ≤ n := ha.trans (𝒢.mp              hn).1
        exact_mod_cast this
    _ = ((b + 1 - a : ℕ) : ℝ) := by
        rw [𝒷               , 𝓖           , nsmul_eq_mul, mul_one]

private lemma logExp_abs_le (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ n, |f n| ≤ B) : |logExp N f| ≤ B := by
  unfold logExp
  refine (𝒲                         _ _).trans ?_
  calc ∑ n ∈ Icc 1 N, |logWeight N n * f n|
      ≤ ∑ n ∈ Icc 1 N, logWeight N n * B := by
        refine 𝒦                 fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
        exact mul_le_mul_of_nonneg_left (hf n) (logWeight_nonneg hN)
    _ = B := by rw [← 𝒵             , sum_logWeight hN, one_mul]

private lemma logExp_shift (N s : ℕ) (hN : 0 < N) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ n, |f n| ≤ B) :
    |logExp N (fun n => f (n + s)) - logExp N f| ≤ 3 * B * (s : ℝ) / (harmonic N : ℝ) := by
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  by_cases hNs : N < s
  · have h1 := logExp_abs_le N hN (fun n => f (n + s)) B (fun n => hf (n + s))
    have h2 := logExp_abs_le N hN f B hf
    have hHle : (harmonic N : ℝ) ≤ (s : ℝ) := by
      have : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast hNs.le
      exact (harmonic_le_nat N).trans this
    have hdiv : 1 ≤ (s : ℝ) / (harmonic N : ℝ) := (one_le_div hHpos).mpr hHle
    calc |logExp N (fun n => f (n + s)) - logExp N f|
        ≤ |logExp N (fun n => f (n + s))| + |logExp N f| := abs_sub _ _
      _ ≤ 2 * B := by linarith
      _ ≤ 3 * B * ((s : ℝ) / (harmonic N : ℝ)) := by nlinarith
      _ = 3 * B * (s : ℝ) / (harmonic N : ℝ) := by ring
  · have hsN : s ≤ N := not_lt.mp hNs
    have hreidx : logExp N (fun n => f (n + s)) =
        ∑ m ∈ Icc (1 + s) (N + s), logWeight N (m - s) * f m := by
      unfold logExp
      refine 𝓊              (fun n _ => n + s) ?_ ?_ ?_ ?_
      · intro n hn; simp only [𝒢             ] at hn ⊢; omega
      · intro n1 _ n2 _ h; omega
      · intro m hm; simp only [𝒢             ] at hm; refine ⟨m - s, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
      · intro n _
        rw [Nat.add_sub_cancel]
    have hsplit1 : Icc (1 + s) (N + s) = Icc (1 + s) N ∪ Icc (N + 1) (N + s) := by
      ext m; simp only [𝒢             , 𝓒               ]; omega
    have hdisj1 : Disjoint (Icc (1 + s) N) (Icc (N + 1) (N + s)) := by
      rw [𝓃                   ]; intro m h1 h2; simp only [𝒢             ] at h1 h2; omega
    have hsplit2 : Icc 1 N = Icc 1 s ∪ Icc (1 + s) N := by
      ext m; simp only [𝒢             , 𝓒               ]; omega
    have hdisj2 : Disjoint (Icc 1 s) (Icc (1 + s) N) := by
      rw [𝓃                   ]; intro m h1 h2; simp only [𝒢             ] at h1 h2; omega
    rw [hreidx, hsplit1, 𝓋                hdisj1]
    unfold logExp
    conv_lhs => rhs; rw [hsplit2, 𝓋                hdisj2]
    have hsub_sum : ∑ m ∈ Icc (1 + s) N, logWeight N (m - s) * f m -
          ∑ m ∈ Icc (1 + s) N, logWeight N m * f m =
        ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m := by
      rw [← 𝒪                     ]
      refine 𝒞                rfl fun m _ => by ring
    have hdiff_eq : (∑ m ∈ Icc (1 + s) N, logWeight N (m - s) * f m +
          ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m) -
        (∑ m ∈ Icc 1 s, logWeight N m * f m + ∑ m ∈ Icc (1 + s) N, logWeight N m * f m) =
        ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
        ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m -
        ∑ m ∈ Icc 1 s, logWeight N m * f m := by
      rw [← hsub_sum]
      ring
    rw [hdiff_eq]
    have hb1 : |∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m| ≤
        B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (𝒲                         _ _).trans ?_
      have hnonneg (m : ℕ) (hm : m ∈ Icc (1 + s) N) :
          0 ≤ logWeight N (m - s) - logWeight N m := by
        have hm1 : 1 + s ≤ m := (𝒢.mp              hm).1
        unfold logWeight
        rw [← sub_div]
        refine div_nonneg (sub_nonneg.mpr ?_) hHpos.le
        have hpos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := by
          have : 1 ≤ m - s := by omega
          exact_mod_cast this
        refine inv_anti₀ hpos ?_
        exact_mod_cast 𝓥          m s
      calc ∑ m ∈ Icc (1 + s) N, |(logWeight N (m - s) - logWeight N m) * f m|
          ≤ ∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * B := by
            refine 𝒦                 fun m hm => ?_
            rw [abs_mul, abs_of_nonneg (hnonneg m hm)]
            exact mul_le_mul_of_nonneg_left (hf m) (hnonneg m hm)
        _ = (∑ m ∈ Icc (1 + s) N, logWeight N (m - s) - ∑ m ∈ Icc (1 + s) N, logWeight N m) * B := by
            rw [← 𝒵             , 𝒪                     ]
        _ ≤ ((s : ℝ) / (harmonic N : ℝ)) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB
            have hshift_sum : ∑ m ∈ Icc (1 + s) N, logWeight N (m - s) =
                ∑ k ∈ Icc 1 (N - s), logWeight N k := by
              refine 𝓊              (fun m _ => m - s) ?_ ?_ ?_ ?_
              · intro m hm; simp only [𝒢             ] at hm ⊢; omega
              · intro m1 hm1 m2 hm2 h
                simp only [𝒢             ] at hm1 hm2
                omega
              · intro k hk
                simp only [𝒢             ] at hk
                refine ⟨k + s, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
              · intro m _; rfl
            rw [hshift_sum]
            have hle_total : ∑ k ∈ Icc 1 (N - s), logWeight N k ≤ ∑ k ∈ Icc 1 N, logWeight N k :=
              𝓜                                     (𝔰                           (𝓥          N s))
                fun k _ _ => logWeight_nonneg hN
            have hpart : ∑ k ∈ Icc 1 N, logWeight N k - ∑ m ∈ Icc (1 + s) N, logWeight N m =
                ∑ m ∈ Icc 1 s, logWeight N m := by
              rw [hsplit2, 𝓋                hdisj2]; ring
            have hle_s : ∑ m ∈ Icc 1 s, logWeight N m ≤ (s : ℝ) / (harmonic N : ℝ) := by
              unfold logWeight
              rw [← 𝒿             ]
              refine div_le_div_of_nonneg_right ?_ hHpos.le
              simpa using sum_inv_Icc_le 1 s (le_refl 1)
            linarith
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have hb2 : |∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m| ≤
        B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (𝒲                         _ _).trans ?_
      calc ∑ m ∈ Icc (N + 1) (N + s), |logWeight N (m - s) * f m|
          ≤ ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * B := by
            refine 𝒦                 fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
            exact mul_le_mul_of_nonneg_left (hf m) (logWeight_nonneg hN)
        _ = (∑ m ∈ Icc (N + 1) (N + s), ((m - s : ℕ) : ℝ)⁻¹) / (harmonic N : ℝ) * B := by
            unfold logWeight
            rw [← 𝒵             , ← 𝒿             ]
        _ ≤ (s : ℝ) / (harmonic N : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hHpos.le) hB
            calc ∑ m ∈ Icc (N + 1) (N + s), ((m - s : ℕ) : ℝ)⁻¹
                ≤ ∑ _ ∈ Icc (N + 1) (N + s), (1 : ℝ) := by
                  refine 𝒦                 fun m hm => inv_le_one_of_one_le₀ ?_
                  have : 1 ≤ m - s := by simp only [𝒢             ] at hm; omega
                  exact_mod_cast this
              _ = (s : ℝ) := by
                  rw [𝒷               , 𝓖           , nsmul_eq_mul, mul_one]
                  congr 1; omega
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have hb3 : |∑ m ∈ Icc 1 s, logWeight N m * f m| ≤ B * (s : ℝ) / (harmonic N : ℝ) := by
      refine (𝒲                         _ _).trans ?_
      calc ∑ m ∈ Icc 1 s, |logWeight N m * f m|
          ≤ ∑ m ∈ Icc 1 s, logWeight N m * B := by
            refine 𝒦                 fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
            exact mul_le_mul_of_nonneg_left (hf m) (logWeight_nonneg hN)
        _ = (∑ m ∈ Icc 1 s, (m : ℝ)⁻¹) / (harmonic N : ℝ) * B := by
            unfold logWeight
            rw [← 𝒵             , ← 𝒿             ]
        _ ≤ (s : ℝ) / (harmonic N : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hHpos.le) hB
            simpa using sum_inv_Icc_le 1 s (le_refl 1)
        _ = B * (s : ℝ) / (harmonic N : ℝ) := by ring
    have htri1 := abs_sub (∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
        ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m)
        (∑ m ∈ Icc 1 s, logWeight N m * f m)
    have htri2 := abs_add_le (∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m)
        (∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m)
    calc |∑ m ∈ Icc (1 + s) N, (logWeight N (m - s) - logWeight N m) * f m +
            ∑ m ∈ Icc (N + 1) (N + s), logWeight N (m - s) * f m -
            ∑ m ∈ Icc 1 s, logWeight N m * f m|
        ≤ 3 * (B * (s : ℝ) / (harmonic N : ℝ)) := by linarith
      _ = 3 * B * (s : ℝ) / (harmonic N : ℝ) := by ring

private lemma prob_eq_logExp {α : Type*} [DecidableEq α] (N : ℕ) (X : ℕ → α) (a : α) :
    prob (Icc 1 N) (logWeight N) X a = logExp N (fun n => if X n = a then 1 else 0) := by
  unfold prob logExp
  rw [𝒽                ]
  refine 𝒞                rfl fun n _ => ?_
  by_cases h : X n = a <;> simp [h]

private lemma prob_shift_close {α : Type*} [DecidableEq α] (N s : ℕ) (hN : 0 < N)
    (X : ℕ → α) (a : α) :
    |prob (Icc 1 N) (logWeight N) (fun n => X (n + s)) a - prob (Icc 1 N) (logWeight N) X a| ≤
      3 * (s : ℝ) / (harmonic N : ℝ) := by
  rw [prob_eq_logExp, prob_eq_logExp]
  have hf : ∀ n, |(if X n = a then (1 : ℝ) else 0)| ≤ 1 := fun n => by split_ifs <;> norm_num
  simpa using logExp_shift N s hN (fun n => if X n = a then (1 : ℝ) else 0) 1 zero_le_one hf

private lemma prob_mod_close (N Q : ℕ) (hN : 0 < N) (hQ : 0 < Q) (r : Fin Q) :
    |prob (Icc 1 N) (logWeight N) (fun n => (⟨n % Q, 𝒬          n hQ⟩ : Fin Q)) r - (Q : ℝ)⁻¹| ≤
      6 * (Q : ℝ) / (harmonic N : ℝ) := by
  let Y : ℕ → Fin Q := fun n => ⟨n % Q, 𝒬          n hQ⟩
  let P : Fin Q → ℝ := prob (Icc 1 N) (logWeight N) Y
  let z0 : Fin Q := ⟨0, hQ⟩
  have hdiff (u : Fin Q) : |P z0 - P u| ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by
    let s : ℕ := (Q - u.1) % Q
    have hs_lt : s < Q := 𝒬          _ hQ
    have hshift_eq : prob (Icc 1 N) (logWeight N) (fun n => Y (n + s)) z0 = P u := by
      unfold P prob
      congr 1
      ext n
      simp only [𝒹                , Y, z0, Fin.ext_iff]
      have hu : u.1 < Q := u.2
      have hadd : (n + s) % Q = (n % Q + (Q - u.1)) % Q := by
        dsimp [s]
        simp [𝓎          ]
      constructor
      · rintro ⟨hn, hmod⟩
        refine ⟨hn, ?_⟩
        rw [hadd] at hmod
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hlt1 : 0 < n % Q + (Q - u.1) := by omega
        have hlt2 : n % Q + (Q - u.1) < 2 * Q := by have := 𝒬          n hQ; omega
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
      · rintro ⟨hn, hmod⟩
        refine ⟨hn, ?_⟩
        rw [hadd, hmod, Nat.add_sub_cancel' hu.le, Nat.mod_self]
    rw [← hshift_eq, abs_sub_comm]
    have hsh := prob_shift_close N s hN Y z0
    have hs_le : (s : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hs_lt.le
    have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
    calc |prob (Icc 1 N) (logWeight N) (fun n => Y (n + s)) z0 - prob (Icc 1 N) (logWeight N) Y z0|
        ≤ 3 * (s : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by gcongr
  have hsumP : ∑ u : Fin Q, P u = 1 :=
    sum_prob (Icc 1 N) (logWeight N) (sum_logWeight hN) Y
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hP0_sum : (Q : ℝ) * P z0 - 1 = ∑ u : Fin Q, (P z0 - P u) := by
    rw [𝒪                     , 𝒷               , 𝓅               , 𝓀               ,
        nsmul_eq_mul, hsumP]
  have hP0 : |P z0 - (Q : ℝ)⁻¹| ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) := by
    have h1 : (Q : ℝ) * |P z0 - (Q : ℝ)⁻¹| = |(Q : ℝ) * P z0 - 1| := by
      calc (Q : ℝ) * |P z0 - (Q : ℝ)⁻¹|
          = |(Q : ℝ)| * |P z0 - (Q : ℝ)⁻¹| := by rw [abs_of_pos hQpos]
        _ = |(Q : ℝ) * (P z0 - (Q : ℝ)⁻¹)| := (abs_mul _ _).symm
        _ = |(Q : ℝ) * P z0 - 1| := by rw [mul_sub, mul_inv_cancel₀ hQpos.ne']
    have h2 : |(Q : ℝ) * P z0 - 1| ≤ ∑ u : Fin Q, |P z0 - P u| := by
      rw [hP0_sum]
      exact 𝒲                         _ _
    have h3 : ∑ u : Fin Q, |P z0 - P u| ≤ (Q : ℝ) * (3 * (Q : ℝ) / (harmonic N : ℝ)) := by
      calc ∑ u : Fin Q, |P z0 - P u|
          ≤ ∑ _ : Fin Q, (3 * (Q : ℝ) / (harmonic N : ℝ)) := 𝒦                 fun u _ => hdiff u
        _ = (Q : ℝ) * (3 * (Q : ℝ) / (harmonic N : ℝ)) := by
            rw [𝒷               , 𝓅               , 𝓀               , nsmul_eq_mul]
    rw [← h1] at h2
    exact le_of_mul_le_mul_left (h2.trans h3) hQpos
  have htri2 := abs_add_le (P r - P z0) (P z0 - (Q : ℝ)⁻¹)
  have hsum_eq : (P r - P z0) + (P z0 - (Q : ℝ)⁻¹) = P r - (Q : ℝ)⁻¹ := by ring
  rw [hsum_eq] at htri2
  have hcomm : |P r - P z0| = |P z0 - P r| := abs_sub_comm _ _
  calc |prob (Icc 1 N) (logWeight N) (fun n => (⟨n % Q, 𝒬          n hQ⟩ : Fin Q)) r - (Q : ℝ)⁻¹|
      = |P r - (Q : ℝ)⁻¹| := rfl
    _ ≤ |P r - P z0| + |P z0 - (Q : ℝ)⁻¹| := htri2
    _ = |P z0 - P r| + |P z0 - (Q : ℝ)⁻¹| := by rw [hcomm]
    _ ≤ 3 * (Q : ℝ) / (harmonic N : ℝ) + 3 * (Q : ℝ) / (harmonic N : ℝ) := add_le_add (hdiff r) hP0
    _ = 6 * (Q : ℝ) / (harmonic N : ℝ) := by ring

private lemma entropy_uniformContinuous {α : Type*} [Fintype α] :
    ∀ ε > 0, ∃ η > 0, ∀ p q : α → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn 𝒰              (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous 𝕁.continuousOn                        
  rw [Metric.uniformContinuousOn_iff] at huc
  let d : ℝ := (𝒳            α : ℝ) + 1
  have hd : 0 < d := by positivity
  obtain ⟨δ, hδ, hspec⟩ := huc (ε / d) (div_pos hε hd)
  refine ⟨δ / 2, by positivity, fun p q hp hq hpq => ?_⟩
  unfold entropy
  rw [← 𝒪                     ]
  refine (𝒲                         _ _).trans ?_
  calc ∑ a : α, |𝒰              (p a) - 𝒰              (q a)|
      ≤ ∑ _ : α, (ε / d) := by
        refine 𝒦                 fun a _ => ?_
        have hdist : dist (p a) (q a) < δ := by
          rw [𝔉           ]
          exact (hpq a).trans_lt (half_lt_self hδ)
        exact (hspec (p a) (hp a) (q a) (hq a) hdist).le
    _ = (𝒳            α : ℝ) * (ε / d) := by simp
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hd]
        nlinarith [show (𝒳            α : ℝ) < d by dsimp [d]; linarith]

private lemma condEntropy_uniformContinuous {α β : Type*} [Fintype α] [Fintype β] :
    ∀ ε > 0, ∃ η > 0, ∀ p q : α × β → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b : β, ∑ a : α, p (a, b) ≤ 1) → (∀ b : β, ∑ a : α, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ η) → |condEntropy p - condEntropy q| ≤ ε := by
  intro ε hε
  obtain ⟨η1, hη1, h1⟩ := entropy_uniformContinuous (α := α × β) (ε / 2) (by linarith)
  obtain ⟨η2, hη2, h2⟩ := entropy_uniformContinuous (α := β) (ε / 2) (by linarith)
  let c : ℝ := (𝒳            α : ℝ) + 1
  have hc : 0 < c := by positivity
  refine ⟨min η1 (η2 / c), lt_min hη1 (div_pos hη2 hc), fun p q hp hq hp2 hq2 hpq => ?_⟩
  let p2 : β → ℝ := fun b => ∑ a : α, p (a, b)
  let q2 : β → ℝ := fun b => ∑ a : α, q (a, b)
  have hp2_bnd (b : β) : 0 ≤ p2 b ∧ p2 b ≤ 1 :=
    ⟨𝒯                 fun a _ => (hp (a, b)).1, hp2 b⟩
  have hq2_bnd (b : β) : 0 ≤ q2 b ∧ q2 b ≤ 1 :=
    ⟨𝒯                 fun a _ => (hq (a, b)).1, hq2 b⟩
  have hpq2 (b : β) : |p2 b - q2 b| ≤ η2 := by
    dsimp [p2, q2]
    rw [← 𝒪                     ]
    refine (𝒲                         _ _).trans ?_
    calc ∑ a : α, |p (a, b) - q (a, b)|
        ≤ ∑ _ : α, (η2 / c) := 𝒦                 fun a _ => (hpq (a, b)).trans (min_le_right _ _)
      _ = (𝒳            α : ℝ) * (η2 / c) := by simp
      _ ≤ η2 := by
          rw [mul_div_assoc', div_le_iff₀ hc]
          nlinarith [show (𝒳            α : ℝ) < c by dsimp [c]; linarith]
  have he1 := h1 p q hp hq fun x => (hpq x).trans (min_le_left _ _)
  have he2 := h2 p2 q2 hp2_bnd hq2_bnd hpq2
  unfold condEntropy
  have hsub : (entropy p - entropy p2) - (entropy q - entropy q2) =
      (entropy p - entropy q) - (entropy p2 - entropy q2) := by ring
  change |(entropy p - entropy p2) - (entropy q - entropy q2)| ≤ ε
  rw [hsub]
  exact (abs_sub _ _).trans (by linarith)

private lemma condEntropy_equiv_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq α]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : β ≃ γ) :
    condEntropy (prob S w (fun n => (X n, e (Y n)))) =
      condEntropy (prob S w (fun n => (X n, Y n))) := by
  let eProd : α × β ≃ α × γ := Equiv.prodCongr (Equiv.refl α) e
  have h1 : entropy (prob S w (fun n => (X n, e (Y n)))) =
      entropy (prob S w (fun n => (X n, Y n))) := by
    rw [← entropy_equiv eProd]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp [eProd, Prod.ext_iff]
  have h2 : entropy (fun c : γ => ∑ a : α, prob S w (fun n => (X n, e (Y n))) (a, c)) =
      entropy (fun b : β => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) := by
    rw [← entropy_equiv e]
    congr 1
    ext b
    refine 𝒞                rfl fun a _ => ?_
    unfold prob
    congr 1
    ext n
    simp [Prod.ext_iff]
  unfold condEntropy
  rw [h1, h2]

private lemma condEntropy_equiv_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : α ≃ γ) :
    condEntropy (prob S w (fun n => (e (X n), Y n))) =
      condEntropy (prob S w (fun n => (X n, Y n))) := by
  let eProd : α × β ≃ γ × β := Equiv.prodCongr e (Equiv.refl β)
  have h1 : entropy (prob S w (fun n => (e (X n), Y n))) =
      entropy (prob S w (fun n => (X n, Y n))) := by
    rw [← entropy_equiv eProd]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp [eProd, Prod.ext_iff]
  have h2 : (fun b : β => ∑ c : γ, prob S w (fun n => (e (X n), Y n)) (c, b)) =
      (fun b : β => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) := by
    ext b
    refine (𝓸                 e _ _ fun a => ?_).symm
    unfold prob
    congr 1
    ext n
    simp [Prod.ext_iff]
  unfold condEntropy
  rw [h1, h2]

private lemma prob_marginal_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (a : α) :
    ∑ b : β, prob S w (fun n => (X n, Y n)) (a, b) = prob S w X a := by
  unfold prob
  simp_rw [𝒽                ]
  rw [𝒱              ]
  refine 𝒞                rfl fun n _ => ?_
  by_cases hX : X n = a
  · simp [hX]
  · simp [hX]

private lemma prob_marginal_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (b : β) :
    ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b) = prob S w Y b := by
  unfold prob
  simp_rw [𝒽                ]
  rw [𝒱              ]
  refine 𝒞                rfl fun n _ => ?_
  by_cases hY : Y n = b
  · simp [hY]
  · simp [hY]

private def liouvilleBlock (L n : ℕ) : Fin L → Bool :=
  fun i => decide (liouville (n + i.1 + 1) = 1)

private lemma condEntropy_eq_zero_of_card_eq_one {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hcard : 𝒳            α = 1) : condEntropy p = 0 := by
  have hsub : Subsingleton α := 𝔓.mp                                    hcard.le
  obtain ⟨a0⟩ := 𝔑.mp                    (by omega : 0 < 𝒳            α)
  have h1 : entropy p = ∑ b : β, 𝒰              (p (a0, b)) := by
    unfold entropy
    rw [𝒩                    ]
    have huniq : 𝓗           = ({a0} : Finset α) := by
      ext a; simp [Subsingleton.elim a a0]
    rw [huniq, 𝓱                   ]
  have h2 : entropy (fun b : β => ∑ a : α, p (a, b)) = ∑ b : β, 𝒰              (p (a0, b)) := by
    unfold entropy
    refine 𝒞                rfl fun b _ => ?_
    have huniq : 𝓗           = ({a0} : Finset α) := by
      ext a; simp [Subsingleton.elim a a0]
    dsimp only
    rw [huniq, 𝓱                   ]
  unfold condEntropy
  rw [h1, h2, sub_self]

private lemma condEntropy_liouvilleBlock_mul_le {β : Type*} [Fintype β] [DecidableEq β]
    (N K L : ℕ) (hN : 0 < N) (Y : ℕ → β) :
    condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock (K * L) n, Y n))) ≤
      ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock L (n + j.1 * L), Y n))) := by
  induction K with
  | zero =>
    have hcard : 𝒳            (Fin (0 * L) → Bool) = 1 := by simp
    rw [condEntropy_eq_zero_of_card_eq_one _ hcard]
    simp
  | succ K ih =>
    let e : (Fin ((K + 1) * L) → Bool) ≃ (Fin (K * L) → Bool) × (Fin L → Bool) :=
      { toFun := fun f =>
          (fun i => f ⟨i.1, by have := i.2; rw [𝓲           ]; omega⟩,
           fun j => f ⟨K * L + j.1, by have := j.2; rw [𝓲           ]; omega⟩)
        invFun := fun ⟨f1, f2⟩ i =>
          if h : i.1 < K * L then f1 ⟨i.1, h⟩ else f2 ⟨i.1 - K * L, by
            have hi : i.1 < K * L + L := by simpa [𝓲           ] using i.2
            omega⟩
        left_inv := fun f => by
          ext i
          dsimp
          split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨f1, f2⟩ => by
          ext i
          · dsimp; rw [dif_pos i.2]
          · dsimp; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega) }
    have hsplit_eq : (fun n => (e (liouvilleBlock ((K + 1) * L) n), Y n)) =
        fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n) := by
      funext n
      refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) rfl
      · simp [e, Equiv.coe_fn_mk, liouvilleBlock]
      · simp only [e, Equiv.coe_fn_mk, liouvilleBlock]
        have harg : n + (K * L + j.1) + 1 = n + K * L + j.1 + 1 := by omega
        rw [harg]
    have heq1 : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock ((K + 1) * L) n, Y n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n))) := by
      rw [← condEntropy_equiv_fst _ _ _ _ e, hsplit_eq]
    rw [heq1]
    let P := prob (Icc 1 N) (logWeight N)
      (fun n => ((liouvilleBlock (K * L) n, liouvilleBlock L (n + K * L)), Y n))
    have hP0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
    have hP1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
    have hpair := condEntropy_pair_le hP0 hP1
    have hm1 : (fun ab : (Fin (K * L) → Bool) × β => ∑ c : Fin L → Bool, P ((ab.1, c), ab.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock (K * L) n, Y n)) := by
      ext ⟨a, b⟩
      dsimp [P]
      unfold prob
      simp_rw [𝒽                ]
      rw [𝒱              ]
      refine 𝒞                rfl fun n _ => ?_
      by_cases h1 : liouvilleBlock (K * L) n = a <;> by_cases h2 : Y n = b <;>
        simp [h1, h2, Prod.ext_iff]
    have hm2 : (fun cb : (Fin L → Bool) × β => ∑ a : Fin (K * L) → Bool, P ((a, cb.1), cb.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + K * L), Y n)) := by
      ext ⟨c, b⟩
      dsimp [P]
      unfold prob
      simp_rw [𝒽                ]
      rw [𝒱              ]
      refine 𝒞                rfl fun n _ => ?_
      by_cases h1 : liouvilleBlock L (n + K * L) = c <;> by_cases h2 : Y n = b <;>
        simp [h1, h2, Prod.ext_iff]
    rw [hm1, hm2] at hpair
    rw [Fin.sum_univ_castSucc]
    exact hpair.trans (add_le_add ih (le_refl _))

private lemma condEntropy_mod_prod_le {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α)
    (ps : List ℕ) (hcop : ps.Pairwise 𝓻          ) (hpos : ∀ p ∈ ps, 0 < p) :
    condEntropy (prob (Icc 1 N) (logWeight N)
      (fun n => ((⟨n % ps.prod, 𝒬          n (𝓉             hpos)⟩ : Fin ps.prod), X n))) ≤
      (ps.map fun p => if hp : 0 < p then
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, 𝒬          n hp⟩ : Fin p), X n)))
        else 0).sum := by
  induction ps with
  | nil =>
    simp only [𝕍           , 𝕂           ]
    have hce := condEntropy_eq_zero_of_card_eq_one
      (prob (Icc 1 N) (logWeight N)
        (fun n => ((⟨n % ([] : List ℕ).prod, 𝒬          n (𝓉             hpos)⟩ : Fin ([] : List ℕ).prod), X n)))
      (by rw [𝓀               , 𝕄            ])
    exact hce.le
  | cons q qs ih =>
    have hq_pos : 0 < q := hpos q 𝕊                 
    have hqs_pos : ∀ p ∈ qs, 0 < p := fun p hp => hpos p (𝕌                    q hp)
    have hqs_prod_pos : 0 < qs.prod := 𝓉             hqs_pos
    have hq_cop : q.Coprime qs.prod :=
      Nat.coprime_list_prod_right_iff.mpr (𝓾.mp                  hcop).1
    have hih := ih (𝓾.mp                  hcop).2 hqs_pos
    let f : Fin (q * qs.prod) → Fin q × Fin qs.prod :=
      fun r => (⟨r.1 % q, 𝒬          r.1 hq_pos⟩, ⟨r.1 % qs.prod, 𝒬          r.1 hqs_prod_pos⟩)
    have hf_inj : Function.Injective f := by
      intro r1 r2 hr
      simp only [f, Prod.mk.injEq, Fin.ext_iff] at hr
      have hc := Nat.modEq_and_modEq_iff_modEq_mul hq_cop |>.mp ⟨hr.1, hr.2⟩
      change r1.1 % (q * qs.prod) = r2.1 % (q * qs.prod) at hc
      rw [𝓓                r1.2, 𝓓                r2.2] at hc
      exact Fin.ext hc
    have hf_bij : Function.Bijective f :=
      (𝔔                                        f).mpr ⟨hf_inj, by simp⟩
    let e : Fin (q * qs.prod) ≃ Fin q × Fin qs.prod := Equiv.ofBijective f hf_bij
    have he_eq : (fun n => (e ⟨n % (q * qs.prod), 𝒬          n (𝓍           hq_pos hqs_prod_pos)⟩, X n)) =
        fun n => ((⟨n % q, 𝒬          n hq_pos⟩, ⟨n % qs.prod, 𝒬          n hqs_prod_pos⟩), X n) := by
      funext n
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) rfl
      · simp [e, f, 𝔀                  _ (dvd_mul_right q qs.prod)]
      · simp [e, f, 𝔀                  _ (dvd_mul_left qs.prod q)]
    have hprod_eq : (q :: qs).prod = q * qs.prod := 𝕆             
    have heq1 : condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % (q :: qs).prod, 𝒬          n (𝓉             hpos)⟩ : Fin (q :: qs).prod), X n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % (q * qs.prod), 𝒬          n (𝓍           hq_pos hqs_prod_pos)⟩ : Fin (q * qs.prod)), X n))) := by
      let e0 : Fin (q :: qs).prod ≃ Fin (q * qs.prod) := Fin.castOrderIso hprod_eq |>.toEquiv
      rw [← condEntropy_equiv_fst _ _ _ _ e0]
      congr 1
    rw [heq1, ← condEntropy_equiv_fst _ _ _ _ e, he_eq]
    let P := prob (Icc 1 N) (logWeight N)
      (fun n => (((⟨n % q, 𝒬          n hq_pos⟩ : Fin q),
        (⟨n % qs.prod, 𝒬          n hqs_prod_pos⟩ : Fin qs.prod)), X n))
    have hP0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
    have hP1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
    have hpair := condEntropy_pair_le hP0 hP1
    have hm1 : (fun ab : Fin q × α => ∑ c : Fin qs.prod, P ((ab.1, c), ab.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % q, 𝒬          n hq_pos⟩ : Fin q), X n)) := by
      ext ⟨a, b⟩
      dsimp [P]
      unfold prob
      simp_rw [𝒽                ]
      rw [𝒱              ]
      refine 𝒞                rfl fun n _ => ?_
      by_cases h1 : (⟨n % q, 𝒬          n hq_pos⟩ : Fin q) = a <;> by_cases h2 : X n = b <;>
        simp [h1, h2, Prod.ext_iff]
    have hm2 : (fun cb : Fin qs.prod × α => ∑ a : Fin q, P ((a, cb.1), cb.2)) =
        prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % qs.prod, 𝒬          n hqs_prod_pos⟩ : Fin qs.prod), X n)) := by
      ext ⟨c, b⟩
      dsimp [P]
      unfold prob
      simp_rw [𝒽                ]
      rw [𝒱              ]
      refine 𝒞                rfl fun n _ => ?_
      by_cases h1 : (⟨n % qs.prod, 𝒬          n hqs_prod_pos⟩ : Fin qs.prod) = c <;> by_cases h2 : X n = b <;>
        simp [h1, h2, Prod.ext_iff]
    rw [hm1, hm2] at hpair
    simp only [𝕎            , 𝕃            , dif_pos hq_pos]
    exact hpair.trans (add_le_add (le_refl _) hih)

-- Part 4: Liouville correlations, dyadic entropy decrement, and main theorem

private lemma mutualInfo_eq_sub_condEntropy_swap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) :
    mutualInfo (prob S w (fun n => (X n, Y n))) =
      entropy (prob S w Y) - condEntropy (prob S w (fun n => (Y n, X n))) := by
  let e : α × β ≃ β × α := Equiv.prodComm α β
  have he : entropy (prob S w (fun n => (X n, Y n))) =
      entropy (prob S w (fun n => (Y n, X n))) := by
    rw [← entropy_equiv e]
    congr 1
    ext ⟨a, b⟩
    unfold prob
    congr 1
    ext n
    simp only [e, Prod.ext_iff, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, 𝒹                ]
    tauto
  have hm1 : (fun a => ∑ b : β, prob S w (fun n => (X n, Y n)) (a, b)) = prob S w X := by
    ext a; exact prob_marginal_fst S w X Y a
  have hm2 : (fun b => ∑ a : α, prob S w (fun n => (X n, Y n)) (a, b)) = prob S w Y := by
    ext b; exact prob_marginal_snd S w X Y b
  have hm3 : (fun a => ∑ b : β, prob S w (fun n => (Y n, X n)) (b, a)) = prob S w X := by
    ext a; exact prob_marginal_snd S w Y X a
  unfold mutualInfo condEntropy
  rw [hm1, hm2, hm3, he]
  ring

private lemma mutualInfo_le_entropy_snd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α) (Y : ℕ → β) :
    mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))) ≤
      entropy (prob (Icc 1 N) (logWeight N) Y) := by
  rw [mutualInfo_eq_sub_condEntropy_swap]
  have hce : 0 ≤ condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y n, X n))) :=
    condEntropy_nonneg (fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x)
  linarith

private lemma mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (N : ℕ) (hN : 0 < N) (X : ℕ → α) (Y : ℕ → β) :
    0 ≤ mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))) := by
  let P := prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))
  have hp0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have hp1 : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
  let p1 : α → ℝ := fun a => ∑ b : β, P (a, b)
  let p2 : β → ℝ := fun b => ∑ a : α, P (a, b)
  rw [← klDiv_cond_eq_mutualInfo hp0]
  refine 𝒯                 fun b _ => ?_
  by_cases hb : p2 b = 0
  · have ha0 : ∀ a, P (a, b) = 0 := fun a =>
      le_antisymm (le_trans (𝒥                    (fun x _ => hp0 (x, b)) (𝒴               a)) hb.le) (hp0 (a, b))
    simp [ha0]
  · have hbpos : 0 < p2 b := lt_of_le_of_ne (𝒯                 fun a _ => hp0 (a, b)) (Ne.symm hb)
    refine mul_nonneg hbpos.le (klDiv_nonneg (fun a => div_nonneg (hp0 (a, b)) hbpos.le)
      (fun a => 𝒯                 fun b' _ => hp0 (a, b'))
      (by rw [← 𝒿             ]; exact div_self hbpos.ne')
      (by rw [← 𝒩                    ]; exact hp1)
      (fun a ha => by
        have : P (a, b) ≤ p1 a := 𝒥                    (fun b' _ => hp0 (a, b')) (𝒴               b)
        have : P (a, b) = 0 := le_antisymm (this.trans ha.le) (hp0 (a, b))
        simp [this]))

private lemma liouville_sq_one {n : ℕ} (hn : n ≠ 0) : (liouville n : ℝ) ^ 2 = 1 := by
  rw [liouville_apply hn]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma liouville_abs_le_one (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [liouville_apply hn]
    push_cast
    simp [abs_pow]

private lemma liouville_bool_val {n : ℕ} (hn : n ≠ 0) :
    (if decide (liouville n = 1) then (1 : ℝ) else -1) = (liouville n : ℝ) := by
  rw [liouville_apply hn]
  by_cases he : Even (cardFactors n)
  · simp [he.neg_one_pow]
  · have ho : Odd (cardFactors n) := Nat.not_even_iff_odd.mp he
    simp [ho.neg_one_pow]

private lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    liouville (p * n) = -liouville n := by
  rw [liouville_apply_mul, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

private lemma logExp_liouville_eq (N h : ℕ) :
    logExp N (fun n => (liouville n * liouville (n + h) : ℝ)) =
      (∑ i ∈ range N, (liouville (i + 1) * liouville (i + 1 + h) : ℝ) / (i + 1 : ℝ)) /
        (harmonic N : ℝ) := by
  unfold logExp logWeight
  simp_rw [div_mul_eq_mul_div]
  rw [← 𝒿             ]
  congr 1
  refine (𝓊              (fun i _ => i + 1) ?_ ?_ ?_ ?_).symm
  · intro i hi; simp only [𝓌               ] at hi; exact 𝒢.mpr              ⟨by omega, by omega⟩
  · intro i1 _ i2 _ heq; omega
  · intro n hn; simp only [𝒢             ] at hn; exact ⟨n - 1, 𝓌.mpr                (by omega), by omega⟩
  · intro i _
    push_cast
    ring

private lemma logExp_prime_div_close (N p a : ℕ) (hN : 0 < N) (hp : p.Prime) :
    |logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) -
      logExp N (fun n => (liouville n * liouville (n + a) : ℝ))| ≤
      (p : ℝ) / (harmonic N : ℝ) := by
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have hreidx : logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) =
      ∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ) := by
    unfold logExp
    have hfilt : ∑ n ∈ Icc 1 N, logWeight N n *
        ((if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + a * p) : ℝ)) =
        ∑ n ∈ (Icc 1 N).filter (p ∣ ·), logWeight N n * (p : ℝ) * (liouville n * liouville (n + a * p) : ℝ) := by
      rw [𝒽                ]
      refine 𝒞                rfl fun n _ => ?_
      split_ifs with h <;> ring
    rw [hfilt]
    refine (𝓊              (fun r _ => p * r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      simp only [𝒢             , 𝒹                ] at hr ⊢
      have hpr1 : 1 ≤ p * r := 𝓍           hp.pos hr.1
      have hprN : p * r ≤ N := (𝓣                   p hr.2).trans (Nat.mul_div_le N p)
      exact ⟨⟨hpr1, hprN⟩, dvd_mul_right p r⟩
    · intro r1 _ r2 _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro n hn
      simp only [𝒹                , 𝒢             ] at hn
      obtain ⟨r, rfl⟩ := hn.2
      have hr1 : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        subst this
        omega
      have hrN : r ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hn.1.2)
      exact ⟨r, 𝒢.mpr              ⟨hr1, hrN⟩, rfl⟩
    · intro r _
      have hw : logWeight N (p * r) * (p : ℝ) = logWeight N r := by
        unfold logWeight
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        push_cast
        field_simp [hp0]
      have hl : (liouville (p * r) * liouville (p * r + a * p) : ℝ) =
          (liouville r * liouville (r + a) : ℝ) := by
        rw [show p * r + a * p = p * (r + a) by ring, liouville_prime_mul hp, liouville_prime_mul hp]
        push_cast
        ring
      rw [hw, hl]
  have hsplit : Icc 1 N = Icc 1 (N / p) ∪ Icc (N / p + 1) N := by
    have hdiv_le : N / p ≤ N := Nat.div_le_self N p
    ext r
    simp only [𝒢             , 𝓒               ]
    constructor
    · rintro ⟨hr1, hrN⟩
      rcases le_or_gt r (N / p) with h | h
      · exact Or.inl ⟨hr1, h⟩
      · exact Or.inr ⟨h, hrN⟩
    · rintro (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
      · exact ⟨hr1, hr2.trans hdiv_le⟩
      · exact ⟨le_trans (Nat.le_add_left 1 (N / p)) hr1, hr2⟩
  have hdisj : Disjoint (Icc 1 (N / p)) (Icc (N / p + 1) N) := by
    rw [𝓃                   ]; intro r h1 h2; simp only [𝒢             ] at h1 h2; omega
  rw [hreidx]
  unfold logExp
  rw [hsplit, 𝓋                hdisj]
  have hsub_eq : (∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ)) -
      (∑ r ∈ Icc 1 (N / p), logWeight N r * (liouville r * liouville (r + a) : ℝ) +
       ∑ r ∈ Icc (N / p + 1) N, logWeight N r * (liouville r * liouville (r + a) : ℝ)) =
      -(∑ r ∈ Icc (N / p + 1) N, logWeight N r * (liouville r * liouville (r + a) : ℝ)) := by ring
  rw [hsub_eq, abs_neg]
  refine (𝒲                         _ _).trans ?_
  have htail_le : ∑ r ∈ Icc (N / p + 1) N, |logWeight N r * (liouville r * liouville (r + a) : ℝ)| ≤
      ∑ r ∈ Icc (N / p + 1) N, logWeight N r := by
    refine 𝒦                 fun r _ => ?_
    rw [abs_mul, abs_of_nonneg (logWeight_nonneg hN)]
    have hliou : |(liouville r * liouville (r + a) : ℝ)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (liouville_abs_le_one r) (abs_nonneg _) (liouville_abs_le_one (r + a))
    nlinarith [logWeight_nonneg hN (n := r)]
  refine htail_le.trans ?_
  unfold logWeight
  rw [← 𝒿             ]
  refine div_le_div_of_nonneg_right ?_ hHpos.le
  by_cases hNp : N < p
  · have hdiv0 : N / p = 0 := Nat.div_eq_of_lt hNp
    rw [hdiv0]
    calc ∑ r ∈ Icc 1 N, (r : ℝ)⁻¹
        ≤ (N : ℝ) := by simpa using sum_inv_Icc_le 1 N (le_refl 1)
      _ ≤ (p : ℝ) := by exact_mod_cast hNp.le
  · have hcard_le : N - N / p ≤ p * (N / p + 1) := by
      have hlt : N < p * (N / p + 1) := by
        have := 𝓘               N p
        have hmod : N % p < p := 𝒬          N hp.pos
        nlinarith
      exact (𝓥          N (N / p)).trans hlt.le
    have hinv_le (r : ℕ) (hr : r ∈ Icc (N / p + 1) N) :
        (r : ℝ)⁻¹ ≤ ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
      have hr1 : N / p + 1 ≤ r := (𝒢.mp              hr).1
      have hpos : (0 : ℝ) < ((N / p + 1 : ℕ) : ℝ) := by positivity
      exact inv_anti₀ hpos (by exact_mod_cast hr1)
    calc ∑ r ∈ Icc (N / p + 1) N, (r : ℝ)⁻¹
        ≤ ∑ _ ∈ Icc (N / p + 1) N, ((N / p + 1 : ℕ) : ℝ)⁻¹ := 𝒦                 hinv_le
      _ = ((N - N / p : ℕ) : ℝ) * ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
          rw [𝒷               , 𝓖           , nsmul_eq_mul, Nat.succ_sub_succ]
      _ ≤ ((p * (N / p + 1) : ℕ) : ℝ) * ((N / p + 1 : ℕ) : ℝ)⁻¹ := by
          gcongr
      _ = (p : ℝ) := by
          have hpos : ((N / p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hpos]

private lemma cauchy_schwarz_sqrt_weighted {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∑ i ∈ s, w i * 𝒸         (2 * d i) ≤
      𝒸         (2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i)) := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, w i * 𝒸         (2 * d i) :=
    𝒯                 fun i hi => mul_nonneg (hw i hi) (𝔱                _)
  have hsq : (∑ i ∈ s, w i * 𝒸         (2 * d i)) ^ 2 ≤
      2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i) := by
    have heq : ∑ i ∈ s, w i * 𝒸         (2 * d i) =
        ∑ i ∈ s, 𝒸         (w i) * 𝒸         (w i * (2 * d i)) := by
      refine 𝒞                rfl fun i hi => ?_
      rw [𝔲             (hw i hi), ← mul_assoc, 𝔵                  (hw i hi)]
    rw [heq]
    have hcs := 𝔗                              s (fun i => 𝒸         (w i))
      (fun i => 𝒸         (w i * (2 * d i)))
    have hs1 : ∑ i ∈ s, (𝒸         (w i)) ^ 2 = ∑ i ∈ s, w i :=
      𝒞                rfl fun i hi => 𝔇            (hw i hi)
    have hs2 : ∑ i ∈ s, (𝒸         (w i * (2 * d i))) ^ 2 = 2 * ∑ i ∈ s, w i * d i := by
      rw [𝒻             ]
      refine 𝒞                rfl fun i hi => ?_
      rw [𝔇            (mul_nonneg (hw i hi) (by linarith [hd i hi]))]
      ring
    rw [hs1, hs2] at hcs
    linarith
  calc ∑ i ∈ s, w i * 𝒸         (2 * d i)
      = 𝒸         ((∑ i ∈ s, w i * 𝒸         (2 * d i)) ^ 2) := (𝓯            hsum_nonneg).symm
    _ ≤ 𝒸         (2 * (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i)) := 𝓦                 hsq

private lemma correlation_diff_le_sqrt_mutualInfo (N p c L : ℕ) (hN : 0 < N) (hp : p.Prime)
    (hc : 0 < c) (hL : (c + 1) * p ≤ L) :
    let X := liouvilleBlock L
    let Y : ℕ → Fin p := fun n => ⟨n % p, 𝒬          n hp.pos⟩
    let P := prob (Icc 1 N) (logWeight N) (fun n => (X n, Y n))
    |logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)) -
      logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
      𝒸         (2 * mutualInfo P) + 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) +
        3 * (p : ℝ) / (harmonic N : ℝ) := by
  intro X Y P
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  let F0 : ℕ → ℝ := fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)
  have hF0_bnd (n : ℕ) : |F0 n| ≤ (p : ℝ) := by
    dsimp [F0]
    by_cases hd : p ∣ n
    · simp only [hd, ↓reduceIte, abs_mul]
      rw [abs_of_pos hp_pos]
      have hli : |(liouville n : ℝ)| * |(liouville (n + c * p) : ℝ)| ≤ 1 :=
        mul_le_one₀ (liouville_abs_le_one _) (abs_nonneg _) (liouville_abs_le_one _)
      calc (p : ℝ) * (|(liouville n : ℝ)| * |(liouville (n + c * p) : ℝ)|)
          ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hli hp_pos.le
        _ = (p : ℝ) := mul_one _
    · simp [hd, hp_pos.le]
  have hshift_j (j : ℕ) (hj : j ∈ Icc 1 p) :
      |logExp N (fun n => F0 (n + j)) - logExp N F0| ≤ 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by
    have hjle : (j : ℝ) ≤ (p : ℝ) := by exact_mod_cast (𝒢.mp              hj).2
    have hsh := logExp_shift N j hN F0 (p : ℝ) hp_pos.le hF0_bnd
    calc |logExp N (fun n => F0 (n + j)) - logExp N F0|
        ≤ 3 * (p : ℝ) * (j : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (p : ℝ) * (p : ℝ) / (harmonic N : ℝ) := by gcongr
      _ = 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by ring
  let G : ℕ → ℝ := fun n => ∑ j ∈ Icc 1 p,
    (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ)
  have havg_j : |logExp N G - logExp N F0| ≤ 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) := by
    have hG_eq : logExp N G = (∑ j ∈ Icc 1 p, logExp N (fun n => F0 (n + j))) / (p : ℝ) := by
      unfold logExp
      simp_rw [G, 𝒻             ]
      rw [𝒱              , 𝒿             ]
      refine 𝒞                rfl fun j _ => ?_
      rw [div_eq_mul_inv, 𝒵             ]
      refine 𝒞                rfl fun n _ => ?_
      dsimp [F0]
      rw [show n + j + c * p = n + c * p + j by omega]
      split_ifs with h
      · field_simp [hp_pos.ne']
      · simp
    rw [hG_eq]
    have hdiff_eq : (∑ j ∈ Icc 1 p, logExp N (fun n => F0 (n + j))) / (p : ℝ) - logExp N F0 =
        (∑ j ∈ Icc 1 p, (logExp N (fun n => F0 (n + j)) - logExp N F0)) / (p : ℝ) := by
      rw [𝒪                     , 𝒷               , 𝓖           , nsmul_eq_mul]
      have hcard : p + 1 - 1 = p := by omega
      rw [hcard]
      field_simp [hp_pos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
    refine (𝒲                         _ _).trans ?_
    calc ∑ j ∈ Icc 1 p, |logExp N (fun n => F0 (n + j)) - logExp N F0|
        ≤ ∑ _ ∈ Icc 1 p, (3 * (p : ℝ) ^ 2 / (harmonic N : ℝ)) := 𝒦                 hshift_j
      _ = (p : ℝ) * (3 * (p : ℝ) ^ 2 / (harmonic N : ℝ)) := by
          rw [𝒷               , 𝓖           , nsmul_eq_mul]
          have hcard : p + 1 - 1 = p := by omega
          rw [hcard]
      _ = 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) * (p : ℝ) := by ring
  have hL1 : p ≤ L := le_trans (Nat.le_mul_of_pos_left p (by omega)) hL
  let idx1 (r : Fin p) : Fin L := ⟨p - r.1 - 1, by
    have hr : r.1 < p := r.2
    have hp1 : 1 ≤ p := hp.one_le
    omega⟩
  let idx2 (r : Fin p) : Fin L := ⟨p - r.1 + c * p - 1, by
    have hr : r.1 < p := r.2
    have h1 : p - r.1 ≤ p := 𝓥          p r.1
    have h2 : 1 ≤ p - r.1 := by omega
    have h3 : p + c * p = (c + 1) * p := by ring
    omega⟩
  let g (r : Fin p) (x : Fin L → Bool) : ℝ :=
    (if x (idx1 r) then 1 else -1) * (if x (idx2 r) then 1 else -1)
  have hg_abs (r : Fin p) (x : Fin L → Bool) : |g r x| ≤ 1 := by
    dsimp [g]
    rw [abs_mul]
    have h1 : |(if x (idx1 r) then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |(if x (idx2 r) then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
    exact mul_le_one₀ h1 (abs_nonneg _) h2
  have hg_match (n : ℕ) (r : Fin p) :
      g r (X n) = (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ) := by
    have hr : r.1 < p := r.2
    have h1 : n + (p - r.1 - 1) + 1 = n + (p - r.1) := by omega
    have h2 : n + (p - r.1 + c * p - 1) + 1 = n + (p - r.1) + c * p := by omega
    simp only [g, idx1, idx2, X, liouvilleBlock, h1, h2,
      liouville_bool_val (by omega : n + (p - r.1) ≠ 0),
      liouville_bool_val (by omega : n + (p - r.1) + c * p ≠ 0)]
  have hG_eq_g (n : ℕ) : G n = g (Y n) (X n) := by
    dsimp [G]
    let j0 : ℕ := p - (Y n).1
    have hj0_mem : j0 ∈ Icc 1 p := by
      have : (Y n).1 < p := (Y n).2
      exact 𝒢.mpr              ⟨by omega, by omega⟩
    have hj0_dvd : p ∣ n + j0 := by
      dsimp [j0, Y]
      have hmod : n % p < p := 𝒬          n hp.pos
      have heq : n + (p - n % p) = (n / p + 1) * p := by
        have hdm := 𝓘               n p
        have hsum : n = p * (n / p) + n % p := hdm.symm
        calc n + (p - n % p) = (p * (n / p) + n % p) + (p - n % p) := by
              conv_lhs => lhs; rw [hsum]
          _ = p * (n / p) + p := by omega
          _ = (n / p + 1) * p := by ring
      rw [heq]
      exact dvd_mul_left p (n / p + 1)
    have huniq (j : ℕ) (hj : j ∈ Icc 1 p) : p ∣ n + j ↔ j = j0 := by
      constructor
      · intro hdvd
        have hj1 : 1 ≤ j ∧ j ≤ p := 𝒢.mp              hj
        have hj01 : 1 ≤ j0 ∧ j0 ≤ p := 𝒢.mp              hj0_mem
        rcases le_total j j0 with h | h
        · have hd : p ∣ j0 - j := by
            have := 𝔍           hj0_dvd hdvd
            rwa [show n + j0 - (n + j) = j0 - j by omega] at this
          have hlt : j0 - j < p := by omega
          have hz := 𝓭                        hd hlt
          omega
        · have hd : p ∣ j - j0 := by
            have := 𝔍           hdvd hj0_dvd
            rwa [show n + j - (n + j0) = j - j0 by omega] at this
          have hlt : j - j0 < p := by omega
          have hz := 𝓭                        hd hlt
          omega
      · rintro rfl; exact hj0_dvd
    have hsum_single : ∑ j ∈ Icc 1 p,
        (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ) =
        (liouville (n + j0) * liouville (n + j0 + c * p) : ℝ) := by
      rw [← 𝔯                    (Icc 1 p) _ hj0_mem]
      rw [if_pos hj0_dvd, one_mul]
      have hzero : ∑ j ∈ (Icc 1 p).erase j0,
          (if p ∣ n + j then (1 : ℝ) else 0) * (liouville (n + j) * liouville (n + j + c * p) : ℝ) = 0 := by
        refine 𝓐                  fun j hj => ?_
        have hmem := 𝔦                       hj
        have hne := 𝔥                      hj
        rw [if_neg (fun hd => hne ((huniq j hmem).mp hd)), zero_mul]
      rw [hzero, add_zero]
    rw [hsum_single, hg_match n (Y n)]
  have hlogG_sum : logExp N G = ∑ r : Fin p, ∑ x : Fin L → Bool, P (x, r) * g r x := by
    unfold logExp
    simp_rw [hG_eq_g]
    have hpart : ∀ n ∈ Icc 1 N, logWeight N n * g (Y n) (X n) =
        ∑ r : Fin p, ∑ x : Fin L → Bool, if (X n, Y n) = (x, r) then logWeight N n * g r x else 0 := by
      intro n _
      rw [𝒱              ]
      have h1 : ∀ x : Fin L → Bool,
          (∑ r : Fin p, if (X n, Y n) = (x, r) then logWeight N n * g r x else 0) =
          if X n = x then logWeight N n * g (Y n) x else 0 := by
        intro x
        by_cases hx : X n = x
        · simp [hx, Prod.ext_iff]
        · simp [hx, Prod.ext_iff]
      simp_rw [h1]
      simp
    rw [𝒞                rfl hpart]
    rw [𝒱              ]
    refine 𝒞                rfl fun r _ => ?_
    rw [𝒱              ]
    refine 𝒞                rfl fun x _ => ?_
    dsimp [P]
    unfold prob
    rw [𝒽                , 𝒵             ]
    refine 𝒞                rfl fun n _ => ?_
    split_ifs <;> ring
  let p1 : (Fin L → Bool) → ℝ := fun x => ∑ r : Fin p, P (x, r)
  let p2 : Fin p → ℝ := fun r => ∑ x : Fin L → Bool, P (x, r)
  have hp0 : ∀ x, 0 ≤ P x := fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have hp1_sum : ∑ x, P x = 1 := sum_prob _ _ (sum_logWeight hN) _
  have hp2_nonneg (r : Fin p) : 0 ≤ p2 r := 𝒯                 fun x _ => hp0 (x, r)
  have hp2_sum : ∑ r : Fin p, p2 r = 1 := by
    dsimp [p2]; rw [𝒱              , ← 𝒩                    ]; exact hp1_sum
  have hp1_eq (x : Fin L → Bool) : p1 x = prob (Icc 1 N) (logWeight N) X x :=
    prob_marginal_fst (Icc 1 N) (logWeight N) X Y x
  have hlog_uncond (r : Fin p) :
      |∑ x : Fin L → Bool, p1 x * g r x -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
        3 * (p : ℝ) / (harmonic N : ℝ) := by
    have heq_exp : ∑ x : Fin L → Bool, p1 x * g r x =
        logExp N (fun n => (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ)) := by
      have h1 : logExp N (fun n => g r (X n)) = ∑ x : Fin L → Bool, p1 x * g r x := by
        unfold logExp
        have hpart : ∀ n ∈ Icc 1 N, logWeight N n * g r (X n) =
            ∑ x : Fin L → Bool, if X n = x then logWeight N n * g r x else 0 := fun n _ => by simp
        rw [𝒞                rfl hpart, 𝒱              ]
        refine 𝒞                rfl fun x _ => ?_
        rw [hp1_eq x]
        unfold prob
        rw [𝒽                , 𝒵             ]
        refine 𝒞                rfl fun n _ => ?_
        split_ifs <;> ring
      rw [← h1]
      unfold logExp
      refine 𝒞                rfl fun n _ => ?_
      dsimp only
      rw [hg_match n r]
    rw [heq_exp]
    have hf : ∀ n, |(liouville n * liouville (n + c * p) : ℝ)| ≤ 1 := fun n => by
      rw [abs_mul]
      exact mul_le_one₀ (liouville_abs_le_one _) (abs_nonneg _) (liouville_abs_le_one _)
    have hsh := logExp_shift N (p - r.1) hN (fun n => (liouville n * liouville (n + c * p) : ℝ)) 1
      zero_le_one hf
    have hle_p : ((p - r.1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast 𝓥          p r.1
    calc |logExp N (fun n => (liouville (n + (p - r.1)) * liouville (n + (p - r.1) + c * p) : ℝ)) -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))|
        = |logExp N (fun n => (liouville (n + (p - r.1)) * liouville ((n + (p - r.1)) + c * p) : ℝ)) -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| := by rfl
      _ ≤ 3 * 1 * ((p - r.1 : ℕ) : ℝ) / (harmonic N : ℝ) := hsh
      _ ≤ 3 * (p : ℝ) / (harmonic N : ℝ) := by
          rw [mul_one]
          gcongr
  have havg_uncond :
      |(∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x) -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤
        3 * (p : ℝ) / (harmonic N : ℝ) := by
    have heq : (∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x) -
        logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) =
        ∑ r : Fin p, p2 r * (∑ x : Fin L → Bool, p1 x * g r x -
          logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) := by
      have hsum2 : ∑ r : Fin p, p2 r * logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) =
          logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) := by
        rw [← 𝒵             , hp2_sum, one_mul]
      conv_lhs => rhs; rw [← hsum2]
      rw [← 𝒪                     ]
      refine 𝒞                rfl fun r _ => by ring
    rw [heq]
    refine (𝒲                         _ _).trans ?_
    calc ∑ r : Fin p, |p2 r * (∑ x : Fin L → Bool, p1 x * g r x -
            logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))|
        ≤ ∑ r : Fin p, p2 r * (3 * (p : ℝ) / (harmonic N : ℝ)) := by
          refine 𝒦                 fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (hp2_nonneg r)]
          exact mul_le_mul_of_nonneg_left (hlog_uncond r) (hp2_nonneg r)
      _ = 3 * (p : ℝ) / (harmonic N : ℝ) := by rw [← 𝒵             , hp2_sum, one_mul]
  let d (r : Fin p) : ℝ := klDiv (fun x => P (x, r) / p2 r) p1
  have hd_nonneg (r : Fin p) : 0 ≤ d r := by
    by_cases hr : p2 r = 0
    · have ha0 : ∀ x, P (x, r) = 0 := fun x =>
        le_antisymm (le_trans (𝒥                    (fun y _ => hp0 (y, r)) (𝒴               x)) hr.le)
          (hp0 (x, r))
      simp [d, klDiv, ha0]
    · have hrpos : 0 < p2 r := lt_of_le_of_ne (hp2_nonneg r) (Ne.symm hr)
      refine klDiv_nonneg (fun x => div_nonneg (hp0 (x, r)) hrpos.le)
        (fun x => 𝒯                 fun r' _ => hp0 (x, r'))
        (by rw [← 𝒿             ]; exact div_self hrpos.ne')
        (by dsimp [p1]; rw [← 𝒩                    ]; exact hp1_sum)
        (fun x hx => by
          have : P (x, r) ≤ p1 x := 𝒥                    (fun r' _ => hp0 (x, r')) (𝒴               r)
          have : P (x, r) = 0 := le_antisymm (this.trans hx.le) (hp0 (x, r))
          simp [this])
  have hpinsker_r (r : Fin p) :
      |(∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x| ≤
        p2 r * 𝒸         (2 * d r) := by
    by_cases hr : p2 r = 0
    · have ha0 : ∀ x, P (x, r) = 0 := fun x =>
        le_antisymm (le_trans (𝒥                    (fun y _ => hp0 (y, r)) (𝒴               x)) hr.le)
          (hp0 (x, r))
      simp [hr, ha0]
    · have hrpos : 0 < p2 r := lt_of_le_of_ne (hp2_nonneg r) (Ne.symm hr)
      have heq : (∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x =
          p2 r * ∑ x : Fin L → Bool, (P (x, r) / p2 r - p1 x) * g r x := by
        rw [𝒻             , 𝒻             , ← 𝒪                     ]
        refine 𝒞                rfl fun x _ => ?_
        field_simp [hrpos.ne']
      rw [heq, abs_mul, abs_of_pos hrpos]
      refine mul_le_mul_of_nonneg_left ?_ hrpos.le
      refine (𝒲                         _ _).trans ?_
      have htv : ∑ x : Fin L → Bool, |(P (x, r) / p2 r - p1 x) * g r x| ≤
          ∑ x : Fin L → Bool, |P (x, r) / p2 r - p1 x| := by
        refine 𝒦                 fun x _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_abs r x)
      refine htv.trans ?_
      exact pinsker_finite (fun x => div_nonneg (hp0 (x, r)) hrpos.le)
        (fun x => 𝒯                 fun r' _ => hp0 (x, r'))
        (by rw [← 𝒿             ]; exact div_self hrpos.ne')
        (by dsimp [p1]; rw [← 𝒩                    ]; exact hp1_sum)
        (fun x hx => by
          have : P (x, r) ≤ p1 x := 𝒥                    (fun r' _ => hp0 (x, r')) (𝒴               r)
          have : P (x, r) = 0 := le_antisymm (this.trans hx.le) (hp0 (x, r))
          simp [this])
  have hmi_diff :
      |logExp N G - ∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x| ≤
        𝒸         (2 * mutualInfo P) := by
    rw [hlogG_sum, ← 𝒪                     ]
    refine (𝒲                         _ _).trans ?_
    calc ∑ r : Fin p, |(∑ x : Fin L → Bool, P (x, r) * g r x) - p2 r * ∑ x : Fin L → Bool, p1 x * g r x|
        ≤ ∑ r : Fin p, p2 r * 𝒸         (2 * d r) := 𝒦                 fun r _ => hpinsker_r r
      _ ≤ 𝒸         (2 * (∑ r : Fin p, p2 r) * (∑ r : Fin p, p2 r * d r)) :=
          cauchy_schwarz_sqrt_weighted 𝓗           p2 d (fun r _ => hp2_nonneg r) (fun r _ => hd_nonneg r)
      _ = 𝒸         (2 * mutualInfo P) := by
          rw [hp2_sum, mul_one]
          congr 2
          exact klDiv_cond_eq_mutualInfo hp0
  have htri1 := abs_sub_le (logExp N F0) (logExp N G)
    (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
  have htri2 := abs_sub_le (logExp N G) (∑ r : Fin p, p2 r * ∑ x : Fin L → Bool, p1 x * g r x)
    (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
  rw [abs_sub_comm (logExp N F0) (logExp N G)] at htri1
  change |logExp N F0 - logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))| ≤ _
  linarith

private def scaleStep (t : ℕ) : ℕ := 2 * Nat.log 2 (t + 4) + 3

private def scaleSeq (M0 : ℕ) : ℕ → ℕ
  | 0 => M0
  | t + 1 => scaleSeq M0 t + scaleStep t

private lemma scaleSeq_ge (M0 t : ℕ) : M0 ≤ scaleSeq M0 t := by
  induction t with
  | zero => exact le_refl _
  | succ t ih => exact ih.trans (𝔃                _ _)

private lemma scaleSeq_le (M0 t : ℕ) :
    scaleSeq M0 t ≤ (M0 + 4) * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
  have hbound : ∀ k : ℕ, scaleSeq M0 k ≤ M0 + k * (2 * Nat.log 2 (k + 4) + 3) := by
    intro k
    induction k with
    | zero => simp [scaleSeq]
    | succ k ih =>
      have h2 : Nat.log 2 (k + 4) ≤ Nat.log 2 (k + 1 + 4) := Nat.log_mono_right (by omega)
      calc scaleSeq M0 (k + 1)
          = scaleSeq M0 k + scaleStep k := rfl
        _ ≤ M0 + k * (2 * Nat.log 2 (k + 4) + 3) + (2 * Nat.log 2 (k + 4) + 3) := by
            dsimp [scaleStep]; omega
        _ = M0 + (k + 1) * (2 * Nat.log 2 (k + 4) + 3) := by ring
        _ ≤ M0 + (k + 1) * (2 * Nat.log 2 (k + 1 + 4) + 3) := by gcongr
  have hbound_t := hbound t
  have hlog2 : 2 ≤ Nat.log 2 (t + 4) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    omega
  have h3 : 2 * Nat.log 2 (t + 4) + 3 ≤ 4 * (Nat.log 2 (t + 4) + 1) := by omega
  have h4 : M0 ≤ M0 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
    have : 1 ≤ (t + 1) * (Nat.log 2 (t + 4) + 1) := 𝓍           (by omega) (by omega)
    nlinarith
  have h5 : t * (2 * Nat.log 2 (t + 4) + 3) ≤ 4 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by
    calc t * (2 * Nat.log 2 (t + 4) + 3)
        ≤ (t + 1) * (2 * Nat.log 2 (t + 4) + 3) := 𝓢                    _ (by omega)
      _ ≤ (t + 1) * (4 * (Nat.log 2 (t + 4) + 1)) := 𝓣                   _ h3
      _ = 4 * (t + 1) * (Nat.log 2 (t + 4) + 1) := by ring
  nlinarith

private lemma sum_inv_two_pow_scaleStep_le (T : ℕ) :
    ∑ t ∈ range T, ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ 1 / 6 := by
  have hterm (t : ℕ) : ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) := by
    have hlt : t + 4 < 2 ^ (Nat.log 2 (t + 4) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (t + 4)
    have hpow : 2 * (t + 4) ^ 2 ≤ 2 ^ scaleStep t := by
      have h1 : t + 4 ≤ 2 * 2 ^ Nat.log 2 (t + 4) := by
        rw [pow_succ, mul_comm] at hlt
        omega
      have h2 : (t + 4) ^ 2 ≤ (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 = 4 * 2 ^ (2 * Nat.log 2 (t + 4)) := by ring
      have h4 : 2 * (2 * 2 ^ Nat.log 2 (t + 4)) ^ 2 = 2 ^ (2 * Nat.log 2 (t + 4) + 3) := by
        rw [h3, show 2 * (4 * 2 ^ (2 * Nat.log 2 (t + 4))) = 2 ^ 3 * 2 ^ (2 * Nat.log 2 (t + 4)) by ring,
            ← pow_add, add_comm 3]
      dsimp [scaleStep]
      omega
    have hle1 : ((2 ^ scaleStep t : ℕ) : ℝ)⁻¹ ≤ (2 * ((t + 4 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hpos : (0 : ℝ) < 2 * ((t + 4 : ℕ) : ℝ) ^ 2 := by positivity
      exact inv_anti₀ hpos (by exact_mod_cast hpow)
    have hle2 : (2 * ((t + 4 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (1 / 2 : ℝ) * (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) := by
      have h1 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < (t : ℝ) + 4 := by positivity
      push_cast
      rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
      have hid : 1 / 2 * (1 / ((t : ℝ) + 3) - 1 / ((t : ℝ) + 4)) =
          1 / (2 * ((t : ℝ) + 3) * ((t : ℝ) + 4)) := by
        field_simp
        ring
      rw [hid, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith
    exact hle1.trans hle2
  refine (𝒦                 fun t _ => hterm t).trans ?_
  rw [← 𝒻             ]
  have htel : ∑ t ∈ range T, (((t + 3 : ℕ) : ℝ)⁻¹ - ((t + 4 : ℕ) : ℝ)⁻¹) =
      (3 : ℝ)⁻¹ - ((T + 3 : ℕ) : ℝ)⁻¹ := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [𝓮                    , ih]
      push_cast
      ring
  rw [htel]
  have : (0 : ℝ) ≤ ((T + 3 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private lemma sum_inv_scaleSeq_unbounded (M0 : ℕ) (B : ℝ) :
    ∃ T : ℕ, 0 < T ∧ B ≤ ∑ t ∈ range T, (scaleSeq M0 t : ℝ)⁻¹ := by
  have hharm : Tendsto (fun R : ℕ => (harmonic R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
    exact 𝓰.comp                      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let C : ℝ := 2 * ((M0 + 4 : ℕ) : ℝ)
  have hC : 0 < C := by positivity
  have htarget : ∃ R : ℕ, 1 ≤ R ∧ B * C + 4 ≤ (harmonic (R + 4) : ℝ) := by
    have hev := (hharm.comp (tendsto_add_atTop_nat 4)).eventually (eventually_ge_atTop (B * C + 4))
    obtain ⟨R, hR⟩ := (hev.and (eventually_ge_atTop 1)).exists
    exact ⟨R, hR.2, hR.1⟩
  obtain ⟨R, hR1, hRharm⟩ := htarget
  refine ⟨2 ^ (R + 1), by positivity, ?_⟩
  have hstep_mono : ∀ t : ℕ, 1 ≤ t → scaleSeq M0 1 ≤ scaleSeq M0 t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; exact le_refl _
      · exact (ih (by omega)).trans (𝔃                _ _)
  have hblock (k : ℕ) (hk : 1 ≤ k) :
      (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ ≤
        ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ := by
    have hterm (t : ℕ) (ht : t ∈ Ico (2 ^ k) (2 ^ (k + 1))) :
        (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ ≤ (scaleSeq M0 t : ℝ)⁻¹ := by
      have ht_ge : 2 ^ k ≤ t := (𝓙.mp              ht).1
      have ht_lt : t < 2 ^ (k + 1) := (𝓙.mp              ht).2
      have hpos : 0 < scaleSeq M0 t := by
        have hstep1 : 1 ≤ scaleSeq M0 1 := by
          rw [scaleSeq, scaleStep]
          omega
        have ht1 : 1 ≤ t := by
          have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.le_trans hstep1 (hstep_mono t ht1)
      have hlog_le : Nat.log 2 (t + 4) ≤ k + 3 := by
        refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) ?_)
        have h1 : (4 : ℕ) < 2 ^ (k + 2) := by
          have : 2 ^ 3 ≤ 2 ^ (k + 2) := 𝒶                    (by norm_num) (by omega)
          omega
        have h2 : t + 4 < 2 ^ (k + 1) + 2 ^ (k + 2) := by omega
        have h3 : 2 ^ (k + 1) ≤ 2 ^ (k + 3) := 𝒶                    (by norm_num) (by omega)
        have h4 : 2 ^ (k + 2) ≤ 2 ^ (k + 3) := 𝒶                    (by norm_num) (by omega)
        rw [pow_succ, mul_comm]
        linarith
      have hle_nat : scaleSeq M0 t ≤ (M0 + 4) * 2 ^ (k + 1) * (k + 4) := by
        have h1 : t + 1 ≤ 2 ^ (k + 1) := by omega
        have h2 : Nat.log 2 (t + 4) + 1 ≤ k + 4 := by omega
        calc scaleSeq M0 t
            ≤ (M0 + 4) * (t + 1) * (Nat.log 2 (t + 4) + 1) := scaleSeq_le M0 t
          _ ≤ (M0 + 4) * 2 ^ (k + 1) * (Nat.log 2 (t + 4) + 1) := by gcongr
          _ ≤ (M0 + 4) * 2 ^ (k + 1) * (k + 4) := by gcongr
      exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle_nat)
    calc (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹
        = (2 ^ k : ℝ) * (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ := by
          push_cast
          rw [pow_succ]
          have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
          have h2 : ((M0 + 4 : ℕ) : ℝ) ≠ 0 := by positivity
          have h3 : ((k + 4 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2, h3]
      _ = ∑ _ ∈ Ico (2 ^ k) (2 ^ (k + 1)), (((M0 + 4) * 2 ^ (k + 1) * (k + 4) : ℕ) : ℝ)⁻¹ := by
          rw [𝒷               , Nat.card_Ico, nsmul_eq_mul]
          congr 1
          have hle : 2 ^ k ≤ 2 ^ (k + 1) := 𝒶                    (by norm_num) (by omega)
          have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
          rw [hsub]
          push_cast
          rfl
      _ ≤ ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ := 𝒦                 hterm
  have hsum_blocks : ∑ k ∈ Icc 1 R, ∑ t ∈ Ico (2 ^ k) (2 ^ (k + 1)), (scaleSeq M0 t : ℝ)⁻¹ ≤
      ∑ t ∈ range (2 ^ (R + 1)), (scaleSeq M0 t : ℝ)⁻¹ := by
    have hdisj : (Icc 1 R : Set ℕ).PairwiseDisjoint (fun k => Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro k1 _ k2 _ hne
      dsimp [Function.onFun]
      rw [𝓃                   ]
      intro t ht1 ht2
      simp only [𝓙             ] at ht1 ht2
      rcases lt_or_gt_of_ne hne with h | h
      · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := 𝒶                    (by norm_num) (by omega)
        omega
      · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := 𝒶                    (by norm_num) (by omega)
        omega
    rw [← 𝔚                  hdisj]
    refine 𝓜                                     ?_ fun _ _ _ => by positivity
    intro t ht
    simp only [𝔫                 , 𝒢             , 𝓙             , 𝓌               ] at ht ⊢
    obtain ⟨k, ⟨_, hkR⟩, _, htk⟩ := ht
    exact htk.trans_le (𝒶                    (by norm_num) (by omega))
  have hharm_sub : (harmonic (R + 4) : ℝ) - 4 ≤ ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
    have h1 : (harmonic (R + 4) : ℝ) = ∑ j ∈ (Icc 1 (R + 4) : Finset ℕ), (j : ℝ)⁻¹ :=
      harmonic_eq_sum_Icc (R + 4)
    have hsplit : (Icc 1 (R + 4) : Finset ℕ) = (Icc 1 4 : Finset ℕ) ∪ (Icc 5 (R + 4) : Finset ℕ) := by
      ext j; simp only [𝒢             , 𝓒               ]; omega
    have hdisj : Disjoint (Icc 1 4 : Finset ℕ) (Icc 5 (R + 4) : Finset ℕ) := by
      rw [𝓃                   ]; intro j h1 h2; simp only [𝒢             ] at h1 h2; omega
    have h4 : ∑ j ∈ (Icc 1 4 : Finset ℕ), (j : ℝ)⁻¹ ≤ 4 := by
      simpa using sum_inv_Icc_le 1 4 (le_refl 1)
    have hshift : ∑ j ∈ (Icc 5 (R + 4) : Finset ℕ), (j : ℝ)⁻¹ = ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
      refine 𝓊              (fun j _ => j - 4) ?_ ?_ ?_ ?_
      · intro j hj; simp only [𝒢             ] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [𝒢             ] at hj1 hj2; omega
      · intro k hk
        simp only [𝒢             ] at hk ⊢
        exact ⟨k + 4, ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [𝒢             ] at hj; congr 2; omega
    rw [h1, hsplit, 𝓋                hdisj, hshift] at *
    linarith
  have hcombine : B ≤ ∑ k ∈ Icc 1 R, (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ := by
    have heq : ∑ k ∈ Icc 1 R, (2 * ((M0 + 4 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))⁻¹ =
        C⁻¹ * ∑ k ∈ Icc 1 R, ((k + 4 : ℕ) : ℝ)⁻¹ := by
      rw [𝒻             ]
      refine 𝒞                rfl fun k _ => ?_
      dsimp [C]
      rw [mul_inv]
    rw [heq, ← div_eq_inv_mul, le_div_iff₀ hC]
    linarith
  exact hcombine.trans ((𝒦                 fun k hk => hblock k (𝒢.mp              hk).1).trans hsum_blocks)

private lemma dyadicPrimes_pairwise_coprime (m : ℕ) :
    (dyadicPrimes m).toList.Pairwise 𝓻           := by
  have hnodup : (dyadicPrimes m).toList.Nodup := 𝔤                   _
  refine hnodup.pairwise_of_forall_ne fun p hp q hq hne => ?_
  have hp_prime : p.Prime := (𝒹.mp                 ((𝓑                ).mp hp)).2
  have hq_prime : q.Prime := (𝒹.mp                 ((𝓑                ).mp hq)).2
  exact (Nat.coprime_primes hp_prime hq_prime).mpr hne

private lemma dyadicPrimes_pos {m p : ℕ} (hp : p ∈ dyadicPrimes m) : 0 < p :=
  (𝒹.mp                 hp).2.pos

private lemma entropy_le_block_mul_log2 (N L : ℕ) (hN : 0 < N) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) ≤ (L : ℝ) * 𝒜        2 := by
  have h0 : ∀ x, 0 ≤ prob (Icc 1 N) (logWeight N) (liouvilleBlock L) x :=
    fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x
  have h1 : ∑ x, prob (Icc 1 N) (logWeight N) (liouvilleBlock L) x = 1 :=
    sum_prob _ _ (sum_logWeight hN) _
  have hle := entropy_le_log_card h0 h1
  have hcard : 𝒳            (Fin L → Bool) = 2 ^ L := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, 𝓆           ] at hle
  exact hle

private lemma block_entropy_div_le_log2 (N L : ℕ) (hN : 0 < N) (hL : 0 < L) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) / (L : ℝ) ≤ 𝒜        2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [div_le_iff₀ hL_pos, mul_comm (𝒜        2) (L : ℝ)]
  exact entropy_le_block_mul_log2 N L hN

private lemma block_entropy_div_nonneg (N L : ℕ) (hN : 0 < N) :
    0 ≤ entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L)) / (L : ℝ) :=
  div_nonneg (entropy_nonneg
    (fun x => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x)
    (fun x => prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x))
    (by positivity)

private lemma sum_range_sub_rev (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ 𝔛            T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih => rw [𝓮                    , ih]; ring

private lemma entropy_liouvilleBlock_congr (N L1 L2 : ℕ) (hL : L1 = L2) :
    entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L1)) =
      entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock L2)) := by
  subst hL
  rfl

private lemma condEntropy_prod_unit {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (hN : 0 < N) (Z : ℕ → α) :
    condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
    entropy (prob (Icc 1 N) (logWeight N) Z) := by
  unfold condEntropy
  have hm2 : (fun b : Unit => ∑ a : α,
      prob (Icc 1 N) (logWeight N) (fun n => (Z n, ())) (a, b)) = fun _ => 1 := by
    ext b
    rw [prob_marginal_snd]
    unfold prob
    have hfilt : (Icc 1 N).filter (fun _ => () = b) = Icc 1 N := by ext n; simp
    rw [hfilt, sum_logWeight hN]
  have hent0 : entropy (fun _ : Unit => (1 : ℝ)) = 0 := by unfold entropy; simp
  have h1 : entropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) Z) := by
    have heq : prob (Icc 1 N) (logWeight N) Z =
        fun x => prob (Icc 1 N) (logWeight N) (fun n => (Z n, ())) (x, ()) := by
      ext x; unfold prob; congr 1; ext n; simp [Prod.ext_iff]
    rw [heq]
    exact (entropy_equiv (Equiv.prodPUnit α).symm _).symm
  rw [hm2, hent0, sub_zero, h1]

private lemma dyadic_scale_avgMI_le (N m C K : ℕ) (hN : 0 < N) (hm : 28 ≤ m) (hC : 0 < C) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 < δ)
    (huc_cond : ∀ p q : (Fin (C * 2 ^ (m + 2)) → Bool) × Fin ((dyadicPrimes m).toList.prod) → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b, ∑ a, p (a, b) ≤ 1) → (∀ b, ∑ a, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ 3 * ((K * (C * 2 ^ (m + 2)) : ℕ) : ℝ) / (harmonic N : ℝ)) →
      |condEntropy p - condEntropy q| ≤ δ / (8 * (K : ℝ)))
    (huc_entQ : ∀ p q : Fin ((dyadicPrimes m).toList.prod) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ 6 * ((dyadicPrimes m).toList.prod : ℝ) / (harmonic N : ℝ)) →
      |entropy p - entropy q| ≤ δ / 8)
    (huc_entX : ∀ p q : (Fin (C * 2 ^ (m + 2)) → Bool) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ 3 * ((K * (C * 2 ^ (m + 2)) : ℕ) : ℝ) / (harmonic N : ℝ)) →
      |entropy p - entropy q| ≤ δ / 8) :
    (∑ p ∈ dyadicPrimes m, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m + 2)) n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes m).card : ℝ) ≤
    ((40 : ℝ) / 3 * (C : ℝ)) * (m : ℝ) *
      (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m + 2)))) / ((C * 2 ^ (m + 2) : ℕ) : ℝ) -
        entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (K * (C * 2 ^ (m + 2))))) /
          ((K * (C * 2 ^ (m + 2) : ℕ) : ℕ) : ℝ)) +
    ((m + 2 : ℕ) : ℝ) * 𝒜        2 / (K : ℝ) + 3 * δ / 8 := by
  let P := dyadicPrimes m
  let L := C * 2 ^ (m + 2)
  let Q := P.toList.prod
  let C' : ℝ := (40 : ℝ) / 3 * (C : ℝ)
  have hL_pos : 0 < L := by positivity
  have hQ_pos : 0 < Q := 𝓉             fun p hp => dyadicPrimes_pos (𝓑.mp                 hp)
  have hP_ne : P.Nonempty := dyadicPrimes_nonempty m
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := 𝓳.mpr            (𝓨.mpr               hP_ne)
  have hP_ge1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast 𝓨.mpr               hP_ne
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  let X_L := liouvilleBlock L
  let X_KL := liouvilleBlock (K * L)
  let Y_Q : ℕ → Fin Q := fun n => ⟨n % Q, 𝒬          n hQ_pos⟩
  let ps := P.toList
  have hps_pos : ∀ p ∈ ps, 0 < p := fun p hp => dyadicPrimes_pos (𝓑.mp                 hp)
  have hps_cop : ps.Pairwise 𝓻           := dyadicPrimes_pairwise_coprime m
  have hlogQ_eq : 𝒜        (Q : ℝ) = ∑ p ∈ P, 𝒜        (p : ℝ) := by
    have hQprod : (Q : ℝ) = ∏ p ∈ P, (p : ℝ) := by
      dsimp [Q]
      rw [← 𝔞                      P (fun p => (p : ℝ))]
      simp only [Nat.cast_list_prod]
    rw [hQprod, 𝔷            ]
    intro p hp
    exact_mod_cast (dyadicPrimes_pos hp).ne'
  have hmi_p_le (p : ℕ) (hp_mem : p ∈ P) :
      (if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) ≤
      𝒜        (p : ℝ) -
        if hp : 0 < p then
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, 𝒬          n hp⟩ : Fin p), X_L n))) else 0 := by
    have hp_pos : 0 < p := dyadicPrimes_pos hp_mem
    rw [dif_pos hp_pos, dif_pos hp_pos, mutualInfo_eq_sub_condEntropy_swap]
    have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
    have hent := entropy_le_log_card
      (fun r => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN)
        (fun n => (⟨n % p, 𝒬          n hp_pos⟩ : Fin p)) r)
      (sum_prob _ _ (sum_logWeight hN) _)
    rw [𝓀               ] at hent
    linarith
  have hsub_Q := condEntropy_mod_prod_le N hN X_L ps hps_cop hps_pos
  have hsum_mi_le :
      (∑ p ∈ P, if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) ≤
      (𝒜        (Q : ℝ) - entropy (prob (Icc 1 N) (logWeight N) Y_Q)) +
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
    have h1 : (∑ p ∈ P, if hp : 0 < p then
          mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) ≤
        ∑ p ∈ P, (𝒜        (p : ℝ) -
          if hp : 0 < p then
            condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, 𝒬          n hp⟩ : Fin p), X_L n))) else 0) :=
      𝒦                 fun p hp => hmi_p_le p hp
    rw [𝒪                     , ← hlogQ_eq] at h1
    have hsub_Q' : condEntropy (prob (Icc 1 N) (logWeight N)
        (fun n => ((⟨n % ps.prod, 𝒬          n (𝓉             hps_pos)⟩ : Fin ps.prod), X_L n))) ≤
        ∑ p ∈ P, if hp : 0 < p then
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => ((⟨n % p, 𝒬          n hp⟩ : Fin p), X_L n))) else 0 := by
      rw [← 𝔘                     P]
      exact hsub_Q
    have hmiQ_eq :
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) =
        entropy (prob (Icc 1 N) (logWeight N) Y_Q) -
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y_Q n, X_L n))) :=
      mutualInfo_eq_sub_condEntropy_swap _ _ X_L Y_Q
    have hYQ_eq : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Y_Q n, X_L n))) =
        condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => ((⟨n % ps.prod, 𝒬          n (𝓉             hps_pos)⟩ : Fin ps.prod), X_L n))) := rfl
    linarith
  have hQ_ent_close : |entropy (prob (Icc 1 N) (logWeight N) Y_Q) - 𝒜        (Q : ℝ)| ≤ δ / 8 := by
    have hlogQ_ent : 𝒜        (Q : ℝ) = entropy (fun _ : Fin Q => (Q : ℝ)⁻¹) := by
      unfold entropy
      rw [𝒷               , 𝓅               , 𝓀               , nsmul_eq_mul, 𝒰             , 𝕀           ]
      have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
      field_simp [hQne]
    rw [hlogQ_ent]
    refine huc_entQ (prob (Icc 1 N) (logWeight N) Y_Q) (fun _ : Fin Q => (Q : ℝ)⁻¹)
      (fun r => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ r,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r⟩)
      (fun _ => ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hQ_pos)⟩)
      (fun r => prob_mod_close N Q hN hQ_pos r)
  have hKL_sub := condEntropy_liouvilleBlock_mul_le N K L hN Y_Q
  have hKL_shift (j : Fin K) :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + j.1 * L), Y_Q n))) ≤
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / (8 * (K : ℝ)) := by
    let s := j.1 * L
    let e_s : Fin Q ≃ Fin Q :=
      { toFun := fun r => ⟨(r.1 + s) % Q, 𝒬          _ hQ_pos⟩
        invFun := fun r => ⟨(r.1 + (Q - s % Q)) % Q, 𝒬          _ hQ_pos⟩
        left_inv := fun r => by
          ext
          dsimp
          rw [𝓎          , 𝓺          , ← 𝓎          , add_assoc]
          have hdiv := 𝓘               s Q
          have hlt : s % Q < Q := 𝒬          s hQ_pos
          have heq : s + (Q - s % Q) = (s / Q + 1) * Q := by
            calc s + (Q - s % Q) = (Q * (s / Q) + s % Q) + (Q - s % Q) := by
                  conv_lhs => lhs; rw [← hdiv]
              _ = Q * (s / Q) + Q := by omega
              _ = (s / Q + 1) * Q := by ring
          rw [heq, 𝓫                         , 𝓓                r.2]
        right_inv := fun r => by
          ext
          dsimp
          rw [𝓎          , 𝓺          , ← 𝓎          , add_assoc]
          have hdiv := 𝓘               s Q
          have hlt : s % Q < Q := 𝒬          s hQ_pos
          have heq : (Q - s % Q) + s = (s / Q + 1) * Q := by
            calc (Q - s % Q) + s = (Q - s % Q) + (Q * (s / Q) + s % Q) := by
                  conv_lhs => rhs; rw [← hdiv]
              _ = Q * (s / Q) + Q := by omega
              _ = (s / Q + 1) * Q := by ring
          rw [heq, 𝓫                         , 𝓓                r.2] }
    have heq_s : (fun n => (X_L (n + s), e_s (Y_Q n))) = fun n => (X_L (n + s), Y_Q (n + s)) := by
      funext n
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp [e_s, Y_Q]
      rw [𝓎          , 𝓺          , ← 𝓎          ]
    have hce_eq : condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q n))) =
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q (n + s)))) := by
      rw [← condEntropy_equiv_snd _ _ _ _ e_s, heq_s]
    rw [hce_eq]
    have hs_le : (s : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
      dsimp [s]
      exact_mod_cast 𝓢                    L j.2.le
    have hclose := huc_cond
      (prob (Icc 1 N) (logWeight N) (fun n => (X_L (n + s), Y_Q (n + s))))
      (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n)))
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun r => by
        rw [prob_marginal_snd]
        exact prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r)
      (fun r => by
        rw [prob_marginal_snd]
        exact prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ r)
      (fun xr => by
        have hsh := prob_shift_close N s hN (fun n => (X_L n, Y_Q n)) xr
        have h1 : 3 * (s : ℝ) / (harmonic N : ℝ) ≤ 3 * ((K * L : ℕ) : ℝ) / (harmonic N : ℝ) := by gcongr
        exact hsh.trans h1)
    linarith [le_of_abs_le hclose]
  have hmi_KL := mutualInfo_le_entropy_snd N hN X_KL Y_Q
  have hYQ_bnd : entropy (prob (Icc 1 N) (logWeight N) Y_Q) ≤ 𝒜        (Q : ℝ) := by
    have : Nonempty (Fin Q) := ⟨⟨0, hQ_pos⟩⟩
    have h := entropy_le_log_card
      (fun r => prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) Y_Q r)
      (sum_prob _ _ (sum_logWeight hN) Y_Q)
    rwa [𝓀               ] at h
  have hmi_KL_unfold :
      entropy (prob (Icc 1 N) (logWeight N) X_KL) -
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n))) ≤ 𝒜        (Q : ℝ) := by
    have hm1 : (fun a => ∑ b, prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n)) (a, b)) =
        prob (Icc 1 N) (logWeight N) X_KL := by
      ext a; exact prob_marginal_fst _ _ _ _ a
    unfold mutualInfo at hmi_KL
    unfold condEntropy
    rw [hm1] at hmi_KL
    linarith
  have hsum_KL_bnd :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, Y_Q n))) ≤
      (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / 8 := by
    refine hKL_sub.trans ?_
    calc ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N)
          (fun n => (liouvilleBlock L (n + j.1 * L), Y_Q n)))
        ≤ ∑ _ : Fin K, (condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) +
            δ / (8 * (K : ℝ))) := 𝒦                 fun j _ => hKL_shift j
      _ = (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) +
            (K : ℝ) * (δ / (8 * (K : ℝ))) := by
          rw [𝒷               , 𝓅               , 𝓀               , nsmul_eq_mul]; ring
      _ = (K : ℝ) * condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) + δ / 8 := by
          field_simp [hK_pos_r.ne']
  let diff_h := entropy (prob (Icc 1 N) (logWeight N) X_L) / (L : ℝ) -
    entropy (prob (Icc 1 N) (logWeight N) X_KL) / ((K * L : ℕ) : ℝ)
  have hmiQ_le :
      mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) ≤
      (L : ℝ) * diff_h + 𝒜        (Q : ℝ) / (K : ℝ) + δ / (8 * (K : ℝ)) := by
    have hm1 : (fun a => ∑ b, prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n)) (a, b)) =
        prob (Icc 1 N) (logWeight N) X_L := by
      ext a; exact prob_marginal_fst _ _ _ _ a
    have hmi_eq : mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) =
        entropy (prob (Icc 1 N) (logWeight N) X_L) -
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
      unfold mutualInfo condEntropy; rw [hm1]; ring
    have hdiv_K : entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) -
        𝒜        (Q : ℝ) / (K : ℝ) - δ / (8 * (K : ℝ)) ≤
        condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
      have h1 : (entropy (prob (Icc 1 N) (logWeight N) X_KL) - 𝒜        (Q : ℝ) - δ / 8) / (K : ℝ) ≤
          condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, Y_Q n))) := by
        rw [div_le_iff₀ hK_pos_r]
        linarith
      have heq : (entropy (prob (Icc 1 N) (logWeight N) X_KL) - 𝒜        (Q : ℝ) - δ / 8) / (K : ℝ) =
          entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) -
            𝒜        (Q : ℝ) / (K : ℝ) - δ / (8 * (K : ℝ)) := by
        field_simp [hK_pos_r.ne']
      linarith
    have hmul_eq : (L : ℝ) * diff_h = entropy (prob (Icc 1 N) (logWeight N) X_L) -
        entropy (prob (Icc 1 N) (logWeight N) X_KL) / (K : ℝ) := by
      dsimp [diff_h]
      push_cast
      field_simp [hL_pos_r.ne', hK_pos_r.ne']
    rw [hmi_eq, hmul_eq]
    linarith
  have hKL_sub_unit := condEntropy_liouvilleBlock_mul_le N K L hN (fun _ => ())
  have hunit_eq (Z : ℕ → Fin L → Bool) :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (Z n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) Z) :=
    condEntropy_prod_unit N hN Z
  have hKL_unit_eq :
      condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (X_KL n, ()))) =
      entropy (prob (Icc 1 N) (logWeight N) X_KL) :=
    condEntropy_prod_unit N hN X_KL
  have hX_shift (j : Fin K) :
      entropy (prob (Icc 1 N) (logWeight N) (fun n => liouvilleBlock L (n + j.1 * L))) ≤
      entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8 := by
    let s := j.1 * L
    have hs_le : (s : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
      dsimp [s]; exact_mod_cast 𝓢                    L j.2.le
    have hclose := huc_entX
      (prob (Icc 1 N) (logWeight N) (fun n => X_L (n + s)))
      (prob (Icc 1 N) (logWeight N) X_L)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => ⟨prob_nonneg _ _ (fun _ _ => logWeight_nonneg hN) _ x,
        prob_le_one _ _ (fun _ _ => logWeight_nonneg hN) (sum_logWeight hN) _ x⟩)
      (fun x => by
        have hsh := prob_shift_close N s hN X_L x
        have h1 : 3 * (s : ℝ) / (harmonic N : ℝ) ≤ 3 * ((K * L : ℕ) : ℝ) / (harmonic N : ℝ) := by gcongr
        exact hsh.trans h1)
    linarith [le_of_abs_le hclose]
  have hKL_sub_uncond :
      entropy (prob (Icc 1 N) (logWeight N) X_KL) ≤
      (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := by
    rw [← hKL_unit_eq]
    refine hKL_sub_unit.trans ?_
    calc ∑ j : Fin K, condEntropy (prob (Icc 1 N) (logWeight N) (fun n => (liouvilleBlock L (n + j.1 * L), ())))
        = ∑ j : Fin K, entropy (prob (Icc 1 N) (logWeight N) (fun n => liouvilleBlock L (n + j.1 * L))) := by
          refine 𝒞                rfl fun j _ => hunit_eq _
      _ ≤ ∑ _ : Fin K, (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) :=
          𝒦                 fun j _ => hX_shift j
      _ = (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := by
          rw [𝒷               , 𝓅               , 𝓀               , nsmul_eq_mul]
  have hdiff_lower : -(δ / (8 * (L : ℝ))) ≤ diff_h := by
    have hdiv : entropy (prob (Icc 1 N) (logWeight N) X_KL) / ((K * L : ℕ) : ℝ) ≤
        (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) := by
      push_cast
      rw [div_le_iff₀ (mul_pos hK_pos_r hL_pos_r)]
      calc entropy (prob (Icc 1 N) (logWeight N) X_KL)
          ≤ (K : ℝ) * (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) := hKL_sub_uncond
        _ = (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) * ((K : ℝ) * (L : ℝ)) := by
            field_simp [hL_pos_r.ne']
    dsimp [diff_h]
    have hsplit : (entropy (prob (Icc 1 N) (logWeight N) X_L) + δ / 8) / (L : ℝ) =
        entropy (prob (Icc 1 N) (logWeight N) X_L) / (L : ℝ) + δ / (8 * (L : ℝ)) := by ring
    linarith
  have hL_ratio : (L : ℝ) / (P.card : ℝ) ≤ C' * (m : ℝ) := by
    have hcheb := dyadicPrimes_card_lower m hm
    have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) * (m : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 * m)
    have hcard_ge : (3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ) ≤ (P.card : ℝ) := by
      have h1 : (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((2 : ℝ) * (m : ℝ)) ≤
          (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) := by gcongr
      calc (3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ)
          = (3 / 10 : ℝ) * (2 ^ (m + 1) : ℝ) / ((2 : ℝ) * (m : ℝ)) := by ring
        _ ≤ (P.card : ℝ) := h1.trans hcheb
    have hL_eq : (L : ℝ) = (C : ℝ) * 2 * (2 ^ (m + 1) : ℝ) := by
      dsimp [L]
      push_cast
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [div_le_iff₀ hP_pos, hL_eq]
    calc (C : ℝ) * 2 * (2 ^ (m + 1) : ℝ)
        = C' * (m : ℝ) * ((3 / 20 : ℝ) * (2 ^ (m + 1) : ℝ) / (m : ℝ)) := by
          dsimp [C']
          field_simp [hm_pos.ne']
          ring
      _ ≤ C' * (m : ℝ) * (P.card : ℝ) := by gcongr
  have hlogQ_div_P : 𝒜        (Q : ℝ) / (P.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * 𝒜        2 := by
    rw [div_le_iff₀ hP_pos, hlogQ_eq]
    calc ∑ p ∈ P, 𝒜        (p : ℝ)
        ≤ ∑ _ ∈ P, ((m + 2 : ℕ) : ℝ) * 𝒜        2 := by
          refine 𝒦                 fun p hp => ?_
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
            exact_mod_cast (𝔁.mp              (𝒹.mp                 hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast dyadicPrimes_pos hp
          calc 𝒜        (p : ℝ)
              ≤ 𝒜        ((2 : ℝ) ^ (m + 2)) := 𝔾               hp_pos hp_le
            _ = ((m + 2 : ℕ) : ℝ) * 𝒜        2 := by rw [𝓆           ]
      _ = ((m + 2 : ℕ) : ℝ) * 𝒜        2 * (P.card : ℝ) := by
          rw [𝒷               , nsmul_eq_mul]; ring
  have hscale_mul : ((L : ℝ) / (P.card : ℝ)) * diff_h ≤ C' * (m : ℝ) * diff_h + δ / 8 := by
    by_cases hd0 : 0 ≤ diff_h
    · exact (mul_le_mul_of_nonneg_right hL_ratio hd0).trans (le_add_of_nonneg_right (by positivity))
    · push Not at hd0
      have h1 : ((L : ℝ) / (P.card : ℝ)) * diff_h ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL_pos_r.le hP_pos.le) hd0.le
      have hCm_le_L : C' * (m : ℝ) ≤ (L : ℝ) := by
        have hlin (k : ℕ) (hk : 22 ≤ k) : k + 6 ≤ 2 ^ k := by
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk22 : 22 ≤ k
            · have := ih hk22; rw [pow_succ]; omega
            · have : k = 21 := by omega
              subst this; norm_num
        have hm_sub : m ≤ 2 ^ (m - 6) := by
          have := hlin (m - 6) (by omega)
          omega
        have hm_split : 2 ^ m = 2 ^ 6 * 2 ^ (m - 6) := by
          rw [← pow_add, show 6 + (m - 6) = m by omega]
        have h14 : 14 * m ≤ 2 ^ m := by
          calc 14 * m ≤ 64 * m := by omega
            _ ≤ 2 ^ 6 * 2 ^ (m - 6) := 𝓠              (by norm_num) hm_sub
            _ = 2 ^ m := hm_split.symm
        have h14_r : (14 : ℝ) * (m : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast h14
        dsimp [C', L]
        push_cast
        rw [pow_add]
        nlinarith [show (0 : ℝ) < (C : ℝ) by exact_mod_cast hC]
      have h2 : -(δ / 8) ≤ C' * (m : ℝ) * diff_h := by
        calc -(δ / 8) = (L : ℝ) * -(δ / (8 * (L : ℝ))) := by field_simp [hL_pos_r.ne']
          _ ≤ (L : ℝ) * diff_h := mul_le_mul_of_nonneg_left hdiff_lower hL_pos_r.le
          _ ≤ C' * (m : ℝ) * diff_h := by nlinarith [hd0]
      linarith
  have htot : (∑ p ∈ P, if hp : 0 < p then
        mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) ≤
      (L : ℝ) * diff_h + 𝒜        (Q : ℝ) / (K : ℝ) + (δ / 8 + δ / (8 * (K : ℝ))) := by
    have hQ_sub : 𝒜        (Q : ℝ) - entropy (prob (Icc 1 N) (logWeight N) Y_Q) ≤ δ / 8 := by
      rw [abs_sub_comm] at hQ_ent_close
      exact le_of_abs_le hQ_ent_close
    linarith [hsum_mi_le, hmiQ_le, hQ_sub]
  have hdiv_P := div_le_div_of_nonneg_right htot hP_pos.le
  have herr_le : (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ) ≤ δ / 4 := by
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h1 : δ / (8 * (K : ℝ)) ≤ δ / 8 :=
      div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
    have h2 : δ / 8 + δ / (8 * (K : ℝ)) ≤ δ / 4 := by linarith
    calc (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ)
        ≤ (δ / 4) / (P.card : ℝ) := div_le_div_of_nonneg_right h2 hP_pos.le
      _ ≤ δ / 4 := div_le_self (by positivity) hP_ge1
  have hQ_le : 𝒜        (Q : ℝ) / (K : ℝ) / (P.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * 𝒜        2 / (K : ℝ) := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hlogQ_div_P (by positivity)
  have hL_split : ((L : ℝ) * diff_h + 𝒜        (Q : ℝ) / (K : ℝ) +
      (δ / 8 + δ / (8 * (K : ℝ)))) / (P.card : ℝ) =
    ((L : ℝ) / (P.card : ℝ)) * diff_h + 𝒜        (Q : ℝ) / (K : ℝ) / (P.card : ℝ) +
      (δ / 8 + δ / (8 * (K : ℝ))) / (P.card : ℝ) := by ring
  rw [hL_split] at hdiv_P
  change (∑ p ∈ P, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N) (fun n => (X_L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) /
      (P.card : ℝ) ≤ C' * (m : ℝ) * diff_h + ((m + 2 : ℕ) : ℝ) * 𝒜        2 / (K : ℝ) + 3 * δ / 8
  linarith

private lemma shift_avg_bound (N m c C : ℕ) (hN : 0 < N) (hc : 0 < c) (hcC : c + 1 ≤ C)
    (F : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (havgMI : (∑ p ∈ dyadicPrimes m, if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m + 2)) n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes m).card : ℝ) ≤ ε ^ 2 / 8)
    (hFc : |logExp N (fun n => (liouville n * liouville (n + c) : ℝ)) - F c| ≤ ε / 8)
    (hFcp : ∀ p ∈ dyadicPrimes m,
      |logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)) - F (c * p)| ≤ ε / 8)
    (hp_H1 : (2 ^ (m + 2) : ℝ) / (harmonic N : ℝ) ≤ ε / 8)
    (hp_H2 : 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) / (harmonic N : ℝ) ≤ ε / 16) :
    |((∑ p ∈ dyadicPrimes m, F (c * p)) / ((dyadicPrimes m).card : ℝ)) - F c| ≤ ε := by
  let P := dyadicPrimes m
  let L := C * 2 ^ (m + 2)
  have hP_ne : P.Nonempty := dyadicPrimes_nonempty m
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := 𝓳.mpr            (𝓨.mpr               hP_ne)
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have havg_eq : (∑ p ∈ P, F (c * p)) / (P.card : ℝ) - F c =
      (∑ p ∈ P, (F (c * p) - F c)) / (P.card : ℝ) := by
    rw [𝒪                     , 𝒷               , nsmul_eq_mul]
    field_simp [hP_pos.ne']
  rw [havg_eq, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
  refine (𝒲                         _ _).trans ?_
  let fMI : ℕ → ℝ := fun p => if hp : 0 < p then
    mutualInfo (prob (Icc 1 N) (logWeight N)
      (fun n => (liouvilleBlock L n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0
  have hp_bound (p : ℕ) (hp_mem : p ∈ P) :
      |F (c * p) - F c| ≤ 𝒸         (2 * fMI p) + ε / 2 := by
    have hp_prime : p.Prime := (𝒹.mp                 hp_mem).2
    have hp_pos : 0 < p := hp_prime.pos
    have hp_le_nat : p ≤ 2 ^ (m + 2) := (𝔁.mp              (𝒹.mp                 hp_mem).1).2
    have hp_le : (p : ℝ) ≤ (2 ^ (m + 2) : ℝ) := by exact_mod_cast hp_le_nat
    have hL_fit : (c + 1) * p ≤ L := 𝓠              hcC hp_le_nat
    have hcorr := correlation_diff_le_sqrt_mutualInfo N p c L hN hp_prime hc hL_fit
    have hdiv := logExp_prime_div_close N p c hN hp_prime
    have hFcp_p := hFcp p hp_mem
    have h1 : (p : ℝ) / (harmonic N : ℝ) ≤ ε / 8 :=
      (div_le_div_of_nonneg_right hp_le hHpos.le).trans hp_H1
    have h2 : 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) + 3 * (p : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
      have hnum : 3 * (p : ℝ) ^ 2 + 3 * (p : ℝ) ≤ 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) := by
        nlinarith [hp_le]
      calc 3 * (p : ℝ) ^ 2 / (harmonic N : ℝ) + 3 * (p : ℝ) / (harmonic N : ℝ)
          = (3 * (p : ℝ) ^ 2 + 3 * (p : ℝ)) / (harmonic N : ℝ) := by ring
        _ ≤ 3 * ((2 ^ (m + 2) : ℝ) ^ 2 + (2 ^ (m + 2) : ℝ)) / (harmonic N : ℝ) :=
            div_le_div_of_nonneg_right hnum hHpos.le
        _ ≤ ε / 16 := hp_H2
        _ ≤ ε / 8 := by linarith
    have hfMI_eq : fMI p = mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock L n, (⟨n % p, 𝒬          n hp_pos⟩ : Fin p)))) := by
      dsimp [fMI]; rw [dif_pos hp_pos]
    rw [hfMI_eq]
    have htri1 := abs_sub_le (F (c * p)) (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) (F c)
    have htri2 := abs_sub_le (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ))) (F c)
    have htri3 := abs_sub_le
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (liouville n * liouville (n + c) : ℝ))) (F c)
    rw [abs_sub_comm (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ))) (F (c * p))] at hFcp_p
    rw [abs_sub_comm (logExp N (fun n => (liouville n * liouville (n + c * p) : ℝ)))
      (logExp N (fun n => (if p ∣ n then (p : ℝ) else 0) * (liouville n * liouville (n + c * p) : ℝ)))] at htri2
    linarith
  refine (𝒦                 fun p hp => hp_bound p hp).trans ?_
  rw [𝓂                     , 𝒷               , nsmul_eq_mul]
  have hcs := cauchy_schwarz_sqrt_weighted P (fun _ => (1 : ℝ)) fMI
    (fun _ _ => zero_le_one)
    (fun p _ => by
      dsimp [fMI]
      by_cases hp : 0 < p
      · rw [dif_pos hp]; exact mutualInfo_nonneg N hN _ _
      · simp [hp])
  simp only [one_mul, 𝒷               , nsmul_eq_mul, mul_one] at hcs
  have hsum_le : ∑ p ∈ P, fMI p ≤ (ε ^ 2 / 8) * (P.card : ℝ) := by
    rw [← div_le_iff₀ hP_pos]
    exact havgMI
  have hsqrt_le : 𝒸         (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p) ≤ (P.card : ℝ) * (ε / 2) := by
    have h1 : 2 * (P.card : ℝ) * ∑ p ∈ P, fMI p ≤ ((P.card : ℝ) * (ε / 2)) ^ 2 := by
      calc 2 * (P.card : ℝ) * ∑ p ∈ P, fMI p
          ≤ 2 * (P.card : ℝ) * ((ε ^ 2 / 8) * (P.card : ℝ)) := by gcongr
        _ = ((P.card : ℝ) * (ε / 2)) ^ 2 := by ring
    calc 𝒸         (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p)
        ≤ 𝒸         (((P.card : ℝ) * (ε / 2)) ^ 2) := 𝓦                 h1
      _ = (P.card : ℝ) * (ε / 2) := 𝓯            (by positivity)
  calc (∑ p ∈ P, 𝒸         (2 * fMI p)) + (P.card : ℝ) * (ε / 2)
      ≤ 𝒸         (2 * (P.card : ℝ) * ∑ p ∈ P, fMI p) + (P.card : ℝ) * (ε / 2) := by linarith [hcs]
    _ ≤ (P.card : ℝ) * (ε / 2) + (P.card : ℝ) * (ε / 2) := by linarith
    _ = ε * (P.card : ℝ) := by ring

private lemma finset_forall_pos_eta (P : ℕ → ℝ → Prop)
    (hanti : ∀ t η η', η ≤ η' → P t η' → P t η)
    (S : Finset ℕ) (hS : ∀ t ∈ S, ∃ η > 0, P t η) :
    ∃ η > 0, ∀ t ∈ S, P t η := by
  classical
  induction S using 𝔬                with
  | empty => exact ⟨1, one_pos, fun _ h => absurd h (𝔢                   _)⟩
  | @insert t S hnot ih =>
    obtain ⟨η1, hη1, hP1⟩ := hS t (𝔧                      t S)
    obtain ⟨η2, hη2, hP2⟩ := ih (fun s hs => hS s (𝔨                        hs))
    refine ⟨min η1 η2, lt_min hη1 hη2, fun s hs => ?_⟩
    rcases 𝔩.mp                 hs with rfl | hs'
    · exact hanti s (min η1 η2) η1 (min_le_left _ _) hP1
    · exact hanti s (min η1 η2) η2 (min_le_right _ _) (hP2 s hs')

end OMA.LogTwoPointH1

section MainTheorem

open Filter Topology Finset Real ArithmeticFunction OMA.LogTwoPointH1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H1_R1.H1 := by
  intro u F hu hF a b ha hb ε hε M
  let δ : ℝ := ε ^ 2 / 8
  have hδ : 0 < δ := by positivity
  let C : ℕ := max a b + 1
  have hC_pos : 0 < C := by omega
  let M0 : ℕ := max M 28
  let C' : ℝ := (40 : ℝ) / 3 * (C : ℝ)
  let B : ℝ := (C' * 𝒜        2 + 2) / (5 * δ / 8)
  obtain ⟨T, hT_pos, hT_sum⟩ := sum_inv_scaleSeq_unbounded M0 B
  let m_t (t : ℕ) : ℕ := scaleSeq M0 t
  let K_t (t : ℕ) : ℕ := 2 ^ scaleStep t
  have hK_pos (t : ℕ) : 0 < K_t t := by positivity
  have hm_ge28 (t : ℕ) : 28 ≤ m_t t := (le_max_right M 28).trans (scaleSeq_ge M0 t)
  have hm_geM (t : ℕ) : M ≤ m_t t := (le_max_left M 28).trans (scaleSeq_ge M0 t)
  have hm_step (t : ℕ) : m_t (t + 1) = m_t t + scaleStep t := rfl
  have hL_step (t : ℕ) : C * 2 ^ (m_t (t + 1) + 2) = K_t t * (C * 2 ^ (m_t t + 2)) := by
    rw [hm_step]
    dsimp [K_t]
    rw [show m_t t + scaleStep t + 2 = scaleStep t + (m_t t + 2) by omega, pow_add]
    ring
  let P_uc (t : ℕ) (η : ℝ) : Prop :=
    (∀ p q : (Fin (C * 2 ^ (m_t t + 2)) → Bool) × Fin ((dyadicPrimes (m_t t)).toList.prod) → ℝ,
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) → (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (∀ b, ∑ a, p (a, b) ≤ 1) → (∀ b, ∑ a, q (a, b) ≤ 1) →
      (∀ x, |p x - q x| ≤ η) → |condEntropy p - condEntropy q| ≤ δ / (8 * (K_t t : ℝ))) ∧
    (∀ p q : Fin ((dyadicPrimes (m_t t)).toList.prod) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ δ / 8) ∧
    (∀ p q : (Fin (C * 2 ^ (m_t t + 2)) → Bool) → ℝ,
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) → (∀ a, 0 ≤ q a ∧ q a ≤ 1) →
      (∀ a, |p a - q a| ≤ η) → |entropy p - entropy q| ≤ δ / 8)
  have huc_anti : ∀ t η η', η ≤ η' → P_uc t η' → P_uc t η := fun t η η' hle ⟨h1, h2, h3⟩ =>
    ⟨fun p q hp hq hp2 hq2 hpq => h1 p q hp hq hp2 hq2 fun x => (hpq x).trans hle,
     fun p q hp hq hpq => h2 p q hp hq fun a => (hpq a).trans hle,
     fun p q hp hq hpq => h3 p q hp hq fun a => (hpq a).trans hle⟩
  have huc_each : ∀ t ∈ range T, ∃ η > 0, P_uc t η := by
    intro t _
    obtain ⟨η1, hη1, h1⟩ := condEntropy_uniformContinuous
      (α := Fin (C * 2 ^ (m_t t + 2)) → Bool) (β := Fin ((dyadicPrimes (m_t t)).toList.prod))
      (δ / (8 * (K_t t : ℝ))) (by positivity)
    obtain ⟨η2, hη2, h2⟩ := entropy_uniformContinuous
      (α := Fin ((dyadicPrimes (m_t t)).toList.prod)) (δ / 8) (by positivity)
    obtain ⟨η3, hη3, h3⟩ := entropy_uniformContinuous
      (α := Fin (C * 2 ^ (m_t t + 2)) → Bool) (δ / 8) (by positivity)
    exact ⟨min η1 (min η2 η3), lt_min hη1 (lt_min hη2 hη3),
      fun p q hp hq hp2 hq2 hpq => h1 p q hp hq hp2 hq2 fun x => (hpq x).trans (min_le_left _ _),
      fun p q hp hq hpq => h2 p q hp hq fun a => (hpq a).trans ((min_le_right _ _).trans (min_le_left _ _)),
      fun p q hp hq hpq => h3 p q hp hq fun a => (hpq a).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨η_min, hη_min_pos, hη_min_spec⟩ := finset_forall_pos_eta P_uc huc_anti (range T) huc_each
  let L_max : ℕ := ∑ t ∈ range T, C * 2 ^ (m_t (t + 1) + 2)
  let Q_max : ℕ := ∑ t ∈ range T, (dyadicPrimes (m_t t)).toList.prod
  let p_max : ℕ := ∑ t ∈ range T, 2 ^ (m_t t + 2)
  let shifts : Finset ℕ :=
    {a, b} ∪ ((range T).biUnion fun t =>
      (dyadicPrimes (m_t t)).image (fun p => a * p) ∪ (dyadicPrimes (m_t t)).image (fun p => b * p))
  have hshifts_pos : ∀ h ∈ shifts, 0 < h := by
    intro h hh
    simp only [shifts, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_range, mem_image] at hh
    rcases hh with (rfl | rfl) | ⟨t, _, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)⟩
    · exact ha
    · exact hb
    · exact 𝓍           ha (dyadicPrimes_pos hp)
    · exact 𝓍           hb (dyadicPrimes_pos hp)
  have hharm_top : Tendsto (fun k : ℕ => (harmonic (u k) : ℝ)) atTop atTop :=
    (tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
      (𝓰.comp                      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).comp hu
  let M_err : ℝ := max (3 * (L_max : ℝ) / η_min)
    (max (6 * (Q_max : ℝ) / η_min)
      (max (8 * (p_max : ℝ) / ε) (48 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / ε)))
  have hev_u : ∀ᶠ k in atTop, 0 < u k ∧ M_err + 1 ≤ (harmonic (u k) : ℝ) :=
    (hu.eventually (eventually_gt_atTop 0)).and (hharm_top.eventually (eventually_ge_atTop (M_err + 1)))
  have hev_F : ∀ᶠ k in atTop, ∀ h ∈ shifts,
      |logExp (u k) (fun n => (liouville n * liouville (n + h) : ℝ)) - F h| ≤ ε / 8 := by
    rw [𝔮                    ]
    intro h hh
    have hlim := hF h (hshifts_pos h hh)
    have hev := hlim.eventually (Metric.closedBall_mem_nhds (F h) (by linarith : 0 < ε / 8))
    filter_upwards [hev] with k hk
    rw [logExp_liouville_eq (u k) h]
    simpa [𝔉           ] using hk
  obtain ⟨k0, ⟨hk0_pos, hk0_harm⟩, hk0_F⟩ := (hev_u.and hev_F).exists
  let N := u k0
  have hN : 0 < N := hk0_pos
  have hHpos : 0 < (harmonic N : ℝ) := harmonic_pos hN
  have hH_gt : M_err < (harmonic N : ℝ) := by linarith
  let avgMI (t : ℕ) : ℝ :=
    (∑ p ∈ dyadicPrimes (m_t t), if hp : 0 < p then
      mutualInfo (prob (Icc 1 N) (logWeight N)
        (fun n => (liouvilleBlock (C * 2 ^ (m_t t + 2)) n, (⟨n % p, 𝒬          n hp⟩ : Fin p)))) else 0) /
      ((dyadicPrimes (m_t t)).card : ℝ)
  have hexists_t : ∃ t ∈ range T, avgMI t ≤ δ := by
    by_contra hnone
    push Not at hnone
    have hbound_t (t : ℕ) (ht : t ∈ range T) :
        (5 * δ / 8) / (m_t t : ℝ) <
          C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
              ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
            entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
              ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
          2 * 𝒜        2 / (K_t t : ℝ) := by
      have hm_pos : (0 : ℝ) < (m_t t : ℝ) := by have := hm_ge28 t; exact_mod_cast (by omega : 0 < m_t t)
      have hKL_le : 3 * ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) / (harmonic N : ℝ) ≤ η_min := by
        have hLle : ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) ≤ (L_max : ℝ) := by
          rw [← hL_step t]
          exact_mod_cast 𝒥                    (f := fun s => C * 2 ^ (m_t (s + 1) + 2))
            (fun _ _ => 𝓹           _) ht
        have h1 : 3 * (L_max : ℝ) / η_min < (harmonic N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hH_gt
        have h2 : 3 * (L_max : ℝ) / (harmonic N : ℝ) ≤ η_min := by
          rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hη_min_pos).mp h1; linarith
        exact (div_le_div_of_nonneg_right (by gcongr) hHpos.le).trans h2
      have hQ_le : 6 * ((dyadicPrimes (m_t t)).toList.prod : ℝ) / (harmonic N : ℝ) ≤ η_min := by
        have hQle : ((dyadicPrimes (m_t t)).toList.prod : ℝ) ≤ (Q_max : ℝ) := by
          exact_mod_cast 𝒥                    (f := fun s => (dyadicPrimes (m_t s)).toList.prod)
            (fun _ _ => 𝓹           _) ht
        have h1 : 6 * (Q_max : ℝ) / η_min < (harmonic N : ℝ) :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hH_gt
        have h2 : 6 * (Q_max : ℝ) / (harmonic N : ℝ) ≤ η_min := by
          rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hη_min_pos).mp h1; linarith
        exact (div_le_div_of_nonneg_right (by gcongr) hHpos.le).trans h2
      have hscale := dyadic_scale_avgMI_le N (m_t t) C (K_t t) hN (hm_ge28 t) hC_pos (hK_pos t) δ hδ
        (fun p q hp hq hp2 hq2 hpq => (hη_min_spec t ht).1 p q hp hq hp2 hq2 fun x => (hpq x).trans hKL_le)
        (fun p q hp hq hpq => (hη_min_spec t ht).2.1 p q hp hq fun a => (hpq a).trans hQ_le)
        (fun p q hp hq hpq => (hη_min_spec t ht).2.2 p q hp hq fun a => (hpq a).trans hKL_le)
      have hKL_ent_eq :
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (K_t t * (C * 2 ^ (m_t t + 2))))) /
            ((K_t t * (C * 2 ^ (m_t t + 2)) : ℕ) : ℝ) =
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
            ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ) := by
        rw [entropy_liouvilleBlock_congr N _ _ (hL_step t), hL_step t]
      rw [hKL_ent_eq] at hscale
      have hdelta : δ < avgMI t := hnone t ht
      have havg_lt : (5 * δ / 8) < C' * (m_t t : ℝ) *
          (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
              ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
            entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
              ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
          ((m_t t + 2 : ℕ) : ℝ) * 𝒜        2 / (K_t t : ℝ) := by
        change avgMI t ≤ _ at hscale
        dsimp [C'] at hscale ⊢
        linarith
      have hdiv := div_lt_div_of_pos_right havg_lt hm_pos
      have hm2_div : ((m_t t + 2 : ℕ) : ℝ) * 𝒜        2 / (K_t t : ℝ) / (m_t t : ℝ) ≤
          2 * 𝒜        2 / (K_t t : ℝ) := by
        have hm2_le : ((m_t t + 2 : ℕ) : ℝ) ≤ 2 * (m_t t : ℝ) := by
          have := hm_ge28 t; exact_mod_cast (by omega : m_t t + 2 ≤ 2 * m_t t)
        have hlog2_nn : 0 ≤ 𝒜        2 := 𝓪               (by norm_num)
        have hK_pos_r : (0 : ℝ) < (K_t t : ℝ) := by exact_mod_cast hK_pos t
        rw [div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hK_pos_r.le
        calc ((m_t t + 2 : ℕ) : ℝ) * 𝒜        2 / (m_t t : ℝ)
            ≤ (2 * (m_t t : ℝ)) * 𝒜        2 / (m_t t : ℝ) := by gcongr
          _ = 2 * 𝒜        2 := by field_simp [hm_pos.ne']
      have hsplit_div : (C' * (m_t t : ℝ) *
            (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
                ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
              entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
                ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
            ((m_t t + 2 : ℕ) : ℝ) * 𝒜        2 / (K_t t : ℝ)) / (m_t t : ℝ) =
          C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
                ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ) -
              entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t (t + 1) + 2)))) /
                ((C * 2 ^ (m_t (t + 1) + 2) : ℕ) : ℝ)) +
            ((m_t t + 2 : ℕ) : ℝ) * 𝒜        2 / (K_t t : ℝ) / (m_t t : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hsplit_div] at hdiv
      linarith
    have hsum := 𝔙                             (𝔣.mpr                         hT_pos.ne') hbound_t
    have hlhs : ∑ t ∈ range T, (5 * δ / 8) / (m_t t : ℝ) = (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ := by
      rw [𝒻             ]; refine 𝒞                rfl fun t _ => div_eq_mul_inv _ _
    have htel := sum_range_sub_rev (fun t =>
      entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t t + 2)))) /
        ((C * 2 ^ (m_t t + 2) : ℕ) : ℝ)) T
    simp_rw [𝓂                     , ← 𝒻             ] at hsum
    rw [hlhs, htel] at hsum
    have hsum_k : ∑ t ∈ range T, 2 * 𝒜        2 / (K_t t : ℝ) = 2 * 𝒜        2 * ∑ t ∈ range T, (K_t t : ℝ)⁻¹ := by
      rw [𝒻             ]; refine 𝒞                rfl fun t _ => div_eq_mul_inv _ _
    rw [hsum_k] at hsum
    have hT_ent0 : entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t 0 + 2)))) /
        ((C * 2 ^ (m_t 0 + 2) : ℕ) : ℝ) ≤ 𝒜        2 :=
      block_entropy_div_le_log2 N (C * 2 ^ (m_t 0 + 2)) hN (𝓍           hC_pos (pow_pos (by norm_num) _))
    have hT_entT : 0 ≤ entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t T + 2)))) /
        ((C * 2 ^ (m_t T + 2) : ℕ) : ℝ) :=
      block_entropy_div_nonneg N (C * 2 ^ (m_t T + 2)) hN
    have hK_sum : ∑ t ∈ range T, (K_t t : ℝ)⁻¹ ≤ 1 / 6 := sum_inv_two_pow_scaleStep_le T
    have hlog2_le : 𝒜        2 ≤ 1 := 𝓽.le.trans                  (by norm_num)
    have hC'_nn : 0 ≤ C' := by positivity
    have hcontr1 : (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ < C' * 𝒜        2 + 1 / 3 := by
      have h1 : C' * (entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t 0 + 2)))) /
            ((C * 2 ^ (m_t 0 + 2) : ℕ) : ℝ) -
          entropy (prob (Icc 1 N) (logWeight N) (liouvilleBlock (C * 2 ^ (m_t T + 2)))) /
            ((C * 2 ^ (m_t T + 2) : ℕ) : ℝ)) ≤ C' * 𝒜        2 :=
        mul_le_mul_of_nonneg_left (by linarith) hC'_nn
      have hlog2_nn : 0 ≤ 𝒜        2 := 𝓪               (by norm_num)
      have hK_sum_nn : 0 ≤ ∑ t ∈ range T, (K_t t : ℝ)⁻¹ := 𝒯                 fun _ _ => by positivity
      have h2 : 2 * 𝒜        2 * ∑ t ∈ range T, (K_t t : ℝ)⁻¹ ≤ 1 / 3 := by nlinarith
      linarith
    have hcontr2 : C' * 𝒜        2 + 2 ≤ (5 * δ / 8) * ∑ t ∈ range T, (m_t t : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hT_sum (by positivity : 0 ≤ 5 * δ / 8)
      have hB_eq : (5 * δ / 8) * B = C' * 𝒜        2 + 2 := by dsimp [B]; field_simp [hδ.ne']
      linarith
    linarith
  obtain ⟨t, ht_mem, ht_mi⟩ := hexists_t
  refine ⟨m_t t, hm_geM t, ?_⟩
  have hp_le_pmax : ((2 ^ (m_t t + 2) : ℕ) : ℝ) ≤ (p_max : ℝ) := by
    exact_mod_cast 𝒥                    (f := fun s => 2 ^ (m_t s + 2))
      (fun _ _ => 𝓹           _) ht_mem
  have hp_H1 : (2 ^ (m_t t + 2) : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
    have h1 : 8 * (p_max : ℝ) / ε < (harmonic N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH_gt
    have h2 : (p_max : ℝ) / (harmonic N : ℝ) ≤ ε / 8 := by
      rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hε).mp h1; linarith
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hp_le_pmax) hHpos.le).trans h2
  have hp_H2 : 3 * ((2 ^ (m_t t + 2) : ℝ) ^ 2 + (2 ^ (m_t t + 2) : ℝ)) / (harmonic N : ℝ) ≤ ε / 16 := by
    have h1 : 48 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / ε < (harmonic N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH_gt
    have h2 : 3 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / (harmonic N : ℝ) ≤ ε / 16 := by
      rw [div_le_iff₀ hHpos]; have := (div_lt_iff₀ hε).mp h1; linarith
    have hp_le_pmax' : (2 : ℝ) ^ (m_t t + 2) ≤ (p_max : ℝ) := by simpa using hp_le_pmax
    calc 3 * ((2 ^ (m_t t + 2) : ℝ) ^ 2 + (2 ^ (m_t t + 2) : ℝ)) / (harmonic N : ℝ)
        ≤ 3 * ((p_max : ℝ) ^ 2 + (p_max : ℝ)) / (harmonic N : ℝ) := by gcongr
      _ ≤ ε / 16 := h2
  refine ⟨shift_avg_bound N (m_t t) a C hN ha (by dsimp [C]; omega) F ε hε ht_mi ?_ ?_ hp_H1 hp_H2,
          shift_avg_bound N (m_t t) b C hN hb (by dsimp [C]; omega) F ε hε ht_mi ?_ ?_ hp_H1 hp_H2⟩
  · exact hk0_F a (by simp [shifts])
  · intro p hp
    apply hk0_F
    simp only [shifts, mem_union, mem_biUnion, mem_range, mem_image]
    right; exact ⟨t, mem_range.mp ht_mem, Or.inl ⟨p, hp, rfl⟩⟩
  · exact hk0_F b (by simp [shifts])
  · intro p hp
    apply hk0_F
    simp only [shifts, mem_union, mem_biUnion, mem_range, mem_image]
    right; exact ⟨t, mem_range.mp ht_mem, Or.inr ⟨p, hp, rfl⟩⟩

end MainTheorem
