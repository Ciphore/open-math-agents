import OMAStatements.S_oeis_a374613
open Finset renaming mem_filter → 𝒢,range → 𝒥,Icc → 𝒦,mem_range → 𝒪,mem_Icc → 𝒬,sum_le_sum_of_subset_of_nonneg → 𝒯,mem_powersetCard → 𝒰,sum_congr → 𝒱,sum_le_sum → 𝒳,mem_powerset → 𝒵,sum_const → 𝒷,mem_biUnion → 𝒻,disjoint_left → 𝒽,card_insert_of_notMem → 𝒾,mul_sum → 𝓀,mem_insert_of_mem → 𝓂,card_le_card → 𝓅,sum_insert → 𝓈,mem_sdiff → 𝓉,card_range → 𝓍,mem_insert_self → 𝓎,dvd_prod_of_mem → 𝓏,mem_sigma → 𝓒,sum_biUnion → 𝓖,sum_nonneg → 𝓗,mem_insert → 𝓘,sum_neg_distrib → 𝓚,mem_union_right → 𝓛,mem_union_left → 𝓢,card_filter_add_card_filter_not → 𝓣,erase_insert → 𝓥,sum_filter_add_sum_filter_not → 𝓦,prod_nonneg → 𝓪,prod_insert → 𝓫,prod_attach → 𝓬,sum_filter → 𝓳,card_bij → 𝓷,Ico → 𝓺,card_powersetCard → 𝓽,insert_eq_of_mem → 𝓿,sum_add_distrib → 𝔁,card_union_le → 𝔈,sdiff_subset → 𝔊,prod_le_prod → 𝔍,insert_erase → 𝔎,induction_on → 𝔏,card_biUnion → 𝔐,mem_product → 𝔑,sum_sigma' → 𝔖,prod_congr → 𝔗,sum_image → 𝔛,mem_image → 𝔜,prod_pos → 𝔞,mem_Ico → 𝔟,sum_union_inter → 𝔬,sum_union → 𝔭,sum_sub_distrib → 𝔮,sum_range_succ → 𝔯,sum_div → 𝔰,sum_comm → 𝔱,sum_bij → 𝔲,single_le_sum → 𝔳,prod_sum → 𝔴,prod_subset → 𝔵,prod_le_prod' → 𝔶,prod_inv_distrib → 𝔷,prod_div_distrib → 𝔸,prod_const → 𝔹,powerset_insert → 𝔾,notMem_erase → 𝕀,nonempty_iff_ne_empty → 𝕁,mul_prod_erase → 𝕂,mem_pi → 𝕃,le_sup → 𝕄,inter_eq_right → 𝕆,insert_subset_iff → 𝕊,filter_subset → 𝕌,filter_singleton → 𝕍,filter_mem_eq_inter → 𝕎,erase_subset → 𝕏,eq_empty_iff_forall_notMem → 𝕐,card_singleton → 𝕒,card_product → 𝕓,card_pos → 𝕔,card_filter_le → 𝕕,card_erase_of_mem → 𝕖,card_biUnion_le → 𝕗,abs_sum_le_sum_abs → 𝕘,Icc_subset_Icc → 𝕙,Icc_eq_empty → 𝕚
open Function renaming onFun → 𝓌
open Nat renaming primesLE → 𝒩,mem_primesLE → 𝒲,choose → 𝒸,exists_infinite_primes → 𝓁,lt_succ_iff → 𝓇,prime_dvd_prime_iff_eq → 𝓊,div_add_mod → 𝓋,prime_of_mem_primeFactors → 𝓔,le_of_dvd → 𝓙,ceil → 𝓧,pow_le_pow_right → 𝓨,pow_le_pow_left → 𝓭,mul_le_mul_left → 𝓮,mod_modEq → 𝓯,factorial → 𝓰,mod_lt → 𝓴,primeCounting → 𝓶,mod_eq_of_lt → 𝓸,le_ceil → 𝓹,lt_of_mul_lt_mul_left → 𝔀,lt_pow_succ_log_self → 𝔂,floor → 𝔃,Prime → 𝔄,dvd_iff_mod_eq_zero → 𝔇,lt_floor_add_one → 𝔓,le_log_of_pow_le → 𝔔,pow_log_le_self → 𝔙,ceil_lt_add_one → 𝔚,lt_succ_self → 𝔢,prime_two → 𝔥,find_spec → 𝔦,floor_le → 𝔧,ceil_pos → 𝔨,cast_mul → 𝔩
open Real renaming log → 𝒜,exp → 𝒞,log_le_log → 𝒴,log_le_sub_one_of_pos → 𝒹,exp_pos → 𝒿,log_exp → 𝓆,log_mul → 𝓐,exp_log → 𝓑,exp_nat_mul → 𝓓,log_pow → 𝓜,log_pos → 𝓠,add_one_le_exp → 𝓩,log_two_gt_d9 → 𝓱,exp_one_gt_d9 → 𝓲,exp_add → 𝓵,log_nonneg → 𝓻,log_lt_log → 𝓼,sum_le_exp_of_nonneg → 𝓾,log_div → 𝔅,exp_one_lt_d9 → 𝔘,exp_le_exp → 𝔡,exp_sum → 𝔣,exp_neg → 𝔤,one_lt_exp_iff → 𝕜,one_le_exp → 𝕝
open Set renaming PairwiseDisjoint → 𝓃
open ZMod renaming natCast_eq_zero_iff → 𝒶,natCast_zmod_val → 𝔉,val_cast_of_lt → 𝔒,val_lt → 𝕛


open scoped Nat.Prime

namespace OEIS_A374613

/-! ### Section 1: Elementary real, log, exp, and harmonic sum lemmas -/

lemma exp_ge_pow_div_fact {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / (m.factorial : ℝ) ≤ 𝒞        x := by
  have h1 : x ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ 𝒥            (m + 1), x ^ i / (i.factorial : ℝ) :=
    𝔳                    (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (𝒪.mpr                (𝔢                m))
  exact h1.trans (𝓾                         hx (m + 1))

lemma log_le_of_le_exp_nat {a : ℝ} {k : ℕ} (ha : 0 < a) (h : a ≤ (2.7 : ℝ) ^ k) :
    𝒜        a ≤ k := by
  have hexp : (2.7 : ℝ) ^ k ≤ 𝒞        k := by
    have h1 : (2.7 : ℝ) ≤ 𝒞        1 := by linarith [𝓲                 ]
    calc (2.7 : ℝ) ^ k ≤ (𝒞        1) ^ k := by gcongr
      _ = 𝒞        ((k : ℝ) * 1) := (𝓓                1 k).symm
      _ = 𝒞        k := by ring_nf
  have hle : a ≤ 𝒞        k := h.trans hexp
  calc 𝒜        a ≤ 𝒜        (𝒞        k) := 𝒴               ha hle
    _ = k := 𝓆            k

lemma one_lt_log_three : (1 : ℝ) < 𝒜        3 := by
  have h : 𝒞        1 < 3 := by linarith [𝔘                 ]
  calc (1 : ℝ) = 𝒜        (𝒞        1) := (𝓆            1).symm
    _ < 𝒜        3 := 𝓼               (𝒿            1) h

lemma log_three_lt_two : 𝒜        3 < 2 := by
  have h1 : (3 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
  have h2 : (2.7 : ℝ) ^ 2 ≤ 𝒞        2 := by
    have he : (2.7 : ℝ) ≤ 𝒞        1 := by linarith [𝓲                 ]
    calc (2.7 : ℝ) ^ 2 ≤ (𝒞        1) ^ 2 := by gcongr
      _ = 𝒞        ((2 : ℕ) * (1 : ℝ)) := (𝓓                1 2).symm
      _ = 𝒞        2 := by norm_num
  have h3 : (3 : ℝ) < 𝒞        2 := lt_of_lt_of_le h1 h2
  calc 𝒜        3 < 𝒜        (𝒞        2) := 𝓼               (by norm_num) h3
    _ = 2 := 𝓆            2

lemma log_200_le : 𝒜        200 ≤ 6 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_11664_le : 𝒜        11664 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_9_le : 𝒜        9 ≤ 3 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_24_le : 𝒜        24 ≤ 4 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_1000_le : 𝒜        1000 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma log_15000_le : 𝒜        15000 ≤ 10 :=
  log_le_of_le_exp_nat (by norm_num) (by norm_num)

lemma harmonic_lower (m : ℕ) :
    𝒜        (m + 1 : ℝ) ≤ ∑ n ∈ 𝒦          1 m, (1 : ℝ) / n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : 𝒦          1 (m + 1) = insert (m + 1) (𝒦          1 m) := by
      ext x
      simp only [𝒬             , 𝓘                ]
      omega
    rw [hIcc, 𝓈                 (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hlog : 𝒜        ((m : ℝ) + 2) - 𝒜        ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← 𝔅            hm2.ne' hm1.ne', hdiv]
      have h := 𝒹                          (show (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) by positivity)
      linarith
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h2]
    linarith

lemma harmonic_upper {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ 𝒦          1 m, (1 : ℝ) / n ≤ 1 + 𝒜        m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h0 | hm1
    · have : m = 0 := by omega
      subst this
      simp
    have hm_ge : 1 ≤ m := by omega
    have ih' := ih hm_ge
    have hIcc : 𝒦          1 (m + 1) = insert (m + 1) (𝒦          1 m) := by
      ext x
      simp only [𝒬             , 𝓘                ]
      omega
    rw [hIcc, 𝓈                 (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    have hlog : 𝒜        (m : ℝ) - 𝒜        ((m : ℝ) + 1) ≤ -(1 / ((m : ℝ) + 1)) := by
      rw [← 𝔅            hm_pos.ne' hm1_pos.ne', hdiv]
      have h := 𝒹                          (show (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) by positivity)
      rw [hdiv] at h
      linarith
    push_cast
    linarith

lemma sum_inv_mul_sub_one_eq (z : ℕ) (hz : 2 ≤ z) :
    ∑ n ∈ 𝒦          2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (z : ℝ) := by
  induction z with
  | zero => omega
  | succ z ih =>
    rcases eq_or_lt_of_le hz with h2 | hz2
    · have : z = 1 := by omega
      subst this
      norm_num
    have hz_ge : 2 ≤ z := by omega
    have ih' := ih hz_ge
    have hIcc : 𝒦          2 (z + 1) = insert (z + 1) (𝒦          2 z) := by
      ext x
      simp only [𝒬             , 𝓘                ]
      omega
    rw [hIcc, 𝓈                 (by simp), ih']
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hz1_pos : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    push_cast
    have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
    have hz1_ne : (z : ℝ) + 1 ≠ 0 := hz1_pos.ne'
    have hsplit : (1 : ℝ) / (((z : ℝ) + 1) * ((z : ℝ) + 1 - 1)) =
        1 / (z : ℝ) - 1 / ((z : ℝ) + 1) := by
      have hsub : (z : ℝ) + 1 - 1 = (z : ℝ) := by ring
      rw [hsub]
      field_simp
      ring
    rw [hsplit]
    ring

lemma sum_inv_mul_sub_one_le_one (z : ℕ) :
    ∑ n ∈ 𝒦          2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  by_cases hz : 2 ≤ z
  · rw [sum_inv_mul_sub_one_eq z hz]
    have : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
    linarith
  · have hEmpty : 𝒦          2 z = ∅ := 𝕚                   (by omega)
    rw [hEmpty]
    simp

/-! ### Section 2: Prime reciprocal bounds -/

lemma factorization_le_self {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    n.factorization p ≤ n := by
  by_cases hdiv : p ∣ n
  · have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := 𝓙             hn hpow
    have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have hp2 : 2 ≤ p := hp.two_le
    calc n.factorization p ≤ 2 ^ n.factorization p := h2.le
      _ ≤ p ^ n.factorization p := 𝓭                   hp2 _
      _ ≤ n := hle
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    omega

lemma prod_primesLE_pow_factorization {n z : ℕ} (hn : 1 ≤ n) (hnz : n ≤ z) :
    ∏ p ∈ 𝒩            z, p ^ n.factorization p = n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : n.primeFactors ⊆ 𝒩            z := by
    intro p hp
    rw [𝒲               ]
    have hp_prime : p.Prime := 𝓔                             hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ n := 𝓙             hn hp_dvd
    exact ⟨hp_le.trans hnz, hp_prime⟩
  rw [← 𝔵                  hsub]
  · exact Nat.prod_factorization_pow_eq_self hn0
  · intro p _ hp_not
    have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
    simp [this]

lemma sum_inv_primes_lower {z : ℕ} (hz : 2 ≤ z) :
    𝒜        (𝒜        (z + 1 : ℝ)) - 1 ≤ ∑ p ∈ 𝒩            z, (1 : ℝ) / p := by
  let P := 𝒩            z
  let Q : ℝ := ∏ p ∈ P, ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e
  have hharm : ∑ n ∈ 𝒦          1 z, (1 : ℝ) / n ≤ Q := by
    let φ : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
    have hφ_mem : ∀ n ∈ 𝒦          1 z, φ n ∈ P.pi (fun _ => 𝒥            (z + 1)) := by
      intro n hn
      rw [𝕃            ]
      intro p hp
      rw [𝒪               , 𝓇              ]
      have hn1 : 1 ≤ n := (𝒬.mp              hn).1
      have hp_prime : p.Prime := (𝒲.mp                hp).2
      exact (factorization_le_self hn1 hp_prime).trans (𝒬.mp              hn).2
    have hφ_inj : Set.InjOn φ (𝒦          1 z) := by
      intro m hm n hn hmn
      have hm1 : 1 ≤ m := (𝒬.mp              hm).1
      have hm_le : m ≤ z := (𝒬.mp              hm).2
      have hn1 : 1 ≤ n := (𝒬.mp              hn).1
      have hn_le : n ≤ z := (𝒬.mp              hn).2
      calc m = ∏ p ∈ P, p ^ m.factorization p := (prod_primesLE_pow_factorization hm1 hm_le).symm
        _ = ∏ p ∈ P.attach, p.1 ^ φ m p.1 p.2 := (𝓬                  P (fun p => p ^ m.factorization p)).symm
        _ = ∏ p ∈ P.attach, p.1 ^ φ n p.1 p.2 := by
            refine 𝔗                 rfl fun p _ => ?_
            have := congrFun (congrFun hmn p.1) p.2
            rw [this]
        _ = ∏ p ∈ P, p ^ n.factorization p := 𝓬                  P (fun p => p ^ n.factorization p)
        _ = n := prod_primesLE_pow_factorization hn1 hn_le
    have hprod_eq : ∀ n ∈ 𝒦          1 z,
        (1 : ℝ) / n = ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ φ n p.1 p.2 := by
      intro n hn
      have hn1 : 1 ≤ n := (𝒬.mp              hn).1
      have hnz : n ≤ z := (𝒬.mp              hn).2
      have hnat : (n : ℝ) = ∏ p ∈ P.attach, (p.1 : ℝ) ^ φ n p.1 p.2 := by
        have h : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
          exact_mod_cast (prod_primesLE_pow_factorization hn1 hnz).symm
        rw [← 𝓬                  P (fun p => (p : ℝ) ^ n.factorization p)] at h
        exact h
      rw [hnat, one_div, ← 𝔷                      ]
      refine 𝔗                 rfl fun p _ => ?_
      rw [one_div, inv_pow]
    calc ∑ n ∈ 𝒦          1 z, (1 : ℝ) / n
        = ∑ n ∈ 𝒦          1 z, ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ φ n p.1 p.2 :=
          𝒱                rfl hprod_eq
      _ = ∑ f ∈ (𝒦          1 z).image φ,
            ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ f p.1 p.2 := by
          rw [𝔛               ]
          intro m hm n hn hmn
          exact hφ_inj hm hn hmn
      _ ≤ ∑ f ∈ P.pi (fun _ => 𝒥            (z + 1)),
            ∏ p ∈ P.attach, ((1 : ℝ) / p.1) ^ f p.1 p.2 := by
          refine 𝒯                                     ?_ ?_
          · intro f hf
            rcases 𝔜.mp                hf with ⟨n, hn, rfl⟩
            exact hφ_mem n hn
          · intro f _ _
            exact 𝓪                  fun p _ => by positivity
      _ = Q := (𝔴               P (fun _ => 𝒥            (z + 1)) (fun p e => ((1 : ℝ) / p) ^ e)).symm
  have hQ_upper : Q ≤ 𝒞        ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
    have hfactor : ∀ p ∈ P,
        ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e ≤
          𝒞        ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (𝒲.mp                hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
      have hp_pos : (0 : ℝ) < p := by positivity
      have h1sub_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, div_lt_one hp_pos]
        linarith
      have hgeom : (1 - 1 / (p : ℝ)) * ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e ≤ 1 := by
        have hmul := mul_geom_sum (1 / (p : ℝ)) (z + 1)
        have hmul' : (1 - 1 / (p : ℝ)) * ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e =
            1 - ((1 : ℝ) / p) ^ (z + 1) := by
          have : -(1 - 1 / (p : ℝ)) * ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e =
              -(1 - ((1 : ℝ) / p) ^ (z + 1)) := by
            calc -(1 - 1 / (p : ℝ)) * ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e
                = (1 / (p : ℝ) - 1) * ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e := by ring
              _ = ((1 : ℝ) / p) ^ (z + 1) - 1 := by simpa [one_div] using hmul
              _ = -(1 - ((1 : ℝ) / p) ^ (z + 1)) := by ring
          linarith
        rw [hmul']
        have : (0 : ℝ) ≤ ((1 : ℝ) / p) ^ (z + 1) := by positivity
        linarith
      have hinv : ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ h1sub_pos, mul_comm]
        exact hgeom
      have hinv_eq : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp1]
        ring
      have hsplit : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp1]
        ring
      calc ∑ e ∈ 𝒥            (z + 1), ((1 : ℝ) / p) ^ e
          ≤ 1 + 1 / ((p : ℝ) - 1) := hinv.trans_eq hinv_eq
        _ ≤ 𝒞        (1 / ((p : ℝ) - 1)) := by linarith [𝓩                   (1 / ((p : ℝ) - 1))]
        _ = 𝒞        (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by rw [hsplit]
    have hprod_le : Q ≤ ∏ p ∈ P, 𝒞        ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
      𝔍                   (fun p _ => 𝓗                 fun _ _ => by positivity) hfactor
    have hsub_P : P ⊆ 𝒦          2 z := by
      intro p hp
      rw [𝒲               ] at hp
      exact 𝒬.mpr              ⟨hp.2.two_le, hp.1⟩
    have htail : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ n ∈ 𝒦          2 z, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
            refine 𝒯                                     hsub_P fun n hn _ => ?_
            have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (𝒬.mp              hn).1
            have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
            positivity
        _ ≤ 1 := sum_inv_mul_sub_one_le_one z
    calc Q ≤ ∏ p ∈ P, 𝒞        ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := hprod_le
      _ = 𝒞        (∑ p ∈ P, ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          (𝔣            P _).symm
      _ = 𝒞        ((∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [𝔁                     ]
      _ ≤ 𝒞        ((∑ p ∈ P, (1 : ℝ) / p) + 1) := by
          gcongr
  have hlogz : (0 : ℝ) < 𝒜        (z + 1 : ℝ) := by
    apply 𝓠           
    have : (2 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hmain : 𝒜        (z + 1 : ℝ) ≤ 𝒞        ((∑ p ∈ P, (1 : ℝ) / p) + 1) :=
    (harmonic_lower z).trans (hharm.trans hQ_upper)
  have hlog2 := 𝒴               hlogz hmain
  rw [𝓆           ] at hlog2
  linarith

lemma sum_inv_primes_upper {z : ℕ} (hz : 3 ≤ z) :
    ∑ p ∈ 𝒩            z, (1 : ℝ) / p ≤ 9 + 4 * 𝒜        (𝒜        z) := by
  let J := Nat.log 2 z
  have hJ_pos : 1 ≤ J := by
    have : 2 ^ 1 ≤ z := by omega
    exact 𝔔                    (by norm_num) this
  have hz_lt : z < 2 ^ (J + 1) := 𝔂                        (by norm_num) z
  have h2J_le : 2 ^ J ≤ z := 𝔙                   2 (by omega)
  have hcover : 𝒩            z ⊆
      insert 2 ((𝒦          1 J).biUnion (fun j => 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j))) := by
    intro p hp
    rw [𝒲               ] at hp
    have hp_prime : p.Prime := hp.2
    have hp_le : p ≤ z := hp.1
    by_cases hp2 : p = 2
    · subst hp2; simp
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le (Ne.symm hp2)
      let j := Nat.log 2 p
      have hj1 : 1 ≤ j := 𝔔                    (by norm_num) (by omega)
      have hjJ : j ≤ J := Nat.log_mono_right hp_le
      have hpow_le : 2 ^ j ≤ p := 𝔙                   2 hp_prime.ne_zero
      have hpow_lt : 2 ^ j < p := by
        rcases eq_or_lt_of_le hpow_le with heq | hlt
        · exfalso
          have h2dvd : 2 ∣ p := by
            rw [← heq]
            exact dvd_pow_self 2 (by omega)
          have := (𝓊                          𝔥             hp_prime).mp h2dvd
          exact hp2 this.symm
        · exact hlt
      have hlt_pow : p < 2 ^ (j + 1) := 𝔂                        (by norm_num) p
      refine 𝓂                        (𝒻.mpr                  ⟨j, 𝒬.mpr              ⟨hj1, hjJ⟩, ?_⟩)
      rw [𝓉               , 𝒲               , 𝒲               ]
      refine ⟨⟨hlt_pow.le, hp_prime⟩, ?_⟩
      intro hmem
      omega
  have hdisj : 𝓃                    (𝒦          1 J : Set ℕ)
      (fun j => 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j)) := by
    intro a _ b _ hab
    dsimp [𝓌             ]
    rw [𝒽                   ]
    intro p hpa hpb
    rw [𝓉               , 𝒲               , 𝒲               ] at hpa hpb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ b := 𝓨                    (by norm_num) hlt
      exact hpb.2 ⟨hpa.1.1.trans hpow, hpa.1.2⟩
    · have hpow : 2 ^ (b + 1) ≤ 2 ^ a := 𝓨                    (by norm_num) hgt
      exact hpa.2 ⟨hpb.1.1.trans hpow, hpb.1.2⟩
  have hnot2 : 2 ∉ (𝒦          1 J).biUnion
      (fun j => 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j)) := by
    intro hmem
    rcases 𝒻.mp                  hmem with ⟨j, hj, hp⟩
    rw [𝓉               , 𝒲               , 𝒲               ] at hp
    have hj1 : 1 ≤ j := (𝒬.mp              hj).1
    have h2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := 𝓨                    (by norm_num) hj1
    exact hp.2 ⟨h2, 𝔥            ⟩
  have hsum_le : ∑ p ∈ 𝒩            z, (1 : ℝ) / p ≤
      (1 : ℝ) / 2 + ∑ j ∈ 𝒦          1 J,
        ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), (1 : ℝ) / p := by
    calc ∑ p ∈ 𝒩            z, (1 : ℝ) / p
        ≤ ∑ p ∈ insert 2 ((𝒦          1 J).biUnion
            (fun j => 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j))), (1 : ℝ) / p :=
          𝒯                                     hcover (fun _ _ _ => by positivity)
      _ = (1 : ℝ) / 2 + ∑ p ∈ (𝒦          1 J).biUnion
            (fun j => 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j)), (1 : ℝ) / p := by
          rw [𝓈                 hnot2]
          norm_num
      _ = (1 : ℝ) / 2 + ∑ j ∈ 𝒦          1 J,
            ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), (1 : ℝ) / p := by
          rw [𝓖                  hdisj]
  have hblock : ∀ j ∈ 𝒦          1 J,
      ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), (1 : ℝ) / p ≤ 4 / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (𝒬.mp              hj).1
    have hj_pos : (0 : ℝ) < j := by positivity
    have hlog2_pos : (0 : ℝ) < 𝒜        2 := 𝓠            (by norm_num)
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2) := by positivity
    have hterm : ∀ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j),
        (1 : ℝ) / p ≤ 𝒜        p / ((2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2)) := by
      intro p hp
      rw [𝓉               , 𝒲               , 𝒲               ] at hp
      have hp_prime : p.Prime := hp.1.2
      have hp_gt : 2 ^ j < p := by
        by_contra hle
        push Not at hle
        exact hp.2 ⟨hle, hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have h2j_lt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hp_gt
      have hlog_ge : (j : ℝ) * 𝒜        2 ≤ 𝒜        p := by
        have h1 : (2 : ℝ) ^ j ≤ (p : ℝ) := h2j_lt.le
        have h2 := 𝒴               (by positivity) h1
        rwa [𝓜           ] at h2
      rw [div_le_div_iff₀ hp_pos hdenom_pos, one_mul]
      calc (2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2)
          ≤ (p : ℝ) * ((j : ℝ) * 𝒜        2) := by gcongr
        _ ≤ (p : ℝ) * 𝒜        p := by gcongr
        _ = 𝒜        p * p := by ring
    have hsum_theta :
        ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), 𝒜        p ≤
          𝒜        4 * (2 : ℝ) ^ (j + 1) := by
      calc ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), 𝒜        p
          ≤ ∑ p ∈ 𝒩            (2 ^ (j + 1)), 𝒜        p := by
            refine 𝒯                                     𝔊                   fun p hp _ => ?_
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (𝒲.mp                hp).2.one_lt.le
            exact 𝓻               hp1
        _ = Chebyshev.theta (2 ^ (j + 1) : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
        _ ≤ 𝒜        4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
        _ = 𝒜        4 * (2 : ℝ) ^ (j + 1) := by push_cast; rfl
    have hlog4 : 𝒜        4 = 2 * 𝒜        2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, 𝓜           ]
      norm_num
    calc ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), (1 : ℝ) / p
        ≤ ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j),
            𝒜        p / ((2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2)) := 𝒳                 hterm
      _ = (∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), 𝒜        p) /
            ((2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2)) := (𝔰              _ _ _).symm
      _ ≤ (𝒜        4 * (2 : ℝ) ^ (j + 1)) / ((2 : ℝ) ^ j * ((j : ℝ) * 𝒜        2)) := by
          gcongr
      _ = 4 / (j : ℝ) := by
          rw [hlog4, pow_succ]
          field_simp [hlog2_pos.ne', hj_pos.ne']
          ring
  have hsum_J : ∑ j ∈ 𝒦          1 J, (4 : ℝ) / j ≤ 4 * (1 + 𝒜        J) := by
    calc ∑ j ∈ 𝒦          1 J, (4 : ℝ) / j
        = 4 * ∑ j ∈ 𝒦          1 J, (1 : ℝ) / j := by
          rw [𝓀             ]
          refine 𝒱                rfl fun j _ => by ring
      _ ≤ 4 * (1 + 𝒜        J) := by
          gcongr
          exact harmonic_upper hJ_pos
  have hlogJ : 𝒜        J ≤ 1 + 𝒜        (𝒜        z) := by
    have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
    have hlogz_pos : (0 : ℝ) < 𝒜        z := 𝓠            (by linarith)
    have hJ_le : (J : ℝ) ≤ 2 * 𝒜        z := by
      have h1 : (2 : ℝ) ^ J ≤ (z : ℝ) := by exact_mod_cast h2J_le
      have h2 := 𝒴               (by positivity) h1
      rw [𝓜           ] at h2
      have hlog2 : (0.5 : ℝ) < 𝒜        2 := by linarith [𝓱                 ]
      nlinarith
    have hJ_pos' : (0 : ℝ) < J := by positivity
    calc 𝒜        J ≤ 𝒜        (2 * 𝒜        z) := 𝒴               hJ_pos' hJ_le
      _ = 𝒜        2 + 𝒜        (𝒜        z) := 𝓐            (by norm_num) hlogz_pos.ne'
      _ ≤ 1 + 𝒜        (𝒜        z) := by
          have : 𝒜        2 ≤ 1 := by
            have := 𝒹                          (show (0 : ℝ) < 2 by norm_num)
            linarith
          linarith
  calc ∑ p ∈ 𝒩            z, (1 : ℝ) / p
      ≤ (1 : ℝ) / 2 + ∑ j ∈ 𝒦          1 J,
          ∑ p ∈ 𝒩            (2 ^ (j + 1)) \ 𝒩            (2 ^ j), (1 : ℝ) / p := hsum_le
    _ ≤ (1 : ℝ) / 2 + ∑ j ∈ 𝒦          1 J, (4 : ℝ) / j := by
        gcongr with j hj
        exact hblock j hj
    _ ≤ (1 : ℝ) / 2 + 4 * (1 + 𝒜        J) := by linarith
    _ ≤ (1 : ℝ) / 2 + 4 * (1 + (1 + 𝒜        (𝒜        z))) := by linarith
    _ ≤ 9 + 4 * 𝒜        (𝒜        z) := by linarith

lemma sum_inv_primeFactors_le {B : ℕ} (hB : 2 ≤ B) :
    ∑ p ∈ B.primeFactors, (1 : ℝ) / p ≤ 2 + 𝒜        (2 * 𝒜        B + 1) := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hlogB_pos : 0 < 𝒜        B := 𝓠            (by exact_mod_cast (by omega : 1 < B))
  have hlog2_pos : (0 : ℝ) < 𝒜        2 := 𝓠            (by norm_num)
  let T : ℕ := 𝔃         (𝒜        B / 𝒜        2) + 1
  have hT_ge1 : 1 ≤ T := by omega
  have hT_ge_div : 𝒜        B / 𝒜        2 ≤ (T : ℝ) := by
    have := 𝔓                    (𝒜        B / 𝒜        2)
    push_cast [T]
    exact this.le
  have hT_le : (T : ℝ) ≤ 2 * 𝒜        B + 1 := by
    have hfl : (𝔃         (𝒜        B / 𝒜        2) : ℝ) ≤ 𝒜        B / 𝒜        2 :=
      𝔧            (div_nonneg hlogB_pos.le hlog2_pos.le)
    have hlog2 : (0.5 : ℝ) < 𝒜        2 := by linarith [𝓱                 ]
    have hdiv : 𝒜        B / 𝒜        2 ≤ 2 * 𝒜        B := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    push_cast [T]
    linarith
  let P1 := B.primeFactors.filter (fun p => p ≤ T)
  let P2 := B.primeFactors.filter (fun p => T < p)
  have hsplit : ∑ p ∈ B.primeFactors, (1 : ℝ) / p =
      (∑ p ∈ P1, (1 : ℝ) / p) + (∑ p ∈ P2, (1 : ℝ) / p) := by
    rw [← 𝓦                                    B.primeFactors (fun p => p ≤ T)]
    congr 2
    ext p
    simp [P2]
  have hP1 : ∑ p ∈ P1, (1 : ℝ) / p ≤ 1 + 𝒜        (2 * 𝒜        B + 1) := by
    have hsub : P1 ⊆ 𝒦          1 T := by
      intro p hp
      rw [𝒢                ] at hp
      exact 𝒬.mpr              ⟨(𝓔                             hp.1).one_lt.le, hp.2⟩
    calc ∑ p ∈ P1, (1 : ℝ) / p
        ≤ ∑ n ∈ 𝒦          1 T, (1 : ℝ) / n :=
          𝒯                                     hsub (fun _ _ _ => by positivity)
      _ ≤ 1 + 𝒜        T := harmonic_upper hT_ge1
      _ ≤ 1 + 𝒜        (2 * 𝒜        B + 1) := by
          gcongr
  have hcard_le : (B.primeFactors.card : ℝ) ≤ (T : ℝ) := by
    have hprod2 : 2 ^ B.primeFactors.card ≤ ∏ p ∈ B.primeFactors, p := by
      calc 2 ^ B.primeFactors.card = ∏ _p ∈ B.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ B.primeFactors, p := by
            refine 𝔶                    fun p hp => ?_
            exact (𝓔                             hp).two_le
    have hprod_le : ∏ p ∈ B.primeFactors, p ≤ B :=
      𝓙             (by omega) (Nat.prod_primeFactors_dvd B)
    have h2_le_B : (2 : ℝ) ^ B.primeFactors.card ≤ (B : ℝ) := by
      exact_mod_cast hprod2.trans hprod_le
    have hlog := 𝒴               (by positivity) h2_le_B
    rw [𝓜           ] at hlog
    have hdiv : (B.primeFactors.card : ℝ) ≤ 𝒜        B / 𝒜        2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog
    exact hdiv.trans hT_ge_div
  have hP2 : ∑ p ∈ P2, (1 : ℝ) / p ≤ 1 := by
    have hT_pos : (0 : ℝ) < T := by positivity
    calc ∑ p ∈ P2, (1 : ℝ) / p
        ≤ ∑ _p ∈ P2, (1 : ℝ) / T := by
          refine 𝒳                 fun p hp => ?_
          have hpT : (T : ℝ) < p := by exact_mod_cast (𝒢.mp                 hp).2
          exact one_div_le_one_div_of_le hT_pos hpT.le
      _ = (P2.card : ℝ) / T := by simp [div_eq_mul_inv]
      _ ≤ (B.primeFactors.card : ℝ) / T := by
          gcongr
          exact 𝕌                    _ _
      _ ≤ (T : ℝ) / T := by gcongr
      _ = 1 := div_self hT_pos.ne'
  linarith

/-! ### Section 3: Triple polynomial, roots modulo primes, CRT, and interval counts -/

def triplePoly (h c n : ℕ) : ℕ := n * (n + 2 * h) * (4 * n + c)

def badProd (h : ℕ) : ℕ := h * (4 * h - 1) * (4 * h + 1)

lemma triplePoly_modEq {h c m a b : ℕ} (hab : a ≡ b [MOD m]) :
    triplePoly h c a ≡ triplePoly h c b [MOD m] := by
  unfold triplePoly
  exact (hab.mul (hab.add_right (2 * h))).mul ((hab.mul_left 4).add_right c)

lemma triplePoly_dvd_iff_of_modEq {h c d m a b : ℕ} (hd : d ∣ m) (hab : a ≡ b [MOD m]) :
    d ∣ triplePoly h c a ↔ d ∣ triplePoly h c b := by
  have hmod : triplePoly h c a ≡ triplePoly h c b [MOD d] := (triplePoly_modEq hab).of_dvd hd
  exact 𝔇.trans                       (by rw [hmod]; exact 𝔇.symm                      )

lemma card_roots_mod_prime {h c p : ℕ} (hh : 1 ≤ h) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hndvd : ¬ p ∣ badProd h) :
    ((𝒥            p).filter (fun a => p ∣ triplePoly h c a)).card = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd_h : ¬ p ∣ h := fun hd => hndvd (hd.trans (dvd_mul_of_dvd_left (dvd_mul_right h _) _))
  have hndvd_m : ¬ p ∣ 4 * h - 1 := fun hd =>
    hndvd (hd.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  have hndvd_p : ¬ p ∣ 4 * h + 1 := fun hd =>
    hndvd (hd.trans (dvd_mul_left _ _))
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 4 := (𝒶                        4 p).mp (by simpa using h0)
    have hle : p ≤ 4 := 𝓙             (by norm_num) hd
    omega
  have hh_ne : (h : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd_h ((𝒶                        h p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (𝒶                        2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := 𝓙             (by norm_num) hd
    omega
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ c := (𝒶                        c p).mp h0
    rcases hc with rfl | rfl <;> contradiction
  let r1 : ZMod p := 0
  let r2 : ZMod p := -(2 * (h : ZMod p))
  let r3 : ZMod p := -((c : ZMod p) * (4 : ZMod p)⁻¹)
  have hr12 : r1 ≠ r2 := by
    dsimp [r1, r2]
    intro heq
    have hmul : (2 : ZMod p) * (h : ZMod p) = 0 := by
      simpa using congrArg Neg.neg heq.symm
    rcases mul_eq_zero.mp hmul with h2 | hh0
    · exact h2_ne h2
    · exact hh_ne hh0
  have hr13 : r1 ≠ r3 := by
    dsimp [r1, r3]
    intro heq
    have hmul : (c : ZMod p) * (4 : ZMod p)⁻¹ = 0 := by
      simpa using congrArg Neg.neg heq.symm
    rcases mul_eq_zero.mp hmul with hc0 | hinv
    · exact hc_ne hc0
    · exact inv_ne_zero h4_ne hinv
  have hr23 : r2 ≠ r3 := by
    dsimp [r2, r3]
    intro heq
    have h8 : (8 : ZMod p) * (h : ZMod p) = (c : ZMod p) := by
      have h1 : 4 * (2 * (h : ZMod p)) = 4 * ((c : ZMod p) * (4 : ZMod p)⁻¹) := by
        have hneg : 2 * (h : ZMod p) = (c : ZMod p) * (4 : ZMod p)⁻¹ :=
          neg_inj.mp heq
        rw [hneg]
      have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4_ne
      calc (8 : ZMod p) * (h : ZMod p) = 4 * (2 * (h : ZMod p)) := by ring
        _ = 4 * ((c : ZMod p) * (4 : ZMod p)⁻¹) := h1
        _ = (c : ZMod p) * ((4 : ZMod p) * (4 : ZMod p)⁻¹) := by ring
        _ = (c : ZMod p) := by rw [h4inv, mul_one]
    have hnat : 8 * h = (4 * h - 1) + (4 * h + 1) := by omega
    have hzmod : ((4 * h - 1 : ℕ) : ZMod p) + ((4 * h + 1 : ℕ) : ZMod p) = (c : ZMod p) := by
      have h8' : ((8 * h : ℕ) : ZMod p) = (c : ZMod p) := by simpa [𝔩           ] using h8
      rw [hnat, Nat.cast_add] at h8'
      exact h8'
    rcases hc with rfl | rfl
    · have hp0 : ((4 * h + 1 : ℕ) : ZMod p) = 0 := by linear_combination hzmod
      exact hndvd_p ((𝒶                        _ p).mp hp0)
    · have hm0 : ((4 * h - 1 : ℕ) : ZMod p) = 0 := by linear_combination hzmod
      exact hndvd_m ((𝒶                        _ p).mp hm0)
  let S : Finset (ZMod p) := {r1, r2, r3}
  have hS_card : S.card = 3 := by
    rw [𝒾                           , 𝒾                           , 𝕒                    ]
    · simp [hr23]
    · simp [hr12, hr13]
  rw [← hS_card]
  refine 𝓷               (fun a _ => (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    rw [𝒢                , 𝒪               ] at ha
    have hz : ((triplePoly h c a : ℕ) : ZMod p) = 0 :=
      (𝒶                        _ p).mpr ha.2
    have hpoly : (a : ZMod p) * ((a : ZMod p) + 2 * (h : ZMod p)) *
        (4 * (a : ZMod p) + (c : ZMod p)) = 0 := by
      simpa [triplePoly] using hz
    rcases mul_eq_zero.mp hpoly with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · simp [S, r1, h1]
      · have : (a : ZMod p) = r2 := by dsimp [r2]; linear_combination h2
        simp [S, this]
    · have : (a : ZMod p) = r3 := by
        dsimp [r3]
        have h4a : 4 * (a : ZMod p) = -(c : ZMod p) := by linear_combination h3
        calc (a : ZMod p) = (4 : ZMod p)⁻¹ * (4 * (a : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ h4_ne, one_mul]
          _ = (4 : ZMod p)⁻¹ * (-(c : ZMod p)) := by rw [h4a]
          _ = -((c : ZMod p) * (4 : ZMod p)⁻¹) := by ring
      simp [S, this]
  · intro a ha b hb hab
    rw [𝒢                , 𝒪               ] at ha hb
    have ha_val : ((a : ZMod p).val) = a := 𝔒                   ha.1
    have hb_val : ((b : ZMod p).val) = b := 𝔒                   hb.1
    rw [← ha_val, ← hb_val, hab]
  · intro x hx
    refine ⟨x.val, 𝒢.mpr                 ⟨𝒪.mpr                (𝕛           x), ?_⟩, 𝔉                     x⟩
    rw [← 𝒶                       ]
    have hx' : x = r1 ∨ x = r2 ∨ x = r3 := by simpa [S] using hx
    have hpoly : x * (x + 2 * (h : ZMod p)) * (4 * x + (c : ZMod p)) = 0 := by
      rcases hx' with rfl | rfl | rfl
      · simp [r1]
      · simp [r2]
      · simp only [r3]
        have h4 : (4 : ZMod p) * -((c : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p) = 0 := by
          calc (4 : ZMod p) * -((c : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p)
              = -(c : ZMod p) * ((4 : ZMod p) * (4 : ZMod p)⁻¹) + (c : ZMod p) := by ring
            _ = -(c : ZMod p) * 1 + (c : ZMod p) := by rw [mul_inv_cancel₀ h4_ne]
            _ = 0 := by ring
        rw [h4, mul_zero]
    simpa [triplePoly, 𝔉                    ] using hpoly

lemma card_roots_mod_prod {h c : ℕ} {T : Finset ℕ} (hh : 1 ≤ h)
    (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h) :
    ((𝒥            (∏ p ∈ T, p)).filter (fun a => ∀ p ∈ T, p ∣ triplePoly h c a)).card =
      3 ^ T.card := by
  induction T using 𝔏                   with
  | empty =>
    simp
  | @insert p T hp_not ih =>
    have hp_info := hT p (𝓎                      p T)
    have hT_info : ∀ q ∈ T, q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ badProd h := fun q hq =>
      hT q (𝓂                        hq)
    have ih' := ih hT_info
    let M := ∏ q ∈ T, q
    have hM_pos : 0 < M := 𝔞               fun q hq => (hT_info q hq).1.pos
    have hp_pos : 0 < p := hp_info.1.pos
    have hcop : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
      exact (Nat.coprime_primes hp_info.1 (hT_info q hq).1).mpr hne
    rw [𝓫                  hp_not, 𝒾                            hp_not, pow_succ', ← ih',
      ← card_roots_mod_prime hh hc hp_info.1 hp_info.2.1 hp_info.2.2]
    let Rp := (𝒥            p).filter (fun a => p ∣ triplePoly h c a)
    let RT := (𝒥            M).filter (fun a => ∀ q ∈ T, q ∣ triplePoly h c a)
    let R := (𝒥            (p * M)).filter (fun a => ∀ q ∈ insert p T, q ∣ triplePoly h c a)
    change R.card = Rp.card * RT.card
    rw [← 𝕓                  ]
    refine 𝓷               (fun a _ => (a % p, a % M)) ?_ ?_ ?_
    · intro a ha
      rw [𝒢                , 𝒪               ] at ha
      rw [𝔑                 ]
      constructor
      · rw [𝒢                , 𝒪               ]
        refine ⟨𝓴          a hp_pos, ?_⟩
        have hmod : a ≡ a % p [MOD p] := (𝓯             a p).symm
        exact (triplePoly_dvd_iff_of_modEq dvd_rfl hmod).mp (ha.2 p (𝓎                      p T))
      · rw [𝒢                , 𝒪               ]
        refine ⟨𝓴          a hM_pos, fun q hq => ?_⟩
        have hmod : a ≡ a % M [MOD M] := (𝓯             a M).symm
        have hqdvd : q ∣ M := 𝓏                      id hq
        exact (triplePoly_dvd_iff_of_modEq hqdvd hmod).mp (ha.2 q (𝓂                        hq))
    · intro a ha b hb hab
      rw [𝒢                , 𝒪               ] at ha hb
      have hpair := Prod.ext_iff.mp hab
      have hmodp : a ≡ b [MOD p] := hpair.1
      have hmodM : a ≡ b [MOD M] := hpair.2
      have hmod : a ≡ b [MOD p * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hmodM⟩
      exact Nat.ModEq.eq_of_lt_of_lt hmod ha.1 hb.1
    · rintro ⟨a, b⟩ hab
      rw [𝔑                 , 𝒢                , 𝒪               ,
        𝒢                , 𝒪               ] at hab
      let cr := Nat.chineseRemainder hcop a b
      refine ⟨cr.1, 𝒢.mpr                 ⟨𝒪.mpr               
        (Nat.chineseRemainder_lt_mul hcop a b hp_pos.ne' hM_pos.ne'), fun q hq => ?_⟩, ?_⟩
      · rcases 𝓘.mp                 hq with rfl | hqT
        · exact (triplePoly_dvd_iff_of_modEq dvd_rfl cr.2.1).mpr hab.1.2
        · have hqdvd : q ∣ M := 𝓏                      id hqT
          exact (triplePoly_dvd_iff_of_modEq hqdvd cr.2.2).mpr (hab.2.2 q hqT)
      · exact Prod.ext
          (by
            have hm1 : cr.1 % p = a % p := cr.2.1
            rw [𝓸                hab.1.1] at hm1
            exact hm1)
          (by
            have hm2 : cr.1 % M = b % M := cr.2.2
            rw [𝓸                hab.2.1] at hm2
            exact hm2)

lemma count_mod_eq_approx {N M a : ℕ} (hM : 0 < M) (ha : a < M) :
    |(((𝒥            N).filter (fun n => n % M = a)).card : ℝ) - (N : ℝ) / M| ≤ 1 := by
  let q := N / M + if a < N % M then 1 else 0
  have hcard : ((𝒥            N).filter (fun n => n % M = a)).card = q := by
    rw [← 𝓍                 q]
    refine (𝓷               (fun n _ => n / M) ?_ ?_ ?_).symm.symm
    · intro n hn
      rw [𝒢                , 𝒪               ] at hn
      rw [𝒪               ]
      have hdiv : n = M * (n / M) + a := by
        rw [← hn.2]
        exact (𝓋               n M).symm
      have hN : N = M * (N / M) + N % M := (𝓋               N M).symm
      have hNmod : N % M < M := 𝓴          N hM
      by_cases hlt : a < N % M
      · simp only [q, if_pos hlt]
        have : M * (n / M) < M * (N / M + 1) := by
          rw [mul_add, mul_one]
          omega
        exact 𝔀                         this
      · simp only [q, if_neg hlt]
        have : M * (n / M) < M * (N / M) := by omega
        exact 𝔀                         this
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [𝒢                ] at hn₁ hn₂
      have h1 : n₁ = M * (n₁ / M) + a := by rw [← hn₁.2]; exact (𝓋               n₁ M).symm
      have h2 : n₂ = M * (n₂ / M) + a := by rw [← hn₂.2]; exact (𝓋               n₂ M).symm
      rw [h1, h2, heq]
    · intro k hk
      rw [𝒪               ] at hk
      refine ⟨M * k + a, 𝒢.mpr                 ⟨𝒪.mpr                ?_, ?_⟩, ?_⟩
      · have hN : N = M * (N / M) + N % M := (𝓋               N M).symm
        by_cases hlt : a < N % M
        · simp only [q, if_pos hlt] at hk
          have : M * k ≤ M * (N / M) := 𝓮                   M (𝓇.mp               hk)
          omega
        · simp only [q, if_neg hlt] at hk
          have : M * (k + 1) ≤ M * (N / M) := 𝓮                   M hk
          rw [mul_add, mul_one] at this
          omega
      · rw [Nat.mul_add_mod, 𝓸                ha]
      · rw [Nat.mul_add_div hM, Nat.div_eq_of_lt ha, add_zero]
  rw [hcard]
  have hq_lower : ((N / M : ℕ) : ℝ) ≤ (q : ℝ) := by
    dsimp [q]
    split_ifs <;> push_cast <;> linarith
  have hq_upper : (q : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by
    dsimp [q]
    split_ifs <;> push_cast <;> linarith
  have hM_pos : (0 : ℝ) < M := by positivity
  have hdiv_lower : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast (show (N / M) * M ≤ N by rw [mul_comm]; exact Nat.mul_div_le N M)
  have hdiv_upper : (N : ℝ) / M ≤ ((N / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hM_pos]
    have hlt : N < M * (N / M + 1) := by
      have := 𝓋               N M
      have := 𝓴          N hM
      nlinarith
    exact_mod_cast (show (N : ℕ) ≤ (N / M + 1) * M by rw [mul_comm]; exact hlt.le)
  rw [abs_le]
  constructor <;> linarith

lemma count_div_triplePoly_approx {h c N : ℕ} {T : Finset ℕ} (hh : 1 ≤ h)
    (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h) :
    |(((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) -
        (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ)| ≤ (3 : ℝ) ^ T.card := by
  let M := ∏ p ∈ T, p
  have hM_pos : 0 < M := 𝔞               fun p hp => (hT p hp).1.pos
  let R := (𝒥            M).filter (fun a => ∀ p ∈ T, p ∣ triplePoly h c a)
  have hR_card : R.card = 3 ^ T.card := card_roots_mod_prod hh hc hT
  have hpart : (𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n) =
      R.biUnion (fun a => (𝒥            (N + 1)).filter (fun n => n % M = a)) := by
    ext n
    simp only [𝒢                , 𝒪               , 𝒻                 , R]
    constructor
    · rintro ⟨hn, hdvd⟩
      refine ⟨n % M, ⟨𝓴          n hM_pos, fun p hp => ?_⟩, hn, rfl⟩
      have hmod : n ≡ n % M [MOD M] := (𝓯             n M).symm
      exact (triplePoly_dvd_iff_of_modEq (𝓏                      id hp) hmod).mp (hdvd p hp)
    · rintro ⟨a, ⟨_, hdvd⟩, hn, rfl⟩
      refine ⟨hn, fun p hp => ?_⟩
      have hmod : n ≡ n % M [MOD M] := (𝓯             n M).symm
      exact (triplePoly_dvd_iff_of_modEq (𝓏                      id hp) hmod).mpr (hdvd p hp)
  have hdisj : 𝓃                    (R : Set ℕ)
      (fun a => (𝒥            (N + 1)).filter (fun n => n % M = a)) := by
    intro a _ b _ hab
    dsimp [𝓌             ]
    rw [𝒽                   ]
    intro n hna hnb
    rw [𝒢                ] at hna hnb
    exact hab (hna.2.symm.trans hnb.2)
  have hcard_eq :
      (((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) =
        ∑ a ∈ R, (((𝒥            (N + 1)).filter (fun n => n % M = a)).card : ℝ) := by
    rw [hpart, 𝔐                   hdisj]
    push_cast
    rfl
  have hprod_cast : (M : ℝ) = ∏ p ∈ T, (p : ℝ) := by
    dsimp [M]
    push_cast
    rfl
  have hmain_eq : (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ) =
      ∑ _a ∈ R, (N + 1 : ℝ) / (M : ℝ) := by
    rw [𝒷               , nsmul_eq_mul, hR_card, ← hprod_cast]
    push_cast
    ring
  rw [hcard_eq, hmain_eq, ← 𝔮                     ]
  calc |∑ a ∈ R, ((((𝒥            (N + 1)).filter (fun n => n % M = a)).card : ℝ) -
          (N + 1 : ℝ) / (M : ℝ))|
      ≤ ∑ a ∈ R, |(((𝒥            (N + 1)).filter (fun n => n % M = a)).card : ℝ) -
          (N + 1 : ℝ) / (M : ℝ)| := 𝕘                         _ _
    _ ≤ ∑ _a ∈ R, (1 : ℝ) := by
        refine 𝒳                 fun a ha => ?_
        have ha_lt : a < M := (𝒪.mp                (𝒢.mp                 ha).1)
        simpa using count_mod_eq_approx (N := N + 1) hM_pos ha_lt
    _ = (3 : ℝ) ^ T.card := by
        rw [𝒷               , nsmul_eq_mul, mul_one, hR_card]
        push_cast
        rfl

/-! ### Section 4: Brun's pure sieve -/

lemma alt_choose_sum {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ j ∈ 𝒥            (r + 1), (-1 : ℝ) ^ j * (𝒸          m j : ℝ) =
      (-1 : ℝ) ^ r * (𝒸          (m - 1) r : ℝ) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [𝔯                    , ih, hm_eq, Nat.choose_succ_succ (m - 1) r]
    push_cast
    ring

lemma bonferroni_upper {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) :
    (if A = ∅ then (1 : ℝ) else 0) ≤
      ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card := by
  by_cases hA : A = ∅
  · subst hA
    simp [𝕍                      ]
  · rw [if_neg hA]
    have hcard_pos : 1 ≤ A.card := 𝕔.mpr               (𝕁.mpr                            hA)
    have hpart : A.powerset.filter (fun T => T.card ≤ 2 * k) =
        (𝒥            (2 * k + 1)).biUnion A.powersetCard := by
      ext T
      simp only [𝒢                , 𝒵                  , 𝒻                 ,
        𝒪               , 𝒰                      , 𝓇              ]
      constructor
      · rintro ⟨hsub, hle⟩
        exact ⟨T.card, hle, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩
        exact ⟨hsub, hj⟩
    have hdisj : 𝓃                    (𝒥            (2 * k + 1) : Set ℕ) A.powersetCard := by
      intro i _ j _ hij
      dsimp [𝓌             ]
      rw [𝒽                   ]
      intro T hi hj
      rw [𝒰                      ] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    rw [hpart, 𝓖                  hdisj]
    have hterm : ∀ j ∈ 𝒥            (2 * k + 1),
        ∑ T ∈ A.powersetCard j, (-1 : ℝ) ^ T.card =
          (-1 : ℝ) ^ j * (𝒸          A.card j : ℝ) := by
      intro j _
      calc ∑ T ∈ A.powersetCard j, (-1 : ℝ) ^ T.card
          = ∑ _T ∈ A.powersetCard j, (-1 : ℝ) ^ j := by
            refine 𝒱                rfl fun T hT => ?_
            rw [(𝒰.mp                       hT).2]
        _ = (A.powersetCard j).card * (-1 : ℝ) ^ j := by rw [𝒷               , nsmul_eq_mul]
        _ = (-1 : ℝ) ^ j * (𝒸          A.card j : ℝ) := by
            rw [𝓽                       , mul_comm]
    rw [𝒱                rfl hterm, alt_choose_sum hcard_pos (2 * k)]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    positivity

lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    ∏ p ∈ P, (1 - f p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction P using 𝔏                   with
  | empty => simp
  | @insert p P hp ih =>
    rw [𝓫                  hp, ih, 𝔾                     ]
    have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
      rw [𝒽                   ]
      intro T hT1 hT2
      rw [𝒵                  ] at hT1
      rcases 𝔜.mp                hT2 with ⟨S, _, rfl⟩
      exact hp (hT1 (𝓎                      p S))
    rw [𝔭                hdisj, 𝔛               ]
    · have h1 : (1 - f p) * ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q =
          (∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ q ∈ T, f q) +
            ∑ T ∈ P.powerset, (-1 : ℝ) ^ (insert p T).card * ∏ q ∈ insert p T, f q := by
        rw [sub_mul, one_mul, 𝓀             , sub_eq_add_neg, ← 𝓚                     ]
        congr 1
        refine 𝒱                rfl fun T hT => ?_
        have hpT : p ∉ T := fun h => hp ((𝒵.mp                   hT) h)
        rw [𝒾                            hpT, 𝓫                  hpT, pow_succ]
        ring
      exact h1
    · intro S₁ hS₁ S₂ hS₂ heq
      have hp1 : p ∉ S₁ := fun h => hp ((𝒵.mp                   hS₁) h)
      have hp2 : p ∉ S₂ := fun h => hp ((𝒵.mp                   hS₂) h)
      have h1 : (insert p S₁).erase p = (insert p S₂).erase p := congrArg (fun S => S.erase p) heq
      rwa [𝓥                   hp1, 𝓥                   hp2] at h1

lemma powersetCard_prod_le {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, ∏ p ∈ T, f p ≤ (∑ p ∈ P, f p) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q =
        ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p := by
      have hLHS : ((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q =
          ∑ T ∈ P.powersetCard (j + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
        rw [𝓀             ]
        refine 𝒱                rfl fun T hT => ?_
        have hcard : T.card = j + 1 := (𝒰.mp                       hT).2
        calc ((j + 1 : ℕ) : ℝ) * ∏ q ∈ T, f q
            = ∑ _p ∈ T, ∏ q ∈ T, f q := by
              rw [𝒷               , nsmul_eq_mul, hcard]
          _ = ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
              refine 𝒱                rfl fun p hp => ?_
              exact (𝕂                     T f hp).symm
      have hRHS : ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p =
          ∑ T' ∈ P.powersetCard j, ∑ p ∈ P \ T', f p * ∏ q ∈ T', f q := by
        refine 𝒱                rfl fun T' _ => ?_
        rw [𝓀             ]
        refine 𝒱                rfl fun p _ => mul_comm _ _
      rw [hLHS, hRHS, 𝔖                , 𝔖                ]
      refine 𝔲              (fun ⟨T, p⟩ _ => ⟨T.erase p, p⟩) ?_ ?_ ?_ ?_
      · rintro ⟨T, p⟩ hTp
        rw [𝓒               , 𝒰                      ] at hTp
        rcases hTp with ⟨⟨hTP, hcard⟩, hpT⟩
        rw [𝓒               , 𝒰                      , 𝓉               ]
        refine ⟨⟨(𝕏                   p T).trans hTP, ?_⟩, hTP hpT, 𝕀                   p T⟩
        rw [𝕖                        hpT, hcard]
        omega
      · rintro ⟨T₁, p₁⟩ h1 ⟨T₂, p₂⟩ h2 heq
        rw [𝓒               ] at h1 h2
        have hpair := Sigma.ext_iff.mp heq
        have hp_eq : p₁ = p₂ := by
          have := hpair.2
          simpa using this
        subst hp_eq
        have herase : T₁.erase p₁ = T₂.erase p₁ := hpair.1
        have hp1 : p₁ ∈ T₁ := h1.2
        have hp2 : p₁ ∈ T₂ := h2.2
        have hT_eq : T₁ = T₂ := by
          rw [← 𝔎                   hp1, ← 𝔎                   hp2, herase]
        subst hT_eq
        rfl
      · rintro ⟨T', p⟩ hT'p
        rw [𝓒               , 𝒰                      , 𝓉               ] at hT'p
        rcases hT'p with ⟨⟨hT'P, hcard⟩, hpP, hpT'⟩
        refine ⟨⟨insert p T', p⟩, ?_, ?_⟩
        · rw [𝓒               , 𝒰                      ]
          refine ⟨⟨𝕊.mpr                        ⟨hpP, hT'P⟩, ?_⟩, 𝓎                      p T'⟩
          rw [𝒾                            hpT', hcard]
        · ext1
          · exact 𝓥                   hpT'
          · rfl
      · rintro ⟨T, p⟩ _
        rfl
    have hbound : ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p ≤
        (∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q := by
      rw [𝓀             ]
      refine 𝒳                 fun T' hT' => ?_
      have hT'P : T' ⊆ P := (𝒰.mp                       hT').1
      have hprod_nn : 0 ≤ ∏ q ∈ T', f q := 𝓪                  fun q hq => hf q (hT'P hq)
      have hsdiff : ∑ p ∈ P \ T', f p ≤ ∑ p ∈ P, f p :=
        𝒯                                     𝔊                   fun p hp _ => hf p hp
      calc (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p
          ≤ (∏ q ∈ T', f q) * ∑ p ∈ P, f p := mul_le_mul_of_nonneg_left hsdiff hprod_nn
        _ = (∑ p ∈ P, f p) * ∏ q ∈ T', f q := mul_comm _ _
    have hsum_nn : 0 ≤ ∑ p ∈ P, f p := 𝓗                 hf
    calc ((j + 1).factorial : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q
        = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (j + 1), ∏ q ∈ T, f q) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ = (j.factorial : ℝ) * ∑ T' ∈ P.powersetCard j, (∏ q ∈ T', f q) * ∑ p ∈ P \ T', f p := by
          rw [hstep]
      _ ≤ (j.factorial : ℝ) * ((∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q) := by
          gcongr
      _ = (∑ p ∈ P, f p) * ((j.factorial : ℝ) * ∑ T' ∈ P.powersetCard j, ∏ q ∈ T', f q) := by
          ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ j := by gcongr
      _ = (∑ p ∈ P, f p) ^ (j + 1) := by rw [pow_succ']

lemma tail_sum_le_exp_neg {U : ℝ} {k M : ℕ} (hU : 0 ≤ U) (hk : 4 * U ≤ (2 * k : ℝ)) :
    ∑ j ∈ 𝒦          (2 * k + 1) M, U ^ j / (j.factorial : ℝ) ≤ 𝒞        (-U) := by
  have hterm : ∀ j ∈ 𝒦          (2 * k + 1) M,
      U ^ j / (j.factorial : ℝ) ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) * ((3 * U) ^ j / (j.factorial : ℝ)) := by
    intro j hj
    have hj_ge : 2 * k + 1 ≤ j := (𝒬.mp              hj).1
    have hpow : ((1 : ℝ) / 3) ^ j ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge
    have heq : U ^ j / (j.factorial : ℝ) = ((1 : ℝ) / 3) ^ j * ((3 * U) ^ j / (j.factorial : ℝ)) := by
      have hmul : ((1 : ℝ) / 3) ^ j * (3 * U) ^ j = U ^ j := by
        rw [← mul_pow]
        ring_nf
      calc U ^ j / (j.factorial : ℝ)
          = (((1 : ℝ) / 3) ^ j * (3 * U) ^ j) / (j.factorial : ℝ) := by rw [hmul]
        _ = ((1 : ℝ) / 3) ^ j * ((3 * U) ^ j / (j.factorial : ℝ)) := by ring
    rw [heq]
    gcongr
  have hsum_exp : ∑ j ∈ 𝒦          (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ) ≤
      𝒞        (3 * U) := by
    have hsub : 𝒦          (2 * k + 1) M ⊆ 𝒥            (M + 1) := by
      intro j hj
      rw [𝒪               , 𝓇              ]
      exact (𝒬.mp              hj).2
    calc ∑ j ∈ 𝒦          (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ 𝒥            (M + 1), (3 * U) ^ j / (j.factorial : ℝ) :=
          𝒯                                     hsub (fun _ _ _ => by positivity)
      _ ≤ 𝒞        (3 * U) := 𝓾                         (by positivity) (M + 1)
  have hpow_exp : ((1 : ℝ) / 3) ^ (2 * k + 1) = 𝒞        (-((2 * k + 1 : ℕ) : ℝ) * 𝒜        3) := by
    have h13 : (1 : ℝ) / 3 = 𝒞        (-𝒜        3) := by
      rw [𝔤           , 𝓑            (by norm_num), one_div]
    rw [h13, ← 𝓓               ]
    congr 1
    ring
  have harg : 3 * U - ((2 * k + 1 : ℕ) : ℝ) * 𝒜        3 ≤ -U := by
    have hlog3 := one_lt_log_three
    have hk' : 4 * U ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hk_nn : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  calc ∑ j ∈ 𝒦          (2 * k + 1) M, U ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ 𝒦          (2 * k + 1) M,
          ((1 : ℝ) / 3) ^ (2 * k + 1) * ((3 * U) ^ j / (j.factorial : ℝ)) :=
        𝒳                 hterm
    _ = ((1 : ℝ) / 3) ^ (2 * k + 1) *
          ∑ j ∈ 𝒦          (2 * k + 1) M, (3 * U) ^ j / (j.factorial : ℝ) :=
        (𝓀              _ _ _).symm
    _ ≤ ((1 : ℝ) / 3) ^ (2 * k + 1) * 𝒞        (3 * U) := by gcongr
    _ = 𝒞        (-((2 * k + 1 : ℕ) : ℝ) * 𝒜        3) * 𝒞        (3 * U) := by rw [hpow_exp]
    _ = 𝒞        (3 * U - ((2 * k + 1 : ℕ) : ℝ) * 𝒜        3) := by
        rw [← 𝓵           ]
        congr 1
        ring
    _ ≤ 𝒞        (-U) := by gcongr

lemma choose_le_pow_self (m j : ℕ) : 𝒸          m j ≤ m ^ j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    cases m with
    | zero => simp
    | succ m =>
      calc 𝒸          (m + 1) (j + 1) ≤ (m + 1) * 𝒸          m j := by
            have hdiv : (m + 1) * 𝒸          m j = 𝒸          (m + 1) (j + 1) * (j + 1) :=
              Nat.add_one_mul_choose_eq m j
            have h1 : 𝒸          (m + 1) (j + 1) * 1 ≤ 𝒸          (m + 1) (j + 1) * (j + 1) :=
              𝓮                   _ (by omega)
            omega
        _ ≤ (m + 1) * (m + 1) ^ j := by
            gcongr
            exact (ih m).trans (𝓭                   (by omega) j)
        _ = (m + 1) ^ (j + 1) := by rw [pow_succ']

lemma brun_sieve_triple {h c z k N : ℕ} (hh : 1 ≤ h) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hz : 1 ≤ z)
    (hk : 4 * (∑ p ∈ (𝒦          5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h), (3 : ℝ) / p) ≤
      (2 * k : ℝ)) :
    (((𝒥            (N + 1)).filter
      (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ) ≤
      (z + 1 : ℝ) +
        2 * (N + 1 : ℝ) * 𝒞        (-(∑ p ∈ (𝒦          5 z).filter
          (fun p => p.Prime ∧ ¬ p ∣ badProd h), (3 : ℝ) / p)) +
        (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
  let P := (𝒦          5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h)
  let U : ℝ := ∑ p ∈ P, (3 : ℝ) / p
  have hU_nn : 0 ≤ U := 𝓗                 fun _ _ => by positivity
  have hP_info : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h := by
    intro p hp
    rw [𝒢                , 𝒬             ] at hp
    exact ⟨hp.2.1, hp.1.1, hp.2.2⟩
  have hP_card : P.card ≤ z := by
    calc P.card ≤ (𝒦          5 z).card := 𝕕                     _ _
      _ ≤ (𝒦          1 z).card := 𝓅                   (𝕙                     (by omega) le_rfl)
      _ = z := by simp
  let S := (𝒥            (N + 1)).filter
    (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)
  let S_small := S.filter (fun n => n ≤ z)
  let S_large := S.filter (fun n => z < n)
  have hS_split : (S.card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by
    have hnat : S.card = S_small.card + S_large.card := by
      have h := 𝓣                                      (s := S) (fun n => n ≤ z)
      simpa [S_small, S_large, not_le] using h.symm
    exact_mod_cast hnat
  have hsmall_le : (S_small.card : ℝ) ≤ (z + 1 : ℝ) := by
    have hsub : S_small ⊆ 𝒥            (z + 1) := by
      intro n hn
      rw [𝒢                ] at hn
      rw [𝒪               , 𝓇              ]
      exact hn.2
    have hcard : S_small.card ≤ z + 1 :=
      (𝓅                   hsub).trans_eq (𝓍                 (z + 1))
    exact_mod_cast hcard
  let K := P.powerset.filter (fun T => T.card ≤ 2 * k)
  have hlarge_le : (S_large.card : ℝ) ≤
      ∑ T ∈ K, (-1 : ℝ) ^ T.card *
        (((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) := by
    have hpt : ∀ n ∈ 𝒥            (N + 1),
        (if n ∈ S_large then (1 : ℝ) else 0) ≤
          ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 := by
      intro n hn
      let A := P.filter (fun p => p ∣ triplePoly h c n)
      have hbonf := bonferroni_upper A k
      have hA_eq : ∑ T ∈ A.powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card =
          ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 := by
        rw [← 𝓳                ]
        refine 𝒱                ?_ (fun _ _ => rfl)
        ext T
        simp only [𝒢                , 𝒵                  , K, A]
        constructor
        · rintro ⟨hTA, hcard⟩
          refine ⟨⟨fun p hp => (𝒢.mp                 (hTA hp)).1, hcard⟩, fun p hp =>
            (𝒢.mp                 (hTA hp)).2⟩
        · rintro ⟨⟨hTP, hcard⟩, hdvd⟩
          exact ⟨fun p hp => 𝒢.mpr                 ⟨hTP hp, hdvd p hp⟩, hcard⟩
      rw [hA_eq] at hbonf
      by_cases hn_large : n ∈ S_large
      · rw [if_pos hn_large]
        have hn_info := 𝒢.mp                 hn_large
        have hn_S := 𝒢.mp                 hn_info.1
        have hn_gt : z < n := hn_info.2
        have hA_empty : A = ∅ := by
          rw [𝕐                                ]
          intro p hpA
          rw [𝒢                ] at hpA
          have hpP := hpA.1
          have hp_prime := (hP_info p hpP).1
          have hp_le : p ≤ z := (𝒬.mp              (𝒢.mp                 hpP).1).2
          have hdvd := hpA.2
          unfold triplePoly at hdvd
          rcases hp_prime.dvd_mul.mp hdvd with h12 | h3
          · rcases hp_prime.dvd_mul.mp h12 with h1 | h2
            · have heq := (𝓊                          hp_prime hn_S.2.1).mp h1
              omega
            · have heq := (𝓊                          hp_prime hn_S.2.2.1).mp h2
              omega
          · have heq := (𝓊                          hp_prime hn_S.2.2.2).mp h3
            omega
        simpa [hA_empty] using hbonf
      · rw [if_neg hn_large]
        by_cases hA_empty : A = ∅
        · have h1 : (0 : ℝ) ≤ 1 := by norm_num
          exact h1.trans (by simpa [hA_empty] using hbonf)
        · simpa [hA_empty] using hbonf
    have hS_sub : S_large ⊆ 𝒥            (N + 1) := fun n hn =>
      (𝒢.mp                 (𝒢.mp                 hn).1).1
    calc (S_large.card : ℝ)
        = ∑ n ∈ 𝒥            (N + 1), if n ∈ S_large then (1 : ℝ) else 0 := by
          rw [← 𝓳                , 𝕎                         , 𝕆.mpr                     hS_sub,
            𝒷               , nsmul_eq_mul, mul_one]
      _ ≤ ∑ n ∈ 𝒥            (N + 1),
            ∑ T ∈ K, if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 :=
          𝒳                 hpt
      _ = ∑ T ∈ K, ∑ n ∈ 𝒥            (N + 1),
            if ∀ p ∈ T, p ∣ triplePoly h c n then (-1 : ℝ) ^ T.card else 0 :=
          𝔱              
      _ = ∑ T ∈ K, (-1 : ℝ) ^ T.card *
            (((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) := by
          refine 𝒱                rfl fun T _ => ?_
          rw [← 𝓳                , 𝒷               , nsmul_eq_mul, mul_comm]
  let mainT : Finset ℕ → ℝ := fun T =>
    (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ))
  let errT : Finset ℕ → ℝ := fun T =>
    (-1 : ℝ) ^ T.card *
      ((((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) -
        (3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) * (N + 1 : ℝ))
  have hdecomp :
      ∑ T ∈ K, (-1 : ℝ) ^ T.card *
        (((𝒥            (N + 1)).filter (fun n => ∀ p ∈ T, p ∣ triplePoly h c n)).card : ℝ) =
      (∑ T ∈ K, mainT T) + (∑ T ∈ K, errT T) := by
    rw [← 𝔁                     ]
    refine 𝒱                rfl fun T _ => ?_
    dsimp [mainT, errT]
    ring
  have hmain_bound : ∑ T ∈ K, mainT T ≤ 2 * (N + 1 : ℝ) * 𝒞        (-U) := by
    let f : ℕ → ℝ := fun p => (3 : ℝ) / p
    have hf_nn : ∀ p ∈ P, 0 ≤ f p := fun _ _ => by positivity
    have hmain_rew : ∀ T : Finset ℕ,
        (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))) =
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
      intro T
      rw [𝔸                      , 𝔹                ]
    have hprod_split :
        ∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p =
          (∏ p ∈ P, (1 - f p)) -
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
      rw [prod_one_sub_eq_sum_powerset P f]
      have hsplit := 𝓦                                    P.powerset (fun T => T.card ≤ 2 * k)
        (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p)
      have hnot : P.powerset.filter (fun T => ¬ T.card ≤ 2 * k) =
          P.powerset.filter (fun T => 2 * k < T.card) := by
        ext T
        simp [not_le]
      rw [hnot] at hsplit
      change (∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) +
        (∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) = _ at hsplit
      linarith
    have hprod_le : ∏ p ∈ P, (1 - f p) ≤ 𝒞        (-U) := by
      have hterm : ∀ p ∈ P, 1 - f p ≤ 𝒞        (-f p) := fun p _ => by
        linarith [𝓩                   (-f p)]
      have h0 : ∀ p ∈ P, 0 ≤ 1 - f p := by
        intro p hp
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (hP_info p hp).2.1
        have hp_pos : (0 : ℝ) < p := by linarith
        dsimp [f]
        rw [sub_nonneg, div_le_one hp_pos]
        linarith
      calc ∏ p ∈ P, (1 - f p) ≤ ∏ p ∈ P, 𝒞        (-f p) := 𝔍                   h0 hterm
        _ = 𝒞        (∑ p ∈ P, -f p) := (𝔣            P _).symm
        _ = 𝒞        (-U) := by rw [𝓚                     ]
    have htail_le :
        -∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p ≤ 𝒞        (-U) := by
      have habs :
          -∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p ≤
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card), ∏ p ∈ T, f p := by
        rw [← 𝓚                     ]
        refine 𝒳                 fun T hT => ?_
        have hTP : T ⊆ P := 𝒵.mp                   (𝒢.mp                 hT).1
        have hprod_nn : 0 ≤ ∏ p ∈ T, f p := 𝓪                  fun p hp => hf_nn p (hTP hp)
        have hneg : -((-1 : ℝ) ^ T.card) ≤ 1 := by
          rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h] <;> norm_num
        calc -((-1 : ℝ) ^ T.card * ∏ p ∈ T, f p)
            = (-((-1 : ℝ) ^ T.card)) * ∏ p ∈ T, f p := by ring
          _ ≤ 1 * ∏ p ∈ T, f p := mul_le_mul_of_nonneg_right hneg hprod_nn
          _ = ∏ p ∈ T, f p := one_mul _
      have hpart : P.powerset.filter (fun T => 2 * k < T.card) =
          (𝒦          (2 * k + 1) P.card).biUnion P.powersetCard := by
        ext T
        simp only [𝒢                , 𝒵                  , 𝒻                 ,
          𝒬             , 𝒰                      ]
        constructor
        · rintro ⟨hTP, hgt⟩
          exact ⟨T.card, ⟨hgt, 𝓅                   hTP⟩, hTP, rfl⟩
        · rintro ⟨j, ⟨hj1, _⟩, hTP, rfl⟩
          exact ⟨hTP, hj1⟩
      have hdisj : 𝓃                    (𝒦          (2 * k + 1) P.card : Set ℕ) P.powersetCard := by
        intro i _ j _ hij
        dsimp [𝓌             ]
        rw [𝒽                   ]
        intro T hi hj
        rw [𝒰                      ] at hi hj
        exact hij (hi.2.symm.trans hj.2)
      have hsum_j : ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card), ∏ p ∈ T, f p ≤
          ∑ j ∈ 𝒦          (2 * k + 1) P.card, U ^ j / (j.factorial : ℝ) := by
        rw [hpart, 𝓖                  hdisj]
        refine 𝒳                 fun j _ => ?_
        have hfact := powersetCard_prod_le P f hf_nn j
        have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        rw [le_div_iff₀ hfact_pos, mul_comm]
        exact hfact
      exact habs.trans (hsum_j.trans (tail_sum_le_exp_neg hU_nn hk))
    calc ∑ T ∈ K, mainT T
        = (N + 1 : ℝ) * ∑ T ∈ K, (-1 : ℝ) ^ T.card * ((3 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ))) := by
          rw [𝓀             ]
          refine 𝒱                rfl fun T _ => ?_
          dsimp [mainT]
          ring
      _ = (N + 1 : ℝ) * ∑ T ∈ K, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
          congr 1
          exact 𝒱                rfl fun T _ => hmain_rew T
      _ = (N + 1 : ℝ) * ((∏ p ∈ P, (1 - f p)) -
            ∑ T ∈ P.powerset.filter (fun T => 2 * k < T.card),
              (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) := by rw [hprod_split]
      _ ≤ (N + 1 : ℝ) * (𝒞        (-U) + 𝒞        (-U)) := by
          gcongr
          linarith
      _ = 2 * (N + 1 : ℝ) * 𝒞        (-U) := by ring
  have herr_bound : ∑ T ∈ K, errT T ≤ (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
    have hterm_err : ∀ T ∈ K, errT T ≤ (3 : ℝ) ^ T.card := by
      intro T hT
      have hTP : T ⊆ P := 𝒵.mp                   (𝒢.mp                 hT).1
      have hT_info : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ badProd h := fun p hp => hP_info p (hTP hp)
      have happrox := count_div_triplePoly_approx (N := N) hh hc hT_info
      have herr_abs : |errT T| ≤ (3 : ℝ) ^ T.card := by
        dsimp [errT]
        rw [abs_mul]
        have h1 : |(-1 : ℝ) ^ T.card| = 1 := by
          rcases neg_one_pow_eq_or ℝ T.card with h1 | h1 <;> rw [h1] <;> norm_num
        rw [h1, one_mul]
        exact happrox
      exact le_trans (le_abs_self _) herr_abs
    have hK_part : K = (𝒥            (2 * k + 1)).biUnion P.powersetCard := by
      ext T
      simp only [𝒢                , 𝒵                  , 𝒻                 ,
        𝒪               , 𝒰                      , 𝓇              , K]
      constructor
      · rintro ⟨hTP, hcard⟩
        exact ⟨T.card, hcard, hTP, rfl⟩
      · rintro ⟨j, hj, hTP, rfl⟩
        exact ⟨hTP, hj⟩
    have hK_disj : 𝓃                    (𝒥            (2 * k + 1) : Set ℕ) P.powersetCard := by
      intro i _ j _ hij
      dsimp [𝓌             ]
      rw [𝒽                   ]
      intro T hi hj
      rw [𝒰                      ] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    have hsum_3 : ∑ T ∈ K, (3 : ℝ) ^ T.card =
        ∑ j ∈ 𝒥            (2 * k + 1), (𝒸          P.card j : ℝ) * (3 : ℝ) ^ j := by
      rw [hK_part, 𝓖                  hK_disj]
      refine 𝒱                rfl fun j _ => ?_
      calc ∑ T ∈ P.powersetCard j, (3 : ℝ) ^ T.card
          = ∑ _T ∈ P.powersetCard j, (3 : ℝ) ^ j := by
            refine 𝒱                rfl fun T hT => ?_
            rw [(𝒰.mp                       hT).2]
        _ = (P.powersetCard j).card * (3 : ℝ) ^ j := by rw [𝒷               , nsmul_eq_mul]
        _ = (𝒸          P.card j : ℝ) * (3 : ℝ) ^ j := by rw [𝓽                       ]
    have h3z_ge1 : (1 : ℝ) ≤ 3 * (z : ℝ) := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    calc ∑ T ∈ K, errT T
        ≤ ∑ T ∈ K, (3 : ℝ) ^ T.card := 𝒳                 hterm_err
      _ = ∑ j ∈ 𝒥            (2 * k + 1), (𝒸          P.card j : ℝ) * (3 : ℝ) ^ j := hsum_3
      _ ≤ ∑ j ∈ 𝒥            (2 * k + 1), (3 * (z : ℝ)) ^ j := by
          refine 𝒳                 fun j _ => ?_
          have hch : (𝒸          P.card j : ℝ) ≤ (z : ℝ) ^ j := by
            have h1 : 𝒸          P.card j ≤ P.card ^ j := choose_le_pow_self P.card j
            have h2 : P.card ^ j ≤ z ^ j := 𝓭                   hP_card j
            exact_mod_cast h1.trans h2
          calc (𝒸          P.card j : ℝ) * (3 : ℝ) ^ j
              ≤ (z : ℝ) ^ j * (3 : ℝ) ^ j := by gcongr
            _ = (3 * (z : ℝ)) ^ j := by ring
      _ ≤ ∑ _j ∈ 𝒥            (2 * k + 1), (3 * (z : ℝ)) ^ (2 * k) := by
          refine 𝒳                 fun j hj => ?_
          have hj_le : j ≤ 2 * k := 𝓇.mp               (𝒪.mp                hj)
          exact pow_le_pow_right₀ h3z_ge1 hj_le
      _ = (2 * k + 1 : ℝ) * (3 * (z : ℝ)) ^ (2 * k) := by
          rw [𝒷               , nsmul_eq_mul, 𝓍                ]
          push_cast
          rfl
  linarith

/-! ### Section 5: Consecutive prime gaps and main theorem -/

noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.find (𝓁                          (p + 1))

lemma nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  (𝔦             (𝓁                          (p + 1))).2

lemma lt_nextPrime (p : ℕ) : p < nextPrime p :=
  Nat.lt_of_succ_le (𝔦             (𝓁                          (p + 1))).1

lemma not_prime_between_nextPrime {p r : ℕ} (hpr : p < r) (hrq : r < nextPrime p) :
    ¬ r.Prime := by
  intro hr
  exact Nat.find_min (𝓁                          (p + 1)) hrq ⟨hpr, hr⟩

lemma nextPrime_le_two_mul {p : ℕ} (hp : p.Prime) : nextPrime p ≤ 2 * p := by
  obtain ⟨q, hqp, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact (Nat.find_min' (𝓁                          (p + 1)) ⟨hpq, hqp⟩).trans hq2p

lemma sum_prime_gaps_le (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∑ p ∈ S, (nextPrime p - p) ≤ 2 * N := by
  have hdisj : 𝓃                    (S : Set ℕ) (fun p => 𝓺          p (nextPrime p)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp [𝓌             ]
    rw [𝒽                   ]
    intro x hx₁ hx₂
    rw [𝔟             ] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : nextPrime p₁ ≤ p₂ := by
        by_contra hlt'
        push Not at hlt'
        exact not_prime_between_nextPrime hlt hlt' (hS p₂ hp₂).1
      omega
    · have hle : nextPrime p₂ ≤ p₁ := by
        by_contra hlt'
        push Not at hlt'
        exact not_prime_between_nextPrime hgt hlt' (hS p₁ hp₁).1
      omega
  have hsub : S.biUnion (fun p => 𝓺          p (nextPrime p)) ⊆ 𝒥            (2 * N) := by
    intro x hx
    rcases 𝒻.mp                  hx with ⟨p, hp, hxp⟩
    rw [𝔟             ] at hxp
    rw [𝒪               ]
    have hp_info := hS p hp
    have hq_le := nextPrime_le_two_mul hp_info.1
    omega
  calc ∑ p ∈ S, (nextPrime p - p)
      = ∑ p ∈ S, (𝓺          p (nextPrime p)).card := by
        refine 𝒱                rfl fun p _ => ?_
        rw [Nat.card_Ico]
    _ = (S.biUnion (fun p => 𝓺          p (nextPrime p))).card := (𝔐                   hdisj).symm
    _ ≤ (𝒥            (2 * N)).card := 𝓅                   hsub
    _ = 2 * N := 𝓍                 (2 * N)

end OEIS_A374613

open OEIS_A374613

namespace OEIS_A374613

lemma exists_N_param (P₀ : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ 𝒞        300 ≤ 𝒜        (N : ℝ) ∧ 100 * (P₀ : ℝ) ≤ 𝒜        (N : ℝ) := by
  let M : ℝ := max (𝒞        300) (100 * (P₀ : ℝ))
  let N : ℕ := 𝓧        (𝒞        M) + 1
  have hM_ge_exp : 𝒞        300 ≤ M := le_max_left _ _
  have hM_ge_P₀ : 100 * (P₀ : ℝ) ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (𝒿            300) hM_ge_exp
  have hN_gt_exp : 𝒞        M < (N : ℝ) := by
    have h1 : 𝒞        M ≤ (𝓧        (𝒞        M) : ℝ) := 𝓹           _
    push_cast [N]
    linarith
  have hN_ge_2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < 𝒞        M := 𝕜.mpr                   hM_pos
    have h2 : (1 : ℝ) < (𝓧        (𝒞        M) : ℝ) := lt_of_lt_of_le h1 (𝓹           _)
    have h3 : 1 ≤ 𝓧        (𝒞        M) := 𝔨.mpr            (𝒿            M)
    omega
  have hL_ge_M : M ≤ 𝒜        (N : ℝ) := by
    have h1 := 𝒴               (𝒿            M) hN_gt_exp.le
    rwa [𝓆           ] at h1
  exact ⟨N, hN_ge_2, hM_ge_exp.trans hL_ge_M, hM_ge_P₀.trans hL_ge_M⟩

lemma exists_H_param (L : ℝ) (hL : 1 ≤ L) :
    ∃ H : ℕ, 8 * L ≤ (H : ℝ) ∧ (H : ℝ) ≤ 9 * L ∧ 1 ≤ H := by
  refine ⟨𝓧        (8 * L), 𝓹           (8 * L), ?_, 𝔨.mpr            (by linarith)⟩
  have h1 : (𝓧        (8 * L) : ℝ) < 8 * L + 1 := 𝔚                   (by linarith)
  linarith

lemma exists_z_param (t : ℝ) (ht : 75 ≤ t) :
    ∃ z : ℕ, 3 ≤ z ∧ (z : ℝ) ≤ 𝒞        t ∧ 𝒞        t < (z : ℝ) + 1 := by
  refine ⟨𝔃         (𝒞        t), ?_, 𝔧            (𝒿            t).le, 𝔓                    _⟩
  have hexp_ge : (75 : ℝ) ≤ 𝒞        t := by
    calc (75 : ℝ) ≤ t := ht
      _ ≤ t + 1 := by linarith
      _ ≤ 𝒞        t := 𝓩                   t
  have hfl : 75 ≤ 𝔃         (𝒞        t) := Nat.le_floor hexp_ge
  omega

lemma exists_k_param (u : ℝ) (hu : 0 ≤ u) :
    ∃ k : ℕ, 54 + 24 * u ≤ (k : ℝ) ∧ (k : ℝ) < 55 + 24 * u := by
  refine ⟨𝓧        (54 + 24 * u), 𝓹           _, ?_⟩
  have h := 𝔚                   (show (0 : ℝ) ≤ 54 + 24 * u by linarith)
  linarith

lemma pi_small_lower_bound (P₀ N H : ℕ) (hN_ge_2 : 2 ≤ N)
    (hL_ge_P₀ : 100 * (P₀ : ℝ) ≤ 𝒜        (N : ℝ))
    (hL_ge_1e8 : (100000000 : ℝ) ≤ 𝒜        (N : ℝ))
    (hH_ge : 8 * 𝒜        (N : ℝ) ≤ (H : ℝ)) :
    (1 / 8 : ℝ) * ((N : ℝ) / 𝒜        (N : ℝ)) ≤
      ((((𝒦          P₀ N).filter 𝔄        ).filter
        (fun p => nextPrime p - p ≤ 2 * H)).card : ℝ) := by
  let L := 𝒜        (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_pos : 0 < L := by linarith
  have hexp_L : 𝒞        L = (N : ℝ) := 𝓑            hN_pos
  have hN_ge_L2 : L ^ 2 / 2 ≤ (N : ℝ) := by
    have h1 := exp_ge_pow_div_fact hL_pos.le 2
    rw [hexp_L] at h1
    norm_num [𝓰            ] at h1
    exact h1
  have hN_ge_L3 : L ^ 3 / 6 ≤ (N : ℝ) := by
    have h1 := exp_ge_pow_div_fact hL_pos.le 3
    rw [hexp_L] at h1
    norm_num [𝓰            ] at h1
    exact h1
  let Pi_N : Finset ℕ := (𝒦          P₀ N).filter 𝔄        
  have hPi_N_ge : (1 / 4 : ℝ) * ((N : ℝ) / L) ≤ (Pi_N.card : ℝ) := by
    have hpi := Chebyshev.pi_ge N
    have hcover : 𝒩            N ⊆ 𝒥            P₀ ∪ Pi_N := by
      intro p hp
      rw [𝒲               ] at hp
      by_cases hlt : p < P₀
      · exact 𝓢                     _ (𝒪.mpr                hlt)
      · exact 𝓛                      _ (𝒢.mpr                 ⟨𝒬.mpr              ⟨by omega, hp.1⟩, hp.2⟩)
    have hcard_le : 𝓶                 N ≤ P₀ + Pi_N.card := by
      calc 𝓶                 N = (𝒩            N).card := (Nat.primesLE_card_eq_primeCounting N).symm
        _ ≤ (𝒥            P₀ ∪ Pi_N).card := 𝓅                   hcover
        _ ≤ (𝒥            P₀).card + Pi_N.card := 𝔈                    _ _
        _ = P₀ + Pi_N.card := by rw [𝓍                ]
    have hpi_cast : ((N : ℝ) * 𝒜        2 - 𝒜        ((N : ℝ) + 1)) / L ≤
        (P₀ : ℝ) + (Pi_N.card : ℝ) := by
      have h1 : (𝓶                 N : ℝ) ≤ (P₀ : ℝ) + (Pi_N.card : ℝ) := by exact_mod_cast hcard_le
      exact hpi.trans h1
    have hlogN1 : 𝒜        ((N : ℝ) + 1) ≤ 1 + L := by
      have h1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      have h2 := 𝒴               (by positivity) h1
      rw [𝓐            (by norm_num) hN_pos.ne'] at h2
      have hlog2 : 𝒜        2 ≤ 1 := by
        linarith [𝒹                          (show (0 : ℝ) < 2 by norm_num)]
      linarith
    have h1L_le : 1 + L ≤ 0.01 * (N : ℝ) := by nlinarith
    have hlog2_gt : (0.69 : ℝ) ≤ 𝒜        2 := by linarith [𝓱                 ]
    have hP₀_le : (P₀ : ℝ) ≤ 0.01 * ((N : ℝ) / L) := by
      have h1 : (P₀ : ℝ) ≤ 0.01 * L := by linarith
      have h2 : L ≤ (N : ℝ) / L := by
        rw [le_div_iff₀ hL_pos]
        have hL6 : (6 : ℝ) ≤ L := by linarith only [hL_ge_1e8]
        have hL2_le : L * L ≤ L ^ 3 / 6 := by
          calc L * L = 1 * (L * L) := by ring
            _ ≤ (L / 6) * (L * L) := mul_le_mul_of_nonneg_right (by linarith only [hL6]) (by positivity)
            _ = L ^ 3 / 6 := by ring
        linarith only [hL2_le, hN_ge_L3]
      linarith
    have hnum : (0.68 : ℝ) * (N : ℝ) ≤ (N : ℝ) * 𝒜        2 - 𝒜        ((N : ℝ) + 1) := by
      nlinarith
    have hdiv : (0.68 : ℝ) * ((N : ℝ) / L) ≤ ((N : ℝ) * 𝒜        2 - 𝒜        ((N : ℝ) + 1)) / L := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum hL_pos.le
    linarith
  let Pi_large := Pi_N.filter (fun p => 2 * H < nextPrime p - p)
  let Pi_small := Pi_N.filter (fun p => nextPrime p - p ≤ 2 * H)
  have hPi_split : (Pi_N.card : ℝ) = (Pi_small.card : ℝ) + (Pi_large.card : ℝ) := by
    have h := 𝓣                                      (s := Pi_N) (fun p => nextPrime p - p ≤ 2 * H)
    have hnot_eq : Pi_N.filter (fun p => ¬ nextPrime p - p ≤ 2 * H) = Pi_large := by
      ext p
      simp only [𝒢                , not_le, Pi_large]
    rw [hnot_eq] at h
    exact_mod_cast h.symm
  have hPi_large_le : (Pi_large.card : ℝ) ≤ (1 / 8 : ℝ) * ((N : ℝ) / L) := by
    have hS : ∀ p ∈ Pi_large, p.Prime ∧ p ≤ N := by
      intro p hp
      rw [𝒢                , 𝒢                , 𝒬             ] at hp
      exact ⟨hp.1.2, hp.1.1.2⟩
    have hgap := sum_prime_gaps_le Pi_large N hS
    have hsum_ge : (Pi_large.card : ℝ) * (2 * (H : ℝ)) ≤
        ∑ p ∈ Pi_large, ((nextPrime p - p : ℕ) : ℝ) := by
      have h1 : ∑ _p ∈ Pi_large, (2 * H) ≤ ∑ p ∈ Pi_large, (nextPrime p - p) := by
        refine 𝒳                 fun p hp => ?_
        have hlt : 2 * H < nextPrime p - p := (𝒢.mp                 hp).2
        omega
      rw [𝒷               , smul_eq_mul] at h1
      exact_mod_cast h1
    have hgap_r : ∑ p ∈ Pi_large, ((nextPrime p - p : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hgap
    have hmul : (Pi_large.card : ℝ) * (16 * L) ≤ 2 * (N : ℝ) := by
      have h16 : (16 : ℝ) * L ≤ 2 * (H : ℝ) := by linarith
      have hnn : (0 : ℝ) ≤ (Pi_large.card : ℝ) := Nat.cast_nonneg _
      calc (Pi_large.card : ℝ) * (16 * L) ≤ (Pi_large.card : ℝ) * (2 * (H : ℝ)) :=
            mul_le_mul_of_nonneg_left h16 hnn
        _ ≤ 2 * (N : ℝ) := hsum_ge.trans hgap_r
    rw [show (1 / 8 : ℝ) * ((N : ℝ) / L) = (2 * (N : ℝ)) / (16 * L) by ring]
    rw [le_div_iff₀ (show (0 : ℝ) < 16 * L by positivity)]
    linarith
  linarith

lemma sieve_term_upper_bound {N H z k h c : ℕ} (hN_ge1 : 1 ≤ N)
    (hh1 : 1 ≤ h) (hhH : h ≤ H) (hc : c = 4 * h - 1 ∨ c = 4 * h + 1)
    (hz_ge3 : 3 ≤ z)
    (hL_pos : 0 < 𝒜        (N : ℝ))
    (hu_ge_300 : 300 ≤ 𝒜        (𝒜        (N : ℝ)))
    (hH_le : (H : ℝ) ≤ 9 * 𝒜        (N : ℝ))
    (hz_le_exp : (z : ℝ) ≤ 𝒞        (𝒜        (N : ℝ) / (200 * 𝒜        (𝒜        (N : ℝ)))))
    (hexp_lt_z1 : 𝒞        (𝒜        (N : ℝ) / (200 * 𝒜        (𝒜        (N : ℝ)))) < (z : ℝ) + 1)
    (hk_ge : 54 + 24 * 𝒜        (𝒜        (N : ℝ)) ≤ (k : ℝ))
    (hk_lt : (k : ℝ) < 55 + 24 * 𝒜        (𝒜        (N : ℝ))) :
    (((𝒥            (N + 1)).filter
        (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ) ≤
      4 * (N : ℝ) / (1000 * 𝒜        (N : ℝ) ^ 2) +
        51 * 𝒜        (N : ℝ) * 𝒞        (𝒜        (N : ℝ) / 3) := by
  let L := 𝒜        (N : ℝ)
  let u := 𝒜        L
  let t := L / (200 * u)
  have hu_pos : 0 < u := by linarith
  have hexp_u : 𝒞        u = L := 𝓑            hL_pos
  have hL_ge_u3 : u ^ 3 / 6 ≤ L := by
    have h1 := exp_ge_pow_div_fact hu_pos.le 3
    rw [hexp_u] at h1
    norm_num [𝓰            ] at h1
    exact h1
  have hz_ge1 : 1 ≤ z := by omega
  have hu3_ge : 15000 * u ≤ u ^ 3 / 6 := by
    have hu2 : 90000 ≤ u ^ 2 := by nlinarith only [hu_ge_300]
    have hu3 : 90000 * u ≤ u ^ 3 := by
      calc 90000 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hu2 hu_pos.le
        _ = u ^ 3 := by ring
    linarith only [hu3]
  have ht_ge : (75 : ℝ) ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu3_ge, hL_ge_u3]
  have hlog_z_le : 𝒜        (z : ℝ) ≤ t := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    calc 𝒜        (z : ℝ) ≤ 𝒜        (𝒞        t) := 𝒴               hz_pos hz_le_exp
      _ = t := 𝓆            t
  have hloglog_z_le : 𝒜        (𝒜        (z : ℝ)) ≤ u := by
    have hz_ge_e : 𝒞        1 ≤ (z : ℝ) := by
      have : 𝒞        1 ≤ 3 := by linarith [𝔘                 ]
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge3
      linarith
    have hlogz_ge1 : 1 ≤ 𝒜        (z : ℝ) := by
      calc (1 : ℝ) = 𝒜        (𝒞        1) := (𝓆            1).symm
        _ ≤ 𝒜        (z : ℝ) := 𝒴               (𝒿            1) hz_ge_e
    have ht_le_L : t ≤ L := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc 𝒜        (𝒜        (z : ℝ)) ≤ 𝒜        L := 𝒴               (by linarith) (hlog_z_le.trans ht_le_L)
      _ = u := rfl
  have hloglog_z1_ge : u - 6 - 𝒜        u ≤ 𝒜        (𝒜        ((z : ℝ) + 1)) := by
    have h1 : t < 𝒜        ((z : ℝ) + 1) := by
      calc t = 𝒜        (𝒞        t) := (𝓆            t).symm
        _ < 𝒜        ((z : ℝ) + 1) := 𝓼               (𝒿            t) hexp_lt_z1
    have h2 : 𝒜        t ≤ 𝒜        (𝒜        ((z : ℝ) + 1)) :=
      𝒴               (by linarith) h1.le
    have hlog_t : 𝒜        t = u - 𝒜        200 - 𝒜        u := by
      dsimp [t]
      rw [𝔅            hL_pos.ne' (by positivity), 𝓐            (by norm_num) hu_pos.ne']
      dsimp [u]
      ring
    linarith [log_200_le]
  have hk2_le : (2 * k : ℝ) ≤ 49 * u := by nlinarith [hu_ge_300]
  have hk21_le : (2 * k + 1 : ℝ) ≤ 50 * L := by
    have h1 : u ≤ L := by linarith [𝒹                          hL_pos]
    nlinarith [hu_ge_300]
  let P := (𝒦          5 z).filter (fun p => p.Prime ∧ ¬ p ∣ badProd h)
  let U : ℝ := ∑ p ∈ P, (3 : ℝ) / p
  have hP_sub : P ⊆ 𝒩            z := by
    intro p hp
    rw [𝒢                , 𝒬             ] at hp
    exact 𝒲.mpr                ⟨hp.1.2, hp.2.1⟩
  have hU_upper : U ≤ 27 + 12 * u := by
    have hsum : ∑ p ∈ P, (1 : ℝ) / p ≤ 9 + 4 * u := by
      calc ∑ p ∈ P, (1 : ℝ) / p
          ≤ ∑ p ∈ 𝒩            z, (1 : ℝ) / p :=
            𝒯                                     hP_sub (fun _ _ _ => by positivity)
        _ ≤ 9 + 4 * 𝒜        (𝒜        z) := sum_inv_primes_upper hz_ge3
        _ ≤ 9 + 4 * u := by linarith [hloglog_z_le]
    have hU3 : U = 3 * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [𝓀             ]
      refine 𝒱                rfl fun p _ => by ring
    linarith
  have h4U_le : 4 * U ≤ (2 * k : ℝ) := by linarith
  have hbrun := brun_sieve_triple (N := N) hh1 hc hz_ge1 h4U_le
  have hbad_ge2 : 2 ≤ badProd h := by
    unfold badProd
    have : 1 * (4 * 1 - 1) * (4 * 1 + 1) ≤ h * (4 * h - 1) * (4 * h + 1) := by
      gcongr
    omega
  have hbad_le : (badProd h : ℝ) ≤ 15000 * L ^ 3 := by
    have hh_le : (h : ℝ) ≤ 9 * L := by
      have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
      exact this.trans hH_le
    have hbad_nat : badProd h ≤ h * (4 * h) * (5 * h) := by
      unfold badProd
      gcongr <;> omega
    have hbad_r : (badProd h : ℝ) ≤ 20 * (h : ℝ) ^ 3 := by
      have : (badProd h : ℝ) ≤ (h : ℝ) * (4 * (h : ℝ)) * (5 * (h : ℝ)) := by exact_mod_cast hbad_nat
      linarith [show (h : ℝ) * (4 * (h : ℝ)) * (5 * (h : ℝ)) = 20 * (h : ℝ) ^ 3 by ring]
    calc (badProd h : ℝ) ≤ 20 * (h : ℝ) ^ 3 := hbad_r
      _ ≤ 20 * (9 * L) ^ 3 := by gcongr
      _ = 14580 * L ^ 3 := by ring
      _ ≤ 15000 * L ^ 3 := by
          have : 0 ≤ L ^ 3 := by positivity
          linarith
  have hbad_sum : ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p ≤ 5 + 𝒜        u := by
    have hlogB : 𝒜        (badProd h : ℝ) ≤ 10 + 3 * u := by
      have hpos : (0 : ℝ) < (badProd h : ℝ) := by exact_mod_cast (by omega : 0 < badProd h)
      calc 𝒜        (badProd h : ℝ)
          ≤ 𝒜        (15000 * L ^ 3) := 𝒴               hpos hbad_le
        _ = 𝒜        15000 + 𝒜        (L ^ 3) := 𝓐            (by norm_num) (by positivity)
        _ = 𝒜        15000 + 3 * u := by rw [𝓜           ]; norm_num; rfl
        _ ≤ 10 + 3 * u := by linarith [log_15000_le]
    have h2B1 : 2 * 𝒜        (badProd h : ℝ) + 1 ≤ 9 * u := by nlinarith [hu_ge_300]
    have hlog2B1 : 𝒜        (2 * 𝒜        (badProd h : ℝ) + 1) ≤ 3 + 𝒜        u := by
      have hpos : (0 : ℝ) < 2 * 𝒜        (badProd h : ℝ) + 1 := by
        have : (0 : ℝ) ≤ 𝒜        (badProd h : ℝ) :=
          𝓻               (by exact_mod_cast (by omega : 1 ≤ badProd h))
        linarith
      calc 𝒜        (2 * 𝒜        (badProd h : ℝ) + 1)
          ≤ 𝒜        (9 * u) := 𝒴               hpos h2B1
        _ = 𝒜        9 + 𝒜        u := 𝓐            (by norm_num) hu_pos.ne'
        _ ≤ 3 + 𝒜        u := by linarith [log_9_le]
    exact (sum_inv_primeFactors_le hbad_ge2).trans (by linarith)
  have hcover_P : 𝒩            z ⊆ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)) := by
    intro p hp
    rw [𝒲               ] at hp
    by_cases hp2 : p = 2
    · subst hp2; simp
    · by_cases hp3 : p = 3
      · subst hp3; simp
      · refine 𝓂                        (𝓂                        ?_)
        have hp5 : 5 ≤ p := by
          have : p ≠ 4 := fun h4 => by subst h4; exact absurd hp.2 (by decide)
          have := hp.2.two_le
          omega
        by_cases hdvd : p ∣ badProd h
        · exact 𝓛                      _ (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, by omega⟩)
        · exact 𝓢                     _ (𝒢.mpr                 ⟨𝒬.mpr              ⟨hp5, hp.1⟩, hp.2, hdvd⟩)
  have hsum_P_ge : (5 / 6 : ℝ) * u ≤ ∑ p ∈ P, (1 : ℝ) / p := by
    have hsub_sum : ∑ p ∈ 𝒩            z, (1 : ℝ) / p ≤
        1 / 2 + 1 / 3 + (∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p := by
      have hunion : ∑ p ∈ P ∪ (badProd h).primeFactors, (1 : ℝ) / p ≤
          (∑ p ∈ P, (1 : ℝ) / p) + ∑ p ∈ (badProd h).primeFactors, (1 : ℝ) / p := by
        have hinter := 𝔬                      (s₁ := P) (s₂ := (badProd h).primeFactors)
          (f := fun p : ℕ => (1 : ℝ) / p)
        have hnn : 0 ≤ ∑ p ∈ P ∩ (badProd h).primeFactors, (1 : ℝ) / p :=
          𝓗                 fun _ _ => by positivity
        linarith only [hinter, hnn]
      have h1 : ∑ p ∈ 𝒩            z, (1 : ℝ) / p ≤
          ∑ p ∈ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)), (1 : ℝ) / p :=
        𝒯                                     hcover_P (fun _ _ _ => by positivity)
      have h2step : ∑ p ∈ insert 2 (insert 3 (P ∪ (badProd h).primeFactors)), (1 : ℝ) / p ≤
          (1 : ℝ) / 2 + ∑ p ∈ insert 3 (P ∪ (badProd h).primeFactors), (1 : ℝ) / p := by
        by_cases h2 : 2 ∈ insert 3 (P ∪ (badProd h).primeFactors)
        · rw [𝓿                       h2]
          linarith only
        · rw [𝓈                 h2]
          norm_num
      have h3step : ∑ p ∈ insert 3 (P ∪ (badProd h).primeFactors), (1 : ℝ) / p ≤
          (1 : ℝ) / 3 + ∑ p ∈ P ∪ (badProd h).primeFactors, (1 : ℝ) / p := by
        by_cases h3 : 3 ∈ P ∪ (badProd h).primeFactors
        · rw [𝓿                       h3]
          linarith only
        · rw [𝓈                 h3]
          norm_num
      linarith only [h1, h2step, h3step, hunion]
    have hlow := sum_inv_primes_lower (by omega : 2 ≤ z)
    have hlog_u : 𝒜        u ≤ 3 + u / 24 := by
      have h1 : 𝒜        u = 𝒜        24 + 𝒜        (u / 24) := by
        rw [← 𝓐            (by norm_num) (by positivity)]
        congr 1
        ring
      have h2 : 𝒜        (u / 24) ≤ u / 24 - 1 := 𝒹                          (by positivity)
      linarith [log_24_le]
    linarith [hloglog_z1_ge, hbad_sum, hu_ge_300]
  have hU_ge : 2 * u + 𝒜        1000 ≤ U := by
    have hU3 : U = 3 * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [𝓀             ]
      refine 𝒱                rfl fun p _ => by ring
    linarith [log_1000_le, hu_ge_300]
  have hexp_negU : 𝒞        (-U) ≤ 1 / (1000 * L ^ 2) := by
    have h1 : 𝒞        (-U) ≤ 𝒞        (-(2 * u + 𝒜        1000)) := by gcongr
    have h2 : 𝒞        (-(2 * u + 𝒜        1000)) = 1 / (1000 * L ^ 2) := by
      rw [𝔤           , 𝓵           , 𝓑            (by norm_num)]
      have h2u : 𝒞        (2 * u) = L ^ 2 := by
        rw [show (2 : ℝ) * u = (2 : ℕ) * u by norm_num, 𝓓               , hexp_u]
      rw [h2u, one_div, mul_comm]
    exact h1.trans_eq h2
  have hmain_term : 2 * ((N : ℝ) + 1) * 𝒞        (-U) ≤ 4 * (N : ℝ) / (1000 * L ^ 2) := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    calc 2 * ((N : ℝ) + 1) * 𝒞        (-U)
        ≤ 2 * (2 * (N : ℝ)) * (1 / (1000 * L ^ 2)) := by gcongr
      _ = 4 * (N : ℝ) / (1000 * L ^ 2) := by ring
  have h3z_pow : (3 * (z : ℝ)) ^ (2 * k) ≤ 𝒞        (L / 3) := by
    have h3z_pos : (0 : ℝ) < 3 * (z : ℝ) := by positivity
    have hlog_3z : 𝒜        (3 * (z : ℝ)) ≤ L / (150 * u) := by
      rw [𝓐            (by norm_num) (by positivity)]
      have hdiff : (2 : ℝ) + t ≤ L / (150 * u) := by
        have h2600 : 2 ≤ L / (600 * u) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hu3_ge, hL_ge_u3, hu_pos]
        dsimp [t]
        have heq : L / (150 * u) - L / (200 * u) = L / (600 * u) := by
          field_simp [hu_pos.ne']
          ring
        linarith only [h2600, heq]
      linarith only [log_three_lt_two, hlog_z_le, hdiff]
    have hexp_eq : (3 * (z : ℝ)) ^ (2 * k) = 𝒞        ((2 * k : ℕ) * 𝒜        (3 * (z : ℝ))) := by
      rw [𝓓               , 𝓑            h3z_pos]
    rw [hexp_eq]
    have harg : ((2 * k : ℕ) : ℝ) * 𝒜        (3 * (z : ℝ)) ≤ L / 3 := by
      have hmul : ((2 * k : ℕ) : ℝ) * 𝒜        (3 * (z : ℝ)) ≤ (49 * u) * (L / (150 * u)) := by
        have h2k' : ((2 * k : ℕ) : ℝ) ≤ 49 * u := by
          rw [𝔩           , Nat.cast_ofNat]
          exact hk2_le
        have hlogz_nn : 0 ≤ 𝒜        (3 * (z : ℝ)) := 𝓻               (by
          have hz1r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
          linarith only [hz1r])
        exact mul_le_mul h2k' hlog_3z hlogz_nn (by positivity)
      have h49 : (49 * u) * (L / (150 * u)) = (49 / 150) * L := by
        field_simp [hu_pos.ne']
      linarith only [hmul, h49, hL_pos]
    exact 𝔡.mpr               harg
  have hz1_le : (z : ℝ) + 1 ≤ 𝒞        (L / 3) := by
    have h1 : (z : ℝ) + 1 ≤ 𝒞        t + 1 := by linarith only [hz_le_exp]
    have h2 : 𝒞        t + 1 ≤ 2 * 𝒞        t := by
      have hge1 : (1 : ℝ) ≤ 𝒞        t := 𝕝               (by linarith only [ht_ge])
      linarith only [hge1]
    have h3 : 2 * 𝒞        t ≤ 𝒞        (t + 1) := by
      have h2e : (2 : ℝ) ≤ 𝒞        1 := by linarith only [𝓲                 ]
      calc 2 * 𝒞        t ≤ 𝒞        1 * 𝒞        t :=
            mul_le_mul_of_nonneg_right h2e (𝒿            t).le
        _ = 𝒞        (t + 1) := by rw [← 𝓵           ]; ring_nf
    have ht1 : t + 1 ≤ L / 3 := by
      have hdiv : t ≤ L / 6 := by
        dsimp [t]
        exact div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith only [hu_ge_300])
      have hL6 : 6 ≤ L := by linarith only [hu3_ge, hL_ge_u3, hu_ge_300]
      linarith only [hdiv, hL6]
    calc (z : ℝ) + 1 ≤ 2 * 𝒞        t := h1.trans h2
      _ ≤ 𝒞        (t + 1) := h3
      _ ≤ 𝒞        (L / 3) := 𝔡.mpr               ht1
  have herr_term : (z : ℝ) + 1 + (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k) ≤
      51 * L * 𝒞        (L / 3) := by
    have hL1 : 1 ≤ L := by linarith only [hu3_ge, hL_ge_u3, hu_ge_300]
    have hexp_nn : 0 ≤ 𝒞        (L / 3) := (𝒿            _).le
    have h2k1_nn : 0 ≤ 2 * (k : ℝ) + 1 := by positivity
    have hpow_le : (3 * (z : ℝ)) ^ (2 * k) ≤ 𝒞        (L / 3) := h3z_pow
    have hmul1 : (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k) ≤ (50 * L) * 𝒞        (L / 3) :=
      mul_le_mul hk21_le hpow_le (by positivity) (by positivity)
    have h50 : (50 * L + 1) * 𝒞        (L / 3) ≤ (51 * L) * 𝒞        (L / 3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hL1]) hexp_nn
    linarith only [hz1_le, hmul1, h50]
  have hbrun' :
      ((((𝒥            (N + 1)).filter
        (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)).card : ℝ)) ≤
      2 * ((N : ℝ) + 1) * 𝒞        (-U) +
        ((z : ℝ) + 1 + (2 * (k : ℝ) + 1) * (3 * (z : ℝ)) ^ (2 * k)) := by
    linarith only [hbrun]
  exact hbrun'.trans (add_le_add hmain_term herr_term)

end OEIS_A374613

open OEIS_A374613

theorem OMA.solution : type_of% @OMA.S_oeis_a374613.main := by
  classical
  by_contra hnot
  have hfin : Set.Finite {p : ℕ | p.Prime ∧ ∃ q : ℕ,
      q.Prime ∧ p < q ∧ (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      ¬ (2 * (p + q) - 1).Prime ∧ ¬ (2 * (p + q) + 1).Prime} := Set.not_infinite.mp hnot
  let P₀ : ℕ := max 3 (hfin.toFinset.sup id + 1)
  have hP₀_ge3 : 3 ≤ P₀ := le_max_left _ _
  have hnot_mem : ∀ p : ℕ, p.Prime → P₀ ≤ p →
      (2 * (p + nextPrime p) - 1).Prime ∨ (2 * (p + nextPrime p) + 1).Prime := by
    intro p hp hge
    have hp_not_fin : p ∉ hfin.toFinset := by
      intro hmem
      have hsup : p ≤ hfin.toFinset.sup id := 𝕄             (f := id) hmem
      have : p < P₀ := lt_of_le_of_lt hsup (lt_of_lt_of_le (𝔢                _) (le_max_right 3 _))
      omega
    have hp_not_set : p ∉ {p : ℕ | p.Prime ∧ ∃ q : ℕ,
        q.Prime ∧ p < q ∧ (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
        ¬ (2 * (p + q) - 1).Prime ∧ ¬ (2 * (p + q) + 1).Prime} := by
      simpa using hp_not_fin
    by_contra hneither
    push Not at hneither
    exact hp_not_set ⟨hp, nextPrime p, nextPrime_prime p, lt_nextPrime p,
      fun r h1 h2 => not_prime_between_nextPrime h1 h2, hneither.1, hneither.2⟩
  obtain ⟨N, hN_ge_2, hL_ge_exp, hL_ge_P₀⟩ := exists_N_param P₀
  let L : ℝ := 𝒜        (N : ℝ)
  let u : ℝ := 𝒜        L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge_1e8 : (100000000 : ℝ) ≤ L := by
    have h1 : (300 : ℝ) ^ 4 / 24 ≤ 𝒞        300 := exp_ge_pow_div_fact (by norm_num) 4
    have h2 : (100000000 : ℝ) ≤ (300 : ℝ) ^ 4 / 24 := by norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  have hu_ge_300 : (300 : ℝ) ≤ u := by
    have h1 := 𝒴               (𝒿            300) hL_ge_exp
    rwa [𝓆           ] at h1
  have hu_pos : 0 < u := by linarith
  have hexp_u : 𝒞        u = L := 𝓑            hL_pos
  have hL_ge_u3 : u ^ 3 / 6 ≤ L := by
    have h1 := exp_ge_pow_div_fact hu_pos.le 3
    rw [hexp_u] at h1
    norm_num [𝓰            ] at h1
    exact h1
  have hexp_L : 𝒞        L = (N : ℝ) := 𝓑            hN_pos
  have hNL_pos : 0 < (N : ℝ) / L := by positivity
  obtain ⟨H, hH_ge, hH_le, hH_ge1⟩ := exists_H_param L (by linarith)
  have hPi_small_ge := pi_small_lower_bound P₀ N H hN_ge_2 hL_ge_P₀ hL_ge_1e8 hH_ge
  let Pi_small := ((𝒦          P₀ N).filter 𝔄        ).filter (fun p => nextPrime p - p ≤ 2 * H)
  let A : ℕ → ℕ → Finset ℕ := fun h c =>
    (𝒥            (N + 1)).filter (fun n => n.Prime ∧ (n + 2 * h).Prime ∧ (4 * n + c).Prime)
  have hcover_small : Pi_small ⊆ (𝒦          1 H).biUnion (fun h => A h (4 * h - 1) ∪ A h (4 * h + 1)) := by
    intro p hp
    rw [𝒢                , 𝒢                , 𝒬             ] at hp
    rcases hp with ⟨⟨⟨hp_P₀, hp_N⟩, hp_prime⟩, hgap_le⟩
    have hp_ge3 : 3 ≤ p := hP₀_ge3.trans hp_P₀
    have hq_prime : (nextPrime p).Prime := nextPrime_prime p
    have hq_gt : p < nextPrime p := lt_nextPrime p
    have hq_ge3 : 3 ≤ nextPrime p := by omega
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
    have hq_odd : nextPrime p % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
    have heven : (nextPrime p - p) % 2 = 0 := by omega
    let h := (nextPrime p - p) / 2
    have h2h : nextPrime p - p = 2 * h := by omega
    have hq_eq : nextPrime p = p + 2 * h := by omega
    have hh1 : 1 ≤ h := by omega
    have hhH : h ≤ H := by omega
    refine 𝒻.mpr                  ⟨h, 𝒬.mpr              ⟨hh1, hhH⟩, ?_⟩
    have hcond := hnot_mem p hp_prime hp_P₀
    have h4m : 2 * (p + nextPrime p) - 1 = 4 * p + (4 * h - 1) := by omega
    have h4p : 2 * (p + nextPrime p) + 1 = 4 * p + (4 * h + 1) := by omega
    rcases hcond with hm | hp'
    · refine 𝓢                     _ (𝒢.mpr                 ⟨𝒪.mpr                (by omega), ?_⟩)
      rw [← hq_eq, ← h4m]
      exact ⟨hp_prime, hq_prime, hm⟩
    · refine 𝓛                      _ (𝒢.mpr                 ⟨𝒪.mpr                (by omega), ?_⟩)
      rw [← hq_eq, ← h4p]
      exact ⟨hp_prime, hq_prime, hp'⟩
  have hPi_small_sum : (Pi_small.card : ℝ) ≤
      ∑ h ∈ 𝒦          1 H, (((A h (4 * h - 1)).card : ℝ) + ((A h (4 * h + 1)).card : ℝ)) := by
    have hnat : Pi_small.card ≤ ∑ h ∈ 𝒦          1 H, ((A h (4 * h - 1)).card + (A h (4 * h + 1)).card) := by
      calc Pi_small.card
          ≤ ((𝒦          1 H).biUnion (fun h => A h (4 * h - 1) ∪ A h (4 * h + 1))).card :=
            𝓅                   hcover_small
        _ ≤ ∑ h ∈ 𝒦          1 H, (A h (4 * h - 1) ∪ A h (4 * h + 1)).card := 𝕗                     
        _ ≤ ∑ h ∈ 𝒦          1 H, ((A h (4 * h - 1)).card + (A h (4 * h + 1)).card) := by
            refine 𝒳                 fun h _ => 𝔈                    _ _
    exact_mod_cast hnat
  have ht_ge : (75 : ℝ) ≤ L / (200 * u) := by
    have hu3_ge : 15000 * u ≤ u ^ 3 / 6 := by
      have hu2 : 90000 ≤ u ^ 2 := by nlinarith only [hu_ge_300]
      have hu3 : 90000 * u ≤ u ^ 3 := by
        calc 90000 * u ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right hu2 hu_pos.le
          _ = u ^ 3 := by ring
      linarith only [hu3]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu3_ge, hL_ge_u3]
  obtain ⟨z, hz_ge3, hz_le_exp, hexp_lt_z1⟩ := exists_z_param (L / (200 * u)) ht_ge
  obtain ⟨k, hk_ge, hk_lt⟩ := exists_k_param u hu_pos.le
  have hsum_A : (Pi_small.card : ℝ) ≤
      (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * 𝒞        (L / 3)) := by
    calc (Pi_small.card : ℝ)
        ≤ ∑ h ∈ 𝒦          1 H, (((A h (4 * h - 1)).card : ℝ) + ((A h (4 * h + 1)).card : ℝ)) :=
          hPi_small_sum
      _ ≤ ∑ _h ∈ 𝒦          1 H,
            (2 * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * 𝒞        (L / 3))) := by
          refine 𝒳                 fun h hh => ?_
          have hh1 : 1 ≤ h := (𝒬.mp              hh).1
          have hhH : h ≤ H := (𝒬.mp              hh).2
          have h1 := sieve_term_upper_bound (by omega) hh1 hhH (Or.inl rfl) hz_ge3
            hL_pos hu_ge_300 hH_le hz_le_exp hexp_lt_z1 hk_ge hk_lt
          have h2 := sieve_term_upper_bound (by omega) hh1 hhH (Or.inr rfl) hz_ge3
            hL_pos hu_ge_300 hH_le hz_le_exp hexp_lt_z1 hk_ge hk_lt
          linarith
      _ = (H : ℝ) * (2 * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * 𝒞        (L / 3))) := by
          rw [𝒷               , nsmul_eq_mul, Nat.card_Icc]
          simp
      _ = (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * 𝒞        (L / 3)) := by ring
  have hmain_part : (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2)) ≤ (72 / 1000 : ℝ) * ((N : ℝ) / L) := by
    have h2H : 2 * (H : ℝ) ≤ 18 * L := by linarith
    have hnn : 0 ≤ 4 * (N : ℝ) / (1000 * L ^ 2) := by positivity
    calc (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2))
        ≤ (18 * L) * (4 * (N : ℝ) / (1000 * L ^ 2)) := mul_le_mul_of_nonneg_right h2H hnn
      _ = (72 / 1000 : ℝ) * ((N : ℝ) / L) := by
          field_simp [hL_pos.ne']
          ring
  have herr_part : (2 * (H : ℝ)) * (51 * L * 𝒞        (L / 3)) ≤ (1 / 24 : ℝ) * ((N : ℝ) / L) := by
    have h2H : 2 * (H : ℝ) ≤ 18 * L := by linarith
    have hprod1 : (2 * (H : ℝ)) * (51 * L * 𝒞        (L / 3)) ≤ 918 * L ^ 2 * 𝒞        (L / 3) := by
      have hnn : 0 ≤ 51 * L * 𝒞        (L / 3) := by positivity
      calc (2 * (H : ℝ)) * (51 * L * 𝒞        (L / 3))
          ≤ (18 * L) * (51 * L * 𝒞        (L / 3)) := mul_le_mul_of_nonneg_right h2H hnn
        _ = 918 * L ^ 2 * 𝒞        (L / 3) := by ring
    have hexp23 : 24 * 918 * L ^ 3 ≤ 𝒞        (2 * L / 3) := by
      have hpow4 : (2 * L / 3) ^ 4 / 24 ≤ 𝒞        (2 * L / 3) :=
        exp_ge_pow_div_fact (by positivity) 4
      have h1 : 24 * 918 * L ^ 3 ≤ (2 * L / 3) ^ 4 / 24 := by
        have hcoef : (24 * 918 : ℝ) ≤ (16 / 1944 : ℝ) * L := by linarith [hL_ge_1e8]
        have hmul : 24 * 918 * L ^ 3 ≤ ((16 / 1944 : ℝ) * L) * L ^ 3 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        linarith [show ((16 / 1944 : ℝ) * L) * L ^ 3 = (2 * L / 3) ^ 4 / 24 by ring]
      exact h1.trans hpow4
    have hfinal : 918 * L ^ 2 * 𝒞        (L / 3) ≤ (1 / 24 : ℝ) * ((N : ℝ) / L) := by
      rw [show (1 / 24 : ℝ) * ((N : ℝ) / L) = (N : ℝ) / (24 * L) by ring,
        le_div_iff₀ (show (0 : ℝ) < 24 * L by positivity)]
      have hmul : 24 * 918 * L ^ 3 * 𝒞        (L / 3) ≤ 𝒞        (2 * L / 3) * 𝒞        (L / 3) :=
        mul_le_mul_of_nonneg_right hexp23 (𝒿            _).le
      have hexp_eq : 𝒞        (2 * L / 3) * 𝒞        (L / 3) = (N : ℝ) := by
        rw [← 𝓵           , show 2 * L / 3 + L / 3 = L by ring, hexp_L]
      have hlhs : 918 * L ^ 2 * 𝒞        (L / 3) * (24 * L) =
          24 * 918 * L ^ 3 * 𝒞        (L / 3) := by ring
      linarith only [hlhs, hmul, hexp_eq]
    exact hprod1.trans hfinal
  have hcontra : (1 / 8 : ℝ) * ((N : ℝ) / L) ≤ (72 / 1000 + 1 / 24 : ℝ) * ((N : ℝ) / L) := by
    calc (1 / 8 : ℝ) * ((N : ℝ) / L) ≤ (Pi_small.card : ℝ) := hPi_small_ge
      _ ≤ (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2) + 51 * L * 𝒞        (L / 3)) := hsum_A
      _ = (2 * (H : ℝ)) * (4 * (N : ℝ) / (1000 * L ^ 2)) +
            (2 * (H : ℝ)) * (51 * L * 𝒞        (L / 3)) := by ring
      _ ≤ (72 / 1000 : ℝ) * ((N : ℝ) / L) + (1 / 24 : ℝ) * ((N : ℝ) / L) :=
          add_le_add hmain_part herr_part
      _ = (72 / 1000 + 1 / 24 : ℝ) * ((N : ℝ) / L) := by ring
  nlinarith [hNL_pos]



