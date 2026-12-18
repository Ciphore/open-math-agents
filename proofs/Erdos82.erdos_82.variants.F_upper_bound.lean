import FormalConjectures.ErdosProblems.«82»
open Finset renaming mem_filter → 𝒜,univ → 𝒞,range_orderEmbOfFin → 𝒢,mem_univ → 𝒦,sum_le_sum → 𝒯,sum_congr → 𝒰,subset_univ → 𝒱,sum_const → 𝒳,disjoint_left → 𝒵,sum_subset → 𝒸,range → 𝒹,mem_sdiff → 𝒻,Icc → 𝒽,sum_eq_zero → 𝒾,single_le_sum → 𝒿,sum_add_distrib → 𝓀,sum_nonneg → 𝓁,prod_nonneg → 𝓅,mem_powersetCard → 𝓆,mul_sum → 𝓇,prod_congr → 𝓈,prod_coe_sort → 𝓉,card_le_card → 𝓊,mem_range → 𝓍,card_union_of_disjoint → 𝓎,sum_comm → 𝓏,mem_Icc → 𝓒,filter_subset → 𝓓,card_univ → 𝓔,sum_coe_sort → 𝓖,card_powersetCard → 𝓘,mem_product → 𝓚,sum_sub_distrib → 𝓜,mem_union → 𝓦,card_product → 𝓪,sum_mul → 𝓫,prod_eq_one → 𝓬,mem_erase → 𝓲,prod_mul_distrib → 𝓳,card_bij → 𝓶,sum_bij → 𝓸,mem_coe → 𝓹,sum_filter → 𝔂,prod_const → 𝔃,card_range → 𝔄,mem_image → 𝔅,card_image_of_injective → 𝔉,prod_bij → 𝔊,exists_subset_card_eq → 𝔍,mem_union_right → 𝔓,card_biUnion_le → 𝔔,mem_union_left → 𝔖,mem_powerset → 𝔞,mem_biUnion → 𝔟,prod_union → 𝔣,sum_union → 𝔦,card_map → 𝔨,card_fin → 𝔩,mem_map → 𝔬,image → 𝔯,union_subset → 𝔹,union_sdiff_of_subset → 𝔾,sum_neg_distrib → 𝕀,sum_lt_sum → 𝕁,sum_boole → 𝕂,ssubset_univ_iff → 𝕃,sdiff_subset → 𝕄,sdiff_disjoint → 𝕆,prod_sdiff → 𝕊,prod_le_prod → 𝕌,prod_le_one → 𝕍,prod_ite → 𝕎,prod_const_one → 𝕏,notMem_union → 𝕐,mem_sigma → 𝕒,inter_eq_left → 𝕓,erase_eq_of_notMem → 𝕔,disjoint_union_left → 𝕕,card_sigma → 𝕖,card_sdiff → 𝕗,card_lt_card → 𝕘,card_le_card_of_injOn → 𝕙,card_image_le → 𝕚,card_erase_add_one → 𝕛
open Fintype renaming prod_sum → 𝓋,card_fin → 𝓌,sum_equiv → 𝓐,sum_prod_type → 𝓥,card_eq_nat_card → 𝔐,card_coe → 𝔢,sum_bool → 𝔵,prod_equiv → 𝔶,card_congr → 𝔷,card → 𝔸
open Function.Embedding renaming coeFn_mk → 𝓷
open Nat renaming choose → 𝒬,cast_nonneg → 𝒷,factorial → 𝓃,descFactorial_eq_factorial_mul_choose → 𝓑,cast_le → 𝓨,mul_le_mul_right → 𝓩,log_mono_right → 𝓭,descFactorial_le_pow → 𝓴,mul_le_mul → 𝓼,mul_div_le → 𝓽,pow_le_pow_right → 𝓾,add_le_add_right → 𝓿,lt_succ_self → 𝔏,add_one_mul_choose_eq → 𝔒,le_mul_of_pos_right → 𝔜,choose_symm_half → 𝔡,pow_log_le_self → 𝔤,pow_le_pow_left → 𝔥,factorial_succ → 𝔧,factorial_pos → 𝔫,mul_comm → 𝔲,card_Icc → 𝔳,le_ceil → 𝔴
open Real renaming sqrt → 𝒥,exp → 𝒩,log → 𝒪,rpow_natCast → 𝒶,rpow_mul → 𝓂,sum_le_exp_of_nonneg → 𝓗,sqrt_pos → 𝓙,exp_one_lt_d9 → 𝓛,sq_sqrt → 𝓠,exp_pos → 𝓢,sqrt_le_sqrt → 𝓣,sqrt_nonneg → 𝓧,sqrt_eq_rpow → 𝓮,rpow_le_rpow → 𝓯,rpow_one → 𝓰,mul_rpow → 𝓱,exp_nat_mul → 𝓵,rpow_pos_of_pos → 𝓺,rpow_def_of_pos → 𝓻,sqrt_mul → 𝔀,rpow_add → 𝔁,rpow_le_rpow_of_exponent_le → 𝔇,rpow_le_rpow_of_exponent_ge → 𝔈,sqrt_sq → 𝔗,le_sqrt → 𝔘,exp_add → 𝔙,tendsto_log_atTop → 𝔚,le_log_iff_exp_le → 𝔛,one_le_rpow → 𝔪,log_nonneg → 𝔭,exp_le_exp → 𝔮,div_rpow → 𝔰,exp_sum → 𝔱,tendsto_sqrt_atTop → 𝕜,sqrt_one → 𝕝,sqrt_lt_sqrt → 𝕞,sqrt_le_left → 𝕟,rpow_nonneg → 𝕠,rpow_neg → 𝕡,rpow_lt_rpow → 𝕢,one_le_exp → 𝕣,norm_of_nonneg → 𝕤,norm_natCast → 𝕥,mul_self_sqrt → 𝕦,lt_log_iff_exp_lt → 𝕧,log_pow → 𝕨,log_pos → 𝕩,log_le_log → 𝕪,inv_rpow → 𝕫,exp_neg → 𝕬,exp_log → 𝕭,add_one_le_exp → 𝕮,abs_exp_sub_one_sub_id_le → 𝕯
open Set renaming range → 𝒲,mem_range_self → 𝒴,mem_toFinset → 𝔎,ncard_eq_toFinset_card' → 𝔑


/-! # Upper bound on F(n) for Erdős Problem 82 (Alon-Krivelevich-Sudakov) -/

namespace OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1

open SimpleGraph Filter Asymptotics

def H1 : Prop :=
  open scoped Classical in
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ U : Finset (Fin n), 2 ≤ U.card →
    (∑ G : SimpleGraph (Fin n),
      (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) *
      (∏ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2),
        if G.Adj e.1 e.2
        then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
        else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))))
    ≤ (n : ℝ) * (C₁ / (U.card : ℝ)) ^ ((U.card : ℝ) / 2)

def H2 : Prop :=
  open scoped Classical in
  ∀ C₁ : ℝ, 0 < C₁ → ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ k : ℕ, 𝒥         (n : ℝ) ≤ (k : ℝ) → k ≤ n →
      (((𝒞           : Finset (Finset (Fin n))).filter (fun U =>
        U.card = k ∧ ∃ a b : Fin n, a ≤ b ∧ (b : ℝ) - (a : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ∧
          (U.filter (· < a)).card ≤ k / (Nat.log 2 k + 1) ∧
          (U.filter (b < ·)).card ≤ k / (Nat.log 2 k + 1))).card : ℝ) *
      ((n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2)) < 1 / (2 * (n : ℝ) ^ 2)

def H3 : Prop :=
  open scoped Classical in
  ∀ c₂ : ℝ, 0 < c₂ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ k : ℕ, C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (k : ℝ) → k ≤ n →
      (∑ G : SimpleGraph (Fin n),
        (if ∃ U : Finset (Fin n), U.card = k ∧
            (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
            (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
              k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
              k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
          then (1 : ℝ) else 0) *
        (∏ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2),
          if G.Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))))
      < 1 / (2 * (n : ℝ) ^ 2)

section Helpers

open scoped Classical

private lemma prob_factor_bounds {n : ℕ} (hn : 1 ≤ n) (u v : Fin n) :
    0 ≤ (1 / 4 + (u : ℝ) / (2 * n)) * (1 / 4 + (v : ℝ) / (2 * n)) ∧
    (1 / 4 + (u : ℝ) / (2 * n)) * (1 / 4 + (v : ℝ) / (2 * n)) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound (w : Fin n) : 0 ≤ 1 / 4 + (w : ℝ) / (2 * n) ∧ 1 / 4 + (w : ℝ) / (2 * n) ≤ 1 := by
    have hw0 : (0 : ℝ) ≤ w := 𝒷               w
    have hw1 : (w : ℝ) ≤ n := 𝓨.mpr           w.isLt.le
    constructor
    · positivity
    · have h1 : (w : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
  obtain ⟨hu0, hu1⟩ := hbound u
  obtain ⟨hv0, hv1⟩ := hbound v
  exact ⟨mul_nonneg hu0 hv0, mul_le_one₀ hu1 hv0 hv1⟩

private lemma weight_nonneg {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    0 ≤ ∏ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2),
      if G.Adj e.1 e.2
      then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
      else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n)) := by
  refine 𝓅                  fun e _ => ?_
  obtain ⟨h0, h1⟩ := prob_factor_bounds hn e.1 e.2
  split_ifs
  · exact h0
  · linarith

private lemma sum_weight_eq_one (n : ℕ) :
    (∑ G : SimpleGraph (Fin n),
      ∏ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2),
        if G.Adj e.1 e.2
        then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
        else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))) = 1 := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let eGraph : SimpleGraph (Fin n) ≃ ({p : Fin n × Fin n // p ∈ E} → Bool) :=
    { toFun := fun G e => decide (G.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            if h : u < v then f ⟨(u, v), 𝒜.mpr                 ⟨𝒦               _, h⟩⟩ = true
            else if h' : v < u then f ⟨(v, u), 𝒜.mpr                 ⟨𝒦               _, h'⟩⟩ = true
            else False
          symm := ⟨by
            intro u v h
            rcases lt_trichotomy u v with huv | rfl | hvu
            · have hn : ¬ v < u := lt_asymm huv
              simpa [huv, hn] using h
            · simp at h
            · have hn : ¬ u < v := lt_asymm hvu
              simpa [hvu, hn] using h⟩
          loopless := ⟨by
            intro u h
            simp at h⟩ }
      left_inv := fun G => by
        ext u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv]
        · simp
        · have hn : ¬ u < v := lt_asymm hvu
          simp [hn, hvu, G.adj_comm]
      right_inv := fun f => by
        ext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (𝒜.mp                 he).2
        simp [huv] }
  let q : {p : Fin n × Fin n // p ∈ E} → ℝ := fun e =>
    (1 / 4 + (e.1.1 : ℝ) / (2 * n)) * (1 / 4 + (e.1.2 : ℝ) / (2 * n))
  have h1 :
      (∑ G : SimpleGraph (Fin n),
        ∏ e ∈ E,
          if G.Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))) =
      ∑ f : ({p : Fin n × Fin n // p ∈ E} → Bool),
        ∏ e : {p : Fin n × Fin n // p ∈ E}, if f e = true then q e else 1 - q e := by
    refine 𝓐                 eGraph _ _ fun G => ?_
    rw [← 𝓉                    E]
    refine 𝓈                 rfl fun ⟨e, he⟩ _ => ?_
    simp [eGraph, q]
  have hps := 𝓋                (fun (e : {p : Fin n × Fin n // p ∈ E}) (b : Bool) =>
    if b = true then q e else 1 - q e)
  rw [h1, ← hps]
  refine 𝓬                  fun e _ => ?_
  simp

private lemma regular_of_isRegularInduced {n : ℕ} {G : SimpleGraph (Fin n)} {S : Subgraph G}
    (hS : Erdos82.IsRegularInduced S) :
    ∃ d : ℕ, ∀ u ∈ S.verts.toFinset, (S.verts.toFinset.filter (fun v => G.Adj u v)).card = d := by
  obtain ⟨hind, d, hd⟩ := hS
  refine ⟨d, fun u hu => ?_⟩
  have hu' : u ∈ S.verts := 𝔎.mp                hu
  have h1 : (S.verts.toFinset.filter (fun v => G.Adj u v)).card =
      𝔸            (S.coe.neighborSet ⟨u, hu'⟩) := by
    rw [← 𝔢               ]
    refine 𝔷                  ?_
    exact
      { toFun := fun ⟨v, hv⟩ => ⟨⟨v, 𝔎.mp                (𝒜.mp                 hv).1⟩,
          hind.adj.mpr (𝒜.mp                 hv).2⟩
        invFun := fun ⟨⟨v, hv⟩, hadj⟩ => ⟨v, 𝒜.mpr                
          ⟨𝔎.mpr                hv, S.coe_adj_sub _ _ hadj⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [h1, 𝔐                       ]
  have h2 := hd ⟨u, hu'⟩
  dsimp only [SimpleGraph.degree, SimpleGraph.neighborFinset] at h2
  rw [@Set.toFinset_card _ _ ((fun v => Subgraph.coeFiniteAt v) ⟨u, hu'⟩),
    @𝔐                        _ ((fun v => Subgraph.coeFiniteAt v) ⟨u, hu'⟩)] at h2
  exact h2

private lemma partition_subset {n k : ℕ} (hk : 16 ≤ k) (U : Finset (Fin n)) (hU : U.card = k)
    (c₂ : ℝ) :
    (∃ a b : Fin n, a ≤ b ∧ (b : ℝ) - (a : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ∧
      (U.filter (· < a)).card ≤ k / (Nat.log 2 k + 1) ∧
      (U.filter (b < ·)).card ≤ k / (Nat.log 2 k + 1)) ∨
    (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
      k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
      k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card) := by
  set m := k / (Nat.log 2 k + 1)
  have hlog : 4 ≤ Nat.log 2 k := by
    have : Nat.log 2 16 ≤ Nat.log 2 k := 𝓭                  hk
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have hm5 : 5 * m ≤ k := by
    have hmul : (Nat.log 2 k + 1) * m ≤ k := 𝓽              k (Nat.log 2 k + 1)
    have hle : 5 * m ≤ (Nat.log 2 k + 1) * m := 𝓩                    m (by omega)
    omega
  have hm_lt : m < k - 1 - m := by omega
  have hbm_lt : k - 1 - m < k := by omega
  let e := U.orderEmbOfFin hU
  let a := e ⟨m, by omega⟩
  let b := e ⟨k - 1 - m, hbm_lt⟩
  have hab : a < b := by
    change e ⟨m, by omega⟩ < e ⟨k - 1 - m, hbm_lt⟩
    rw [e.lt_iff_lt]
    exact Fin.mk_lt_mk.mpr hm_lt
  have hlt_card : (U.filter (· < a)).card = m := by
    have himg : U.filter (· < a) = 𝔯            (fun i : Fin m => e ⟨i.1, by omega⟩) 𝒞           := by
      ext x
      simp only [𝒜                , 𝔅               , 𝒦              , true_and]
      constructor
      · rintro ⟨hxU, hxa⟩
        have hxmem : x ∈ 𝒲         e := by rw [𝒢                         ]; exact hxU
        obtain ⟨j, rfl⟩ := hxmem
        have hj : j < ⟨m, by omega⟩ := (e.lt_iff_lt).mp hxa
        exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨?_, ?_⟩
        · have : e ⟨i.1, by omega⟩ ∈ 𝒲         e := 𝒴                  _
          rwa [𝒢                         ] at this
        · exact (e.lt_iff_lt).mpr (Fin.mk_lt_mk.mpr i.isLt)
    rw [himg, 𝔉                              _ (fun i j hij => by
      have := e.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)), 𝔩              ]
  have hgt_card : (U.filter (b < ·)).card = m := by
    have himg : U.filter (b < ·) =
        𝔯            (fun i : Fin m => e ⟨k - 1 - i.1, by omega⟩) 𝒞           := by
      ext x
      simp only [𝒜                , 𝔅               , 𝒦              , true_and]
      constructor
      · rintro ⟨hxU, hbx⟩
        have hxmem : x ∈ 𝒲         e := by rw [𝒢                         ]; exact hxU
        obtain ⟨j, rfl⟩ := hxmem
        have hj : k - 1 - m < j.1 := (e.lt_iff_lt).mp hbx
        refine ⟨⟨k - 1 - j.1, by omega⟩, ?_⟩
        have hidx : (⟨k - 1 - (k - 1 - j.1), by omega⟩ : Fin k) = j := by
          apply Fin.ext
          dsimp
          omega
        rw [hidx]
      · rintro ⟨i, rfl⟩
        refine ⟨?_, ?_⟩
        · have : e ⟨k - 1 - i.1, by omega⟩ ∈ 𝒲         e := 𝒴                  _
          rwa [𝒢                         ] at this
        · exact (e.lt_iff_lt).mpr (Fin.mk_lt_mk.mpr (by omega))
    rw [himg, 𝔉                              _ (fun i j hij => by
      have := congrArg Fin.val (e.injective hij)
      dsimp at this
      exact Fin.ext (by omega)), 𝔩              ]
  by_cases hspan : (b : ℝ) - (a : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ)
  · left
    exact ⟨a, b, hab.le, hspan, hlt_card.le, hgt_card.le⟩
  · right
    have hle1 : m ≤ (U.filter (· ≤ a)).card := by
      rw [← hlt_card]
      refine 𝓊                   fun x hx => ?_
      simp only [𝒜                ] at hx ⊢
      exact ⟨hx.1, le_of_lt hx.2⟩
    have hle2 : m ≤ (U.filter (b ≤ ·)).card := by
      rw [← hgt_card]
      refine 𝓊                   fun x hx => ?_
      simp only [𝒜                ] at hx ⊢
      exact ⟨hx.1, le_of_lt hx.2⟩
    exact ⟨a, b, hab, le_of_not_ge hspan, hle1, hle2⟩

end Helpers

theorem main : H1 → H2 → H3 → type_of% @Erdos82.erdos_82.variants.F_upper_bound := by
  classical
  intro h1 h2 h3
  obtain ⟨C₁, hC₁, h_single⟩ := h1
  obtain ⟨c₂, hc₂, N₁, h_case1⟩ := h2 C₁ hC₁
  obtain ⟨C, hC, N₂, h_case2⟩ := h3 c₂ hc₂
  have htend : Tendsto (fun n : ℕ => 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ))
      atTop atTop := by
    refine Tendsto.atTop_mul_atTop₀ (𝕜.comp                       tendsto_natCast_atTop_atTop) ?_
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (𝔚.comp                      tendsto_natCast_atTop_atTop)
  have hlog_tend : Tendsto (fun n : ℕ => (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (𝔚.comp                      tendsto_natCast_atTop_atTop)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (16 / C))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp (hlog_tend.eventually_ge_atTop (1 / C))
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 1)
  let N := max (max N₁ N₂) (max (max N₃ N₄) (max N₅ 2))
  have hF_bound : ∀ n : ℕ, N ≤ n →
      (Erdos82.F n : ℝ) ≤ (C + 1) * (𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnN₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hnN₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hnN₅ : N₅ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hn)
    let bound : ℝ := C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)
    let K : ℕ := Nat.ceil bound
    have hbound16 : 16 ≤ bound := by
      have h3 := hN₃ n hnN₃
      dsimp only [bound]
      rw [mul_assoc]
      exact (div_le_iff₀' hC).mp h3
    have hlog1 : 1 ≤ C * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := (div_le_iff₀' hC).mp (hN₄ n hnN₄)
    have hbound_sqrt : 𝒥         (n : ℝ) ≤ bound := by
      dsimp only [bound]
      calc 𝒥         (n : ℝ)
          = 1 * 𝒥         (n : ℝ) := (one_mul _).symm
        _ ≤ (C * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) * 𝒥         (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlog1 (𝓧                _)
        _ = C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := by ring
    have hK16 : 16 ≤ K := by
      exact_mod_cast (hbound16.trans (𝔴           bound))
    have hK_real : bound ≤ (K : ℝ) := 𝔴           bound
    have h_exists_G : ∃ G : SimpleGraph (Fin n),
        ∀ S : Subgraph G, Erdos82.IsRegularInduced S → S.verts.ncard < K := by
      by_cases hKn : K ≤ n
      · let w : SimpleGraph (Fin n) → ℝ := fun G =>
          ∏ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2),
            if G.Adj e.1 e.2
            then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
            else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
        let bad : SimpleGraph (Fin n) → Prop := fun G =>
          ∃ S : Subgraph G, Erdos82.IsRegularInduced S ∧ K ≤ S.verts.ncard
        have hbad_sum : (∑ G : SimpleGraph (Fin n), (if bad G then (1 : ℝ) else 0) * w G) < 1 := by
          have hstep : ∀ k ∈ 𝒽          K n,
              (∑ G : SimpleGraph (Fin n),
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                  then (1 : ℝ) else 0) * w G) < 1 / (n : ℝ) ^ 2 := by
            intro k hk
            rw [𝓒             ] at hk
            have hk16 : 16 ≤ k := le_trans hK16 hk.1
            have hk2 : 2 ≤ k := by omega
            have hk_bound : bound ≤ (k : ℝ) := hK_real.trans (𝓨.mpr           hk.1)
            have hk_sqrt : 𝒥         (n : ℝ) ≤ (k : ℝ) := hbound_sqrt.trans hk_bound
            let Small := (𝒞           : Finset (Finset (Fin n))).filter (fun U =>
              U.card = k ∧ ∃ a b : Fin n, a ≤ b ∧ (b : ℝ) - (a : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ∧
                (U.filter (· < a)).card ≤ k / (Nat.log 2 k + 1) ∧
                (U.filter (b < ·)).card ≤ k / (Nat.log 2 k + 1))
            have hpt : ∀ G : SimpleGraph (Fin n),
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                  then (1 : ℝ) else 0) * w G ≤
                (∑ U ∈ Small,
                  (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) * w G) +
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                    (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                      k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                      k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
                  then (1 : ℝ) else 0) * w G := by
              intro G
              have hwG := weight_nonneg hn1 G
              by_cases hG : ∃ U : Finset (Fin n), U.card = k ∧
                  (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
              · simp only [hG, ↓reduceIte, one_mul]
                obtain ⟨U, hUk, hUreg⟩ := hG
                rcases partition_subset hk16 U hUk c₂ with hsm | hlg
                · have hUSm : U ∈ Small := 𝒜.mpr                 ⟨𝒦               _, hUk, hsm⟩
                  have hle1 : w G ≤ ∑ U' ∈ Small,
                      (if ∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d
                        then (1 : ℝ) else 0) * w G := by
                    refine 𝒿                    (f := fun U' =>
                        (if ∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d
                          then (1 : ℝ) else 0) * w G)
                      (fun U' _ => mul_nonneg (by split_ifs <;> norm_num) hwG) hUSm |>.trans_eq' ?_
                    simp [hUreg]
                  have hle2 : 0 ≤ (if ∃ U : Finset (Fin n), U.card = k ∧
                      (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                      (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
                      then (1 : ℝ) else 0) * w G := mul_nonneg (by split_ifs <;> norm_num) hwG
                  linarith
                · have hGlg : ∃ U : Finset (Fin n), U.card = k ∧
                      (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                      (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card) := ⟨U, hUk, hUreg, hlg⟩
                  have hsum0 : 0 ≤ ∑ U' ∈ Small,
                      (if ∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d
                        then (1 : ℝ) else 0) * w G :=
                    𝓁                 fun U' _ => mul_nonneg (by split_ifs <;> norm_num) hwG
                  simp only [hGlg, ↓reduceIte, one_mul]
                  linarith
              · simp only [hG, ↓reduceIte, zero_mul]
                have hsum0 : 0 ≤ ∑ U' ∈ Small,
                    (if ∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d
                      then (1 : ℝ) else 0) * w G :=
                  𝓁                 fun U' _ => mul_nonneg (by split_ifs <;> norm_num) hwG
                have hle2 : 0 ≤ (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                    (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                      k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                      k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
                    then (1 : ℝ) else 0) * w G := mul_nonneg (by split_ifs <;> norm_num) hwG
                linarith
            have hsum_le :
                (∑ G : SimpleGraph (Fin n),
                  (if ∃ U : Finset (Fin n), U.card = k ∧
                      (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                    then (1 : ℝ) else 0) * w G) ≤
                (∑ U ∈ Small, ∑ G : SimpleGraph (Fin n),
                  (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) * w G) +
                (∑ G : SimpleGraph (Fin n),
                  (if ∃ U : Finset (Fin n), U.card = k ∧
                      (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                      (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                        k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
                    then (1 : ℝ) else 0) * w G) := by
              calc (∑ G : SimpleGraph (Fin n),
                      (if ∃ U : Finset (Fin n), U.card = k ∧
                          (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                        then (1 : ℝ) else 0) * w G)
                  ≤ ∑ G : SimpleGraph (Fin n),
                      ((∑ U ∈ Small,
                        (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d
                          then (1 : ℝ) else 0) * w G) +
                      (if ∃ U : Finset (Fin n), U.card = k ∧
                          (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
                          (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
                            k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
                            k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
                        then (1 : ℝ) else 0) * w G) := 𝒯                 fun G _ => hpt G
                _ = _ := by rw [𝓀                     , 𝓏              ]
            have hb1 :
                (∑ U ∈ Small, ∑ G : SimpleGraph (Fin n),
                  (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) * w G)
                < 1 / (2 * (n : ℝ) ^ 2) := by
              have hb1a :
                  (∑ U ∈ Small, ∑ G : SimpleGraph (Fin n),
                    (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) * w G)
                  ≤ (Small.card : ℝ) * ((n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2)) := by
                calc _ ≤ ∑ U ∈ Small, (n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2) := by
                        refine 𝒯                 fun U hU => ?_
                        have hUk : U.card = k := (𝒜.mp                 hU).2.1
                        have hs := h_single n hn1 U (by omega)
                        dsimp only [w]
                        rw [hUk] at hs
                        exact hs
                  _ = _ := by rw [𝒳               , nsmul_eq_mul]
              exact hb1a.trans_lt (h_case1 n hnN₁ k hk_sqrt hk.2)
            have hb2 := h_case2 n hnN₂ k hk_bound hk.2
            have heq : 1 / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2 := by ring
            linarith
          have hpt_bad : ∀ G : SimpleGraph (Fin n),
              (if bad G then (1 : ℝ) else 0) * w G ≤
              ∑ k ∈ 𝒽          K n,
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                  then (1 : ℝ) else 0) * w G := by
            intro G
            have hwG := weight_nonneg hn1 G
            by_cases hG : bad G
            · simp only [hG, ↓reduceIte, one_mul]
              obtain ⟨S, hSreg, hSK⟩ := hG
              let U := S.verts.toFinset
              have hUk : U.card = S.verts.ncard := 𝔑                           S.verts |>.symm
              have hUle : U.card ≤ n := by
                simpa using (U.card_le_univ.trans_eq (𝓌                n))
              have hmem : U.card ∈ 𝒽          K n := 𝓒.mpr              ⟨by omega, hUle⟩
              have hUreg := regular_of_isRegularInduced hSreg
              have hex : ∃ U' : Finset (Fin n), U'.card = U.card ∧
                  (∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d) := ⟨U, rfl, hUreg⟩
              refine 𝒿                    (f := fun k =>
                  (if ∃ U' : Finset (Fin n), U'.card = k ∧
                      (∃ d : ℕ, ∀ u ∈ U', (U'.filter (fun v => G.Adj u v)).card = d)
                    then (1 : ℝ) else 0) * w G)
                (fun k _ => mul_nonneg (by split_ifs <;> norm_num) hwG) hmem |>.trans_eq' ?_
              simp [hex]
            · simp only [hG, ↓reduceIte, zero_mul]
              exact 𝓁                 fun k _ => mul_nonneg (by split_ifs <;> norm_num) hwG
          have hsum_bad :
              (∑ G : SimpleGraph (Fin n), (if bad G then (1 : ℝ) else 0) * w G) ≤
              ∑ k ∈ 𝒽          K n, ∑ G : SimpleGraph (Fin n),
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                  then (1 : ℝ) else 0) * w G := by
            calc _ ≤ ∑ G : SimpleGraph (Fin n), ∑ k ∈ 𝒽          K n,
                      (if ∃ U : Finset (Fin n), U.card = k ∧
                          (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                        then (1 : ℝ) else 0) * w G := 𝒯                 fun G _ => hpt_bad G
              _ = _ := 𝓏              
          have hIcc_ne : (𝒽          K n).Nonempty := ⟨K, 𝓒.mpr              ⟨le_rfl, hKn⟩⟩
          have hsum_lt :
              (∑ k ∈ 𝒽          K n, ∑ G : SimpleGraph (Fin n),
                (if ∃ U : Finset (Fin n), U.card = k ∧
                    (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
                  then (1 : ℝ) else 0) * w G) <
              ∑ _ ∈ 𝒽          K n, (1 / (n : ℝ) ^ 2) :=
            𝕁                 (fun k hk => (hstep k hk).le) ⟨K, 𝓒.mpr              ⟨le_rfl, hKn⟩, hstep K (𝓒.mpr              ⟨le_rfl, hKn⟩)⟩
          have hcard_le : ((𝒽          K n).card : ℝ) ≤ (n : ℝ) := by
            have : (𝒽          K n).card ≤ n := by
              rw [𝔳           ]
              omega
            exact_mod_cast this
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
          have hbound1 : (∑ _ ∈ 𝒽          K n, (1 / (n : ℝ) ^ 2)) ≤ 1 := by
            rw [𝒳               , nsmul_eq_mul]
            calc ((𝒽          K n).card : ℝ) * (1 / (n : ℝ) ^ 2)
                ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 1 / (n : ℝ) := by field_simp
              _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) (by positivity)
          linarith
        by_contra! hall
        have hsum_eq : (∑ G : SimpleGraph (Fin n), (if bad G then (1 : ℝ) else 0) * w G) = 1 := by
          have h1 : ∀ G : SimpleGraph (Fin n), (if bad G then (1 : ℝ) else 0) * w G = w G := by
            intro G
            obtain ⟨S, hS1, hS2⟩ := hall G
            have hbadG : bad G := ⟨S, hS1, hS2⟩
            simp [hbadG]
          simp_rw [h1]
          exact sum_weight_eq_one n
        linarith
      · refine ⟨⊥, fun S _ => ?_⟩
        have hcard : S.verts.ncard ≤ n := by
          have := S.verts.toFinset.card_le_univ
          rw [𝓌               ] at this
          rwa [𝔑                          ]
        omega
    obtain ⟨G, hG⟩ := h_exists_G
    have hF_le_K : Erdos82.F n ≤ K := by
      rw [Erdos82.F]
      refine csSup_le ⟨0, fun G' => ⟨⊥, ⟨fun _ hv _ => False.elim hv, 0, fun v => False.elim v.2⟩, Nat.zero_le _⟩⟩ ?_
      · intro k hk
        obtain ⟨S, hSreg, hSk⟩ := hk G
        exact le_trans hSk (hG S hSreg).le
    have hK_ub : (K : ℝ) ≤ bound + 1 := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ bound)
      exact le_of_lt this
    have hsq1 : 1 ≤ 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := hN₅ n hnN₅
    calc (Erdos82.F n : ℝ)
        ≤ (K : ℝ) := by exact_mod_cast hF_le_K
      _ ≤ bound + 1 := hK_ub
      _ ≤ bound + 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := by linarith
      _ = (C + 1) * (𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) := by
          dsimp only [bound]
          ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨C + 1, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have h1 : 1 ≤ n := by omega
  have hsq : 0 ≤ 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := by
    have : 0 ≤ (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := 𝕠                (𝔭               (by exact_mod_cast h1)) _
    positivity
  rw [𝕥                , 𝕤                   hsq]
  exact hF_bound n hn

end OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1

namespace E82H1
open scoped Classical

section Helpers

private lemma factorial_mul_exp_ge_pow (j : ℕ) :
    (j : ℝ) ^ j ≤ (𝒩        1) ^ j * (j.factorial : ℝ) := by
  have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hsum : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ 𝒩        (j : ℝ) := by
    have h1 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤
        ∑ i ∈ 𝒹            (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
      𝒿                    (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (𝓍.mpr                (𝔏                j))
    exact h1.trans (𝓗                         (𝒷               j) (j + 1))
  have hexp : 𝒩        (j : ℝ) = (𝒩        1) ^ j := by
    rw [← mul_one (j : ℝ), 𝓵               ]
  rw [hexp, div_le_iff₀ hj_pos] at hsum
  exact hsum

private lemma central_binom_sq_mul_le (r : ℕ) :
    𝒬          (2 * r) r ^ 2 * (2 * r + 1) ≤ 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1) * 𝒬          (2 * r + 2) (r + 1) =
        2 * (2 * r + 1) * 𝒬          (2 * r) r := by
      have h1 : (r + 1) * 𝒬          (2 * r + 2) (r + 1) =
          (2 * r + 2) * 𝒬          (2 * r + 1) r := by
        rw [𝔲           , ← 𝔒                         (2 * r + 1) r]
      have h2 : (r + 1) * 𝒬          (2 * r + 1) r =
          (2 * r + 1) * 𝒬          (2 * r) r := by
        rw [← 𝔡                    r, 𝔲            (r + 1), ← 𝔒                         (2 * r) r]
      calc (r + 1) * 𝒬          (2 * r + 2) (r + 1)
          = (2 * r + 2) * 𝒬          (2 * r + 1) r := h1
        _ = 2 * ((r + 1) * 𝒬          (2 * r + 1) r) := by ring
        _ = 2 * ((2 * r + 1) * 𝒬          (2 * r) r) := by rw [h2]
        _ = 2 * (2 * r + 1) * 𝒬          (2 * r) r := by ring
    have hmul : (𝒬          (2 * (r + 1)) (r + 1) ^ 2 * (2 * (r + 1) + 1)) * (r + 1) ^ 2 ≤
        16 ^ (r + 1) * (r + 1) ^ 2 := by
      have h2r : 2 * (r + 1) = 2 * r + 2 := by ring
      rw [h2r]
      calc (𝒬          (2 * r + 2) (r + 1) ^ 2 * (2 * r + 3)) * (r + 1) ^ 2
          = ((r + 1) * 𝒬          (2 * r + 2) (r + 1)) ^ 2 * (2 * r + 3) := by ring
        _ = (2 * (2 * r + 1) * 𝒬          (2 * r) r) ^ 2 * (2 * r + 3) := by rw [hstep]
        _ = (4 * (2 * r + 1) * (2 * r + 3)) * (𝒬          (2 * r) r ^ 2 * (2 * r + 1)) := by ring
        _ ≤ (4 * (2 * r + 1) * (2 * r + 3)) * 16 ^ r := Nat.mul_le_mul_left _ ih
        _ ≤ (16 * (r + 1) ^ 2) * 16 ^ r := by
            refine 𝓩                    _ ?_
            nlinarith
        _ = 16 ^ (r + 1) * (r + 1) ^ 2 := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private lemma choose_div_pow_le_inv_sqrt (R s : ℕ) :
    (𝒬          R s : ℝ) / (2 : ℝ) ^ R ≤ 1 / 𝒥         ((R + 1 : ℕ) : ℝ) := by
  have hmid : 𝒬          R s ≤ 𝒬          R (R / 2) := Nat.choose_le_middle s R
  rcases Nat.even_or_odd' R with ⟨r, rfl | rfl⟩
  · have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv] at hmid
    have hnat : 𝒬          (2 * r) r ^ 2 * (2 * r + 1) ≤ 16 ^ r := central_binom_sq_mul_le r
    have hreal : (𝒬          (2 * r) r : ℝ) ^ 2 * ((2 * r + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (2 * r)) ^ 2 := by
      have h16 : (16 : ℝ) ^ r = ((2 : ℝ) ^ (2 * r)) ^ 2 := by
        calc (16 : ℝ) ^ r = ((2 : ℝ) ^ 4) ^ r := by norm_num
          _ = (2 : ℝ) ^ (4 * r) := by rw [← pow_mul]
          _ = ((2 : ℝ) ^ (2 * r)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      exact (by exact_mod_cast hnat : (𝒬          (2 * r) r : ℝ) ^ 2 * ((2 * r + 1 : ℕ) : ℝ) ≤ (16 : ℝ) ^ r).trans_eq h16
    have hsq : ((𝒬          (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r)) ^ 2 ≤
        (1 / 𝒥         ((2 * r + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, 𝓠            (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hle : (𝒬          (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r) ≤
        1 / 𝒥         ((2 * r + 1 : ℕ) : ℝ) := by
      by_contra! hgt
      have := mul_self_lt_mul_self (by positivity) hgt
      rw [← sq, ← sq] at this
      linarith
    have hsub : (𝒬          (2 * r) s : ℝ) / (2 : ℝ) ^ (2 * r) ≤
        (𝒬          (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmid) (by positivity)
    exact hsub.trans hle
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv] at hmid
    have hdbl : 2 * 𝒬          (2 * r + 1) r = 𝒬          (2 * r + 2) (r + 1) := by
      have hsym : 𝒬          (2 * r + 1) (r + 1) = 𝒬          (2 * r + 1) r := 𝔡                    r
      rw [Nat.choose_succ_succ (2 * r + 1) r, hsym]
      omega
    have hnat : 𝒬          (2 * (r + 1)) (r + 1) ^ 2 * (2 * (r + 1) + 1) ≤ 16 ^ (r + 1) :=
      central_binom_sq_mul_le (r + 1)
    have h2r : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [h2r] at hnat
    have hreal : (𝒬          (2 * r + 2) (r + 1) : ℝ) ^ 2 * ((2 * r + 3 : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (2 * r + 2)) ^ 2 := by
      have h16 : (16 : ℝ) ^ (r + 1) = ((2 : ℝ) ^ (2 * r + 2)) ^ 2 := by
        calc (16 : ℝ) ^ (r + 1) = ((2 : ℝ) ^ 4) ^ (r + 1) := by norm_num
          _ = (2 : ℝ) ^ (4 * (r + 1)) := by rw [← pow_mul]
          _ = ((2 : ℝ) ^ (2 * r + 2)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      have hnat' : 𝒬          (2 * r + 2) (r + 1) ^ 2 * (2 * r + 3) ≤ 16 ^ (r + 1) := by
        simpa [add_assoc] using hnat
      exact (by exact_mod_cast hnat' : (𝒬          (2 * r + 2) (r + 1) : ℝ) ^ 2 * ((2 * r + 3 : ℕ) : ℝ) ≤ (16 : ℝ) ^ (r + 1)).trans_eq h16
    have hsq : ((𝒬          (2 * r + 2) (r + 1) : ℝ) / (2 : ℝ) ^ (2 * r + 2)) ^ 2 ≤
        (1 / 𝒥         ((2 * r + 3 : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, one_pow, 𝓠            (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hle1 : (𝒬          (2 * r + 2) (r + 1) : ℝ) / (2 : ℝ) ^ (2 * r + 2) ≤
        1 / 𝒥         ((2 * r + 3 : ℕ) : ℝ) := by
      by_contra! hgt
      have := mul_self_lt_mul_self (by positivity) hgt
      rw [← sq, ← sq] at this
      linarith
    have hle2 : 1 / 𝒥         ((2 * r + 3 : ℕ) : ℝ) ≤
        1 / 𝒥         ((2 * r + 1 + 1 : ℕ) : ℝ) := by
      refine one_div_le_one_div_of_le (𝓙.mpr             (by positivity)) ?_
      refine 𝓣                 ?_
      norm_cast
      omega
    have heq : (𝒬          (2 * r + 1) r : ℝ) / (2 : ℝ) ^ (2 * r + 1) =
        (𝒬          (2 * r + 2) (r + 1) : ℝ) / (2 : ℝ) ^ (2 * r + 2) := by
      have hdbl_r : (2 : ℝ) * (𝒬          (2 * r + 1) r : ℝ) =
          (𝒬          (2 * r + 2) (r + 1) : ℝ) := by exact_mod_cast hdbl
      rw [← hdbl_r, pow_succ]
      field_simp
      ring
    have hsub : (𝒬          (2 * r + 1) s : ℝ) / (2 : ℝ) ^ (2 * r + 1) ≤
        (𝒬          (2 * r + 1) r : ℝ) / (2 : ℝ) ^ (2 * r + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmid) (by positivity)
    exact hsub.trans (heq ▸ hle1.trans hle2)

private lemma nat_succ_mul_three_quarters_le (q : ℕ) :
    ((q + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ q ≤ 2 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rcases Nat.lt_or_ge q 2 with hq | hq
    · interval_cases q <;> norm_num
    · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hstep : ((q + 2 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      calc ((q + 1 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (q + 1)
          = (((q + 2 : ℕ) : ℝ) * (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ q := by
            rw [pow_succ]; ring_nf
        _ ≤ ((q + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ ≤ 2 := ih

private lemma bool_subset_card_sum {m : ℕ} (F : Finset (Fin m)) (s₀ : ℕ) :
    (∑ g : ({i : Fin m // i ∈ F} → Bool),
      if (𝒞.filter           (fun i => g i = true)).card = s₀ then (1 : ℝ) else 0) =
    (𝒬          F.card s₀ : ℝ) := by
  let S : Finset ({i : Fin m // i ∈ F} → Bool) :=
    𝒞.filter           (fun g => (𝒞.filter           (fun i => g i = true)).card = s₀)
  have h1 : (∑ g : ({i : Fin m // i ∈ F} → Bool),
      if (𝒞.filter           (fun i => g i = true)).card = s₀ then (1 : ℝ) else 0) =
      (S.card : ℝ) := by
    rw [𝕂               ]
  rw [h1]
  let e : ({i : Fin m // i ∈ F} → Bool) ≃ Finset {i : Fin m // i ∈ F} :=
    { toFun := fun g => 𝒞.filter           (fun i => g i = true)
      invFun := fun A i => decide (i ∈ A)
      left_inv := fun g => by ext i; simp
      right_inv := fun A => by ext i; simp }
  have hcard : S.card = ((𝒞           : Finset (Finset {i : Fin m // i ∈ F})).filter
      (fun A => A.card = s₀)).card := by
    refine 𝓶               (fun g _ => e g) ?_ ?_ ?_
    · intro g hg
      simp only [S, 𝒜                , 𝒦              , true_and] at hg ⊢
      exact hg
    · intro g₁ _ g₂ _ h
      exact e.injective h
    · intro A hA
      simp only [𝒜                , 𝒦              , true_and] at hA
      refine ⟨e.symm A, ?_, e.apply_symm_apply A⟩
      simp only [S, 𝒜                , 𝒦              , true_and]
      change (e (e.symm A)).card = s₀
      rw [e.apply_symm_apply A]
      exact hA
  rw [hcard]
  have hpow : (𝒞           : Finset (Finset {i : Fin m // i ∈ F})).filter (fun A => A.card = s₀) =
      𝒞.powersetCard           s₀ := by
    ext A
    simp [𝓆                      ]
  rw [hpow, 𝓘                       , 𝓔               , 𝔢               ]

private lemma bernoulli_point_le {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp : ∀ i, 1 / 16 ≤ p i ∧ p i ≤ 9 / 16) (t : ℕ) :
    (∑ f : Fin m → Bool,
      (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
      (∏ i : Fin m, if f i = true then p i else 1 - p i)) ≤
    12 / 𝒥         (m : ℝ) := by
  let w₃ : Fin m → Fin 3 → ℝ := fun i c =>
    match c with
    | ⟨0, _⟩ => p i - 1 / 16
    | ⟨1, _⟩ => 15 / 16 - p i
    | ⟨2, _⟩ => 1 / 8
  let q₃ : Fin m → Fin 3 → Bool → ℝ := fun _ c b =>
    match c with
    | ⟨0, _⟩ => if b = true then 1 else 0
    | ⟨1, _⟩ => if b = false then 1 else 0
    | ⟨2, _⟩ => 1 / 2
  have hw_nonneg : ∀ i c, 0 ≤ w₃ i c := by
    intro i c
    have := hp i
    fin_cases c <;> simp only [w₃] <;> linarith
  have hw_sum : ∀ i, ∑ c : Fin 3, w₃ i c = 1 := by
    intro i
    simp [Fin.sum_univ_three, w₃]
    ring
  have hq_nonneg : ∀ i c b, 0 ≤ q₃ i c b := by
    intro i c b
    fin_cases c <;> cases b <;> simp [q₃]
  have hmix : ∀ i b, (if b = true then p i else 1 - p i) = ∑ c : Fin 3, w₃ i c * q₃ i c b := by
    intro i b
    cases b <;> simp [Fin.sum_univ_three, w₃, q₃] <;> ring
  have hexpand : ∀ f : Fin m → Bool,
      (∏ i : Fin m, if f i = true then p i else 1 - p i) =
      ∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) * (∏ i : Fin m, q₃ i (c i) (f i)) := by
    intro f
    calc (∏ i : Fin m, if f i = true then p i else 1 - p i)
        = ∏ i : Fin m, ∑ c : Fin 3, w₃ i c * q₃ i c (f i) := by
          refine 𝓈                 rfl fun i _ => hmix i (f i)
      _ = ∑ c : Fin m → Fin 3, ∏ i : Fin m, (w₃ i (c i) * q₃ i (c i) (f i)) :=
          𝓋                (fun i c => w₃ i c * q₃ i c (f i))
      _ = ∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) * (∏ i : Fin m, q₃ i (c i) (f i)) := by
          refine 𝒰                rfl fun c _ => 𝓳                      
  have hswap :
      (∑ f : Fin m → Bool,
        (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
        (∏ i : Fin m, if f i = true then p i else 1 - p i)) =
      ∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) *
        (∑ f : Fin m → Bool,
          (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
          (∏ i : Fin m, q₃ i (c i) (f i))) := by
    simp_rw [hexpand, 𝓇             ]
    rw [𝓏              ]
    refine 𝒰                rfl fun c _ => ?_
    refine 𝒰                rfl fun f _ => by ring
  have hinner : ∀ c : Fin m → Fin 3,
      (∑ f : Fin m → Bool,
        (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
        (∏ i : Fin m, q₃ i (c i) (f i))) ≤
      1 / 𝒥         (((𝒞.filter           (fun i => c i = 2)).card + 1 : ℕ) : ℝ) := by
    intro c
    let F := 𝒞.filter           (fun i : Fin m => c i = 2)
    let eBool : (Fin m → Bool) ≃ ({i : Fin m // i ∈ F} → Bool) × ({i : Fin m // i ∉ F} → Bool) :=
      { toFun := fun f => (fun i => f i.1, fun i => f i.1)
        invFun := fun p i => if h : i ∈ F then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
        left_inv := fun f => by ext i; by_cases h : i ∈ F <;> simp [h]
        right_inv := fun p => by ext i <;> simp [i.2] }
    have hsum_split :
        (∑ f : Fin m → Bool,
          (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
          (∏ i : Fin m, q₃ i (c i) (f i))) =
        ∑ f_out : ({i : Fin m // i ∉ F} → Bool),
          (∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) *
          (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
            (if (𝒞.filter           (fun i => f_in i = true)).card +
                (𝒞.filter           (fun i => f_out i = true)).card = t then (1 : ℝ) else 0) *
            (1 / 2 : ℝ) ^ F.card) := by
      rw [𝓐                 eBool _ (fun p =>
          (if (𝒞.filter           (fun i => (eBool.symm p) i = true)).card = t then (1 : ℝ) else 0) *
          (∏ i : Fin m, q₃ i (c i) ((eBool.symm p) i)))
        (fun f => by simp)]
      rw [𝓥                    , 𝓏              ]
      refine 𝒰                rfl fun f_out _ => ?_
      rw [𝓇             ]
      refine 𝒰                rfl fun f_in _ => ?_
      let g := eBool.symm (f_in, f_out)
      have hcard_g : (𝒞.filter           (fun i => g i = true)).card =
          (𝒞.filter           (fun i => f_in i = true)).card +
          (𝒞.filter           (fun i => f_out i = true)).card := by
        have hpart : 𝒞.filter           (fun i => g i = true) =
            (𝒞.filter           (fun i => f_in i = true)).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            (𝒞.filter           (fun i => f_out i = true)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext i
          simp only [𝓦               , 𝔬             , 𝒜                , 𝒦              , true_and,
            𝓷                          , g, eBool]
          constructor
          · intro hg
            by_cases hi : i ∈ F
            · left; refine ⟨⟨i, hi⟩, ?_, rfl⟩; simpa [hi] using hg
            · right; refine ⟨⟨i, hi⟩, ?_, rfl⟩; simpa [hi] using hg
          · rintro (⟨⟨j, hj⟩, h1, rfl⟩ | ⟨⟨j, hj⟩, h1, rfl⟩)
            · simpa [hj] using h1
            · simpa [hj] using h1
        have hdisj : Disjoint
            ((𝒞.filter           (fun i => f_in i = true)).map ⟨Subtype.val, Subtype.val_injective⟩)
            ((𝒞.filter           (fun i => f_out i = true)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
          rw [𝒵                   ]
          rintro x hx1 hx2
          simp only [𝔬             , 𝒜                , 𝒦              , true_and,
            𝓷                          ] at hx1 hx2
          rcases hx1 with ⟨⟨j1, hj1⟩, _, rfl⟩
          rcases hx2 with ⟨⟨j2, hj2⟩, _, hjeq⟩
          dsimp only at hjeq
          exact hj2 (hjeq ▸ hj1)
        rw [hpart, 𝓎                             hdisj, 𝔨              , 𝔨              ]
      have hprod_g : (∏ i : Fin m, q₃ i (c i) (g i)) =
          (∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) * (1 / 2 : ℝ) ^ F.card := by
        have hpart : (∏ i : Fin m, q₃ i (c i) (g i)) =
            (∏ i ∈ F, q₃ i (c i) (g i)) * (∏ i ∈ 𝒞           \ F, q₃ i (c i) (g i)) := by
          rw [← 𝕊                 (𝒱                  F)]
          ring
        rw [hpart]
        have hF : (∏ i ∈ F, q₃ i (c i) (g i)) = (1 / 2 : ℝ) ^ F.card := by
          calc ∏ i ∈ F, q₃ i (c i) (g i)
              = ∏ _ ∈ F, (1 / 2 : ℝ) := by
                refine 𝓈                 rfl fun i hi => ?_
                have hc2 : c i = 2 := (𝒜.mp                 hi).2
                simp [hc2, q₃]
            _ = (1 / 2 : ℝ) ^ F.card := by rw [𝔃                ]
        have hFc : (∏ i ∈ 𝒞           \ F, q₃ i (c i) (g i)) =
            ∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i) := by
          rw [← 𝓉                    (𝒞           \ F)]
          refine 𝔊               (fun i _ => ⟨i.1, (𝒻.mp                i.2).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact 𝒦               _
          · intro a _ b _ h; exact Subtype.ext (congr_arg (fun x : {i : Fin m // i ∉ F} => x.1) h)
          · intro j _
            refine ⟨⟨j.1, 𝒻.mpr                ⟨𝒦               _, j.2⟩⟩, 𝒦               _, rfl⟩
          · intro ⟨i, hi⟩ _
            have hni : i ∉ F := (𝒻.mp                hi).2
            simp [g, eBool, hni]
        rw [hF, hFc, mul_comm]
      rw [hcard_g, hprod_g]
      ring
    rw [hsum_split]
    have hinner_f : ∀ f_out : ({i : Fin m // i ∉ F} → Bool),
        (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
          (if (𝒞.filter           (fun i => f_in i = true)).card +
              (𝒞.filter           (fun i => f_out i = true)).card = t then (1 : ℝ) else 0) *
          (1 / 2 : ℝ) ^ F.card) ≤
        1 / 𝒥         ((F.card + 1 : ℕ) : ℝ) := by
      intro f_out
      set k_out := (𝒞.filter           (fun i => f_out i = true)).card
      by_cases hkt : k_out ≤ t
      · have heq :
            (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
              (if (𝒞.filter           (fun i => f_in i = true)).card + k_out = t then (1 : ℝ) else 0) *
              (1 / 2 : ℝ) ^ F.card) =
            (𝒬          F.card (t - k_out) : ℝ) / (2 : ℝ) ^ F.card := by
          rw [← 𝓫             ]
          have hs : (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
              if (𝒞.filter           (fun i => f_in i = true)).card + k_out = t then (1 : ℝ) else 0) =
              (𝒬          F.card (t - k_out) : ℝ) := by
            rw [← bool_subset_card_sum F (t - k_out)]
            refine 𝒰                rfl fun f_in _ => ?_
            split_ifs with h1 h2
            · rfl
            · exact absurd (by omega : (𝒞.filter           (fun i => f_in i = true)).card = t - k_out) h2
            · exact absurd (by omega : (𝒞.filter           (fun i => f_in i = true)).card + k_out = t) h1
            · rfl
          rw [hs, one_div, inv_pow, ← div_eq_mul_inv]
        rw [heq]
        exact choose_div_pow_le_inv_sqrt F.card (t - k_out)
      · have hzero :
            (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
              (if (𝒞.filter           (fun i => f_in i = true)).card + k_out = t then (1 : ℝ) else 0) *
              (1 / 2 : ℝ) ^ F.card) = 0 := by
          refine 𝒾                  fun f_in _ => ?_
          have : (𝒞.filter           (fun i => f_in i = true)).card + k_out ≠ t := by omega
          rw [if_neg this, zero_mul]
        rw [hzero]
        positivity
    have hprod_out : (∑ f_out : ({i : Fin m // i ∉ F} → Bool),
        ∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) ≤ 1 := by
      rw [← 𝓋                (fun (i : {i : Fin m // i ∉ F}) (b : Bool) => q₃ i.1 (c i.1) b)]
      refine 𝕍                  (fun i _ => ?_) (fun i _ => ?_)
      · exact 𝓁                 fun b _ => hq_nonneg i.1 (c i.1) b
      · have hni : c i.1 ≠ 2 := by
          intro hc2
          exact i.2 (𝒜.mpr                 ⟨𝒦               _, hc2⟩)
        have hlt3 : (c i.1).val < 3 := (c i.1).isLt
        have h012 : c i.1 = 0 ∨ c i.1 = 1 ∨ c i.1 = 2 := by
          rcases (by omega : (c i.1).val = 0 ∨ (c i.1).val = 1 ∨ (c i.1).val = 2) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases h012 with h0 | h1 | h2
        · simp [h0, q₃]
        · simp [h1, q₃]
        · exact absurd h2 hni
    calc ∑ f_out : ({i : Fin m // i ∉ F} → Bool),
          (∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) *
          (∑ f_in : ({i : Fin m // i ∈ F} → Bool),
            (if (𝒞.filter           (fun i => f_in i = true)).card +
                (𝒞.filter           (fun i => f_out i = true)).card = t then (1 : ℝ) else 0) *
            (1 / 2 : ℝ) ^ F.card)
        ≤ ∑ f_out : ({i : Fin m // i ∉ F} → Bool),
          (∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) *
          (1 / 𝒥         ((F.card + 1 : ℕ) : ℝ)) := by
          refine 𝒯                 fun f_out _ => ?_
          refine mul_le_mul_of_nonneg_left (hinner_f f_out) ?_
          exact 𝓅                  fun i _ => hq_nonneg i.1 (c i.1) (f_out i)
      _ = (∑ f_out : ({i : Fin m // i ∉ F} → Bool),
            ∏ i : {i : Fin m // i ∉ F}, q₃ i.1 (c i.1) (f_out i)) *
          (1 / 𝒥         ((F.card + 1 : ℕ) : ℝ)) := (𝓫              _ _ _).symm
      _ ≤ 1 * (1 / 𝒥         ((F.card + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hprod_out (by positivity)
      _ = 1 / 𝒥         ((F.card + 1 : ℕ) : ℝ) := one_mul _
  rw [hswap]
  set q : ℕ := m / 16
  let Rfn (c : Fin m → Fin 3) : ℕ := (𝒞.filter           (fun i => c i = 2)).card
  have hpoint : ∀ c : Fin m → Fin 3,
      (1 / 𝒥         ((Rfn c + 1 : ℕ) : ℝ)) ≤
      (1 / 𝒥         ((q + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ Rfn c := by
    intro c
    by_cases hR : q ≤ Rfn c
    · have h1 : 1 / 𝒥         ((Rfn c + 1 : ℕ) : ℝ) ≤ 1 / 𝒥         ((q + 1 : ℕ) : ℝ) := by
        refine one_div_le_one_div_of_le (𝓙.mpr             (by positivity)) ?_
        exact 𝓣                 (by exact_mod_cast 𝓿                    hR 1)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ Rfn c := by positivity
      linarith
    · have hRlt : Rfn c ≤ q := le_of_not_ge hR
      have h1 : 1 / 𝒥         ((Rfn c + 1 : ℕ) : ℝ) ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (by positivity)
        rw [𝔘            (by norm_num) (by positivity)]
        norm_num
      have h2 : 1 ≤ (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ Rfn c := by
        have hp : (2 : ℝ) ^ Rfn c ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hRlt
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hp
      have h3 : (0 : ℝ) ≤ 1 / 𝒥         ((q + 1 : ℕ) : ℝ) := by positivity
      linarith
  have hsum_w : (∑ c : Fin m → Fin 3, ∏ i : Fin m, w₃ i (c i)) = 1 := by
    rw [← 𝓋                (fun (i : Fin m) (x : Fin 3) => w₃ i x)]
    exact 𝓬                  fun i _ => hw_sum i
  have hsum_exp : (∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) * (1 / 2 : ℝ) ^ Rfn c) =
      (15 / 16 : ℝ) ^ m := by
    have hrw : ∀ c : Fin m → Fin 3,
        (∏ i : Fin m, w₃ i (c i)) * (1 / 2 : ℝ) ^ Rfn c =
        ∏ i : Fin m, w₃ i (c i) * (if c i = 2 then (1 / 2 : ℝ) else 1) := by
      intro c
      have hpow : (1 / 2 : ℝ) ^ Rfn c = ∏ i : Fin m, (if c i = 2 then (1 / 2 : ℝ) else 1) := by
        rw [𝕎              , 𝕏                    , mul_one, 𝔃                ]
      rw [hpow, 𝓳                      ]
    simp_rw [hrw]
    rw [← 𝓋                (fun (i : Fin m) (x : Fin 3) => w₃ i x * (if x = 2 then (1 / 2 : ℝ) else 1))]
    calc ∏ i : Fin m, ∑ c : Fin 3, w₃ i c * (if c = 2 then (1 / 2 : ℝ) else 1)
        = ∏ _ : Fin m, (15 / 16 : ℝ) := by
          refine 𝓈                 rfl fun i _ => ?_
          simp [Fin.sum_univ_three, w₃]
          ring
      _ = (15 / 16 : ℝ) ^ m := by rw [𝔃                , 𝓔               , 𝓌               ]
  have hterm1 : 1 / 𝒥         ((q + 1 : ℕ) : ℝ) ≤ 4 / 𝒥         (m : ℝ) := by
    have hm_lt : m < 16 * (q + 1) := by omega
    have hsqrt_le : 𝒥         (m : ℝ) ≤ 4 * 𝒥         ((q + 1 : ℕ) : ℝ) := by
      have h1 : (m : ℝ) ≤ 16 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hm_lt.le
      calc 𝒥         (m : ℝ)
          ≤ 𝒥         (16 * ((q + 1 : ℕ) : ℝ)) := 𝓣                 h1
        _ = 𝒥         16 * 𝒥         ((q + 1 : ℕ) : ℝ) := 𝔀             (by norm_num) _
        _ = 4 * 𝒥         ((q + 1 : ℕ) : ℝ) := by
            have : 𝒥         16 = 4 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, 𝔗            (by norm_num)]
            rw [this]
    rw [div_le_div_iff₀ (𝓙.mpr             (by positivity)) (𝓙.mpr             (by exact_mod_cast hm))]
    linarith
  have hterm2 : (2 : ℝ) ^ q * (15 / 16 : ℝ) ^ m ≤ 8 / 𝒥         (m : ℝ) := by
    have h16q : 16 * q ≤ m := by omega
    have hpow : (15 / 16 : ℝ) ^ m ≤ (15 / 16 : ℝ) ^ (16 * q) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h16q
    have h215 : (2 : ℝ) * (15 / 16 : ℝ) ^ 16 ≤ 3 / 4 := by norm_num
    have hq_pow : (2 : ℝ) ^ q * (15 / 16 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ q := by
      calc (2 : ℝ) ^ q * (15 / 16 : ℝ) ^ m
          ≤ (2 : ℝ) ^ q * (15 / 16 : ℝ) ^ (16 * q) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((2 : ℝ) * (15 / 16 : ℝ) ^ 16) ^ q := by rw [pow_mul, ← mul_pow]
        _ ≤ (3 / 4 : ℝ) ^ q := pow_le_pow_left₀ (by positivity) h215 q
    have hsqrt_le : 𝒥         (m : ℝ) ≤ 4 * ((q + 1 : ℕ) : ℝ) := by
      have hm_lt : m < 16 * (q + 1) := by omega
      have h1 : (m : ℝ) ≤ 16 * ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hm_lt.le
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      calc 𝒥         (m : ℝ)
          ≤ 𝒥         (16 * ((q + 1 : ℕ) : ℝ)) := 𝓣                 h1
        _ = 4 * 𝒥         ((q + 1 : ℕ) : ℝ) := by
            rw [𝔀             (by norm_num), show 𝒥         16 = 4 by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, 𝔗            (by norm_num)]]
        _ ≤ 4 * ((q + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [𝕟                 (by positivity)]
            nlinarith
    rw [le_div_iff₀ (𝓙.mpr             (by exact_mod_cast hm))]
    calc ((2 : ℝ) ^ q * (15 / 16 : ℝ) ^ m) * 𝒥         (m : ℝ)
        ≤ (3 / 4 : ℝ) ^ q * (4 * ((q + 1 : ℕ) : ℝ)) :=
          mul_le_mul hq_pow hsqrt_le (𝓧                _) (by positivity)
      _ = 4 * (((q + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ q) := by ring
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (nat_succ_mul_three_quarters_le q) (by norm_num)
      _ = 8 := by norm_num
  calc ∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) *
        (∑ f : Fin m → Bool,
          (if (𝒞.filter           (fun i => f i = true)).card = t then (1 : ℝ) else 0) *
          (∏ i : Fin m, q₃ i (c i) (f i)))
      ≤ ∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) *
          ((1 / 𝒥         ((q + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ Rfn c) := by
        refine 𝒯                 fun c _ => ?_
        refine mul_le_mul_of_nonneg_left ((hinner c).trans (hpoint c)) ?_
        exact 𝓅                  fun i _ => hw_nonneg i (c i)
    _ = (∑ c : Fin m → Fin 3, ∏ i : Fin m, w₃ i (c i)) * (1 / 𝒥         ((q + 1 : ℕ) : ℝ)) +
          (2 : ℝ) ^ q * (∑ c : Fin m → Fin 3, (∏ i : Fin m, w₃ i (c i)) * (1 / 2 : ℝ) ^ Rfn c) := by
        simp_rw [mul_add, 𝓀                     , ← 𝓫             ]
        congr 1
        rw [𝓇             ]
        refine 𝒰                rfl fun c _ => by ring
    _ = (1 / 𝒥         ((q + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ q * (15 / 16 : ℝ) ^ m := by
        rw [hsum_w, one_mul, hsum_exp]
    _ ≤ 4 / 𝒥         (m : ℝ) + 8 / 𝒥         (m : ℝ) := add_le_add hterm1 hterm2
    _ = 12 / 𝒥         (m : ℝ) := by ring

private lemma sum_graph_weight_eq_one (k : ℕ) (q : Fin k → Fin k → ℝ) :
    (∑ G : SimpleGraph (Fin k),
      ∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
        if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) = 1 := by
  let E := 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2)
  let eGraph : SimpleGraph (Fin k) ≃ ({p : Fin k × Fin k // p ∈ E} → Bool) :=
    { toFun := fun G e => decide (G.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            if h : u < v then f ⟨(u, v), 𝒜.mpr                 ⟨𝒦               _, h⟩⟩ = true
            else if h' : v < u then f ⟨(v, u), 𝒜.mpr                 ⟨𝒦               _, h'⟩⟩ = true
            else False
          symm := ⟨by
            intro u v h
            rcases lt_trichotomy u v with huv | rfl | hvu
            · have hn : ¬ v < u := lt_asymm huv
              simpa [huv, hn] using h
            · simp at h
            · have hn : ¬ u < v := lt_asymm hvu
              simpa [hvu, hn] using h⟩
          loopless := ⟨by intro u h; simp at h⟩ }
      left_inv := fun G => by
        ext u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv]
        · simp
        · have hn : ¬ u < v := lt_asymm hvu
          simp [hn, hvu, G.adj_comm]
      right_inv := fun f => by
        ext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (𝒜.mp                 he).2
        simp [huv] }
  let q' : {p : Fin k × Fin k // p ∈ E} → ℝ := fun e => q e.1.1 e.1.2
  have h1 :
      (∑ G : SimpleGraph (Fin k),
        ∏ e ∈ E, if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) =
      ∑ f : ({p : Fin k × Fin k // p ∈ E} → Bool),
        ∏ e : {p : Fin k × Fin k // p ∈ E}, if f e = true then q' e else 1 - q' e := by
    refine 𝓐                 eGraph _ _ fun G => ?_
    rw [← 𝓉                    E]
    refine 𝓈                 rfl fun ⟨e, he⟩ _ => ?_
    simp [eGraph, q']
  rw [h1, ← 𝓋                (fun (e : {p : Fin k × Fin k // p ∈ E}) (b : Bool) =>
    if b = true then q' e else 1 - q' e)]
  refine 𝓬                  fun e _ => ?_
  simp

private lemma graph_target_le : ∀ (k : ℕ), 1 ≤ k → ∀ (q : Fin k → Fin k → ℝ),
    (∀ i j, 1 / 16 ≤ q i j ∧ q i j ≤ 9 / 16) → ∀ (target : Fin k → ℕ),
    (∑ G : SimpleGraph (Fin k),
      (if ∀ u : Fin k, (𝒞.filter           (fun v => G.Adj u v)).card = target u then (1 : ℝ) else 0) *
      (∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
        if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2))
    ≤ (12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)
  | 0, hk, _, _, _ => by omega
  | 1, _, q, hq, target => by
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, 𝕝            , div_one]
    calc (∑ G : SimpleGraph (Fin 1),
          (if ∀ u : Fin 1, (𝒞.filter           (fun v => G.Adj u v)).card = target u then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin 1 × Fin 1 => p.1 < p.2),
            if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2))
        ≤ ∑ G : SimpleGraph (Fin 1),
          (∏ e ∈ 𝒞.filter           (fun p : Fin 1 × Fin 1 => p.1 < p.2),
            if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := by
          refine 𝒯                 fun G _ => ?_
          have hw : 0 ≤ ∏ e ∈ 𝒞.filter           (fun p : Fin 1 × Fin 1 => p.1 < p.2),
              if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2 := by
            refine 𝓅                  fun e _ => ?_
            have := hq e.1 e.2
            split_ifs <;> linarith
          by_cases hcond : ∀ u : Fin 1, (𝒞.filter           (fun v => G.Adj u v)).card = target u
          · rw [if_pos hcond, one_mul]
          · rw [if_neg hcond, zero_mul]
            exact hw
      _ = 1 := sum_graph_weight_eq_one 1 q
  | m + 2, _, q, hq, target => by
    let k := m + 1
    have hk1 : 1 ≤ k := by omega
    let eSplit : SimpleGraph (Fin (k + 1)) ≃ (Fin k → Bool) × SimpleGraph (Fin k) :=
      { toFun := fun G =>
          (fun i => decide (G.Adj 0 i.succ),
           { Adj := fun i j => G.Adj i.succ j.succ
             symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
             loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ })
        invFun := fun p =>
          { Adj := fun u v =>
              if hu : u = 0 then
                if hv : v = 0 then False else p.1 (v.pred hv) = true
              else
                if hv : v = 0 then p.1 (u.pred hu) = true
                else p.2.Adj (u.pred hu) (v.pred hv)
            symm := ⟨by
              intro u v h
              by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp only [hu, hv, ↓reduceDIte] at h ⊢
              all_goals first | exact h | exact (p.2.adj_comm _ _).mp h⟩
            loopless := ⟨by
              intro u h
              by_cases hu : u = 0 <;> simp only [hu, ↓reduceDIte] at h
              · exact p.2.loopless.irrefl _ h⟩ }
        left_inv := fun G => by
          ext u v
          by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp only [hu, hv, ↓reduceDIte]
          · subst hu; simp
          · subst hu; simp [Fin.succ_pred]
          · subst hv; simp [Fin.succ_pred, G.adj_comm]
          · simp [Fin.succ_pred]
        right_inv := fun ⟨s, G'⟩ => by
          refine Prod.ext ?_ ?_
          · ext i; simp [Fin.succ_ne_zero]
          · ext i j; simp [Fin.succ_ne_zero] }
    let q_top : Fin k → ℝ := fun i => q 0 i.succ
    let q_sub : Fin k → Fin k → ℝ := fun i j => q i.succ j.succ
    have hq_top : ∀ i, 1 / 16 ≤ q_top i ∧ q_top i ≤ 9 / 16 := fun i => hq 0 i.succ
    have hq_sub : ∀ i j, 1 / 16 ≤ q_sub i j ∧ q_sub i j ≤ 9 / 16 := fun i j => hq i.succ j.succ
    have hprod_split : ∀ (s : Fin k → Bool) (G' : SimpleGraph (Fin k)),
        (∏ e ∈ 𝒞.filter           (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
          if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) =
        (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i) *
        (∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
          if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2) := by
      intro s G'
      let E := 𝒞.filter           (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2)
      let E0 := E.filter (fun p => p.1 = 0)
      let E1 := E.filter (fun p => p.1 ≠ 0)
      have hpart : E = E0 ∪ E1 := by
        ext p; simp only [E0, E1, 𝓦               , 𝒜                ]; tauto
      have hdisj : Disjoint E0 E1 := by
        rw [𝒵                   ]
        intro p hp0 hp1
        simp only [E0, E1, 𝒜                ] at hp0 hp1
        exact hp1.2 hp0.2
      change (∏ e ∈ E, if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) = _
      rw [hpart, 𝔣                 hdisj]
      have hE0 : (∏ e ∈ E0, if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) =
          ∏ i : Fin k, if s i = true then q_top i else 1 - q_top i := by
        refine 𝔊               (fun p hp => p.2.pred (by
          simp only [E0, E, 𝒜                , 𝒦              , true_and] at hp
          intro h0
          rw [hp.2, h0] at hp
          exact lt_irrefl 0 hp.1)) ?_ ?_ ?_ ?_
        · intro _ _; exact 𝒦               _
        · intro p1 hp1 p2 hp2 h
          simp only [E0, E, 𝒜                , 𝒦              , true_and] at hp1 hp2
          refine Prod.ext ?_ (Fin.pred_inj.mp h)
          rw [hp1.2, hp2.2]
        · intro i _
          refine ⟨(0, i.succ), ?_, by simp⟩
          exact 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒦               _, Fin.succ_pos i⟩, rfl⟩
        · intro p hp
          simp only [E0, E, 𝒜                , 𝒦              , true_and] at hp
          have hp2 : p.2 ≠ 0 := by intro h0; rw [hp.2, h0] at hp; exact lt_irrefl 0 hp.1
          have hp1 : p.1 = 0 := hp.2
          simp only [eSplit, Equiv.coe_fn_symm_mk, hp1, hp2, ↓reduceDIte, q_top, Fin.succ_pred]
      have hE1 : (∏ e ∈ E1, if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) =
          ∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
            if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2 := by
        refine 𝔊               (fun p hp => (p.1.pred (𝒜.mp                 hp).2, p.2.pred (by
          simp only [E1, E, 𝒜                , 𝒦              , true_and] at hp
          intro h0
          have : p.1 < 0 := h0 ▸ hp.1
          exact absurd this (Fin.not_lt_zero p.1)))) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [E1, E, 𝒜                , 𝒦              , true_and] at hp ⊢
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
          exact hp.1
        · intro p1 hp1 p2 hp2 h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.pred_inj.mp h.1) (Fin.pred_inj.mp h.2)
        · intro e he
          simp only [𝒜                , 𝒦              , true_and] at he
          refine ⟨(e.1.succ, e.2.succ), ?_, by simp⟩
          simp only [E1, E, 𝒜                , 𝒦              , true_and]
          exact ⟨Fin.succ_lt_succ_iff.mpr he, Fin.succ_ne_zero e.1⟩
        · intro p hp
          simp only [E1, E, 𝒜                , 𝒦              , true_and] at hp
          have hp2 : p.2 ≠ 0 := by intro h0; have : p.1 < 0 := h0 ▸ hp.1; exact absurd this (Fin.not_lt_zero p.1)
          simp only [eSplit, Equiv.coe_fn_symm_mk, hp.2, hp2, ↓reduceDIte, q_sub, Fin.succ_pred]
      rw [hE0, hE1]
    have hdeg_split : ∀ (s : Fin k → Bool) (G' : SimpleGraph (Fin k)),
        (∀ u : Fin (k + 1), (𝒞.filter           (fun v => (eSplit.symm (s, G')).Adj u v)).card = target u) →
        ((𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 ∧
         ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => G'.Adj i j)).card =
           target i.succ - (if s i = true then 1 else 0)) := by
      intro s G' hG
      have heSplit_zero : ∀ v : Fin (k + 1),
          (eSplit.symm (s, G')).Adj 0 v = (if hv : v = 0 then False else s (v.pred hv) = true) := by
        intro v
        simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte]
      have heSplit_succ : ∀ (i : Fin k) (v : Fin (k + 1)),
          (eSplit.symm (s, G')).Adj i.succ v = (if hv : v = 0 then s i = true else G'.Adj i (v.pred hv)) := by
        intro i v
        simp only [eSplit, Equiv.coe_fn_symm_mk, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
      constructor
      · have h0 := hG 0
        have heq : (𝒞.filter           (fun v : Fin (k + 1) => (eSplit.symm (s, G')).Adj 0 v)).card =
            (𝒞.filter           (fun i : Fin k => s i = true)).card := by
          refine 𝓶               (fun v hv => v.pred (by
            simp only [𝒜                , 𝒦              , true_and, heSplit_zero] at hv
            intro h0'; simp [h0'] at hv)) ?_ ?_ ?_
          · intro v hv
            simp only [𝒜                , 𝒦              , true_and, heSplit_zero] at hv ⊢
            by_cases hv0 : v = 0
            · rw [dif_pos hv0] at hv; exact hv.elim
            · rw [dif_neg hv0] at hv; exact hv
          · intro v1 _ v2 _ h; exact Fin.pred_inj.mp h
          · intro i hi
            simp only [𝒜                , 𝒦              , true_and] at hi
            refine ⟨i.succ, ?_, by simp⟩
            simp only [𝒜                , 𝒦              , true_and, heSplit_zero,
              Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
            exact hi
        omega
      · intro i
        have hi := hG i.succ
        let F := 𝒞.filter           (fun v : Fin (k + 1) => (eSplit.symm (s, G')).Adj i.succ v)
        let F' := 𝒞.filter           (fun j : Fin k => G'.Adj i j)
        have hF_split : F.card = F'.card + (if s i = true then 1 else 0) := by
          have hsub : (F.erase 0).card = F'.card := by
            refine 𝓶               (fun v hv => v.pred (𝓲.mp                hv).1) ?_ ?_ ?_
            · intro v hv
              have hv0 : v ≠ 0 := (𝓲.mp                hv).1
              have hvF := (𝓲.mp                hv).2
              simp only [F, 𝒜                , 𝒦              , true_and, heSplit_succ,
                hv0, ↓reduceDIte] at hvF
              simp only [F', 𝒜                , 𝒦              , true_and]
              exact hvF
            · intro v1 _ v2 _ h; exact Fin.pred_inj.mp h
            · intro j hj
              simp only [F', 𝒜                , 𝒦              , true_and] at hj
              refine ⟨j.succ, ?_, by simp⟩
              rw [𝓲               ]
              refine ⟨Fin.succ_ne_zero j, ?_⟩
              simp only [F, 𝒜                , 𝒦              , true_and, heSplit_succ,
                Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ]
              exact hj
          by_cases hsi : s i = true
          · have h0mem : (0 : Fin (k + 1)) ∈ F := by
              simp only [F, 𝒜                , 𝒦              , true_and, heSplit_succ, ↓reduceDIte]
              exact hsi
            rw [← 𝕛                         h0mem, hsub, if_pos hsi]
          · have h0not : (0 : Fin (k + 1)) ∉ F := by
              simp only [F, 𝒜                , 𝒦              , true_and, heSplit_succ, ↓reduceDIte]
              exact hsi
            rw [← 𝕔                         h0not, hsub, if_neg hsi, add_zero]
        have hF_eq : F.card = target i.succ := hi
        have hF'_eq : F'.card = (𝒞.filter           (fun j : Fin k => G'.Adj i j)).card := rfl
        rw [hF_eq, hF'_eq] at hF_split
        omega
    have hw_nonneg_s : ∀ s : Fin k → Bool,
        0 ≤ ∏ i : Fin k, if s i = true then q_top i else 1 - q_top i := by
      intro s
      refine 𝓅                  fun i _ => ?_
      have := hq_top i
      split_ifs <;> linarith
    have hw_nonneg_G' : ∀ G' : SimpleGraph (Fin k),
        0 ≤ ∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
          if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2 := by
      intro G'
      refine 𝓅                  fun e _ => ?_
      have := hq_sub e.1 e.2
      split_ifs <;> linarith
    have hsplit_sum :
        (∑ G : SimpleGraph (Fin (m + 2)),
          (if ∀ u : Fin (m + 2), (𝒞.filter           (fun v => G.Adj u v)).card = target u then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2),
            if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2)) =
        ∑ s : Fin k → Bool, ∑ G' : SimpleGraph (Fin k),
          (if ∀ u : Fin (k + 1), (𝒞.filter           (fun v => (eSplit.symm (s, G')).Adj u v)).card = target u then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
            if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := by
      rw [← 𝓐                 eSplit.symm _ _ (fun _ => rfl), 𝓥                    ]
    have hstep1 :
        (∑ s : Fin k → Bool, ∑ G' : SimpleGraph (Fin k),
          (if ∀ u : Fin (k + 1), (𝒞.filter           (fun v => (eSplit.symm (s, G')).Adj u v)).card = target u then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
            if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2)) ≤
        ∑ s : Fin k → Bool,
          (if (𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 then (1 : ℝ) else 0) *
          (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i) *
          (∑ G' : SimpleGraph (Fin k),
            (if ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => G'.Adj i j)).card =
                target i.succ - (if s i = true then 1 else 0) then (1 : ℝ) else 0) *
            (∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
              if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2)) := by
      refine 𝒯                 fun s _ => ?_
      rw [𝓇             ]
      refine 𝒯                 fun G' _ => ?_
      rw [hprod_split s G']
      have hwG' := hw_nonneg_G' G'
      have hws := hw_nonneg_s s
      by_cases hcond : ∀ u : Fin (k + 1),
          (𝒞.filter           (fun v => (eSplit.symm (s, G')).Adj u v)).card = target u
      · obtain ⟨hs0, hGi⟩ := hdeg_split s G' hcond
        rw [if_pos hcond, if_pos hs0, if_pos hGi]
        ring_nf
        exact le_rfl
      · rw [if_neg hcond, zero_mul]
        positivity
    have hIH : ∀ s : Fin k → Bool,
        (∑ G' : SimpleGraph (Fin k),
          (if ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => G'.Adj i j)).card =
              target i.succ - (if s i = true then 1 else 0) then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
            if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2)) ≤
        (12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ) :=
      fun s => graph_target_le k hk1 q_sub hq_sub (fun i => target i.succ - (if s i = true then 1 else 0))
    have houter : (∑ s : Fin k → Bool,
          (if (𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 then (1 : ℝ) else 0) *
          (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i)) ≤
        12 / 𝒥         (k : ℝ) :=
      bernoulli_point_le hk1 q_top hq_top (target 0)
    have hmul_eq : (12 / 𝒥         (k : ℝ)) * ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) =
        (12 : ℝ) ^ (m + 2 - 1) / 𝒥         (((m + 2 - 1).factorial : ℕ) : ℝ) := by
      have hk_eq : m + 2 - 1 = k := rfl
      have hkm : k = (k - 1) + 1 := by omega
      have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have hnat : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [hkm, 𝔧                 , ← hkm]
        exact_mod_cast hnat
      have hsqrt_mul : 𝒥         (k : ℝ) * 𝒥         (((k - 1).factorial : ℕ) : ℝ) =
          𝒥         ((k.factorial : ℕ) : ℝ) := by
        rw [← 𝔀             (𝒷               k), ← hfact]
      have hpow : (12 : ℝ) * (12 : ℝ) ^ (k - 1) = (12 : ℝ) ^ k := by
        conv_rhs => rw [hkm, pow_succ']
      rw [hk_eq, div_mul_div_comm, hpow, hsqrt_mul]
    calc (∑ G : SimpleGraph (Fin (m + 2)),
          (if ∀ u : Fin (m + 2), (𝒞.filter           (fun v => G.Adj u v)).card = target u then (1 : ℝ) else 0) *
          (∏ e ∈ 𝒞.filter           (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2),
            if G.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2))
        = ∑ s : Fin k → Bool, ∑ G' : SimpleGraph (Fin k),
            (if ∀ u : Fin (k + 1), (𝒞.filter           (fun v => (eSplit.symm (s, G')).Adj u v)).card = target u then (1 : ℝ) else 0) *
            (∏ e ∈ 𝒞.filter           (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2),
              if (eSplit.symm (s, G')).Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := hsplit_sum
      _ ≤ ∑ s : Fin k → Bool,
            (if (𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 then (1 : ℝ) else 0) *
            (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i) *
            (∑ G' : SimpleGraph (Fin k),
              (if ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => G'.Adj i j)).card =
                  target i.succ - (if s i = true then 1 else 0) then (1 : ℝ) else 0) *
              (∏ e ∈ 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2),
                if G'.Adj e.1 e.2 then q_sub e.1 e.2 else 1 - q_sub e.1 e.2)) := hstep1
      _ ≤ ∑ s : Fin k → Bool,
            (if (𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 then (1 : ℝ) else 0) *
            (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i) *
            ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) := by
          refine 𝒯                 fun s _ => ?_
          refine mul_le_mul_of_nonneg_left (hIH s) ?_
          exact mul_nonneg (by split_ifs <;> norm_num) (hw_nonneg_s s)
      _ = (∑ s : Fin k → Bool,
            (if (𝒞.filter           (fun i : Fin k => s i = true)).card = target 0 then (1 : ℝ) else 0) *
            (∏ i : Fin k, if s i = true then q_top i else 1 - q_top i)) *
            ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) := (𝓫              _ _ _).symm
      _ ≤ (12 / 𝒥         (k : ℝ)) * ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right houter (by positivity)
      _ = (12 : ℝ) ^ (m + 2 - 1) / 𝒥         (((m + 2 - 1).factorial : ℕ) : ℝ) := hmul_eq

end Helpers

theorem proof : OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1.H1 := by
  refine ⟨1000, by norm_num, fun n hn U hU => ?_⟩
  set k : ℕ := U.card
  have hk2 : 2 ≤ k := hU
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by
    simpa [k] using (U.card_le_univ.trans_eq (𝓌                n))
  let emb : Fin k ↪o Fin n := U.orderEmbOfFin rfl
  let p_edge : Fin n → Fin n → ℝ := fun u v =>
    (1 / 4 + (u : ℝ) / (2 * n)) * (1 / 4 + (v : ℝ) / (2 * n))
  have hp_bound : ∀ u v : Fin n, 1 / 16 ≤ p_edge u v ∧ p_edge u v ≤ 9 / 16 := by
    intro u v
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 (w : Fin n) : 1 / 4 ≤ 1 / 4 + (w : ℝ) / (2 * n) ∧ 1 / 4 + (w : ℝ) / (2 * n) ≤ 3 / 4 := by
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := 𝒷               w
      have hw1 : (w : ℝ) ≤ (n : ℝ) := 𝓨.mpr           w.isLt.le
      constructor
      · have : 0 ≤ (w : ℝ) / (2 * (n : ℝ)) := by positivity
        linarith
      · have : (w : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
    obtain ⟨hu0, hu1⟩ := h1 u
    obtain ⟨hv0, hv1⟩ := h1 v
    dsimp only [p_edge]
    exact ⟨by nlinarith, by nlinarith⟩
  let q : Fin k → Fin k → ℝ := fun i j => p_edge (emb i) (emb j)
  have hq_bound : ∀ i j, 1 / 16 ≤ q i j ∧ q i j ≤ 9 / 16 := fun i j => hp_bound (emb i) (emb j)
  let E_n := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let E_U := E_n.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)
  let E_out := E_n \ E_U
  let E_k := 𝒞.filter           (fun p : Fin k × Fin k => p.1 < p.2)
  let eEdge : {p : Fin k × Fin k // p ∈ E_k} ≃ {p : Fin n × Fin n // p ∈ E_U} :=
    { toFun := fun p => ⟨(emb p.1.1, emb p.1.2), by
        have hp := (𝒜.mp                 p.2).2
        refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒦               _, emb.lt_iff_lt.mpr hp⟩, ?_, ?_⟩
        · have : emb p.1.1 ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this
        · have : emb p.1.2 ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this⟩
      invFun := fun p =>
        let hmem1 : p.1.1 ∈ 𝒲         emb := by
          rw [𝒢                         ]; exact (𝒜.mp                 p.2).2.1
        let hmem2 : p.1.2 ∈ 𝒲         emb := by
          rw [𝒢                         ]; exact (𝒜.mp                 p.2).2.2
        ⟨(Classical.choose hmem1, Classical.choose hmem2), by
          refine 𝒜.mpr                 ⟨𝒦               _, ?_⟩
          rw [← emb.lt_iff_lt, Classical.choose_spec hmem1, Classical.choose_spec hmem2]
          exact (𝒜.mp                 (𝒜.mp                 p.2).1).2⟩
      left_inv := fun ⟨⟨i, j⟩, _⟩ => by
        refine Subtype.ext (Prod.ext ?_ ?_) <;> dsimp only
        · exact emb.injective (Classical.choose_spec (show emb i ∈ 𝒲         emb from ⟨i, rfl⟩))
        · exact emb.injective (Classical.choose_spec (show emb j ∈ 𝒲         emb from ⟨j, rfl⟩))
      right_inv := fun ⟨⟨u, v⟩, hp⟩ => by
        refine Subtype.ext (Prod.ext ?_ ?_) <;> dsimp only
        · exact Classical.choose_spec (show u ∈ 𝒲         emb by
            rw [𝒢                         ]; exact (𝒜.mp                 hp).2.1)
        · exact Classical.choose_spec (show v ∈ 𝒲         emb by
            rw [𝒢                         ]; exact (𝒜.mp                 hp).2.2) }
  let eGraph_n : SimpleGraph (Fin n) ≃ ({p : Fin n × Fin n // p ∈ E_n} → Bool) :=
    { toFun := fun G e => decide (G.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            if h : u < v then f ⟨(u, v), 𝒜.mpr                 ⟨𝒦               _, h⟩⟩ = true
            else if h' : v < u then f ⟨(v, u), 𝒜.mpr                 ⟨𝒦               _, h'⟩⟩ = true
            else False
          symm := ⟨by
            intro u v h
            rcases lt_trichotomy u v with huv | rfl | hvu
            · have hn : ¬ v < u := lt_asymm huv; simpa [huv, hn] using h
            · simp at h
            · have hn : ¬ u < v := lt_asymm hvu; simpa [hvu, hn] using h⟩
          loopless := ⟨by intro u h; simp at h⟩ }
      left_inv := fun G => by
        ext u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv]
        · simp
        · have hn : ¬ u < v := lt_asymm hvu; simp [hn, hvu, G.adj_comm]
      right_inv := fun f => by
        ext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (𝒜.mp                 he).2
        simp only [dif_pos huv]
        cases f ⟨(u, v), he⟩ <;> simp }
  let eGraph_k : SimpleGraph (Fin k) ≃ ({p : Fin k × Fin k // p ∈ E_k} → Bool) :=
    { toFun := fun H e => decide (H.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            if h : u < v then f ⟨(u, v), 𝒜.mpr                 ⟨𝒦               _, h⟩⟩ = true
            else if h' : v < u then f ⟨(v, u), 𝒜.mpr                 ⟨𝒦               _, h'⟩⟩ = true
            else False
          symm := ⟨by
            intro u v h
            rcases lt_trichotomy u v with huv | rfl | hvu
            · have hn : ¬ v < u := lt_asymm huv; simpa [huv, hn] using h
            · simp at h
            · have hn : ¬ u < v := lt_asymm hvu; simpa [hvu, hn] using h⟩
          loopless := ⟨by intro u h; simp at h⟩ }
      left_inv := fun H => by
        ext u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv]
        · simp
        · have hn : ¬ u < v := lt_asymm hvu; simp [hn, hvu, H.adj_comm]
      right_inv := fun f => by
        ext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (𝒜.mp                 he).2
        simp only [dif_pos huv]
        cases f ⟨(u, v), he⟩ <;> simp }
  let eFnSplit : ({p : Fin n × Fin n // p ∈ E_n} → Bool) ≃
      ({p : Fin n × Fin n // p ∈ E_U} → Bool) × ({p : Fin n × Fin n // p ∈ E_out} → Bool) :=
    { toFun := fun f => (fun p => f ⟨p.1, (𝒜.mp                 p.2).1⟩,
        fun p => f ⟨p.1, (𝒻.mp                p.2).1⟩)
      invFun := fun pr p =>
        if h : p.1 ∈ E_U then pr.1 ⟨p.1, h⟩
        else pr.2 ⟨p.1, 𝒻.mpr                ⟨p.2, h⟩⟩
      left_inv := fun f => by ext p; by_cases h : p.1 ∈ E_U <;> simp [h]
      right_inv := fun pr => by
        ext p
        · simp [p.2]
        · have hn : p.1 ∉ E_U := (𝒻.mp                p.2).2
          simp [hn] }
  let eSplit : SimpleGraph (Fin n) ≃ SimpleGraph (Fin k) × ({p : Fin n × Fin n // p ∈ E_out} → Bool) :=
    eGraph_n.trans (eFnSplit.trans (Equiv.prodCongr (Equiv.arrowCongr eEdge.symm (Equiv.refl Bool) |>.trans eGraph_k.symm) (Equiv.refl _)))
  have heSplit_adj : ∀ (H : SimpleGraph (Fin k)) (f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool) (u v : Fin n),
      (eSplit.symm (H, f_out)).Adj u v =
        (if h : u < v then
          (if hu : (u, v) ∈ E_U then decide (H.Adj (eEdge.symm ⟨(u, v), hu⟩).1.1 (eEdge.symm ⟨(u, v), hu⟩).1.2)
           else f_out ⟨(u, v), 𝒻.mpr                ⟨𝒜.mpr                 ⟨𝒦               _, h⟩, hu⟩⟩) = true
         else if h' : v < u then
          (if hv : (v, u) ∈ E_U then decide (H.Adj (eEdge.symm ⟨(v, u), hv⟩).1.1 (eEdge.symm ⟨(v, u), hv⟩).1.2)
           else f_out ⟨(v, u), 𝒻.mpr                ⟨𝒜.mpr                 ⟨𝒦               _, h'⟩, hv⟩⟩) = true
         else False) :=
    fun _ _ _ _ => rfl
  have hadj_eq : ∀ (H : SimpleGraph (Fin k)) (f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool)
      (i j : Fin k), (eSplit.symm (H, f_out)).Adj (emb i) (emb j) ↔ H.Adj i j := by
    intro H f_out i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hij' : emb i < emb j := emb.lt_iff_lt.mpr hij
      have hmem : (emb i, emb j) ∈ E_U := by
        refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒦               _, hij'⟩, ?_, ?_⟩
        · have : emb i ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this
        · have : emb j ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this
      have he1 : eEdge.symm ⟨(emb i, emb j), hmem⟩ = ⟨(i, j), 𝒜.mpr                 ⟨𝒦               _, hij⟩⟩ := by
        rw [Equiv.symm_apply_eq]; ext <;> rfl
      rw [heSplit_adj]
      simp [hij', hmem, he1]
    · simp
    · have hji' : emb j < emb i := emb.lt_iff_lt.mpr hji
      have hij' : ¬ emb i < emb j := lt_asymm hji'
      have hmem : (emb j, emb i) ∈ E_U := by
        refine 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒦               _, hji'⟩, ?_, ?_⟩
        · have : emb j ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this
        · have : emb i ∈ 𝒲         emb := 𝒴                  _
          rwa [𝒢                         ] at this
      have he1 : eEdge.symm ⟨(emb j, emb i), hmem⟩ = ⟨(j, i), 𝒜.mpr                 ⟨𝒦               _, hji⟩⟩ := by
        rw [Equiv.symm_apply_eq]; ext <;> rfl
      rw [heSplit_adj]
      simp [hij', hji', hmem, he1, H.adj_comm]
  have hdeg_iff : ∀ (H : SimpleGraph (Fin k)) (f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool),
      (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => (eSplit.symm (H, f_out)).Adj u v)).card = d) ↔
      (∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d) := by
    intro H f_out
    have hcard : ∀ i : Fin k,
        (U.filter (fun v => (eSplit.symm (H, f_out)).Adj (emb i) v)).card =
        (𝒞.filter           (fun j : Fin k => H.Adj i j)).card := by
      intro i
      refine 𝓶               (fun v hv =>
        let hmem : v ∈ 𝒲         emb := by
          rw [𝒢                         ]; exact (𝒜.mp                 hv).1
        Classical.choose hmem) ?_ ?_ ?_
      · intro v hv
        simp only [𝒜                , 𝒦              , true_and] at hv ⊢
        have hmem : v ∈ 𝒲         emb := by rw [𝒢                         ]; exact hv.1
        have heq : emb (Classical.choose hmem) = v := Classical.choose_spec hmem
        rw [← heq] at hv
        exact (hadj_eq H f_out i _).mp hv.2
      · intro v1 hv1 v2 hv2 h
        have h1 : v1 ∈ 𝒲         emb := by rw [𝒢                         ]; exact (𝒜.mp                 hv1).1
        have h2 : v2 ∈ 𝒲         emb := by rw [𝒢                         ]; exact (𝒜.mp                 hv2).1
        have := congrArg emb h
        rwa [Classical.choose_spec h1, Classical.choose_spec h2] at this
      · intro j hj
        simp only [𝒜                , 𝒦              , true_and] at hj
        have hU : emb j ∈ U := by
          have : emb j ∈ 𝒲         emb := 𝒴                  _; rwa [𝒢                         ] at this
        refine ⟨emb j, 𝒜.mpr                 ⟨hU, (hadj_eq H f_out i j).mpr hj⟩, ?_⟩
        exact emb.injective (Classical.choose_spec (show emb j ∈ 𝒲         emb by
          rw [𝒢                         ]; exact hU))
    constructor
    · rintro ⟨d, hd⟩
      have hd' : ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d := by
        intro i
        have hU : emb i ∈ U := by
          have : emb i ∈ 𝒲         emb := 𝒴                  _; rwa [𝒢                         ] at this
        rw [← hcard i]
        exact hd (emb i) hU
      have hdlt : d < k := by
        let i0 : Fin k := ⟨0, hk1⟩
        rw [← hd' i0]
        have hnot : i0 ∉ 𝒞.filter           (fun j : Fin k => H.Adj i0 j) := by
          simp
        have hss : 𝒞.filter           (fun j : Fin k => H.Adj i0 j) ⊂ 𝒞           :=
          𝕃.mpr                       (fun h => by rw [h] at hnot; exact hnot (𝒦               _))
        simpa using 𝕘                   hss
      exact ⟨d, 𝓍.mpr                hdlt, hd'⟩
    · rintro ⟨d, _, hd⟩
      refine ⟨d, fun u hu => ?_⟩
      have hmem : u ∈ 𝒲         emb := by rw [𝒢                         ]; exact hu
      obtain ⟨i, rfl⟩ := hmem
      rw [hcard i]
      exact hd i
  have hw_split : ∀ (H : SimpleGraph (Fin k)) (f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool),
      (∏ e ∈ E_n,
        if (eSplit.symm (H, f_out)).Adj e.1 e.2
        then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
        else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))) =
      (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) *
      (∏ e : {p : Fin n × Fin n // p ∈ E_out},
        if f_out e = true then p_edge e.1.1 e.1.2 else 1 - p_edge e.1.1 e.1.2) := by
    intro H f_out
    have hpart : E_n = E_U ∪ E_out := (𝔾                            (𝓓                    _ _)).symm
    have hdisj : Disjoint E_U E_out :=
      𝒵.mpr                    fun _ hx1 hx2 => (𝒻.mp                hx2).2 hx1
    rw [hpart, 𝔣                 hdisj]
    have hEU : (∏ e ∈ E_U, if (eSplit.symm (H, f_out)).Adj e.1 e.2 then p_edge e.1 e.2 else 1 - p_edge e.1 e.2) =
        ∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2 := by
      rw [← 𝓉                    E_U, ← 𝓉                    E_k]
      refine 𝔶                  eEdge.symm _ _ fun ⟨⟨u, v⟩, huv⟩ => ?_
      have huU : u ∈ U := (𝒜.mp                 huv).2.1
      have hvU : v ∈ U := (𝒜.mp                 huv).2.2
      have hmu : u ∈ 𝒲         emb := by rwa [𝒢                         ]
      have hmv : v ∈ 𝒲         emb := by rwa [𝒢                         ]
      obtain ⟨i, rfl⟩ := hmu
      obtain ⟨j, rfl⟩ := hmv
      have hadj : (eSplit.symm (H, f_out)).Adj (emb i) (emb j) ↔ H.Adj i j := hadj_eq H f_out i j
      have heij : (eEdge.symm ⟨(emb i, emb j), huv⟩).1 = (i, j) := by
        have : eEdge.symm ⟨(emb i, emb j), huv⟩ = ⟨(i, j), 𝒜.mpr                 ⟨𝒦               _,
            emb.lt_iff_lt.mp (𝒜.mp                 (𝒜.mp                 huv).1).2⟩⟩ := by
          rw [Equiv.symm_apply_eq]; ext <;> rfl
        rw [this]
      have heij1 : (eEdge.symm ⟨(emb i, emb j), huv⟩).1.1 = i := congrArg Prod.fst heij
      have heij2 : (eEdge.symm ⟨(emb i, emb j), huv⟩).1.2 = j := congrArg Prod.snd heij
      rw [heij1, heij2]
      dsimp only [q]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hadj.mp h1) h2
      · exact absurd (hadj.mpr h2) h1
      · rfl
    have hEout : (∏ e ∈ E_out, if (eSplit.symm (H, f_out)).Adj e.1 e.2 then p_edge e.1 e.2 else 1 - p_edge e.1 e.2) =
        ∏ e : {p : Fin n × Fin n // p ∈ E_out},
          if f_out e = true then p_edge e.1.1 e.1.2 else 1 - p_edge e.1.1 e.1.2 := by
      rw [← 𝓉                    E_out]
      refine 𝓈                 rfl fun ⟨⟨u, v⟩, huv⟩ _ => ?_
      have huv_n : (u, v) ∈ E_n := (𝒻.mp                huv).1
      have hlt : u < v := (𝒜.mp                 huv_n).2
      have hnotU : (u, v) ∉ E_U := (𝒻.mp                huv).2
      rw [heSplit_adj]
      simp [hlt, hnotU]
    rw [hEU, hEout]
  have hsum_out : (∑ f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool,
      ∏ e : {p : Fin n × Fin n // p ∈ E_out},
        if f_out e = true then p_edge e.1.1 e.1.2 else 1 - p_edge e.1.1 e.1.2) = 1 := by
    rw [← 𝓋                (fun (e : {p : Fin n × Fin n // p ∈ E_out}) (b : Bool) =>
      if b = true then p_edge e.1.1 e.1.2 else 1 - p_edge e.1.1 e.1.2)]
    refine 𝓬                  fun e _ => ?_
    rw [𝔵               ]
    simp
  have hreduce :
      (∑ G : SimpleGraph (Fin n),
        (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) *
        (∏ e ∈ E_n,
          if G.Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n)))) =
      ∑ H : SimpleGraph (Fin k),
        (if ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
          then (1 : ℝ) else 0) *
        (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := by
    rw [← 𝓐                 eSplit.symm _ _ (fun p => by rfl)]
    rw [𝓥                    ]
    refine 𝒰                rfl fun H _ => ?_
    have hrw : ∀ f_out : {p : Fin n × Fin n // p ∈ E_out} → Bool,
        (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => (eSplit.symm (H, f_out)).Adj u v)).card = d then (1 : ℝ) else 0) *
        (∏ e ∈ E_n,
          if (eSplit.symm (H, f_out)).Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))) =
        ((if ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
            then (1 : ℝ) else 0) *
          (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2)) *
        (∏ e : {p : Fin n × Fin n // p ∈ E_out},
          if f_out e = true then p_edge e.1.1 e.1.2 else 1 - p_edge e.1.1 e.1.2) := by
      intro f_out
      have hite : (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => (eSplit.symm (H, f_out)).Adj u v)).card = d
            then (1 : ℝ) else 0) =
          if ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
            then (1 : ℝ) else 0 := by
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ((hdeg_iff H f_out).mp h1) h2
        · exact absurd ((hdeg_iff H f_out).mpr h2) h1
        · rfl
      rw [hite]
      change _ * (∏ e ∈ E_n, if (eSplit.symm (H, f_out)).Adj e.1 e.2 then p_edge e.1 e.2 else 1 - p_edge e.1 e.2) = _
      rw [hw_split H f_out]
      ring
    simp_rw [hrw, ← 𝓇             , hsum_out, mul_one]
  have hw_k_nonneg : ∀ H : SimpleGraph (Fin k),
      0 ≤ ∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2 := by
    intro H
    refine 𝓅                  fun e _ => ?_
    have := hq_bound e.1 e.2
    split_ifs <;> linarith
  have hsum_d :
      (∑ H : SimpleGraph (Fin k),
        (if ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
          then (1 : ℝ) else 0) *
        (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2)) ≤
      ∑ d ∈ 𝒹            k, ∑ H : SimpleGraph (Fin k),
        (if ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d then (1 : ℝ) else 0) *
        (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := by
    rw [𝓏              ]
    refine 𝒯                 fun H _ => ?_
    rw [← 𝓫             ]
    refine mul_le_mul_of_nonneg_right ?_ (hw_k_nonneg H)
    by_cases hH : ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
    · obtain ⟨d, hd, hdi⟩ := hH
      rw [if_pos ⟨d, hd, hdi⟩]
      refine le_trans ?_ (𝒿                    (fun d' _ => by split_ifs <;> norm_num) hd)
      rw [if_pos hdi]
    · rw [if_neg hH]
      exact 𝓁                 fun d' _ => by split_ifs <;> norm_num
  have hbound_k : (k : ℝ) * ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) ≤
      (n : ℝ) * (1000 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkn_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hfact_eq : 𝒥         (((k - 1).factorial : ℕ) : ℝ) * 𝒥         (k : ℝ) =
        𝒥         ((k.factorial : ℕ) : ℝ) := by
      have hkm : k = (k - 1) + 1 := by omega
      have hf : (k.factorial : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
        have hf_nat : k.factorial = (k - 1).factorial * k := by
          calc k.factorial = ((k - 1) + 1).factorial := by rw [← hkm]
            _ = (k - 1 + 1) * (k - 1).factorial := 𝔧                  (k - 1)
            _ = (k - 1).factorial * k := by rw [← hkm, mul_comm]
        exact_mod_cast hf_nat
      rw [← 𝔀             (by positivity), ← hf]
    have hfact_lb := factorial_mul_exp_ge_pow k
    have hsqrt_fact : (k : ℝ) ^ ((k : ℝ) / 2) ≤ (𝒩        1) ^ ((k : ℝ) / 2) * 𝒥         ((k.factorial : ℕ) : ℝ) := by
      have hsq : ((k : ℝ) ^ ((k : ℝ) / 2)) ^ 2 ≤ ((𝒩        1) ^ ((k : ℝ) / 2) * 𝒥         ((k.factorial : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, 𝓠            (by positivity)]
        have hp1 : ((k : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (k : ℝ) ^ k := by
          rw [← 𝒶                 ((k : ℝ) ^ ((k : ℝ) / 2)) 2, ← 𝓂             (𝒷               k),
            show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, 𝒶                ]
        have hp2 : ((𝒩        1) ^ ((k : ℝ) / 2)) ^ 2 = (𝒩        1) ^ k := by
          rw [← 𝒶                 ((𝒩        1) ^ ((k : ℝ) / 2)) 2, ← 𝓂             (𝓢            1).le,
            show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, 𝒶                ]
        rw [hp1, hp2]
        exact hfact_lb
      by_contra! hgt
      have := mul_self_lt_mul_self (by positivity) hgt
      rw [← sq, ← sq] at this
      linarith
    have hsqrt_k_le : 𝒥         (k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
      have hk_2k : k ≤ 2 ^ k := Nat.lt_pow_self (by decide : 1 < 2) |>.le
      have hk_2k_r : (k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [𝒶                ]
        exact_mod_cast hk_2k
      have h1 : 𝒥         (k : ℝ) ≤ 𝒥         ((2 : ℝ) ^ (k : ℝ)) := 𝓣                 hk_2k_r
      have h2 : 𝒥         ((2 : ℝ) ^ (k : ℝ)) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [𝓮                , ← 𝓂             (by norm_num)]
        congr 1; ring
      exact h1.trans_eq h2
    have h12_le : (12 : ℝ) ^ (k - 1) ≤ (144 : ℝ) ^ ((k : ℝ) / 2) := by
      have h1 : (12 : ℝ) ^ (k - 1) ≤ (12 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      have h2 : (12 : ℝ) ^ k = (144 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← 𝒶                 12 k]
        have : (12 : ℝ) ^ (k : ℝ) = ((12 : ℝ) ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := by
          rw [← 𝓂             (by norm_num)]; congr 1; ring
        rw [this]; norm_num
      exact h1.trans_eq h2
    have hmain_frac : (12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ) ≤
        (1000 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
      have hnum : (12 : ℝ) ^ (k - 1) * 𝒥         (k : ℝ) ≤
          (144 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) :=
        mul_le_mul h12_le hsqrt_k_le (by positivity) (by positivity)
      have hexp3 : 𝒩        1 < 3 := 𝓛.trans                  (by norm_num)
      have h288 : 144 * 2 * 𝒩        1 ≤ 1000 := by linarith
      have hrpow_comb : (144 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) * (𝒩        1) ^ ((k : ℝ) / 2) ≤
          (1000 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← 𝓱             (by positivity) (by positivity), ← 𝓱             (by positivity) (𝓢            1).le]
        exact 𝓯                 (by positivity) h288 (by positivity)
      have hlhs_eq : (12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ) =
          ((12 : ℝ) ^ (k - 1) * 𝒥         (k : ℝ)) / 𝒥         ((k.factorial : ℕ) : ℝ) := by
        rw [← hfact_eq]
        have : 𝒥         (k : ℝ) ≠ 0 := (𝓙.mpr             hk_pos).ne'
        field_simp [this]
      rw [hlhs_eq, 𝔰             (by norm_num) (𝒷               k)]
      rw [div_le_div_iff₀ (𝓙.mpr             (by positivity)) (𝓺                    hk_pos _)]
      calc ((12 : ℝ) ^ (k - 1) * 𝒥         (k : ℝ)) * (k : ℝ) ^ ((k : ℝ) / 2)
          ≤ ((144 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2)) *
              ((𝒩        1) ^ ((k : ℝ) / 2) * 𝒥         ((k.factorial : ℕ) : ℝ)) :=
            mul_le_mul hnum hsqrt_fact (by positivity) (by positivity)
        _ = ((144 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) * (𝒩        1) ^ ((k : ℝ) / 2)) *
              𝒥         ((k.factorial : ℕ) : ℝ) := by ring
        _ ≤ (1000 : ℝ) ^ ((k : ℝ) / 2) * 𝒥         ((k.factorial : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hrpow_comb (𝓧                _)
    exact mul_le_mul hkn_real hmain_frac (by positivity) (𝒷               n)
  calc (∑ G : SimpleGraph (Fin n),
        (if ∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d then (1 : ℝ) else 0) *
        (∏ e ∈ E_n,
          if G.Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))))
      = ∑ H : SimpleGraph (Fin k),
          (if ∃ d ∈ 𝒹            k, ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d
            then (1 : ℝ) else 0) *
          (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := hreduce
    _ ≤ ∑ d ∈ 𝒹            k, ∑ H : SimpleGraph (Fin k),
          (if ∀ i : Fin k, (𝒞.filter           (fun j : Fin k => H.Adj i j)).card = d then (1 : ℝ) else 0) *
          (∏ e ∈ E_k, if H.Adj e.1 e.2 then q e.1 e.2 else 1 - q e.1 e.2) := hsum_d
    _ ≤ ∑ _ ∈ 𝒹            k, (12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ) :=
        𝒯                 fun d _ => graph_target_le k hk1 q hq_bound (fun _ => d)
    _ = (k : ℝ) * ((12 : ℝ) ^ (k - 1) / 𝒥         (((k - 1).factorial : ℕ) : ℝ)) := by
        rw [𝒳               , 𝔄                , nsmul_eq_mul]
    _ ≤ (n : ℝ) * (1000 / (k : ℝ)) ^ ((k : ℝ) / 2) := hbound_k

end E82H1

namespace E82H2
section Helpers

open scoped Classical

private lemma factorial_mul_exp_ge_pow (j : ℕ) :
    (j : ℝ) ^ j ≤ (𝒩        1) ^ j * (j.factorial : ℝ) := by
  have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hsum : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ 𝒩        (j : ℝ) := by
    have h1 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤
        ∑ i ∈ 𝒹            (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
      𝒿                    (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (𝓍.mpr                (𝔏                j))
    exact h1.trans (𝓗                         (𝒷               j) (j + 1))
  have hexp : 𝒩        (j : ℝ) = (𝒩        1) ^ j := by
    rw [← mul_one (j : ℝ), 𝓵               ]
  rw [hexp, div_le_iff₀ hj_pos] at hsum
  exact hsum

private lemma choose_real_le {W j : ℕ} (hj : 1 ≤ j) :
    (𝒬          W j : ℝ) ≤ (𝒩        1 * (W : ℝ) / (j : ℝ)) ^ j := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have h1 : (𝒬          W j : ℝ) * (j.factorial : ℝ) ≤ (W : ℝ) ^ j := by
    have hnat : 𝒬          W j * j.factorial ≤ W ^ j := by
      rw [mul_comm, ← 𝓑                                        ]
      exact 𝓴                        W j
    exact_mod_cast hnat
  have h2 := factorial_mul_exp_ge_pow j
  have h3 : (𝒬          W j : ℝ) * (j : ℝ) ^ j ≤ (𝒩        1 * (W : ℝ)) ^ j := by
    calc (𝒬          W j : ℝ) * (j : ℝ) ^ j
        ≤ (𝒬          W j : ℝ) * ((𝒩        1) ^ j * (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (𝒷               _)
      _ = (𝒩        1) ^ j * ((𝒬          W j : ℝ) * (j.factorial : ℝ)) := by ring
      _ ≤ (𝒩        1) ^ j * (W : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (𝒩        1 * (W : ℝ)) ^ j := by rw [mul_pow]
  rw [div_pow, le_div_iff₀ (pow_pos hjpos j)]
  exact h3

private lemma card_leCard_le (n m : ℕ) (hn : 1 ≤ n) :
    ((𝒞           : Finset (Finset (Fin n))).filter (fun L => L.card ≤ m)).card ≤
      (m + 1) * n ^ m := by
  let S := (𝒞           : Finset (Finset (Fin n))).filter (fun L => L.card ≤ m)
  let T := (𝒹            (m + 1)).biUnion (fun i => (𝒞           : Finset (Fin n)).powersetCard i)
  have hsub : S ⊆ T := by
    intro L hL
    simp only [S, 𝒜                , 𝒦              , true_and] at hL
    simp only [T, 𝔟                 , 𝓍               , 𝓆                      ]
    exact ⟨L.card, Nat.lt_succ_of_le hL, 𝒱                  _, rfl⟩
  have hcard : S.card ≤ T.card := 𝓊                   hsub
  have hT : T.card ≤ ∑ i ∈ 𝒹            (m + 1), 𝒬          n i := by
    refine (𝔔                     ).trans ?_
    refine 𝒯                 fun i _ => ?_
    rw [𝓘                       , 𝓔               , 𝓌               ]
  have hsum : ∑ i ∈ 𝒹            (m + 1), 𝒬          n i ≤ (m + 1) * n ^ m := by
    calc ∑ i ∈ 𝒹            (m + 1), 𝒬          n i
        ≤ ∑ _ ∈ 𝒹            (m + 1), n ^ m := by
          refine 𝒯                 fun i hi => ?_
          rw [𝓍               ] at hi
          have hch : 𝒬          n i ≤ n ^ i := by
            have hf : 1 ≤ i.factorial := 𝔫                 i
            calc 𝒬          n i
                ≤ 𝒬          n i * i.factorial := 𝔜                       _ hf
              _ = n.descFactorial i := by rw [mul_comm, 𝓑                                        ]
              _ ≤ n ^ i := 𝓴                        n i
          exact hch.trans (𝓾                    hn (Nat.le_of_lt_succ hi))
      _ = (m + 1) * n ^ m := by rw [𝒳               , 𝔄                , smul_eq_mul]
  exact hcard.trans (hT.trans hsum)

private lemma pow_div_log_le_four_pow {n k : ℕ} (_hk : 1 ≤ k)
    (hsqrt : 𝒥         (n : ℝ) ≤ (k : ℝ)) :
    n ^ (k / (Nat.log 2 k + 1)) ≤ 4 ^ k := by
  have hn_le_k2 : n ≤ k ^ 2 := by
    have hr : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hsq := mul_self_le_mul_self (𝓧                n) hsqrt
      rw [𝕦                  (𝒷               n), ← sq] at hsq
      exact hsq
    exact_mod_cast hr
  have hk_lt : k ≤ 2 ^ (Nat.log 2 k + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hn_le_4 : n ≤ 4 ^ (Nat.log 2 k + 1) := by
    calc n ≤ k ^ 2 := hn_le_k2
      _ ≤ (2 ^ (Nat.log 2 k + 1)) ^ 2 := 𝔥                   hk_lt 2
      _ = (2 ^ 2) ^ (Nat.log 2 k + 1) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 4 ^ (Nat.log 2 k + 1) := by norm_num
  have hmul : (Nat.log 2 k + 1) * (k / (Nat.log 2 k + 1)) ≤ k :=
    𝓽              k (Nat.log 2 k + 1)
  calc n ^ (k / (Nat.log 2 k + 1))
      ≤ (4 ^ (Nat.log 2 k + 1)) ^ (k / (Nat.log 2 k + 1)) :=
        𝔥                   hn_le_4 _
    _ = 4 ^ ((Nat.log 2 k + 1) * (k / (Nat.log 2 k + 1))) := by rw [← pow_mul]
    _ ≤ 4 ^ k := 𝓾                    (by decide) hmul

private lemma card_mid_le (n : ℕ) (a : Fin n) (W : ℕ) :
    ((𝒞           : Finset (Fin n)).filter (fun x => a ≤ x ∧ (x : ℕ) ≤ (a : ℕ) + W)).card ≤
      W + 1 := by
  let M := (𝒞           : Finset (Fin n)).filter (fun x => a ≤ x ∧ (x : ℕ) ≤ (a : ℕ) + W)
  change M.card ≤ W + 1
  have h1 : M.card ≤ (𝒹            (W + 1)).card := by
    refine 𝕙                            (fun x => (x : ℕ) - (a : ℕ)) ?_ ?_
    · intro x hx
      have hx' := (𝒜.mp                 (𝓹.mp              hx)).2
      have ha : (a : ℕ) ≤ (x : ℕ) := hx'.1
      have hle : (x : ℕ) ≤ (a : ℕ) + W := hx'.2
      exact 𝓹.mpr              (𝓍.mpr                (by dsimp only; omega))
    · intro x hx y hy hxy
      have hx' := (𝒜.mp                 (𝓹.mp              hx)).2
      have hy' := (𝒜.mp                 (𝓹.mp              hy)).2
      have ha1 : (a : ℕ) ≤ (x : ℕ) := hx'.1
      have ha2 : (a : ℕ) ≤ (y : ℕ) := hy'.1
      dsimp only at hxy
      exact Fin.ext (by omega)
  exact h1.trans (by simp [𝔄                ])

end Helpers

theorem proof : OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1.H2 := by
  intro C₁ hC₁
  refine ⟨1 / (4096 * (C₁ + 1)), by positivity, ?_⟩
  set c₂ : ℝ := 1 / (4096 * (C₁ + 1))
  set α : ℝ := (1 / 2 : ℝ) * 𝒪        (4 / 3)
  have hα : 0 < α := by
    have : 0 < 𝒪        (4 / 3) := 𝕩            (by norm_num)
    positivity
  set M_decay : ℝ := 16 * (𝓃             15 : ℝ) / α ^ 15
  set B_req : ℝ := max (max (16 : ℝ) (1 / c₂)) M_decay
  have hB_pos : 0 < B_req := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B_req ^ 2)
  refine ⟨max N₁ 2, fun n hn k hk_sqrt hk_le => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hsqrt_gt_B : B_req < 𝒥         (n : ℝ) := by
    have hn_gt_B2 : B_req ^ 2 < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hnN₁)
    have hsq := 𝕞                 (sq_nonneg B_req) hn_gt_B2
    rwa [𝔗            hB_pos.le] at hsq
  have hk_gt_16 : (16 : ℝ) < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (lt_of_lt_of_le hsqrt_gt_B hk_sqrt)
  have hk16 : 16 ≤ k := by
    have : (16 : ℝ) ≤ (k : ℝ) := hk_gt_16.le
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_gt_inv_c2 : 1 / c₂ < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_of_lt_of_le hsqrt_gt_B hk_sqrt)
  have hc2_k32 : 1 ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) := by
    have hk_le_k32 : (k : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (𝓰             _).symm
        _ ≤ (k : ℝ) ^ (3 / 2 : ℝ) := 𝔇                                hk_ge1 (by norm_num)
    have h1 : 1 < c₂ * (k : ℝ) := by rwa [div_lt_iff₀ (by positivity : 0 < c₂), mul_comm] at hk_gt_inv_c2
    have h2 : c₂ * (k : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hk_le_k32 (by positivity)
    linarith
  set m : ℕ := k / (Nat.log 2 k + 1)
  have hm5 : 5 * m ≤ k := by
    have hlog : 4 ≤ Nat.log 2 k := by
      have h16 : Nat.log 2 16 = 4 := by decide
      exact h16 ▸ 𝓭                  hk16
    have hmul : (Nat.log 2 k + 1) * m ≤ k := 𝓽              k (Nat.log 2 k + 1)
    have hle : 5 * m ≤ (Nat.log 2 k + 1) * m := 𝓩                    m (by omega)
    omega
  have hm_le_n : m ≤ n := by omega
  set W : ℕ := Nat.floor (c₂ * (k : ℝ) ^ (3 / 2 : ℝ))
  let LeCard := (𝒞           : Finset (Finset (Fin n))).filter (fun L => L.card ≤ m)
  let Mid (a : Fin n) :=
    (𝒞           : Finset (Fin n)).filter (fun x => a ≤ x ∧ (x : ℕ) ≤ (a : ℕ) + W)
  let Small := (𝒞           : Finset (Finset (Fin n))).filter (fun U =>
    U.card = k ∧ ∃ a b : Fin n, a ≤ b ∧ (b : ℝ) - (a : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ∧
      (U.filter (· < a)).card ≤ m ∧ (U.filter (b < ·)).card ≤ m)
  let Pool := 𝒞.sigma           (fun a : Fin n =>
    LeCard ×ˢ LeCard ×ˢ ((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)))
  have hSmall_sub : Small ⊆ Pool.image (fun p => p.2.1 ∪ p.2.2.2 ∪ p.2.2.1) := by
    intro U hU
    simp only [Small, 𝒜                , 𝒦              , true_and] at hU
    rcases hU with ⟨hUk, a, b, hab, hspan, hLa, hRb⟩
    let L := U.filter (· < a)
    let R := U.filter (b < ·)
    let M := U.filter (fun x => a ≤ x ∧ x ≤ b)
    have hUeq : L ∪ M ∪ R = U := by
      ext x
      simp only [L, M, R, 𝓦               , 𝒜                ]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_or_ge x a with hxa | hax
        · exact Or.inl (Or.inl ⟨hx, hxa⟩)
        · rcases le_or_gt x b with hxb | hbx
          · exact Or.inl (Or.inr ⟨hx, hax, hxb⟩)
          · exact Or.inr ⟨hx, hbx⟩
    have hdisjLM : Disjoint L M := by
      rw [𝒵                   ]
      intro x hxL hxM
      simp only [L, M, 𝒜                ] at hxL hxM
      exact absurd hxL.2 (not_lt.mpr hxM.2.1)
    have hdisjLR : Disjoint L R := by
      rw [𝒵                   ]
      intro x hxL hxR
      simp only [L, R, 𝒜                ] at hxL hxR
      have : x < b := lt_of_lt_of_le hxL.2 hab
      exact absurd hxR.2 (not_lt.mpr this.le)
    have hdisjMR : Disjoint M R := by
      rw [𝒵                   ]
      intro x hxM hxR
      simp only [M, R, 𝒜                ] at hxM hxR
      exact absurd hxR.2 (not_lt.mpr hxM.2.2)
    have hdisjLMR : Disjoint (L ∪ M) R := 𝕕.mpr                          ⟨hdisjLR, hdisjMR⟩
    have hcard_eq : L.card + M.card + R.card = k := by
      rw [← 𝓎                             hdisjLM, ← 𝓎                             hdisjLMR, hUeq, hUk]
    have hL_le : L.card ≤ m := hLa
    have hR_le : R.card ≤ m := hRb
    have hMcard : k - 2 * m ≤ M.card ∧ M.card ≤ k := by omega
    have hb_le_W : (b : ℕ) ≤ (a : ℕ) + W := by
      have hab_nat : (a : ℕ) ≤ (b : ℕ) := hab
      have hba_real : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Nat.cast_sub hab_nat]
        exact hspan
      have hba_nat : (b : ℕ) - (a : ℕ) ≤ W := Nat.le_floor hba_real
      omega
    have hMsub : M ⊆ Mid a := by
      intro x hx
      simp only [M, 𝒜                ] at hx
      simp only [Mid, 𝒜                , 𝒦              , true_and]
      have hxb_nat : (x : ℕ) ≤ (b : ℕ) := hx.2.2
      exact ⟨hx.2.1, hxb_nat.trans hb_le_W⟩
    simp only [𝔅               , Pool, 𝕒               , 𝒦              , 𝓚                 ,
      𝔞                  , 𝒜                , true_and]
    refine ⟨⟨a, L, R, M⟩, ⟨?_, ?_, hMsub, hMcard⟩, hUeq⟩
    · simp only [LeCard, 𝒜                , 𝒦              , true_and]; exact hLa
    · simp only [LeCard, 𝒜                , 𝒦              , true_and]; exact hRb
  have hLeCard : (LeCard.card : ℝ) ≤ ((n : ℝ) + 1) * (4 : ℝ) ^ k := by
    have h1 : LeCard.card ≤ (m + 1) * n ^ m := card_leCard_le n m hn1
    have h2 : n ^ m ≤ 4 ^ k := pow_div_log_le_four_pow hk1 hk_sqrt
    have h3 : (m + 1) * n ^ m ≤ (n + 1) * 4 ^ k :=
      𝓼              (𝓿                    hm_le_n 1) h2
    exact_mod_cast h1.trans h3
  have hW_bound : ((W + 1 : ℕ) : ℝ) ≤ 2 * c₂ * (k : ℝ) ^ (3 / 2 : ℝ) := by
    have hf : (W : ℝ) ≤ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
    push_cast
    linarith
  have hexp3 : 𝒩        1 < 3 := 𝓛.trans                  (by norm_num)
  have hbase_le : 4 * 𝒩        1 * c₂ ≤ 1 := by
    have h1 : 4 * 𝒩        1 * c₂ = 𝒩        1 / (1024 * (C₁ + 1)) := by
      dsimp only [c₂]; field_simp; ring
    rw [h1, div_le_one (by positivity)]
    nlinarith
  have hchoose_bound : ∀ j ∈ 𝒽          (k - 2 * m) k,
      (𝒬          (W + 1) j : ℝ) ≤
        (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
    intro j hj
    rw [𝓒             ] at hj
    have hj_ge_half : (k : ℝ) / 2 ≤ (j : ℝ) := by
      have hnat : k ≤ 2 * j := by omega
      have : (k : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hnat
      linarith
    have hj1 : 1 ≤ j := by omega
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have h1 := choose_real_le (W := W + 1) hj1
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * 𝒥         (k : ℝ) := by
      have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hsplit, 𝔁             hkpos, 𝓰            , 𝓮                ]
    have h2 : 𝒩        1 * ((W + 1 : ℕ) : ℝ) / (j : ℝ) ≤
        4 * 𝒩        1 * c₂ * 𝒥         (k : ℝ) := by
      calc 𝒩        1 * ((W + 1 : ℕ) : ℝ) / (j : ℝ)
          ≤ 𝒩        1 * (2 * c₂ * (k : ℝ) ^ (3 / 2 : ℝ)) / ((k : ℝ) / 2) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hj_ge_half
            exact mul_le_mul_of_nonneg_left hW_bound (𝓢            1).le
        _ = 4 * 𝒩        1 * c₂ * 𝒥         (k : ℝ) := by
            rw [hk32]
            field_simp; ring
    have h3 : (𝒩        1 * ((W + 1 : ℕ) : ℝ) / (j : ℝ)) ^ j ≤
        (4 * 𝒩        1 * c₂ * 𝒥         (k : ℝ)) ^ j := by
      exact pow_le_pow_left₀ (by positivity) h2 j
    have h4 : (4 * 𝒩        1 * c₂ * 𝒥         (k : ℝ)) ^ j =
        (4 * 𝒩        1 * c₂) ^ (j : ℝ) * (𝒥         (k : ℝ)) ^ (j : ℝ) := by
      rw [mul_pow, ← 𝒶                 (4 * 𝒩        1 * c₂) j, ← 𝒶                 (𝒥         (k : ℝ)) j]
    have h5 : (4 * 𝒩        1 * c₂) ^ (j : ℝ) ≤ (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) :=
      𝔈                                (by positivity) hbase_le hj_ge_half
    have h6 : (𝒥         (k : ℝ)) ^ (j : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) / 2) := by
      have hsq_ge1 : 1 ≤ 𝒥         (k : ℝ) := by
        rw [𝔘            (by norm_num) (𝒷               k)]
        norm_num
        exact_mod_cast hk1
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj.2
      calc (𝒥         (k : ℝ)) ^ (j : ℝ)
          ≤ (𝒥         (k : ℝ)) ^ (k : ℝ) := 𝔇                                hsq_ge1 hj_le_k
        _ = ((k : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by rw [𝓮                ]
        _ = (k : ℝ) ^ ((k : ℝ) / 2) := by
            rw [← 𝓂             (𝒷               k)]
            congr 1
            ring
    calc (𝒬          (W + 1) j : ℝ)
        ≤ (𝒩        1 * ((W + 1 : ℕ) : ℝ) / (j : ℝ)) ^ j := h1
      _ ≤ (4 * 𝒩        1 * c₂ * 𝒥         (k : ℝ)) ^ j := h3
      _ = (4 * 𝒩        1 * c₂) ^ (j : ℝ) * (𝒥         (k : ℝ)) ^ (j : ℝ) := h4
      _ ≤ (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) :=
          mul_le_mul h5 h6 (by positivity) (by positivity)
  have hMid_bound : ∀ a : Fin n,
      (((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)).card : ℝ) ≤
        ((n : ℝ) + 1) * ((4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) := by
    intro a
    let F := (Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)
    let G := (𝒽          (k - 2 * m) k).biUnion (fun j => (Mid a).powersetCard j)
    have hFG : F ⊆ G := by
      intro M hM
      simp only [F, 𝒜                , 𝔞                  ] at hM
      simp only [G, 𝔟                 , 𝓒             , 𝓆                      ]
      exact ⟨M.card, hM.2, hM.1, rfl⟩
    have hcard_le : F.card ≤ ∑ j ∈ 𝒽          (k - 2 * m) k, 𝒬          (W + 1) j := by
      refine (𝓊                   hFG).trans ((𝔔                     ).trans ?_)
      refine 𝒯                 fun j _ => ?_
      rw [𝓘                       ]
      exact Nat.choose_le_choose j (card_mid_le n a W)
    have hIcc_le : ((𝒽          (k - 2 * m) k).card : ℝ) ≤ (n : ℝ) + 1 := by
      have : (𝒽          (k - 2 * m) k).card ≤ n + 1 := by
        rw [𝔳           ]
        omega
      exact_mod_cast this
    calc (F.card : ℝ)
        ≤ ∑ j ∈ 𝒽          (k - 2 * m) k, (𝒬          (W + 1) j : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _ ∈ 𝒽          (k - 2 * m) k,
            ((4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) :=
          𝒯                 hchoose_bound
      _ = ((𝒽          (k - 2 * m) k).card : ℝ) *
            ((4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) := by
          rw [𝒳               , nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hIcc_le (by positivity)
  have hPool_card : (Small.card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
        (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
    have hc1 : Small.card ≤ Pool.card := (𝓊                   hSmall_sub).trans 𝕚                   
    have hc2 : Pool.card = ∑ a : Fin n,
        LeCard.card * (LeCard.card * ((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)).card) := by
      simp only [Pool, 𝕖                , 𝓪                  ]
    have h16 : (16 : ℝ) ^ k = (256 : ℝ) ^ ((k : ℝ) / 2) := by
      calc (16 : ℝ) ^ k
          = (16 : ℝ) ^ (k : ℝ) := (𝒶                 16 k).symm
        _ = (16 : ℝ) ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by congr 1; ring
        _ = ((16 : ℝ) ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := 𝓂             (by norm_num) 2 ((k : ℝ) / 2)
        _ = (256 : ℝ) ^ ((k : ℝ) / 2) := by norm_num
    have hterm : ∀ a : Fin n,
        (LeCard.card : ℝ) * ((LeCard.card : ℝ) *
          (((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)).card : ℝ)) ≤
        ((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
          (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
      intro a
      calc (LeCard.card : ℝ) * ((LeCard.card : ℝ) *
            (((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)).card : ℝ))
          ≤ (((n : ℝ) + 1) * (4 : ℝ) ^ k) * ((((n : ℝ) + 1) * (4 : ℝ) ^ k) *
              (((n : ℝ) + 1) * ((4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)))) := by
            refine mul_le_mul hLeCard (mul_le_mul hLeCard (hMid_bound a) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = ((n : ℝ) + 1) ^ 3 * ((4 : ℝ) ^ k * (4 : ℝ) ^ k) *
              (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by ring
        _ = ((n : ℝ) + 1) ^ 3 * (16 : ℝ) ^ k *
              (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
            have h44 : (4 : ℝ) ^ k * (4 : ℝ) ^ k = (16 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [h44]
        _ = ((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
              (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by rw [h16]
    calc (Small.card : ℝ)
        ≤ (Pool.card : ℝ) := by exact_mod_cast hc1
      _ = ∑ a : Fin n, (LeCard.card : ℝ) * ((LeCard.card : ℝ) *
            (((Mid a).powerset.filter (fun M => k - 2 * m ≤ M.card ∧ M.card ≤ k)).card : ℝ)) := by
          rw [hc2]; push_cast; rfl
      _ ≤ ∑ _ : Fin n, (((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
            (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) :=
          𝒯                 fun a _ => hterm a
      _ = (n : ℝ) * ((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
            (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) := by
          rw [𝒳               , 𝓔               , 𝓌               , nsmul_eq_mul]
          ring
  have hprod_le : (Small.card : ℝ) * ((n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2)) ≤
      (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 * (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2) := by
    have hdiv_rpow : (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2) =
        C₁ ^ ((k : ℝ) / 2) / (k : ℝ) ^ ((k : ℝ) / 2) :=
      𝔰             hC₁.le (𝒷               k) _
    have hk_rpow_ne : (k : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (𝓺                    hkpos _).ne'
    have hbase_34 : 256 * (4 * 𝒩        1 * c₂) * C₁ ≤ 3 / 4 := by
      have h1 : 256 * (4 * 𝒩        1 * c₂) * C₁ = 𝒩        1 / 4 * (C₁ / (C₁ + 1)) := by
        dsimp only [c₂]; field_simp; ring
      have h2 : C₁ / (C₁ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [h1]
      calc 𝒩        1 / 4 * (C₁ / (C₁ + 1))
          ≤ 𝒩        1 / 4 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 3 / 4 := by linarith
    have hrpow_le : (256 : ℝ) ^ ((k : ℝ) / 2) * (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) *
        C₁ ^ ((k : ℝ) / 2) ≤ (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2) := by
      have hmul1 : (256 : ℝ) ^ ((k : ℝ) / 2) * (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) *
          C₁ ^ ((k : ℝ) / 2) = (256 * (4 * 𝒩        1 * c₂) * C₁) ^ ((k : ℝ) / 2) := by
        rw [← 𝓱             (by positivity) (by positivity),
          ← 𝓱             (by positivity) hC₁.le]
      rw [hmul1]
      calc (256 * (4 * 𝒩        1 * c₂) * C₁) ^ ((k : ℝ) / 2)
          ≤ (3 / 4 : ℝ) ^ ((k : ℝ) / 2) :=
            𝓯                 (by positivity) hbase_34 (by positivity)
        _ ≤ (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2) :=
            𝔈                                (by norm_num) (by norm_num) (by linarith)
    calc (Small.card : ℝ) * ((n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2))
        ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ 3 * (256 : ℝ) ^ ((k : ℝ) / 2) *
            (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2)) *
            ((n : ℝ) * (C₁ / (k : ℝ)) ^ ((k : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hPool_card (by positivity)
      _ = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 *
            ((256 : ℝ) ^ ((k : ℝ) / 2) * (4 * 𝒩        1 * c₂) ^ ((k : ℝ) / 2) *
              C₁ ^ ((k : ℝ) / 2)) := by
          rw [hdiv_rpow]
          field_simp [hk_rpow_ne]
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 * (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hfinal : 2 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3 * (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2) < 1 := by
    set t : ℝ := 𝒥         (n : ℝ)
    have ht_pos : 0 < t := lt_trans hB_pos hsqrt_gt_B
    have hM_lt_t : M_decay < t :=
      lt_of_le_of_lt (le_max_right _ _) hsqrt_gt_B
    have hn_eq : (n : ℝ) = t ^ 2 := (𝓠            (𝒷               n)).symm
    have hpoly : 2 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3 ≤ 16 * t ^ 14 := by
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      calc 2 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3
          ≤ 2 * (n : ℝ) ^ 4 * (2 * (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le 3) (by positivity)
        _ = 16 * (n : ℝ) ^ 7 := by ring
        _ = 16 * t ^ 14 := by rw [hn_eq]; ring
    have hexp_inv : (3 / 4 : ℝ) ^ (t / 2) = (𝒩        (α * t))⁻¹ := by
      have h43 : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
      rw [h43, 𝕫             (by norm_num), 𝓻                    (by norm_num)]
      congr 1
      dsimp only [α]
      ring
    have hexp_ge : (α * t) ^ 15 / (𝓃             15 : ℝ) ≤ 𝒩        (α * t) := by
      have h1 : (α * t) ^ 15 / (𝓃             15 : ℝ) ≤
          ∑ i ∈ 𝒹            16, (α * t) ^ i / (i.factorial : ℝ) :=
        𝒿                    (f := fun i => (α * t) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (𝓍.mpr                (by decide))
      exact h1.trans (𝓗                         (by positivity) 16)
    have hdecay : (3 / 4 : ℝ) ^ (t / 2) ≤ (𝓃             15 : ℝ) / (α * t) ^ 15 := by
      rw [hexp_inv, ← one_div, div_le_div_iff₀ (𝓢            _) (by positivity)]
      have h := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ (𝓃             15 : ℝ))
      have hfact : (𝓃             15 : ℝ) ≠ 0 := by positivity
      calc 1 * (α * t) ^ 15
          = (𝓃             15 : ℝ) * ((α * t) ^ 15 / (𝓃             15 : ℝ)) := by
            field_simp [hfact]
        _ ≤ (𝓃             15 : ℝ) * 𝒩        (α * t) := h
    calc 2 * (n : ℝ) ^ 4 * ((n : ℝ) + 1) ^ 3 * (3 / 4 : ℝ) ^ (t / 2)
        ≤ (16 * t ^ 14) * ((𝓃             15 : ℝ) / (α * t) ^ 15) :=
          mul_le_mul hpoly hdecay (by positivity) (by positivity)
      _ = M_decay / t := by
          dsimp only [M_decay]
          field_simp [ht_pos.ne', hα.ne']
      _ < 1 := (div_lt_one ht_pos).mpr hM_lt_t
  have hgoal : ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 * (3 / 4 : ℝ) ^ (𝒥         (n : ℝ) / 2)) <
      1 / (2 * (n : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact lt_of_le_of_lt hprod_le hgoal

end E82H2

namespace E82H3
open scoped Classical

section Helpers

private lemma sum_pair_lt_eq_double (n : ℕ) (F : Fin n → Fin n → ℝ)
    (hdiag : ∀ u : Fin n, F u u = 0) :
    (∑ u : Fin n, ∑ v : Fin n, F u v) =
    ∑ e ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2), (F e.1 e.2 + F e.2 e.1) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let Egt := 𝒞.filter           (fun p : Fin n × Fin n => p.2 < p.1)
  let Ediag := 𝒞.filter           (fun p : Fin n × Fin n => p.1 = p.2)
  have hpart : (𝒞           : Finset (Fin n × Fin n)) = E ∪ Egt ∪ Ediag := by
    ext p
    simp only [E, Egt, Ediag, 𝓦               , 𝒜                , 𝒦              , true_and]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
  have hdisj1 : Disjoint E Egt := by
    rw [𝒵                   ]; intro p h1 h2
    simp only [E, Egt, 𝒜                ] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hdisj2 : Disjoint (E ∪ Egt) Ediag := by
    rw [𝒵                   ]; intro p h1 h2
    simp only [E, Egt, Ediag, 𝓦               , 𝒜                ] at h1 h2
    rcases h1 with h1 | h1
    · exact h1.2.ne h2.2
    · exact h1.2.ne h2.2.symm
  have hdouble : (∑ u : Fin n, ∑ v : Fin n, F u v) =
      ∑ p : Fin n × Fin n, F p.1 p.2 := (𝓥                     (fun p : Fin n × Fin n => F p.1 p.2)).symm
  rw [hdouble]
  calc ∑ p ∈ (𝒞           : Finset (Fin n × Fin n)), F p.1 p.2
      = (∑ p ∈ E, F p.1 p.2) + (∑ p ∈ Egt, F p.1 p.2) + (∑ p ∈ Ediag, F p.1 p.2) := by
        rw [hpart, 𝔦                hdisj2, 𝔦                hdisj1]
    _ = (∑ p ∈ E, F p.1 p.2) + (∑ p ∈ E, F p.2 p.1) + 0 := by
        have hgt : ∑ p ∈ Egt, F p.1 p.2 = ∑ p ∈ E, F p.2 p.1 := by
          refine 𝓸              (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [E, Egt, 𝒜                , 𝒦              , true_and] at hp ⊢; exact hp
          · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro p hp; refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
            simp only [E, Egt, 𝒜                , 𝒦              , true_and] at hp ⊢; exact hp
          · intro _ _; rfl
        have hdg : ∑ p ∈ Ediag, F p.1 p.2 = 0 := by
          refine 𝒾                  fun p hp => ?_
          have heq : p.1 = p.2 := (𝒜.mp                 hp).2
          rw [heq, hdiag]
        rw [hgt, hdg]
    _ = ∑ e ∈ E, (F e.1 e.2 + F e.2 e.1) := by rw [add_zero, 𝓀                     ]

private lemma chernoff_edge_sum (n : ℕ)
    (q : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)} → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (coef : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)} → ℝ)
    (hcoef : ∀ e, |coef e| ≤ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (L : ℝ) :
    (∑ G : SimpleGraph (Fin n),
      (if (∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
            coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤ L
        then (1 : ℝ) else 0) *
      (∏ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
        if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) ≤
    𝒩        (t * (L - ∑ e, coef e * q e) + t ^ 2 * ∑ e, (coef e) ^ 2) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let eGraph : SimpleGraph (Fin n) ≃ ({p : Fin n × Fin n // p ∈ E} → Bool) :=
    { toFun := fun G e => decide (G.Adj e.1.1 e.1.2)
      invFun := fun f =>
        { Adj := fun u v =>
            if h : u < v then f ⟨(u, v), 𝒜.mpr                 ⟨𝒦               _, h⟩⟩ = true
            else if h' : v < u then f ⟨(v, u), 𝒜.mpr                 ⟨𝒦               _, h'⟩⟩ = true
            else False
          symm := ⟨by
            intro u v h
            rcases lt_trichotomy u v with huv | rfl | hvu
            · have hn : ¬ v < u := lt_asymm huv; simpa [huv, hn] using h
            · simp at h
            · have hn : ¬ u < v := lt_asymm hvu; simpa [hvu, hn] using h⟩
          loopless := ⟨by intro u h; simp at h⟩ }
      left_inv := fun G => by
        ext u v
        rcases lt_trichotomy u v with huv | rfl | hvu
        · simp [huv]
        · simp
        · have hn : ¬ u < v := lt_asymm hvu; simp [hn, hvu, G.adj_comm]
      right_inv := fun f => by
        ext ⟨⟨u, v⟩, he⟩
        have huv : u < v := (𝒜.mp                 he).2
        simp [huv] }
  have hw_nonneg : ∀ G : SimpleGraph (Fin n),
      0 ≤ ∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e := by
    intro G
    refine 𝓅                  fun e _ => ?_
    have := hq e
    split_ifs <;> linarith
  have hmarkov :
      (∑ G : SimpleGraph (Fin n),
        (if (∑ e : {p : Fin n × Fin n // p ∈ E}, coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤ L
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) ≤
      ∑ G : SimpleGraph (Fin n),
        𝒩        (t * (L - ∑ e : {p : Fin n × Fin n // p ∈ E},
          coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0))) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) := by
    refine 𝒯                 fun G _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hw_nonneg G)
    split_ifs with hle
    · exact 𝕣               (mul_nonneg ht0 (sub_nonneg.mpr hle))
    · exact (𝓢            _).le
  have hexp_prod :
      (∑ G : SimpleGraph (Fin n),
        𝒩        (t * (L - ∑ e : {p : Fin n × Fin n // p ∈ E},
          coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0))) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) =
      𝒩        (t * L) * ∏ e : {p : Fin n × Fin n // p ∈ E},
        ((1 - q e) + q e * 𝒩        (-t * coef e)) := by
    have hrew : ∀ G : SimpleGraph (Fin n),
        𝒩        (t * (L - ∑ e : {p : Fin n × Fin n // p ∈ E},
          coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0))) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) =
        𝒩        (t * L) * ∏ e : {p : Fin n × Fin n // p ∈ E},
          (if G.Adj e.1.1 e.1.2 then q e * 𝒩        (-t * coef e) else 1 - q e) := by
      intro G
      have harg : t * (L - ∑ e : {p : Fin n × Fin n // p ∈ E},
            coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) =
          t * L + ∑ e : {p : Fin n × Fin n // p ∈ E},
            (if G.Adj e.1.1 e.1.2 then -t * coef e else 0) := by
        rw [mul_sub, sub_eq_add_neg, 𝓇             , ← 𝕀                     ]
        congr 1
        refine 𝒰                rfl fun e _ => ?_
        split_ifs <;> ring
      rw [harg, 𝔙           , 𝔱           , mul_assoc, ← 𝓳                      ]
      congr 1
      refine 𝓈                 rfl fun e _ => ?_
      split_ifs <;> simp [mul_comm]
    simp_rw [hrew, ← 𝓇             ]
    congr 1
    have hequiv :
        (∑ G : SimpleGraph (Fin n), ∏ e : {p : Fin n × Fin n // p ∈ E},
          if G.Adj e.1.1 e.1.2 then q e * 𝒩        (-t * coef e) else 1 - q e) =
        ∑ f : ({p : Fin n × Fin n // p ∈ E} → Bool), ∏ e : {p : Fin n × Fin n // p ∈ E},
          if f e = true then q e * 𝒩        (-t * coef e) else 1 - q e := by
      refine 𝓐                 eGraph _ _ fun G => ?_
      refine 𝓈                 rfl fun e _ => by simp [eGraph]
    rw [hequiv, ← 𝓋                (fun (e : {p : Fin n × Fin n // p ∈ E}) (b : Bool) =>
      if b = true then q e * 𝒩        (-t * coef e) else 1 - q e)]
    refine 𝓈                 rfl fun e _ => ?_
    simp [add_comm]
  have hmgf : ∀ e : {p : Fin n × Fin n // p ∈ E},
      (1 - q e) + q e * 𝒩        (-t * coef e) ≤
      𝒩        (q e * (-t * coef e) + (t * coef e) ^ 2) := by
    intro e
    set x : ℝ := -t * coef e
    have hx : |x| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht0]
      nlinarith [hcoef e]
    have hexp : 𝒩        x ≤ 1 + x + x ^ 2 := by
      have h := (abs_le.mp (𝕯                              hx)).2
      linarith
    have hq0 : 0 ≤ q e := (hq e).1
    have hq1 : q e ≤ 1 := (hq e).2
    have hx2 : x ^ 2 = (t * coef e) ^ 2 := by dsimp only [x]; ring
    calc (1 - q e) + q e * 𝒩        x
        ≤ (1 - q e) + q e * (1 + x + x ^ 2) := by gcongr
      _ = 1 + q e * x + q e * x ^ 2 := by ring
      _ ≤ 1 + q e * x + x ^ 2 := by gcongr; exact mul_le_of_le_one_left (sq_nonneg x) hq1
      _ = 1 + (q e * x + (t * coef e) ^ 2) := by rw [hx2]; ring
      _ ≤ 𝒩        (q e * x + (t * coef e) ^ 2) := by
          linarith [𝕮                   (q e * x + (t * coef e) ^ 2)]
  have hprod_le :
      (∏ e : {p : Fin n × Fin n // p ∈ E}, ((1 - q e) + q e * 𝒩        (-t * coef e))) ≤
      𝒩        (-t * ∑ e, coef e * q e + t ^ 2 * ∑ e, (coef e) ^ 2) := by
    have hnonneg : ∀ e : {p : Fin n × Fin n // p ∈ E},
        0 ≤ (1 - q e) + q e * 𝒩        (-t * coef e) := by
      intro e
      have := hq e
      have := 𝓢            (-t * coef e)
      nlinarith
    calc (∏ e : {p : Fin n × Fin n // p ∈ E}, ((1 - q e) + q e * 𝒩        (-t * coef e)))
        ≤ ∏ e : {p : Fin n × Fin n // p ∈ E}, 𝒩        (q e * (-t * coef e) + (t * coef e) ^ 2) :=
          𝕌                   (fun e _ => hnonneg e) (fun e _ => hmgf e)
      _ = 𝒩        (∑ e : {p : Fin n × Fin n // p ∈ E}, (q e * (-t * coef e) + (t * coef e) ^ 2)) :=
          (𝔱            _ _).symm
      _ = 𝒩        (-t * ∑ e, coef e * q e + t ^ 2 * ∑ e, (coef e) ^ 2) := by
          congr 1
          rw [𝓀                     , 𝓇             , 𝓇             ]
          congr 1 <;> refine 𝒰                rfl fun e _ => by ring
  calc (∑ G : SimpleGraph (Fin n),
        (if (∑ e : {p : Fin n × Fin n // p ∈ E}, coef e * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤ L
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e))
      ≤ 𝒩        (t * L) * ∏ e : {p : Fin n × Fin n // p ∈ E},
          ((1 - q e) + q e * 𝒩        (-t * coef e)) := hmarkov.trans_eq hexp_prod
    _ ≤ 𝒩        (t * L) * 𝒩        (-t * ∑ e, coef e * q e + t ^ 2 * ∑ e, (coef e) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_le (𝓢            _).le
    _ = 𝒩        (t * (L - ∑ e, coef e * q e) + t ^ 2 * ∑ e, (coef e) ^ 2) := by
        rw [← 𝔙           ]; congr 1; ring

private lemma card_powersetCard_le_pow (n m : ℕ) (_hn : 1 ≤ n) :
    ((𝒞           : Finset (Fin n)).powersetCard m).card ≤ n ^ m := by
  rw [𝓘                       , 𝓔               , 𝓌               ]
  have hf : 1 ≤ m.factorial := 𝔫                 m
  calc 𝒬          n m
      ≤ 𝒬          n m * m.factorial := 𝔜                       _ hf
    _ = n.descFactorial m := by rw [mul_comm, 𝓑                                        ]
    _ ≤ n ^ m := 𝓴                        n m

private lemma log_div_log_two_le {n : ℕ} (hn : 3 ≤ n) :
    (Nat.log 2 n + 1 : ℝ) ≤ 3 * 𝒪        (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog1 : 1 ≤ 𝒪        (n : ℝ) := by
    have hexp3 : 𝒩        1 < 3 := 𝓛.trans                  (by norm_num)
    have : 𝒩        1 ≤ (n : ℝ) := le_trans hexp3.le (by exact_mod_cast hn)
    exact (𝔛                      (by positivity)).mpr this
  have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast 𝔤                   2 (by omega)
  have hlog_pow : (Nat.log 2 n : ℝ) * 𝒪        2 ≤ 𝒪        (n : ℝ) := by
    have h := 𝕪               (by positivity) hpow
    rwa [𝕨           ] at h
  have hlog2 : 1 / 2 < 𝒪        2 := by
    rw [𝕧                      (by norm_num)]
    have hexp4 : 𝒩        1 < 4 := 𝓛.trans                  (by norm_num)
    have hsq : (𝒩        (1 / 2)) ^ 2 < 2 ^ 2 := by
      rw [← 𝓵               ]
      norm_num
      exact hexp4
    by_contra! hle
    have := mul_self_le_mul_self (by norm_num) hle
    rw [← sq, ← sq] at this
    linarith
  have hnat_le : (Nat.log 2 n : ℝ) ≤ 2 * 𝒪        (n : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := 𝒷               _
    nlinarith
  linarith

private lemma log_cubed_le_n_twelfth (n : ℕ) (hn : 1 ≤ n) :
    (𝒪        (n : ℝ)) ^ 3 ≤ 10368 * (n : ℝ) ^ (1 / 12 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog0 : 0 ≤ 𝒪        (n : ℝ) := 𝔭               hn1
  have hsum : ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) ^ 3 / (𝓃             3 : ℝ) ≤
      𝒩        ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) := by
    have h1 : ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) ^ 3 / (𝓃             3 : ℝ) ≤
        ∑ i ∈ 𝒹            4, ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) ^ i / (i.factorial : ℝ) :=
      𝒿                    (f := fun i => ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (𝓍.mpr                (by decide))
    exact h1.trans (𝓗                         (by positivity) 4)
  have hexp : 𝒩        ((1 / 12 : ℝ) * 𝒪        (n : ℝ)) = (n : ℝ) ^ (1 / 12 : ℝ) := by
    rw [𝓻                    (by positivity), mul_comm]
  rw [hexp] at hsum
  have hfact3 : (𝓃             3 : ℝ) = 6 := by norm_num
  rw [hfact3] at hsum
  linarith

private lemma ind_and (P Q : Prop) [Decidable (P ∧ Q)] [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [if_pos ⟨hP, hQ⟩, if_pos hP, if_pos hQ, one_mul]
    · rw [if_neg (fun h => hQ h.2), if_pos hP, if_neg hQ, mul_zero]
  · rw [if_neg (fun h => hP h.1), if_neg hP, zero_mul]

private lemma ind_or_disj (P Q : Prop) [Decidable (P ∨ Q)] [Decidable P] [Decidable Q]
    (hPQ : ¬ (P ∧ Q)) :
    (if P ∨ Q then (1 : ℝ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P
  · have hQ : ¬ Q := fun h => hPQ ⟨hP, h⟩
    rw [if_pos (Or.inl hP), if_pos hP, if_neg hQ, add_zero]
  · by_cases hQ : Q
    · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ, zero_add]
    · rw [if_neg (fun h => h.elim hP hQ), if_neg hP, if_neg hQ, add_zero]

private lemma sum_ite_mem_fin {n : ℕ} (X : Finset (Fin n))
    [DecidablePred (fun v : Fin n => v ∈ X)] :
    (∑ v : Fin n, if v ∈ X then (1 : ℝ) else 0) = (X.card : ℝ) := by
  rw [← 𝔂                ]
  have hf : 𝒞.filter           (fun v : Fin n => v ∈ X) = X := by
    ext v; simp only [𝒜                , 𝒦              , true_and]
  rw [hf, 𝒳               , nsmul_eq_mul, mul_one]

private lemma sum_orderEmb {n m : ℕ} (X : Finset (Fin n)) (hX : X.card = m) (g : Fin n → ℝ) :
    ∑ x ∈ X, g x = ∑ i : Fin m, g (X.orderEmbOfFin hX i) := by
  let emb := X.orderEmbOfFin hX
  refine 𝓸              (fun x hx =>
    let h : x ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx
    Classical.choose h) ?_ ?_ ?_ ?_
  · intro _ _; exact 𝒦               _
  · intro x1 hx1 x2 hx2 h
    have h1 : x1 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx1
    have h2 : x2 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx2
    have := congrArg emb h
    rwa [Classical.choose_spec h1, Classical.choose_spec h2] at this
  · intro i _
    have hi : emb i ∈ X := by
      have : emb i ∈ 𝒲         emb := 𝒴                  _
      rwa [𝒢                         ] at this
    refine ⟨emb i, hi, ?_⟩
    exact emb.injective (Classical.choose_spec (show emb i ∈ 𝒲         emb by
      rw [𝒢                         ]; exact hi))
  · intro x hx
    have h1 : x ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx
    rw [Classical.choose_spec h1]

private lemma sum_pairs_orderEmb {n m : ℕ} (X : Finset (Fin n)) (hX : X.card = m)
    (g : Fin n → ℝ) :
    (∑ x₁ ∈ X, ∑ x₂ ∈ X, if x₁ ≠ x₂ then g x₁ * g x₂ else 0) =
    ∑ i : Fin m, ∑ j : Fin m,
      if i ≠ j then g (X.orderEmbOfFin hX i) * g (X.orderEmbOfFin hX j) else 0 := by
  let emb := X.orderEmbOfFin hX
  refine 𝓸              (fun x₁ hx₁ =>
    let h : x₁ ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx₁
    Classical.choose h) ?_ ?_ ?_ ?_
  · intro _ _; exact 𝒦               _
  · intro x1 hx1 x2 hx2 h
    have h1 : x1 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx1
    have h2 : x2 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx2
    have := congrArg emb h
    rwa [Classical.choose_spec h1, Classical.choose_spec h2] at this
  · intro i _
    have hi : emb i ∈ X := by
      have : emb i ∈ 𝒲         emb := 𝒴                  _
      rwa [𝒢                         ] at this
    refine ⟨emb i, hi, ?_⟩
    exact emb.injective (Classical.choose_spec (show emb i ∈ 𝒲         emb by
      rw [𝒢                         ]; exact hi))
  · intro x₁ hx₁
    have h1 : x₁ ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx₁
    have heq1 : emb (Classical.choose h1) = x₁ := Classical.choose_spec h1
    refine 𝓸              (fun x₂ hx₂ =>
      let h : x₂ ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx₂
      Classical.choose h) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒦               _
    · intro y1 hy1 y2 hy2 h
      have h1' : y1 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hy1
      have h2' : y2 ∈ 𝒲         emb := by rw [𝒢                         ]; exact hy2
      have := congrArg emb h
      rwa [Classical.choose_spec h1', Classical.choose_spec h2'] at this
    · intro j _
      have hj : emb j ∈ X := by
        have : emb j ∈ 𝒲         emb := 𝒴                  _
        rwa [𝒢                         ] at this
      refine ⟨emb j, hj, ?_⟩
      exact emb.injective (Classical.choose_spec (show emb j ∈ 𝒲         emb by
        rw [𝒢                         ]; exact hj))
    · intro x₂ hx₂
      have h2 : x₂ ∈ 𝒲         emb := by rw [𝒢                         ]; exact hx₂
      have heq2 : emb (Classical.choose h2) = x₂ := Classical.choose_spec h2
      have hne : x₁ ≠ x₂ ↔ Classical.choose h1 ≠ Classical.choose h2 := by
        conv_lhs => rw [← heq1, ← heq2]
        exact emb.injective.ne_iff
      by_cases hc : Classical.choose h1 ≠ Classical.choose h2
      · have hx : x₁ ≠ x₂ := hne.mpr hc
        rw [if_pos hx, if_pos hc, heq1, heq2]
      · have hx : ¬ (x₁ ≠ x₂) := fun h => hc (hne.mp h)
        rw [if_neg hx, if_neg hc]

private lemma H3_coef1_sq_le {n m : ℕ} {A B S : Finset (Fin n)}
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hSA : ∀ x, x ∈ S → x ∉ A) (hSB : ∀ x, x ∈ S → x ∉ B) (hAB : ∀ x, x ∈ A → x ∉ B) :
    ∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
      (((if (e.1.1 ∈ S ∧ e.1.2 ∈ B) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ B) then (1 : ℝ) else 0) -
        (if (e.1.1 ∈ S ∧ e.1.2 ∈ A) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ A) then 1 else 0)) ^ 2) ≤
    2 * (S.card : ℝ) * (m : ℝ) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let F_c : Fin n → Fin n → ℝ := fun u v => if u ∈ S ∧ (v ∈ A ∨ v ∈ B) then 1 else 0
  have hFc_nn : ∀ x y : Fin n, 0 ≤ F_c x y := fun x y => by
    dsimp only [F_c]
    by_cases h : x ∈ S ∧ (y ∈ A ∨ y ∈ B)
    · rw [if_pos h]; norm_num
    · rw [if_neg h]
  have h1 : ∑ e : {p : Fin n × Fin n // p ∈ E},
      (((if (e.1.1 ∈ S ∧ e.1.2 ∈ B) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ B) then (1 : ℝ) else 0) -
        (if (e.1.1 ∈ S ∧ e.1.2 ∈ A) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ A) then 1 else 0)) ^ 2) ≤
      ∑ e ∈ E, (F_c e.1 e.2 + F_c e.2 e.1) := by
    rw [𝓖                   E (fun p : Fin n × Fin n =>
      ((if (p.1 ∈ S ∧ p.2 ∈ B) ∨ (p.2 ∈ S ∧ p.1 ∈ B) then (1 : ℝ) else 0) -
        (if (p.1 ∈ S ∧ p.2 ∈ A) ∨ (p.2 ∈ S ∧ p.1 ∈ A) then 1 else 0)) ^ 2)]
    refine 𝒯                 fun ⟨u, v⟩ _ => ?_
    have hnn_uv := hFc_nn u v
    have hnn_vu := hFc_nn v u
    by_cases huS : u ∈ S
    · have huA : u ∉ A := hSA u huS
      have huB : u ∉ B := hSB u huS
      by_cases hvB : v ∈ B
      · have hvA : v ∉ A := fun h => hAB v h hvB
        have hB1 : (u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B) := Or.inl ⟨huS, hvB⟩
        have hA0 : ¬ ((u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A)) :=
          fun h => h.elim (fun h1 => hvA h1.2) (fun h1 => huA h1.2)
        have hF1 : F_c u v = 1 := by dsimp only [F_c]; rw [if_pos ⟨huS, Or.inr hvB⟩]
        rw [if_pos hB1, if_neg hA0, hF1]; linarith
      · by_cases hvA : v ∈ A
        · have hB0 : ¬ ((u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B)) :=
            fun h => h.elim (fun h1 => hvB h1.2) (fun h1 => huB h1.2)
          have hA1 : (u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A) := Or.inl ⟨huS, hvA⟩
          have hF1 : F_c u v = 1 := by dsimp only [F_c]; rw [if_pos ⟨huS, Or.inl hvA⟩]
          rw [if_neg hB0, if_pos hA1, hF1]; norm_num at *; linarith
        · have hB0 : ¬ ((u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B)) :=
            fun h => h.elim (fun h1 => hvB h1.2) (fun h1 => huB h1.2)
          have hA0 : ¬ ((u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A)) :=
            fun h => h.elim (fun h1 => hvA h1.2) (fun h1 => huA h1.2)
          rw [if_neg hB0, if_neg hA0]; linarith
    · by_cases hvS : v ∈ S
      · have hvA : v ∉ A := hSA v hvS
        have hvB : v ∉ B := hSB v hvS
        by_cases huB : u ∈ B
        · have huA : u ∉ A := fun h => hAB u h huB
          have hB1 : (u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B) := Or.inr ⟨hvS, huB⟩
          have hA0 : ¬ ((u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A)) :=
            fun h => h.elim (fun h1 => hvA h1.2) (fun h1 => huA h1.2)
          have hF1 : F_c v u = 1 := by dsimp only [F_c]; rw [if_pos ⟨hvS, Or.inr huB⟩]
          rw [if_pos hB1, if_neg hA0, hF1]; linarith
        · by_cases huA : u ∈ A
          · have hB0 : ¬ ((u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B)) :=
              fun h => h.elim (fun h1 => hvB h1.2) (fun h1 => huB h1.2)
            have hA1 : (u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A) := Or.inr ⟨hvS, huA⟩
            have hF1 : F_c v u = 1 := by dsimp only [F_c]; rw [if_pos ⟨hvS, Or.inl huA⟩]
            rw [if_neg hB0, if_pos hA1, hF1]; norm_num at *; linarith
          · have hB0 : ¬ ((u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B)) :=
              fun h => h.elim (fun h1 => hvB h1.2) (fun h1 => huB h1.2)
            have hA0 : ¬ ((u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A)) :=
              fun h => h.elim (fun h1 => hvA h1.2) (fun h1 => huA h1.2)
            rw [if_neg hB0, if_neg hA0]; linarith
      · have hB0 : ¬ ((u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B)) :=
          fun h => h.elim (fun h1 => huS h1.1) (fun h1 => hvS h1.1)
        have hA0 : ¬ ((u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A)) :=
          fun h => h.elim (fun h1 => huS h1.1) (fun h1 => hvS h1.1)
        rw [if_neg hB0, if_neg hA0]; linarith
  rw [← sum_pair_lt_eq_double n F_c (fun u => by
    dsimp only [F_c]
    rw [if_neg (fun ⟨hS, hABu⟩ => hABu.elim (fun hA => hSA u hS hA) (fun hB => hSB u hS hB))])] at h1
  have h2 : (∑ u : Fin n, ∑ v : Fin n, F_c u v) ≤ 2 * (S.card : ℝ) * (m : ℝ) := by
    rw [← 𝒸                 (𝒱                  S) (fun u _ hu =>
      𝒾                  fun v _ => by dsimp only [F_c]; rw [if_neg (fun h => hu h.1)])]
    calc ∑ u ∈ S, ∑ v : Fin n, F_c u v
        ≤ ∑ _ ∈ S, ((A.card : ℝ) + (B.card : ℝ)) := by
          refine 𝒯                 fun u _ => ?_
          calc ∑ v : Fin n, F_c u v
              ≤ ∑ v : Fin n, ((if v ∈ A then (1 : ℝ) else 0) + (if v ∈ B then (1 : ℝ) else 0)) := by
                refine 𝒯                 fun v _ => ?_
                dsimp only [F_c]
                by_cases hvA : v ∈ A
                · rw [if_pos hvA]
                  have ha : (if u ∈ S ∧ (v ∈ A ∨ v ∈ B) then (1 : ℝ) else 0) ≤ 1 := by
                    by_cases h : u ∈ S ∧ (v ∈ A ∨ v ∈ B)
                    · rw [if_pos h]
                    · rw [if_neg h]; norm_num
                  have hb : (0 : ℝ) ≤ if v ∈ B then 1 else 0 := by
                    by_cases h : v ∈ B
                    · rw [if_pos h]; norm_num
                    · rw [if_neg h]
                  linarith
                · rw [if_neg hvA, zero_add]
                  by_cases hvB : v ∈ B
                  · rw [if_pos hvB]
                    by_cases h : u ∈ S ∧ (v ∈ A ∨ v ∈ B)
                    · rw [if_pos h]
                    · rw [if_neg h]; norm_num
                  · have hnot : ¬ (u ∈ S ∧ (v ∈ A ∨ v ∈ B)) := fun ⟨_, h⟩ => h.elim hvA hvB
                    rw [if_neg hnot, if_neg hvB]
            _ = (∑ v : Fin n, if v ∈ A then (1 : ℝ) else 0) +
                  (∑ v : Fin n, if v ∈ B then (1 : ℝ) else 0) := 𝓀                     
            _ = (A.card : ℝ) + (B.card : ℝ) := by
                rw [sum_ite_mem_fin A, sum_ite_mem_fin B]
      _ = (S.card : ℝ) * ((m : ℝ) + (m : ℝ)) := by
          rw [𝒳               , nsmul_eq_mul, hAcard, hBcard]
      _ = 2 * (S.card : ℝ) * (m : ℝ) := by ring
  exact h1.trans h2

private lemma H3_coef2_sq_le {n m : ℕ} {A B : Finset (Fin n)}
    (hAcard : A.card = m) (hBcard : B.card = m) (hAB : ∀ x, x ∈ A → x ∉ B) :
    ∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
      (((if e.1.1 ∈ B ∧ e.1.2 ∈ B then (2 : ℝ) else 0) -
        (if e.1.1 ∈ A ∧ e.1.2 ∈ A then (2 : ℝ) else 0)) ^ 2) ≤
    4 * (m : ℝ) ^ 2 := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let F_c : Fin n → Fin n → ℝ := fun u v =>
    if (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) then 2 else 0
  have hFc_nn : ∀ x y : Fin n, 0 ≤ F_c x y := fun x y => by
    dsimp only [F_c]
    by_cases h : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
    · rw [if_pos h]; norm_num
    · rw [if_neg h]
  have h1 : ∑ e : {p : Fin n × Fin n // p ∈ E},
      (((if e.1.1 ∈ B ∧ e.1.2 ∈ B then (2 : ℝ) else 0) -
        (if e.1.1 ∈ A ∧ e.1.2 ∈ A then (2 : ℝ) else 0)) ^ 2) ≤
      ∑ e ∈ E, (F_c e.1 e.2 + F_c e.2 e.1) := by
    rw [𝓖                   E (fun p : Fin n × Fin n =>
      ((if p.1 ∈ B ∧ p.2 ∈ B then (2 : ℝ) else 0) -
        (if p.1 ∈ A ∧ p.2 ∈ A then (2 : ℝ) else 0)) ^ 2)]
    refine 𝒯                 fun ⟨u, v⟩ _ => ?_
    by_cases hA : u ∈ A ∧ v ∈ A
    · have hB : ¬ (u ∈ B ∧ v ∈ B) := fun h => hAB u hA.1 h.1
      have hF1 : F_c u v = 2 := by dsimp only [F_c]; rw [if_pos (Or.inl hA)]
      have hF2 : F_c v u = 2 := by dsimp only [F_c]; rw [if_pos (Or.inl ⟨hA.2, hA.1⟩)]
      rw [if_neg hB, if_pos hA, hF1, hF2]; norm_num
    · by_cases hB : u ∈ B ∧ v ∈ B
      · have hF1 : F_c u v = 2 := by dsimp only [F_c]; rw [if_pos (Or.inr hB)]
        have hF2 : F_c v u = 2 := by dsimp only [F_c]; rw [if_pos (Or.inr ⟨hB.2, hB.1⟩)]
        rw [if_pos hB, if_neg hA, hF1, hF2]; norm_num
      · have h1 := hFc_nn u v
        have h2 := hFc_nn v u
        rw [if_neg hB, if_neg hA]; linarith
  have h2 : ∑ e ∈ E, (F_c e.1 e.2 + F_c e.2 e.1) ≤ ∑ u : Fin n, ∑ v : Fin n, F_c u v := by
    let F0 : Fin n → Fin n → ℝ := fun u v => if u = v then 0 else F_c u v
    have hlt : ∑ e ∈ E, (F_c e.1 e.2 + F_c e.2 e.1) = ∑ u : Fin n, ∑ v : Fin n, F0 u v := by
      rw [sum_pair_lt_eq_double n F0 (fun u => by dsimp only [F0]; rw [if_pos rfl])]
      refine 𝒰                rfl fun e he => ?_
      have hne : e.1 ≠ e.2 := ((𝒜.mp                 he).2).ne
      dsimp only [F0]
      rw [if_neg hne, if_neg hne.symm]
    rw [hlt]
    refine 𝒯                 fun u _ => 𝒯                 fun v _ => ?_
    dsimp only [F0]
    by_cases huv : u = v
    · rw [if_pos huv]; exact hFc_nn u v
    · rw [if_neg huv]
  have h3 : (∑ u : Fin n, ∑ v : Fin n, F_c u v) = 4 * (m : ℝ) ^ 2 := by
    have hsplit : ∀ u v : Fin n, F_c u v =
        (if u ∈ A ∧ v ∈ A then (2 : ℝ) else 0) + (if u ∈ B ∧ v ∈ B then (2 : ℝ) else 0) := by
      intro u v
      dsimp only [F_c]
      by_cases hA : u ∈ A ∧ v ∈ A
      · have hB : ¬ (u ∈ B ∧ v ∈ B) := fun h => hAB u hA.1 h.1
        rw [if_pos (Or.inl hA), if_pos hA, if_neg hB, add_zero]
      · by_cases hB : u ∈ B ∧ v ∈ B
        · rw [if_pos (Or.inr hB), if_neg hA, if_pos hB, zero_add]
        · rw [if_neg (fun h => h.elim hA hB), if_neg hA, if_neg hB, add_zero]
    simp_rw [hsplit, 𝓀                     ]
    have hsA : (∑ u : Fin n, ∑ v : Fin n, if u ∈ A ∧ v ∈ A then (2 : ℝ) else 0) =
        2 * (m : ℝ) ^ 2 := by
      rw [← 𝒸                 (𝒱                  A) (fun u _ hu =>
        𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1)])]
      calc ∑ u ∈ A, ∑ v : Fin n, (if u ∈ A ∧ v ∈ A then (2 : ℝ) else 0)
          = ∑ u ∈ A, ∑ _ ∈ A, (2 : ℝ) := by
            refine 𝒰                rfl fun u hu => ?_
            rw [← 𝒸                 (𝒱                  A) (fun v _ hv => by rw [if_neg (fun h => hv h.2)])]
            refine 𝒰                rfl fun v hv => by rw [if_pos ⟨hu, hv⟩]
        _ = 2 * (m : ℝ) ^ 2 := by
            rw [𝒳               , 𝒳               , nsmul_eq_mul, nsmul_eq_mul, hAcard]; ring
    have hsB : (∑ u : Fin n, ∑ v : Fin n, if u ∈ B ∧ v ∈ B then (2 : ℝ) else 0) =
        2 * (m : ℝ) ^ 2 := by
      rw [← 𝒸                 (𝒱                  B) (fun u _ hu =>
        𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1)])]
      calc ∑ u ∈ B, ∑ v : Fin n, (if u ∈ B ∧ v ∈ B then (2 : ℝ) else 0)
          = ∑ u ∈ B, ∑ _ ∈ B, (2 : ℝ) := by
            refine 𝒰                rfl fun u hu => ?_
            rw [← 𝒸                 (𝒱                  B) (fun v _ hv => by rw [if_neg (fun h => hv h.2)])]
            refine 𝒰                rfl fun v hv => by rw [if_pos ⟨hu, hv⟩]
        _ = 2 * (m : ℝ) ^ 2 := by
            rw [𝒳               , 𝒳               , nsmul_eq_mul, nsmul_eq_mul, hBcard]; ring
    rw [hsA, hsB]; ring
  exact h1.trans (h2.trans_eq h3)

private lemma H3_struct_pt {n k m : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hm5 : 5 * m ≤ k) (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (hUk : U.card = k)
    (d : ℕ) (hd : ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d)
    (a b : Fin n) (hab : a < b) (hspan : c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ))
    (hUa : m ≤ (U.filter (· ≤ a)).card) (hUb : m ≤ (U.filter (b ≤ ·)).card) :
    (∃ p ∈ ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard (k - 2 * m)).filter
        (fun p : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) =>
          Disjoint p.1 p.2.1 ∧ Disjoint p.2.2 (p.1 ∪ p.2.1) ∧
          ∀ u ∈ p.1, ∀ v ∈ p.2.1, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)),
      (∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
        ((if (e.1.1 ∈ p.2.2 ∧ e.1.2 ∈ p.2.1) ∨ (e.1.2 ∈ p.2.2 ∧ e.1.1 ∈ p.2.1) then (1 : ℝ) else 0) -
          (if (e.1.1 ∈ p.2.2 ∧ e.1.2 ∈ p.1) ∨ (e.1.2 ∈ p.2.2 ∧ e.1.1 ∈ p.1) then 1 else 0)) *
        (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤
        c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))) ∨
    (∃ p ∈ ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard m).filter
        (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2 ∧
          ∀ u ∈ p.1, ∀ v ∈ p.2, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)),
      (∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
        ((if e.1.1 ∈ p.2 ∧ e.1.2 ∈ p.2 then (2 : ℝ) else 0) -
          (if e.1.1 ∈ p.1 ∧ e.1.2 ∈ p.1 then (2 : ℝ) else 0)) *
        (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤
        -(c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ)))) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let coef₁ (A B S : Finset (Fin n)) (e : Fin n × Fin n) : ℝ :=
    (if (e.1 ∈ S ∧ e.2 ∈ B) ∨ (e.2 ∈ S ∧ e.1 ∈ B) then 1 else 0) -
    (if (e.1 ∈ S ∧ e.2 ∈ A) ∨ (e.2 ∈ S ∧ e.1 ∈ A) then 1 else 0)
  let coef₂ (A B : Finset (Fin n)) (e : Fin n × Fin n) : ℝ :=
    (if e.1 ∈ B ∧ e.2 ∈ B then (2 : ℝ) else 0) -
    (if e.1 ∈ A ∧ e.2 ∈ A then (2 : ℝ) else 0)
  let T₀ : ℝ := c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ))
  let BadTriples := ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard (k - 2 * m)).filter
      (fun p : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) =>
        Disjoint p.1 p.2.1 ∧ Disjoint p.2.2 (p.1 ∪ p.2.1) ∧
        ∀ u ∈ p.1, ∀ v ∈ p.2.1, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
  let BadPairs := ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard m).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2 ∧
        ∀ u ∈ p.1, ∀ v ∈ p.2, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
  let Z1 (A B S : Finset (Fin n)) : ℝ :=
    ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ A B S e.1 * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
  let Z2 (A B : Finset (Fin n)) : ℝ :=
    ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ A B e.1 * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
  obtain ⟨A, hAsub, hAcard⟩ := 𝔍                            hUa
  obtain ⟨B, hBsub, hBcard⟩ := 𝔍                            hUb
  let S := U \ (A ∪ B)
  have hAU : A ⊆ U := hAsub.trans (𝓓                    _ _)
  have hBU : B ⊆ U := hBsub.trans (𝓓                    _ _)
  have hdisjAB : Disjoint A B := by
    rw [𝒵                   ]
    intro x hxA hxB
    have hxa : x ≤ a := (𝒜.mp                 (hAsub hxA)).2
    have hbx : b ≤ x := (𝒜.mp                 (hBsub hxB)).2
    exact absurd (le_trans hbx hxa) (not_le_of_gt hab)
  have hdisjS : Disjoint S (A ∪ B) := 𝕆                    
  have hABU : A ∪ B ⊆ U := 𝔹                   hAU hBU
  have hScard : S.card = k - 2 * m := by
    rw [𝕗                , 𝕓.mpr                    hABU, 𝓎                             hdisjAB, hUk, hAcard, hBcard]
    omega
  have hgap : ∀ u ∈ A, ∀ v ∈ B, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ) := by
    intro u hu v hv
    have hua : ((u : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by exact_mod_cast (𝒜.mp                 (hAsub hu)).2
    have hbv : ((b : ℕ) : ℝ) ≤ ((v : ℕ) : ℝ) := by exact_mod_cast (𝒜.mp                 (hBsub hv)).2
    linarith
  have hsum_zero : Z1 A B S + Z2 A B = 0 := by
    have hdeg_diff :
        (∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ)) -
        (∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ)) = 0 := by
      have hB_eq : ∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ) = (m : ℝ) * (d : ℝ) := by
        calc ∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ)
            = ∑ _ ∈ B, (d : ℝ) := 𝒰                rfl fun v hv => by exact_mod_cast hd v (hBU hv)
          _ = (B.card : ℝ) * (d : ℝ) := by rw [𝒳               , nsmul_eq_mul]
          _ = (m : ℝ) * (d : ℝ) := by rw [hBcard]
      have hA_eq : ∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ) = (m : ℝ) * (d : ℝ) := by
        calc ∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ)
            = ∑ _ ∈ A, (d : ℝ) := 𝒰                rfl fun u hu => by exact_mod_cast hd u (hAU hu)
          _ = (A.card : ℝ) * (d : ℝ) := by rw [𝒳               , nsmul_eq_mul]
          _ = (m : ℝ) * (d : ℝ) := by rw [hAcard]
      linarith
    let F : Fin n → Fin n → ℝ := fun u v =>
      ((if u ∈ B ∧ v ∈ U then (1 : ℝ) else 0) - (if u ∈ A ∧ v ∈ U then 1 else 0)) *
      (if G.Adj u v then 1 else 0)
    have hF_sum : (∑ u : Fin n, ∑ v : Fin n, F u v) =
        (∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ)) -
        (∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ)) := by
      have h1 : (∑ u : Fin n, ∑ v : Fin n,
          (if u ∈ B ∧ v ∈ U then (1 : ℝ) else 0) * (if G.Adj u v then 1 else 0)) =
          ∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ) := by
        calc (∑ u : Fin n, ∑ v : Fin n,
              (if u ∈ B ∧ v ∈ U then (1 : ℝ) else 0) * (if G.Adj u v then 1 else 0))
            = ∑ v ∈ B, ∑ w ∈ U, (if G.Adj v w then (1 : ℝ) else 0) := by
              rw [← 𝒸                 (𝒱                  B) (fun u _ hu =>
                𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1), zero_mul])]
              refine 𝒰                rfl fun v hv => ?_
              rw [← 𝒸                 (𝒱                  U) (fun w _ hw => by
                rw [if_neg (fun h => hw h.2), zero_mul])]
              refine 𝒰                rfl fun w hw => by rw [if_pos ⟨hv, hw⟩, one_mul]
          _ = ∑ v ∈ B, ((U.filter (fun w => G.Adj v w)).card : ℝ) := by
              refine 𝒰                rfl fun v _ => ?_
              rw [← 𝔂                , 𝒳               , nsmul_eq_mul, mul_one]
      have h2 : (∑ u : Fin n, ∑ v : Fin n,
          (if u ∈ A ∧ v ∈ U then (1 : ℝ) else 0) * (if G.Adj u v then 1 else 0)) =
          ∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ) := by
        calc (∑ u : Fin n, ∑ v : Fin n,
              (if u ∈ A ∧ v ∈ U then (1 : ℝ) else 0) * (if G.Adj u v then 1 else 0))
            = ∑ u ∈ A, ∑ w ∈ U, (if G.Adj u w then (1 : ℝ) else 0) := by
              rw [← 𝒸                 (𝒱                  A) (fun u _ hu =>
                𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1), zero_mul])]
              refine 𝒰                rfl fun u hu => ?_
              rw [← 𝒸                 (𝒱                  U) (fun w _ hw => by
                rw [if_neg (fun h => hw h.2), zero_mul])]
              refine 𝒰                rfl fun w hw => by rw [if_pos ⟨hu, hw⟩, one_mul]
          _ = ∑ u ∈ A, ((U.filter (fun w => G.Adj u w)).card : ℝ) := by
              refine 𝒰                rfl fun u _ => ?_
              rw [← 𝔂                , 𝒳               , nsmul_eq_mul, mul_one]
      simp_rw [F, sub_mul, 𝓜                     ]
      rw [h1, h2]
    have hF_diag : ∀ u : Fin n, F u u = 0 := fun u => by
      dsimp only [F]; rw [if_neg (G.loopless.irrefl u), mul_zero]
    have hpair := sum_pair_lt_eq_double n F hF_diag
    have hZ_eq : (∑ e ∈ E, (F e.1 e.2 + F e.2 e.1)) = Z1 A B S + Z2 A B := by
      dsimp only [Z1, Z2]
      rw [← 𝓖                   E, ← 𝓀                     ]
      refine 𝒰                rfl fun ⟨⟨u, v⟩, _⟩ _ => ?_
      have hSA : ∀ x, ¬ (x ∈ S ∧ x ∈ A) := fun x ⟨hxS, hxA⟩ =>
        (𝒵.mp                    hdisjS hxS) (𝔖                     B hxA)
      have hSB : ∀ x, ¬ (x ∈ S ∧ x ∈ B) := fun x ⟨hxS, hxB⟩ =>
        (𝒵.mp                    hdisjS hxS) (𝔓                      A hxB)
      have hAB_n : ∀ x, ¬ (x ∈ A ∧ x ∈ B) := fun x ⟨hxA, hxB⟩ =>
        𝒵.mp                    hdisjAB hxA hxB
      have hU_ind : ∀ x : Fin n,
          (if x ∈ U then (1 : ℝ) else 0) =
            (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) + (if x ∈ S then 1 else 0) := by
        intro x
        by_cases hxA : x ∈ A
        · have hxU : x ∈ U := hAU hxA
          have hxB : x ∉ B := fun h => hAB_n x ⟨hxA, h⟩
          have hxS : x ∉ S := fun h => hSA x ⟨h, hxA⟩
          rw [if_pos hxU, if_pos hxA, if_neg hxB, if_neg hxS]; ring
        · by_cases hxB : x ∈ B
          · have hxU : x ∈ U := hBU hxB
            have hxS : x ∉ S := fun h => hSB x ⟨h, hxB⟩
            rw [if_pos hxU, if_neg hxA, if_pos hxB, if_neg hxS]; ring
          · by_cases hxU : x ∈ U
            · have hxS : x ∈ S := 𝒻.mpr                ⟨hxU, 𝕐.mpr                   ⟨hxA, hxB⟩⟩
              rw [if_pos hxU, if_neg hxA, if_neg hxB, if_pos hxS]; ring
            · have hxS : x ∉ S := fun h => hxU (𝕄                   h)
              rw [if_neg hxU, if_neg hxA, if_neg hxB, if_neg hxS]; ring
      dsimp only [F, coef₁, coef₂]
      by_cases hadj_uv : G.Adj u v
      · have hadj_vu : G.Adj v u := (G.adj_comm u v).mp hadj_uv
        rw [if_pos hadj_uv, if_pos hadj_vu, mul_one, mul_one, mul_one, mul_one]
        have h1B : (if (u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B) then (1 : ℝ) else 0) =
            (if u ∈ S then 1 else 0) * (if v ∈ B then 1 else 0) +
            (if v ∈ S then 1 else 0) * (if u ∈ B then 1 else 0) := by
          rw [ind_or_disj _ _ (fun ⟨h1, h2⟩ => hSB u ⟨h1.1, h2.2⟩), ind_and, ind_and]
        have h1A : (if (u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A) then (1 : ℝ) else 0) =
            (if u ∈ S then 1 else 0) * (if v ∈ A then 1 else 0) +
            (if v ∈ S then 1 else 0) * (if u ∈ A then 1 else 0) := by
          rw [ind_or_disj _ _ (fun ⟨h1, h2⟩ => hSA u ⟨h1.1, h2.2⟩), ind_and, ind_and]
        have h2B : (if u ∈ B ∧ v ∈ B then (2 : ℝ) else 0) =
            2 * ((if u ∈ B then (1 : ℝ) else 0) * (if v ∈ B then 1 else 0)) := by
          by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
          · rw [if_pos ⟨hu, hv⟩, if_pos hu, if_pos hv]; norm_num
          · rw [if_neg (fun h => hv h.2), if_pos hu, if_neg hv]; norm_num
          · rw [if_neg (fun h => hu h.1), if_neg hu, if_pos hv]; norm_num
          · rw [if_neg (fun h => hu h.1), if_neg hu, if_neg hv]; norm_num
        have h2A : (if u ∈ A ∧ v ∈ A then (2 : ℝ) else 0) =
            2 * ((if u ∈ A then (1 : ℝ) else 0) * (if v ∈ A then 1 else 0)) := by
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · rw [if_pos ⟨hu, hv⟩, if_pos hu, if_pos hv]; norm_num
          · rw [if_neg (fun h => hv h.2), if_pos hu, if_neg hv]; norm_num
          · rw [if_neg (fun h => hu h.1), if_neg hu, if_pos hv]; norm_num
          · rw [if_neg (fun h => hu h.1), if_neg hu, if_neg hv]; norm_num
        rw [ind_and (u ∈ B) (v ∈ U), ind_and (u ∈ A) (v ∈ U),
          ind_and (v ∈ B) (u ∈ U), ind_and (v ∈ A) (u ∈ U),
          hU_ind v, hU_ind u, h1B, h1A, h2B, h2A]
        ring
      · have hadj_vu : ¬ G.Adj v u := fun h => hadj_uv ((G.adj_comm u v).mpr h)
        rw [if_neg hadj_uv, if_neg hadj_vu]; ring
    linarith
  have hS_ge_half : (k : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : k ≤ 2 * S.card := by omega
    have : (k : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
    linarith
  set T := c₂ * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
  have hT0_le_T : T₀ ≤ T := by
    dsimp only [T₀, T]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * (16 * (n : ℝ))
        = c₂ * ((k : ℝ) / 2) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * (32 * (n : ℝ)) := by ring
      _ ≤ c₂ * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * (32 * (n : ℝ)) := by
          gcongr
  by_cases hZ1 : Z1 A B S ≤ T
  · left
    refine ⟨(A, B, S), ?_, hZ1⟩
    simp only [𝒜                , 𝓚                 , 𝓆                      ]
    exact ⟨⟨⟨𝒱                  _, hAcard⟩, ⟨𝒱                  _, hBcard⟩,
      ⟨𝒱                  _, hScard⟩⟩, hdisjAB, hdisjS, hgap⟩
  · right
    have hZ2 : Z2 A B ≤ -T₀ := by linarith
    refine ⟨(A, B), ?_, hZ2⟩
    simp only [𝒜                , 𝓚                 , 𝓆                      ]
    exact ⟨⟨⟨𝒱                  _, hAcard⟩, ⟨𝒱                  _, hBcard⟩⟩, hdisjAB, hgap⟩

private lemma H3_bound1_pt {n k m : ℕ} {c₂ C : ℝ}
    (hc₂ : 0 < c₂) (hC : 0 < C) (hc2C4 : 4 ≤ c₂ ^ 2 * C ^ 4 / 24576)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hm1 : 1 ≤ m) (hm5 : 5 * m ≤ k) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hlogn_ge1 : 1 ≤ 𝒪        (n : ℝ)) (hlogn_pos : 0 < 𝒪        (n : ℝ))
    (hk_lb : C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (k : ℝ))
    (hm_lb : (k : ℝ) / (6 * 𝒪        (n : ℝ)) ≤ (m : ℝ))
    {A B S : Finset (Fin n)} (hAcard : A.card = m) (hBcard : B.card = m) (hScard : S.card = k - 2 * m)
    (hdisjAB : Disjoint A B) (hdisjS : Disjoint S (A ∪ B))
    (hgap : ∀ u ∈ A, ∀ v ∈ B, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) :
    (∑ G : SimpleGraph (Fin n),
      (if (∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
            ((if (e.1.1 ∈ S ∧ e.1.2 ∈ B) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ B) then (1 : ℝ) else 0) -
              (if (e.1.1 ∈ S ∧ e.1.2 ∈ A) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ A) then 1 else 0)) *
            (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤
          c₂ * ((S.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
        then (1 : ℝ) else 0) *
      (∏ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
        if G.Adj e.1.1 e.1.2
        then (1 / 4 + (e.1.1 : ℝ) / (2 * (n : ℝ))) * (1 / 4 + (e.1.2 : ℝ) / (2 * (n : ℝ)))
        else 1 - (1 / 4 + (e.1.1 : ℝ) / (2 * (n : ℝ))) * (1 / 4 + (e.1.2 : ℝ) / (2 * (n : ℝ))))) ≤
    𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let p_vert : Fin n → ℝ := fun u => 1 / 4 + (u : ℝ) / (2 * (n : ℝ))
  have hp_vert : ∀ u : Fin n, 1 / 4 ≤ p_vert u ∧ p_vert u ≤ 3 / 4 := by
    intro u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := 𝒷               u
    have hu1 : (u : ℝ) ≤ (n : ℝ) := 𝓨.mpr           u.isLt.le
    constructor
    · have : 0 ≤ (u : ℝ) / (2 * (n : ℝ)) := by positivity
      dsimp only [p_vert]; linarith
    · have : (u : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      dsimp only [p_vert]; linarith
  let q : {p : Fin n × Fin n // p ∈ E} → ℝ := fun e => p_vert e.1.1 * p_vert e.1.2
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := by
    intro e
    obtain ⟨_, _⟩ := hp_vert e.1.1
    obtain ⟨_, _⟩ := hp_vert e.1.2
    exact ⟨by positivity, by nlinarith⟩
  let coef₁ : Fin n × Fin n → ℝ := fun e =>
    (if (e.1 ∈ S ∧ e.2 ∈ B) ∨ (e.2 ∈ S ∧ e.1 ∈ B) then 1 else 0) -
    (if (e.1 ∈ S ∧ e.2 ∈ A) ∨ (e.2 ∈ S ∧ e.1 ∈ A) then 1 else 0)
  have hSA : ∀ x, x ∈ S → x ∉ A := fun x hx => by
    have := 𝒵.mp                    hdisjS hx
    exact fun h => this (𝔖                     B h)
  have hSB : ∀ x, x ∈ S → x ∉ B := fun x hx => by
    have := 𝒵.mp                    hdisjS hx
    exact fun h => this (𝔓                      A h)
  have hAB : ∀ x, x ∈ A → x ∉ B := fun x hx => 𝒵.mp                    hdisjAB hx
  let F_mu : Fin n → Fin n → ℝ := fun u v =>
    ((if u ∈ S ∧ v ∈ B then (1 : ℝ) else 0) - (if u ∈ S ∧ v ∈ A then 1 else 0)) * (p_vert u * p_vert v)
  have hmu_eq : (∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e) =
      ∑ w ∈ S, p_vert w * ((∑ v ∈ B, p_vert v) - (∑ u ∈ A, p_vert u)) := by
    have h1 : (∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e) =
        ∑ e ∈ E, (F_mu e.1 e.2 + F_mu e.2 e.1) := by
      rw [𝓖                   E (fun p : Fin n × Fin n => coef₁ p * (p_vert p.1 * p_vert p.2))]
      refine 𝒰                rfl fun ⟨u, v⟩ _ => ?_
      dsimp only [F_mu, coef₁, q]
      have h1B : (if (u ∈ S ∧ v ∈ B) ∨ (v ∈ S ∧ u ∈ B) then (1 : ℝ) else 0) =
          (if u ∈ S then 1 else 0) * (if v ∈ B then 1 else 0) +
          (if v ∈ S then 1 else 0) * (if u ∈ B then 1 else 0) := by
        rw [ind_or_disj _ _ (fun ⟨h1, h2⟩ => hSB u h1.1 h2.2), ind_and, ind_and]
      have h1A : (if (u ∈ S ∧ v ∈ A) ∨ (v ∈ S ∧ u ∈ A) then (1 : ℝ) else 0) =
          (if u ∈ S then 1 else 0) * (if v ∈ A then 1 else 0) +
          (if v ∈ S then 1 else 0) * (if u ∈ A then 1 else 0) := by
        rw [ind_or_disj _ _ (fun ⟨h1, h2⟩ => hSA u h1.1 h2.2), ind_and, ind_and]
      rw [h1B, h1A, ind_and (u ∈ S) (v ∈ B), ind_and (u ∈ S) (v ∈ A),
        ind_and (v ∈ S) (u ∈ B), ind_and (v ∈ S) (u ∈ A)]
      ring
    rw [h1, ← sum_pair_lt_eq_double n F_mu (fun u => by
      dsimp only [F_mu]
      rw [if_neg (fun ⟨h1, h2⟩ => hSB u h1 h2), if_neg (fun ⟨h1, h2⟩ => hSA u h1 h2)]
      ring)]
    rw [← 𝒸                 (𝒱                  S) (fun w _ hw =>
      𝒾                  fun v _ => by
        dsimp only [F_mu]; rw [if_neg (fun h => hw h.1), if_neg (fun h => hw h.1), sub_self, zero_mul])]
    refine 𝒰                rfl fun w hw => ?_
    have hsB : ∑ v : Fin n, (if w ∈ S ∧ v ∈ B then (1 : ℝ) else 0) * (p_vert w * p_vert v) =
        p_vert w * ∑ v ∈ B, p_vert v := by
      rw [← 𝒸                 (𝒱                  B) (fun v _ hv => by
        rw [if_neg (fun h => hv h.2), zero_mul])]
      rw [𝓇             ]
      refine 𝒰                rfl fun v hv => by rw [if_pos ⟨hw, hv⟩, one_mul]
    have hsA : ∑ v : Fin n, (if w ∈ S ∧ v ∈ A then (1 : ℝ) else 0) * (p_vert w * p_vert v) =
        p_vert w * ∑ v ∈ A, p_vert v := by
      rw [← 𝒸                 (𝒱                  A) (fun v _ hv => by
        rw [if_neg (fun h => hv h.2), zero_mul])]
      rw [𝓇             ]
      refine 𝒰                rfl fun v hv => by rw [if_pos ⟨hw, hv⟩, one_mul]
    simp_rw [F_mu, sub_mul, 𝓜                     , hsB, hsA, mul_sub]
  have hBA_diff : (m : ℝ) * (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ))) ≤
      (∑ v ∈ B, p_vert v) - (∑ u ∈ A, p_vert u) := by
    let embA := A.orderEmbOfFin hAcard
    let embB := B.orderEmbOfFin hBcard
    rw [sum_orderEmb A hAcard p_vert, sum_orderEmb B hBcard p_vert, ← 𝓜                     ]
    calc (m : ℝ) * (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ)))
        = ∑ _ : Fin m, (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ))) := by
          rw [𝒳               , 𝓔               , 𝓌               , nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (p_vert (embB i) - p_vert (embA i)) := by
          refine 𝒯                 fun i _ => ?_
          have hiA : embA i ∈ A := by
            have : embA i ∈ 𝒲         embA := 𝒴                  _
            rwa [𝒢                         ] at this
          have hiB : embB i ∈ B := by
            have : embB i ∈ 𝒲         embB := 𝒴                  _
            rwa [𝒢                         ] at this
          have hdiff : p_vert (embB i) - p_vert (embA i) =
              (((embB i : ℕ) : ℝ) - ((embA i : ℕ) : ℝ)) / (2 * (n : ℝ)) := by
            dsimp only [p_vert]; ring
          rw [hdiff]
          exact div_le_div_of_nonneg_right (hgap (embA i) hiA (embB i) hiB) (by positivity)
  have hmu_lb : 2 * (c₂ * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))) ≤
      ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e := by
    rw [hmu_eq]
    have hS_term : ∀ w ∈ S,
        (1 / 4 : ℝ) * ((m : ℝ) * (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ)))) ≤
        p_vert w * ((∑ v ∈ B, p_vert v) - (∑ u ∈ A, p_vert u)) :=
      fun w _ => mul_le_mul (hp_vert w).1 hBA_diff (by positivity) (by positivity)
    calc 2 * (c₂ * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ)))
        = (S.card : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) * (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ))))) := by ring
      _ = ∑ _ ∈ S, ((1 / 4 : ℝ) * ((m : ℝ) * (c₂ * (k : ℝ) ^ (3 / 2 : ℝ) / (2 * (n : ℝ))))) := by
          rw [𝒳               , nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, p_vert w * ((∑ v ∈ B, p_vert v) - (∑ u ∈ A, p_vert u)) :=
          𝒯                 hS_term
  have hmu_ub : ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e ≤
      2 * (S.card : ℝ) * (m : ℝ) := by
    rw [hmu_eq]
    have hB_ub : ∑ v ∈ B, p_vert v ≤ (m : ℝ) := by
      calc ∑ v ∈ B, p_vert v ≤ ∑ _ ∈ B, (1 : ℝ) :=
            𝒯                 fun v _ => (hp_vert v).2.trans (by norm_num)
        _ = (m : ℝ) := by rw [𝒳               , hBcard, nsmul_eq_mul, mul_one]
    have hA_lb : 0 ≤ ∑ u ∈ A, p_vert u :=
      𝓁                 fun u _ => by linarith [(hp_vert u).1]
    calc ∑ w ∈ S, p_vert w * ((∑ v ∈ B, p_vert v) - (∑ u ∈ A, p_vert u))
        ≤ ∑ _ ∈ S, (1 : ℝ) * (m : ℝ) := by
          refine 𝒯                 fun w _ => ?_
          refine mul_le_mul ((hp_vert w).2.trans (by norm_num)) (by linarith) ?_ (by norm_num)
          exact le_trans (by positivity) hBA_diff
      _ ≤ 2 * (S.card : ℝ) * (m : ℝ) := by
          rw [𝒳               , nsmul_eq_mul]
          nlinarith
  have hC2_ub : ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₁ e.1) ^ 2 ≤
      2 * (S.card : ℝ) * (m : ℝ) :=
    H3_coef1_sq_le hAcard hBcard hSA hSB hAB
  have hcoef1 : ∀ e : {p : Fin n × Fin n // p ∈ E}, |coef₁ e.1| ≤ 2 := by
    intro e; dsimp only [coef₁]; split_ifs <;> norm_num
  set T := c₂ * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
  have hS1 : 1 ≤ S.card := by omega
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
  have hT_pos : 0 < T := by positivity
  have hT_le_Sm : T ≤ (S.card : ℝ) * (m : ℝ) := by
    have : 2 * T ≤ 2 * (S.card : ℝ) * (m : ℝ) := hmu_lb.trans hmu_ub
    linarith
  set t : ℝ := T / (4 * (S.card : ℝ) * (m : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hch := chernoff_edge_sum n q hq (fun e => coef₁ e.1) hcoef1 ht0 ht1 T
  have hexp_le : t * (T - ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e) +
      t ^ 2 * ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₁ e.1) ^ 2 ≤
      -4 * (k : ℝ) * 𝒪        (n : ℝ) := by
    have h1 : t * (T - ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ e.1 * q e) +
        t ^ 2 * ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₁ e.1) ^ 2 ≤
        t * (-T) + t ^ 2 * (2 * (S.card : ℝ) * (m : ℝ)) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hC2_ub (sq_nonneg t))
      refine mul_le_mul_of_nonneg_left (by linarith) ht0
    have h2 : t * (-T) + t ^ 2 * (2 * (S.card : ℝ) * (m : ℝ)) =
        -(T ^ 2 / (8 * (S.card : ℝ) * (m : ℝ))) := by
      dsimp only [t]; field_simp [hS_pos.ne', hm_pos.ne']; ring
    have hS_half : (k : ℝ) / 2 ≤ (S.card : ℝ) := by
      have : k ≤ 2 * S.card := by omega
      have : (k : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
      linarith
    have h3 : 4 * (k : ℝ) * 𝒪        (n : ℝ) ≤ T ^ 2 / (8 * (S.card : ℝ) * (m : ℝ)) := by
      have hT2 : T ^ 2 / (8 * (S.card : ℝ) * (m : ℝ)) =
          c₂ ^ 2 * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ 3 / (2048 * (n : ℝ) ^ 2) := by
        dsimp only [T]
        have hk3 : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
          rw [← 𝒶                 ((k : ℝ) ^ (3 / 2 : ℝ)) 2, ← 𝓂             hk_pos.le,
            show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝒶                ]
        field_simp [hn_pos.ne', hS_pos.ne', hm_pos.ne']
        rw [hk3]
        ring
      have hk4 : C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3 ≤ (k : ℝ) ^ 4 := by
        have h1' : (C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 ≤ (k : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hk_lb 4
        have h2' : (C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 =
            C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3 := by
          have hsq4 : (𝒥         (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
            calc (𝒥         (n : ℝ)) ^ 4 = ((𝒥         (n : ℝ)) ^ 2) ^ 2 := by ring
              _ = (n : ℝ) ^ 2 := by rw [𝓠            hn_pos.le]
          have hlog4 : ((𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 = (𝒪        (n : ℝ)) ^ 3 := by
            rw [← 𝒶                 _ 4, ← 𝓂             hlogn_pos.le,
              show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝒶                ]
          rw [mul_pow, mul_pow, hsq4, hlog4]
        exact h2' ▸ h1'
      rw [hT2]
      calc 4 * (k : ℝ) * 𝒪        (n : ℝ)
          ≤ (c₂ ^ 2 * C ^ 4 / 24576) * (k : ℝ) * 𝒪        (n : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
            exact mul_le_mul_of_nonneg_right hc2C4 hk_pos.le
        _ ≤ (c₂ ^ 2 * C ^ 4 / 24576) * (k : ℝ) * (𝒪        (n : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
        _ = c₂ ^ 2 * (k : ℝ) * (C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3) /
              (24576 * (n : ℝ) ^ 2 * 𝒪        (n : ℝ)) := by
            field_simp [hn_pos.ne', hlogn_pos.ne']
        _ ≤ c₂ ^ 2 * (k : ℝ) * (k : ℝ) ^ 4 / (24576 * (n : ℝ) ^ 2 * 𝒪        (n : ℝ)) := by
            gcongr
        _ = c₂ ^ 2 * ((k : ℝ) / 2) * ((k : ℝ) / (6 * 𝒪        (n : ℝ))) * (k : ℝ) ^ 3 /
              (2048 * (n : ℝ) ^ 2) := by
            field_simp [hn_pos.ne', hlogn_pos.ne']
            ring
        _ ≤ c₂ ^ 2 * (S.card : ℝ) * (m : ℝ) * (k : ℝ) ^ 3 / (2048 * (n : ℝ) ^ 2) := by
            gcongr
    linarith
  exact hch.trans (𝔮.mpr               hexp_le)

private lemma H3_Mreq_eq {c₂ C M_req : ℝ} (hc₂ : 0 < c₂) (hC : 0 < C)
    (hM_eq : M_req = 10368 * 768 * 4 / (c₂ * C ^ (5 / 2 : ℝ))) :
    4 * 10368 = c₂ * C ^ (5 / 2 : ℝ) / 768 * M_req := by
  have hC52 : C ^ (5 / 2 : ℝ) ≠ 0 := (𝓺                    hC (5 / 2)).ne'
  rw [hM_eq]
  field_simp [hc₂.ne', hC52]

private lemma H3_bound2_mu_nonneg {n m k : ℕ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hn_pos : (0 : ℝ) < (n : ℝ))
    {A B : Finset (Fin n)} (hAcard : A.card = m) (hBcard : B.card = m)
    (hgap : ∀ u ∈ A, ∀ v ∈ B, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) :
    0 ≤ ∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
      ((if e.1.1 ∈ B ∧ e.1.2 ∈ B then (2 : ℝ) else 0) -
        (if e.1.1 ∈ A ∧ e.1.2 ∈ A then (2 : ℝ) else 0)) *
      ((1 / 4 + (e.1.1 : ℝ) / (2 * (n : ℝ))) * (1 / 4 + (e.1.2 : ℝ) / (2 * (n : ℝ)))) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let p_vert : Fin n → ℝ := fun u => 1 / 4 + (u : ℝ) / (2 * (n : ℝ))
  have hp_vert : ∀ u : Fin n, 1 / 4 ≤ p_vert u ∧ p_vert u ≤ 3 / 4 := by
    intro u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := 𝒷               u
    have hu1 : (u : ℝ) ≤ (n : ℝ) := 𝓨.mpr           u.isLt.le
    constructor
    · have : 0 ≤ (u : ℝ) / (2 * (n : ℝ)) := by positivity
      dsimp only [p_vert]; linarith
    · have : (u : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      dsimp only [p_vert]; linarith
  let coef₂ : Fin n × Fin n → ℝ := fun e =>
    (if e.1 ∈ B ∧ e.2 ∈ B then (2 : ℝ) else 0) -
    (if e.1 ∈ A ∧ e.2 ∈ A then (2 : ℝ) else 0)
  let F_mu : Fin n → Fin n → ℝ := fun u v =>
    ((if u ∈ B ∧ v ∈ B ∧ u ≠ v then (1 : ℝ) else 0) -
     (if u ∈ A ∧ v ∈ A ∧ u ≠ v then 1 else 0)) * (p_vert u * p_vert v)
  have hmu_eq : (∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * (p_vert e.1.1 * p_vert e.1.2)) =
      (∑ v₁ ∈ B, ∑ v₂ ∈ B, if v₁ ≠ v₂ then p_vert v₁ * p_vert v₂ else 0) -
      (∑ u₁ ∈ A, ∑ u₂ ∈ A, if u₁ ≠ u₂ then p_vert u₁ * p_vert u₂ else 0) := by
    have h1 : (∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * (p_vert e.1.1 * p_vert e.1.2)) =
        ∑ e ∈ E, (F_mu e.1 e.2 + F_mu e.2 e.1) := by
      rw [𝓖                   E (fun p : Fin n × Fin n => coef₂ p * (p_vert p.1 * p_vert p.2))]
      refine 𝒰                rfl fun ⟨u, v⟩ huv => ?_
      have hne : u ≠ v := ((𝒜.mp                 huv).2).ne
      dsimp only [F_mu, coef₂]
      have hB1 : (if v ∈ B ∧ u ∈ B ∧ v ≠ u then (1 : ℝ) else 0) = if u ∈ B ∧ v ∈ B then 1 else 0 := by
        by_cases h : u ∈ B ∧ v ∈ B
        · rw [if_pos ⟨h.2, h.1, hne.symm⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨h'.2.1, h'.1⟩), if_neg h]
      have hB2 : (if u ∈ B ∧ v ∈ B ∧ u ≠ v then (1 : ℝ) else 0) = if u ∈ B ∧ v ∈ B then 1 else 0 := by
        by_cases h : u ∈ B ∧ v ∈ B
        · rw [if_pos ⟨h.1, h.2, hne⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
      have hA1 : (if v ∈ A ∧ u ∈ A ∧ v ≠ u then (1 : ℝ) else 0) = if u ∈ A ∧ v ∈ A then 1 else 0 := by
        by_cases h : u ∈ A ∧ v ∈ A
        · rw [if_pos ⟨h.2, h.1, hne.symm⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨h'.2.1, h'.1⟩), if_neg h]
      have hA2 : (if u ∈ A ∧ v ∈ A ∧ u ≠ v then (1 : ℝ) else 0) = if u ∈ A ∧ v ∈ A then 1 else 0 := by
        by_cases h : u ∈ A ∧ v ∈ A
        · rw [if_pos ⟨h.1, h.2, hne⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
      have h2B : (if u ∈ B ∧ v ∈ B then (2 : ℝ) else 0) = 2 * (if u ∈ B ∧ v ∈ B then (1 : ℝ) else 0) := by
        by_cases h : u ∈ B ∧ v ∈ B
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      have h2A : (if u ∈ A ∧ v ∈ A then (2 : ℝ) else 0) = 2 * (if u ∈ A ∧ v ∈ A then (1 : ℝ) else 0) := by
        by_cases h : u ∈ A ∧ v ∈ A
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      rw [hB1, hB2, hA1, hA2, h2B, h2A]
      ring
    rw [h1, ← sum_pair_lt_eq_double n F_mu (fun u => by
      dsimp only [F_mu]
      rw [if_neg (fun h => h.2.2 rfl), if_neg (fun h => h.2.2 rfl), sub_self, zero_mul])]
    have hB_eq : (∑ u : Fin n, ∑ v : Fin n,
        (if u ∈ B ∧ v ∈ B ∧ u ≠ v then (1 : ℝ) else 0) * (p_vert u * p_vert v)) =
        ∑ v₁ ∈ B, ∑ v₂ ∈ B, if v₁ ≠ v₂ then p_vert v₁ * p_vert v₂ else 0 := by
      rw [← 𝒸                 (𝒱                  B) (fun u _ hu =>
        𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1), zero_mul])]
      refine 𝒰                rfl fun v₁ hv₁ => ?_
      rw [← 𝒸                 (𝒱                  B) (fun v₂ _ hv₂ => by
        rw [if_neg (fun h => hv₂ h.2.1), zero_mul])]
      refine 𝒰                rfl fun v₂ hv₂ => by
        by_cases hne : v₁ ≠ v₂
        · rw [if_pos ⟨hv₁, hv₂, hne⟩, if_pos hne, one_mul]
        · rw [if_neg (fun h => hne h.2.2), if_neg hne, zero_mul]
    have hA_eq : (∑ u : Fin n, ∑ v : Fin n,
        (if u ∈ A ∧ v ∈ A ∧ u ≠ v then (1 : ℝ) else 0) * (p_vert u * p_vert v)) =
        ∑ u₁ ∈ A, ∑ u₂ ∈ A, if u₁ ≠ u₂ then p_vert u₁ * p_vert u₂ else 0 := by
      rw [← 𝒸                 (𝒱                  A) (fun u _ hu =>
        𝒾                  fun v _ => by rw [if_neg (fun h => hu h.1), zero_mul])]
      refine 𝒰                rfl fun u₁ hu₁ => ?_
      rw [← 𝒸                 (𝒱                  A) (fun u₂ _ hu₂ => by
        rw [if_neg (fun h => hu₂ h.2.1), zero_mul])]
      refine 𝒰                rfl fun u₂ hu₂ => by
        by_cases hne : u₁ ≠ u₂
        · rw [if_pos ⟨hu₁, hu₂, hne⟩, if_pos hne, one_mul]
        · rw [if_neg (fun h => hne h.2.2), if_neg hne, zero_mul]
    simp_rw [F_mu, sub_mul, 𝓜                     , hB_eq, hA_eq]
  change 0 ≤ ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * (p_vert e.1.1 * p_vert e.1.2)
  rw [hmu_eq, sum_pairs_orderEmb A hAcard p_vert, sum_pairs_orderEmb B hBcard p_vert, sub_nonneg]
  let embA := A.orderEmbOfFin hAcard
  let embB := B.orderEmbOfFin hBcard
  refine 𝒯                 fun i _ => 𝒯                 fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [if_pos hij, if_pos hij]
    have hiA : embA i ∈ A := by
      have : embA i ∈ 𝒲         embA := 𝒴                  _
      rwa [𝒢                         ] at this
    have hjA : embA j ∈ A := by
      have : embA j ∈ 𝒲         embA := 𝒴                  _
      rwa [𝒢                         ] at this
    have hiB : embB i ∈ B := by
      have : embB i ∈ 𝒲         embB := 𝒴                  _
      rwa [𝒢                         ] at this
    have hjB : embB j ∈ B := by
      have : embB j ∈ 𝒲         embB := 𝒴                  _
      rwa [𝒢                         ] at this
    have hi_le : p_vert (embA i) ≤ p_vert (embB i) := by
      have h1 : 0 ≤ ((embB i : ℕ) : ℝ) - ((embA i : ℕ) : ℝ) := le_trans (by positivity) (hgap _ hiA _ hiB)
      have h2 : ((embA i : ℕ) : ℝ) ≤ ((embB i : ℕ) : ℝ) := by linarith
      dsimp only [p_vert]
      gcongr
    have hj_le : p_vert (embA j) ≤ p_vert (embB j) := by
      have h1 : 0 ≤ ((embB j : ℕ) : ℝ) - ((embA j : ℕ) : ℝ) := le_trans (by positivity) (hgap _ hjA _ hjB)
      have h2 : ((embA j : ℕ) : ℝ) ≤ ((embB j : ℕ) : ℝ) := by linarith
      dsimp only [p_vert]
      gcongr
    exact mul_le_mul hi_le hj_le (by linarith [(hp_vert (embA j)).1]) (by linarith [(hp_vert (embB i)).1])
  · rw [if_neg hij, if_neg hij]

private lemma H3_bound2_case2 {n k m : ℕ} {c₂ C M_req T₀ : ℝ}
    (hc₂ : 0 < c₂) (hC : 0 < C)
    (hM_eq : M_req = 10368 * 768 * 4 / (c₂ * C ^ (5 / 2 : ℝ))) (hn_gt_M6 : M_req ^ 6 < (n : ℝ))
    (hT0_eq : T₀ = c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ)))
    (hn1 : 1 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ)) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hlogn_ge1 : 1 ≤ 𝒪        (n : ℝ)) (hlogn_pos : 0 < 𝒪        (n : ℝ))
    (hk_lb : C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (k : ℝ))
    (hm_lb : (k : ℝ) / (6 * 𝒪        (n : ℝ)) ≤ (m : ℝ)) :
    4 * (k : ℝ) * 𝒪        (n : ℝ) ≤ T₀ / 4 := by
  have hk_lb2 : C * 𝒥         (n : ℝ) ≤ (k : ℝ) := by
    have hlog34 : 1 ≤ (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := 𝔪                hlogn_ge1 (by norm_num)
    calc C * 𝒥         (n : ℝ) = C * 𝒥         (n : ℝ) * 1 := by ring
      _ ≤ C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := by gcongr
      _ ≤ (k : ℝ) := hk_lb
  have hk52 : C ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) ≤ (k : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : (C * 𝒥         (n : ℝ)) ^ (5 / 2 : ℝ) ≤ (k : ℝ) ^ (5 / 2 : ℝ) :=
      𝓯                 (by positivity) hk_lb2 (by norm_num)
    have h2 : (C * 𝒥         (n : ℝ)) ^ (5 / 2 : ℝ) = C ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [𝓱             hC.le (𝓧                n), 𝓮                , ← 𝓂             hn_pos.le,
        show (1 / 2 : ℝ) * (5 / 2 : ℝ) = 5 / 4 by norm_num]
    exact h2 ▸ h1
  have hM_lt : M_req < (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hM0 : 0 ≤ M_req := by rw [hM_eq]; positivity
    have h1 := 𝕢                 (by positivity) hn_gt_M6 (by norm_num : (0 : ℝ) < 1 / 6)
    rw [← 𝒶                 M_req 6, ← 𝓂             hM0,
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, 𝓰            ] at h1
    exact h1
  have hlog_pow : 4 * (𝒪        (n : ℝ)) ^ 2 ≤ c₂ * C ^ (5 / 2 : ℝ) / 768 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h3 := log_cubed_le_n_twelfth n hn1
    have hlog2 : (𝒪        (n : ℝ)) ^ 2 ≤ (𝒪        (n : ℝ)) ^ 3 := by nlinarith
    have hn14 : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← 𝔁             hn_pos, show (1 / 6 : ℝ) + (1 / 12 : ℝ) = 1 / 4 by norm_num]
    calc 4 * (𝒪        (n : ℝ)) ^ 2
        ≤ 4 * (𝒪        (n : ℝ)) ^ 3 := by linarith
      _ ≤ 4 * (10368 * (n : ℝ) ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = c₂ * C ^ (5 / 2 : ℝ) / 768 * (M_req * (n : ℝ) ^ (1 / 12 : ℝ)) := by
          rw [← mul_assoc, H3_Mreq_eq hc₂ hC hM_eq, mul_assoc]
      _ ≤ c₂ * C ^ (5 / 2 : ℝ) / 768 * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ)) := by
          gcongr
      _ = c₂ * C ^ (5 / 2 : ℝ) / 768 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hn14]
  have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv]
    conv_lhs => arg 2; rw [← 𝓰             (n : ℝ)]
    rw [← 𝕡             hn_pos.le, ← 𝔁             hn_pos,
      show (5 / 4 : ℝ) + -(1 : ℝ) = 1 / 4 by norm_num]
  have hT0_div : T₀ / 4 = c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (128 * (n : ℝ)) := by
    rw [hT0_eq]; ring
  have hk52_split : (k : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ (5 / 2 : ℝ) := by
    conv_lhs => arg 1; rw [← 𝓰             (k : ℝ)]
    rw [← 𝔁             hk_pos, show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num]
  rw [hT0_div]
  calc 4 * (k : ℝ) * 𝒪        (n : ℝ)
      = (4 * (𝒪        (n : ℝ)) ^ 2) * (k : ℝ) / 𝒪        (n : ℝ) := by
        field_simp [hlogn_pos.ne']; try ring
    _ ≤ (c₂ * C ^ (5 / 2 : ℝ) / 768 * (n : ℝ) ^ (1 / 4 : ℝ)) * (k : ℝ) / 𝒪        (n : ℝ) := by
        gcongr
    _ = c₂ * (k : ℝ) * (C ^ (5 / 2 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)) / (768 * (n : ℝ) * 𝒪        (n : ℝ)) := by
        rw [← hn54]; field_simp [hn_pos.ne', hlogn_pos.ne']; try ring
    _ ≤ c₂ * (k : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) / (768 * (n : ℝ) * 𝒪        (n : ℝ)) := by
        gcongr
    _ = c₂ * (k : ℝ) * ((k : ℝ) / (6 * 𝒪        (n : ℝ))) * (k : ℝ) ^ (3 / 2 : ℝ) / (128 * (n : ℝ)) := by
        rw [← hk52_split]; field_simp [hn_pos.ne', hlogn_pos.ne']; try ring
    _ ≤ c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (128 * (n : ℝ)) := by
        gcongr

private lemma H3_bound2_pt {n k m : ℕ} {c₂ C M_req : ℝ}
    (hc₂ : 0 < c₂) (hC : 0 < C) (hc2C4 : 4 ≤ c₂ ^ 2 * C ^ 4 / 24576)
    (hM_eq : M_req = 10368 * 768 * 4 / (c₂ * C ^ (5 / 2 : ℝ))) (hn_gt_M6 : M_req ^ 6 < (n : ℝ))
    (hn1 : 1 ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ)) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hlogn_ge1 : 1 ≤ 𝒪        (n : ℝ)) (hlogn_pos : 0 < 𝒪        (n : ℝ))
    (hk_lb : C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (k : ℝ))
    (hm_lb : (k : ℝ) / (6 * 𝒪        (n : ℝ)) ≤ (m : ℝ))
    {A B : Finset (Fin n)} (hAcard : A.card = m) (hBcard : B.card = m)
    (hdisjAB : Disjoint A B)
    (hgap : ∀ u ∈ A, ∀ v ∈ B, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) :
    (∑ G : SimpleGraph (Fin n),
      (if (∑ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
            ((if e.1.1 ∈ B ∧ e.1.2 ∈ B then (2 : ℝ) else 0) -
              (if e.1.1 ∈ A ∧ e.1.2 ∈ A then (2 : ℝ) else 0)) *
            (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)) ≤
          -(c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ)))
        then (1 : ℝ) else 0) *
      (∏ e : {p : Fin n × Fin n // p ∈ 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)},
        if G.Adj e.1.1 e.1.2
        then (1 / 4 + (e.1.1 : ℝ) / (2 * (n : ℝ))) * (1 / 4 + (e.1.2 : ℝ) / (2 * (n : ℝ)))
        else 1 - (1 / 4 + (e.1.1 : ℝ) / (2 * (n : ℝ))) * (1 / 4 + (e.1.2 : ℝ) / (2 * (n : ℝ))))) ≤
    𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let p_vert : Fin n → ℝ := fun u => 1 / 4 + (u : ℝ) / (2 * (n : ℝ))
  have hp_vert : ∀ u : Fin n, 1 / 4 ≤ p_vert u ∧ p_vert u ≤ 3 / 4 := by
    intro u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := 𝒷               u
    have hu1 : (u : ℝ) ≤ (n : ℝ) := 𝓨.mpr           u.isLt.le
    constructor
    · have : 0 ≤ (u : ℝ) / (2 * (n : ℝ)) := by positivity
      dsimp only [p_vert]; linarith
    · have : (u : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      dsimp only [p_vert]; linarith
  let q : {p : Fin n × Fin n // p ∈ E} → ℝ := fun e => p_vert e.1.1 * p_vert e.1.2
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := by
    intro e
    obtain ⟨_, _⟩ := hp_vert e.1.1
    obtain ⟨_, _⟩ := hp_vert e.1.2
    exact ⟨by positivity, by nlinarith⟩
  let coef₂ : Fin n × Fin n → ℝ := fun e =>
    (if e.1 ∈ B ∧ e.2 ∈ B then (2 : ℝ) else 0) -
    (if e.1 ∈ A ∧ e.2 ∈ A then (2 : ℝ) else 0)
  set T₀ : ℝ := c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ))
  have hAB : ∀ x, x ∈ A → x ∉ B := fun x hx => 𝒵.mp                    hdisjAB hx
  have hmu_nonneg : 0 ≤ ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * q e := by
    dsimp only [coef₂, q, p_vert]
    exact H3_bound2_mu_nonneg hc₂ hn_pos hAcard hBcard hgap
  have hC2_ub : ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₂ e.1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 :=
    H3_coef2_sq_le hAcard hBcard hAB
  have hcoef2 : ∀ e : {p : Fin n × Fin n // p ∈ E}, |coef₂ e.1| ≤ 2 := by
    intro e; dsimp only [coef₂]; split_ifs <;> norm_num
  set t : ℝ := min (1 / 2) (T₀ / (8 * (m : ℝ) ^ 2))
  have hT0_pos : 0 < T₀ := by positivity
  have ht0 : 0 ≤ t := le_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hch := chernoff_edge_sum n q hq (fun e => coef₂ e.1) hcoef2 ht0 ht1 (-T₀)
  have hexp_le : t * (-T₀ - ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * q e) +
      t ^ 2 * ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₂ e.1) ^ 2 ≤
      -4 * (k : ℝ) * 𝒪        (n : ℝ) := by
    have h1 : t * (-T₀ - ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * q e) +
        t ^ 2 * ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₂ e.1) ^ 2 ≤
        -t * T₀ + 4 * (m : ℝ) ^ 2 * t ^ 2 := by
      refine add_le_add ?_ ?_
      · calc t * (-T₀ - ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ e.1 * q e)
            ≤ t * (-T₀) := mul_le_mul_of_nonneg_left (by linarith) ht0
          _ = -t * T₀ := by ring
      · calc t ^ 2 * ∑ e : {p : Fin n × Fin n // p ∈ E}, (coef₂ e.1) ^ 2
            ≤ t ^ 2 * (4 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hC2_ub (sq_nonneg t)
          _ = 4 * (m : ℝ) ^ 2 * t ^ 2 := by ring
    have h2 : -t * T₀ + 4 * (m : ℝ) ^ 2 * t ^ 2 ≤ -4 * (k : ℝ) * 𝒪        (n : ℝ) := by
      by_cases hcase : T₀ ≤ 4 * (m : ℝ) ^ 2
      · have ht_eq : t = T₀ / (8 * (m : ℝ) ^ 2) := by
          dsimp only [t]; refine min_eq_right ?_
          rw [div_le_iff₀ (by positivity)]; linarith
        rw [ht_eq]
        have hval : -(T₀ / (8 * (m : ℝ) ^ 2)) * T₀ + 4 * (m : ℝ) ^ 2 * (T₀ / (8 * (m : ℝ) ^ 2)) ^ 2 =
            -(T₀ ^ 2 / (16 * (m : ℝ) ^ 2)) := by
          field_simp [hm_pos.ne']; ring
        rw [hval]
        have hT02 : T₀ ^ 2 / (16 * (m : ℝ) ^ 2) =
            c₂ ^ 2 * (k : ℝ) ^ 5 / (16384 * (n : ℝ) ^ 2) := by
          dsimp only [T₀]
          have hk3 : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
            rw [← 𝒶                 ((k : ℝ) ^ (3 / 2 : ℝ)) 2, ← 𝓂             hk_pos.le,
              show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝒶                ]
          field_simp [hn_pos.ne', hm_pos.ne']
          rw [hk3]
          ring
        have hk4 : C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3 ≤ (k : ℝ) ^ 4 := by
          have h1' : (C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 ≤ (k : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hk_lb 4
          have h2' : (C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 =
              C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3 := by
            have hsq4 : (𝒥         (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
              calc (𝒥         (n : ℝ)) ^ 4 = ((𝒥         (n : ℝ)) ^ 2) ^ 2 := by ring
                _ = (n : ℝ) ^ 2 := by rw [𝓠            hn_pos.le]
            have hlog4 : ((𝒪        (n : ℝ)) ^ (3 / 4 : ℝ)) ^ 4 = (𝒪        (n : ℝ)) ^ 3 := by
              rw [← 𝒶                 _ 4, ← 𝓂             hlogn_pos.le,
                show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝒶                ]
            rw [mul_pow, mul_pow, hsq4, hlog4]
          exact h2' ▸ h1'
        have hbound : 4 * (k : ℝ) * 𝒪        (n : ℝ) ≤ T₀ ^ 2 / (16 * (m : ℝ) ^ 2) := by
          rw [hT02]
          calc 4 * (k : ℝ) * 𝒪        (n : ℝ)
              ≤ (c₂ ^ 2 * C ^ 4 / 24576) * (k : ℝ) * 𝒪        (n : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
                exact mul_le_mul_of_nonneg_right hc2C4 hk_pos.le
            _ ≤ (c₂ ^ 2 * C ^ 4 / 16384) * (k : ℝ) * (𝒪        (n : ℝ)) ^ 3 := by
                have h16 : (c₂ ^ 2 * C ^ 4 / 24576) ≤ c₂ ^ 2 * C ^ 4 / 16384 := by
                  gcongr; norm_num
                have hlog3 : 𝒪        (n : ℝ) ≤ (𝒪        (n : ℝ)) ^ 3 := by
                  calc 𝒪        (n : ℝ) ≤ (𝒪        (n : ℝ)) ^ 2 := by nlinarith
                    _ ≤ (𝒪        (n : ℝ)) ^ 3 := by nlinarith
                refine mul_le_mul (mul_le_mul_of_nonneg_right h16 hk_pos.le) hlog3 hlogn_pos.le (by positivity)
            _ = c₂ ^ 2 * (k : ℝ) * (C ^ 4 * (n : ℝ) ^ 2 * (𝒪        (n : ℝ)) ^ 3) / (16384 * (n : ℝ) ^ 2) := by
                field_simp [hn_pos.ne']
            _ ≤ c₂ ^ 2 * (k : ℝ) * (k : ℝ) ^ 4 / (16384 * (n : ℝ) ^ 2) := by gcongr
            _ = c₂ ^ 2 * (k : ℝ) ^ 5 / (16384 * (n : ℝ) ^ 2) := by ring
        linarith
      · have ht_eq : t = 1 / 2 := by
          dsimp only [t]; refine min_eq_left ?_
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [ht_eq]
        have hval : -(1 / 2 : ℝ) * T₀ + 4 * (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 ≤ -(T₀ / 4) := by
          linarith
        have hbound : 4 * (k : ℝ) * 𝒪        (n : ℝ) ≤ T₀ / 4 :=
          H3_bound2_case2 hc₂ hC hM_eq hn_gt_M6 rfl hn1 hn_pos hk_pos hlogn_ge1 hlogn_pos hk_lb hm_lb
        linarith
    exact h1.trans h2
  exact hch.trans (𝔮.mpr               hexp_le)

end Helpers

set_option maxHeartbeats 800000 in
theorem proof : OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1.H3 := by
  intro c₂ hc₂
  set C : ℝ := max 1 (max (20 / 𝒥         c₂) ((4000 / c₂) ^ (2 / 5 : ℝ)))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc2C4 : 4 ≤ c₂ ^ 2 * C ^ 4 / 24576 := by
    have h20 : 20 / 𝒥         c₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hsq : 400 / c₂ ≤ C ^ 2 := by
      have h1 : (20 / 𝒥         c₂) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h20 2
      rwa [div_pow, 𝓠            hc₂.le, show (20 : ℝ) ^ 2 = 400 by norm_num] at h1
    have h4 : 160000 / c₂ ^ 2 ≤ C ^ 4 := by
      have h1 : (400 / c₂) ^ 2 ≤ (C ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
      have h2 : (C ^ 2) ^ 2 = C ^ 4 := by ring
      have h3 : (400 / c₂) ^ 2 = 160000 / c₂ ^ 2 := by ring
      linarith
    have hmul : 160000 ≤ c₂ ^ 2 * C ^ 4 := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hc₂)).mp h4]
    linarith
  have hc2C52 : 4000 ≤ c₂ * C ^ (5 / 2 : ℝ) := by
    have h52 : (4000 / c₂) ^ (2 / 5 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have hr : 4000 / c₂ ≤ C ^ (5 / 2 : ℝ) := by
      have h := 𝓯                 (by positivity) h52 (by norm_num : (0 : ℝ) ≤ 5 / 2)
      rw [← 𝓂             (by positivity)] at h
      norm_num at h
      exact h
    linarith [(div_le_iff₀ hc₂).mp hr]
  set M_req : ℝ := 10368 * 768 * 4 / (c₂ * C ^ (5 / 2 : ℝ))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (max (256 : ℝ) (M_req ^ 6)) (3 : ℝ))
  refine ⟨C, hC, N₁, fun n hn k hk_lb hk_le => ?_⟩
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₁ (by exact_mod_cast hn))
    exact_mod_cast this.le
  have hn256 : 256 ≤ n := by
    have : (256 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _))
        (lt_of_lt_of_le hN₁ (by exact_mod_cast hn))
    exact_mod_cast this.le
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn_ge1 : 1 ≤ 𝒪        (n : ℝ) := by
    have hexp3 : 𝒩        1 < 3 := 𝓛.trans                  (by norm_num)
    have : 𝒩        1 ≤ (n : ℝ) := le_trans hexp3.le (by exact_mod_cast hn3)
    exact (𝔛                      hn_pos).mpr this
  have hlogn_pos : 0 < 𝒪        (n : ℝ) := by linarith
  have hk_ge_sqrt : 𝒥         (n : ℝ) ≤ (k : ℝ) := by
    have hC1 : 1 ≤ C := le_max_left _ _
    have hlog34 : 1 ≤ (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := 𝔪                hlogn_ge1 (by norm_num)
    calc 𝒥         (n : ℝ)
        = 1 * 𝒥         (n : ℝ) * 1 := by ring
      _ ≤ C * 𝒥         (n : ℝ) * (𝒪        (n : ℝ)) ^ (3 / 4 : ℝ) := by gcongr
      _ ≤ (k : ℝ) := hk_lb
  have hk16 : 16 ≤ k := by
    have h16_le_sqrt : (16 : ℝ) ≤ 𝒥         (n : ℝ) := by
      rw [𝔘            (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hn256
    exact_mod_cast h16_le_sqrt.trans hk_ge_sqrt
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set m : ℕ := k / (Nat.log 2 k + 1)
  have hlogk_ge4 : 4 ≤ Nat.log 2 k := by
    have h16 : Nat.log 2 16 = 4 := by decide
    exact h16 ▸ 𝓭                  hk16
  have hm5 : 5 * m ≤ k := by
    have hmul : (Nat.log 2 k + 1) * m ≤ k := 𝓽              k (Nat.log 2 k + 1)
    have hle : 5 * m ≤ (Nat.log 2 k + 1) * m := 𝓩                    m (by omega)
    omega
  have hm1 : 1 ≤ m := by
    have hpow_le : Nat.log 2 k + 1 ≤ k := by
      have hpow : 2 ^ (Nat.log 2 k) ≤ k := 𝔤                   2 (by omega)
      have hlin : ∀ r : ℕ, 4 ≤ r → r + 1 ≤ 2 ^ r := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => decide
        | succ r hr ih =>
          rw [pow_succ']
          omega
      exact (hlin _ hlogk_ge4).trans hpow
    exact Nat.div_pos hpow_le (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogk_le_logn : (Nat.log 2 k + 1 : ℝ) ≤ 3 * 𝒪        (n : ℝ) := by
    have hle : Nat.log 2 k ≤ Nat.log 2 n := 𝓭                  hk_le
    have h1 : (Nat.log 2 k + 1 : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by exact_mod_cast 𝓿                    hle 1
    exact h1.trans (log_div_log_two_le hn3)
  have hm_lb : (k : ℝ) / (6 * 𝒪        (n : ℝ)) ≤ (m : ℝ) := by
    have hlt : k < (m + 1) * (Nat.log 2 k + 1) := Nat.lt_mul_of_div_lt (𝔏                m) (by positivity)
    have hlt_r : (k : ℝ) < ((m : ℝ) + 1) * (Nat.log 2 k + 1 : ℝ) := by exact_mod_cast hlt
    have hm_2 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    have h1 : (k : ℝ) ≤ (2 * (m : ℝ)) * (3 * 𝒪        (n : ℝ)) := by
      calc (k : ℝ) ≤ ((m : ℝ) + 1) * (Nat.log 2 k + 1 : ℝ) := hlt_r.le
        _ ≤ (2 * (m : ℝ)) * (3 * 𝒪        (n : ℝ)) :=
            mul_le_mul hm_2 hlogk_le_logn (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  let E := 𝒞.filter           (fun p : Fin n × Fin n => p.1 < p.2)
  let p_vert : Fin n → ℝ := fun u => 1 / 4 + (u : ℝ) / (2 * (n : ℝ))
  have hp_vert : ∀ u : Fin n, 1 / 4 ≤ p_vert u ∧ p_vert u ≤ 3 / 4 := by
    intro u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := 𝒷               u
    have hu1 : (u : ℝ) ≤ (n : ℝ) := 𝓨.mpr           u.isLt.le
    constructor
    · have : 0 ≤ (u : ℝ) / (2 * (n : ℝ)) := by positivity
      dsimp only [p_vert]; linarith
    · have : (u : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      dsimp only [p_vert]; linarith
  let q : {p : Fin n × Fin n // p ∈ E} → ℝ := fun e => p_vert e.1.1 * p_vert e.1.2
  have hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1 := by
    intro e
    obtain ⟨h1, h2⟩ := hp_vert e.1.1
    obtain ⟨h3, h4⟩ := hp_vert e.1.2
    exact ⟨by positivity, by nlinarith⟩
  let coef₁ (A B S : Finset (Fin n)) (e : Fin n × Fin n) : ℝ :=
    (if (e.1 ∈ S ∧ e.2 ∈ B) ∨ (e.2 ∈ S ∧ e.1 ∈ B) then 1 else 0) -
    (if (e.1 ∈ S ∧ e.2 ∈ A) ∨ (e.2 ∈ S ∧ e.1 ∈ A) then 1 else 0)
  let coef₂ (A B : Finset (Fin n)) (e : Fin n × Fin n) : ℝ :=
    (if e.1 ∈ B ∧ e.2 ∈ B then (2 : ℝ) else 0) -
    (if e.1 ∈ A ∧ e.2 ∈ A then (2 : ℝ) else 0)
  let T₀ : ℝ := c₂ * (k : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (32 * (n : ℝ))
  let BadTriples := ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard (k - 2 * m)).filter
      (fun p : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) =>
        Disjoint p.1 p.2.1 ∧ Disjoint p.2.2 (p.1 ∪ p.2.1) ∧
        ∀ u ∈ p.1, ∀ v ∈ p.2.1, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
  let BadPairs := ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
      (𝒞           : Finset (Fin n)).powersetCard m).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => Disjoint p.1 p.2 ∧
        ∀ u ∈ p.1, ∀ v ∈ p.2, c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((v : ℕ) : ℝ) - ((u : ℕ) : ℝ))
  let Z1 (A B S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℝ :=
    ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₁ A B S e.1 * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
  let Z2 (A B : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℝ :=
    ∑ e : {p : Fin n × Fin n // p ∈ E}, coef₂ A B e.1 * (if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0)
  have hn_gt_M6 : M_req ^ 6 < (n : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (lt_of_lt_of_le hN₁ (by exact_mod_cast hn))
  have hstruct : ∀ G : SimpleGraph (Fin n),
      (∃ U : Finset (Fin n), U.card = k ∧
        (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
        (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
          m ≤ (U.filter (· ≤ a)).card ∧ m ≤ (U.filter (b ≤ ·)).card)) →
      (∃ p ∈ BadTriples, Z1 p.1 p.2.1 p.2.2 G ≤
          c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))) ∨
      (∃ p ∈ BadPairs, Z2 p.1 p.2 G ≤ -T₀) := by
    rintro G ⟨U, hUk, ⟨d, hd⟩, ⟨a, b, hab, hspan, hUa, hUb⟩⟩
    dsimp only [BadTriples, BadPairs, Z1, Z2, coef₁, coef₂, T₀]
    exact H3_struct_pt hc₂ hn_pos hm5 G U hUk d hd a b hab hspan hUa hUb
  have hw_nonneg : ∀ G : SimpleGraph (Fin n),
      0 ≤ ∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e := by
    intro G
    refine 𝓅                  fun e _ => ?_
    have := hq e
    split_ifs <;> linarith
  have h1_bound : ∀ p ∈ BadTriples,
      (∑ G : SimpleGraph (Fin n),
        (if Z1 p.1 p.2.1 p.2.2 G ≤
            c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) ≤
      𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by
    rintro ⟨A, B, S⟩ hp
    simp only [BadTriples, 𝒜                , 𝓚                 , 𝓆                      ] at hp
    rcases hp with ⟨⟨⟨_, hAcard⟩, ⟨_, hBcard⟩, ⟨_, hScard⟩⟩, hdisjAB, hdisjS, hgap⟩
    dsimp only [Z1, coef₁, q, p_vert]
    exact H3_bound1_pt hc₂ hC hc2C4 hn_pos hk_pos hm1 hm5 hm_pos hlogn_ge1 hlogn_pos
      hk_lb hm_lb hAcard hBcard hScard hdisjAB hdisjS hgap
  have h2_bound : ∀ p ∈ BadPairs,
      (∑ G : SimpleGraph (Fin n),
        (if Z2 p.1 p.2 G ≤ -T₀ then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) ≤
      𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by
    rintro ⟨A, B⟩ hp
    simp only [BadPairs, 𝒜                , 𝓚                 , 𝓆                      ] at hp
    rcases hp with ⟨⟨⟨_, hAcard⟩, ⟨_, hBcard⟩⟩, hdisjAB, hgap⟩
    dsimp only [Z2, coef₂, T₀, q, p_vert]
    exact H3_bound2_pt hc₂ hC hc2C4 rfl hn_gt_M6 hn1 hn_pos hk_pos hm_pos hlogn_ge1 hlogn_pos
      hk_lb hm_lb hAcard hBcard hdisjAB hgap
  have hBad_pt : ∀ G : SimpleGraph (Fin n),
      (if ∃ U : Finset (Fin n), U.card = k ∧
          (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
          (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
            m ≤ (U.filter (· ≤ a)).card ∧ m ≤ (U.filter (b ≤ ·)).card)
        then (1 : ℝ) else 0) *
      (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) ≤
      (∑ p ∈ BadTriples,
        (if Z1 p.1 p.2.1 p.2.2 G ≤
            c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) +
      (∑ p ∈ BadPairs,
        (if Z2 p.1 p.2 G ≤ -T₀ then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) := by
    intro G
    have hwG := hw_nonneg G
    by_cases hG : ∃ U : Finset (Fin n), U.card = k ∧
        (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
        (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
          m ≤ (U.filter (· ≤ a)).card ∧ m ≤ (U.filter (b ≤ ·)).card)
    · rw [if_pos hG, one_mul]
      have hnn1 : ∀ p' ∈ BadTriples, 0 ≤
          (if Z1 p'.1 p'.2.1 p'.2.2 G ≤
              c₂ * ((p'.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
            then (1 : ℝ) else 0) *
          (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
        fun p' _ => mul_nonneg (ite_nonneg zero_le_one le_rfl) hwG
      have hnn2 : ∀ p' ∈ BadPairs, 0 ≤
          (if Z2 p'.1 p'.2 G ≤ -T₀ then (1 : ℝ) else 0) *
          (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
        fun p' _ => mul_nonneg (ite_nonneg zero_le_one le_rfl) hwG
      rcases hstruct G hG with ⟨p, hp, hZ1⟩ | ⟨p, hp, hZ2⟩
      · have hle1 : (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) ≤
            ∑ p' ∈ BadTriples,
              (if Z1 p'.1 p'.2.1 p'.2.2 G ≤
                  c₂ * ((p'.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
                then (1 : ℝ) else 0) *
              (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) := by
          calc (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)
              = (if Z1 p.1 p.2.1 p.2.2 G ≤
                    c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
                  then (1 : ℝ) else 0) *
                (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) := by
                rw [if_pos hZ1, one_mul]
            _ ≤ ∑ p' ∈ BadTriples,
                  (if Z1 p'.1 p'.2.1 p'.2.2 G ≤
                      c₂ * ((p'.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
                    then (1 : ℝ) else 0) *
                  (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
                𝒿                    hnn1 hp
        have hle2 : 0 ≤ ∑ p' ∈ BadPairs,
            (if Z2 p'.1 p'.2 G ≤ -T₀ then (1 : ℝ) else 0) *
            (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
          𝓁                 hnn2
        linarith
      · have hle1 : 0 ≤ ∑ p' ∈ BadTriples,
            (if Z1 p'.1 p'.2.1 p'.2.2 G ≤
                c₂ * ((p'.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
              then (1 : ℝ) else 0) *
            (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
          𝓁                 hnn1
        have hle2 : (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) ≤
            ∑ p' ∈ BadPairs,
              (if Z2 p'.1 p'.2 G ≤ -T₀ then (1 : ℝ) else 0) *
              (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) := by
          calc (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)
              = (if Z2 p.1 p.2 G ≤ -T₀ then (1 : ℝ) else 0) *
                (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) := by
                rw [if_pos hZ2, one_mul]
            _ ≤ ∑ p' ∈ BadPairs,
                  (if Z2 p'.1 p'.2 G ≤ -T₀ then (1 : ℝ) else 0) *
                  (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e) :=
                𝒿                    hnn2 hp
        linarith
    · rw [if_neg hG, zero_mul]
      refine add_nonneg ?_ ?_
      · exact 𝓁                 fun p' _ => mul_nonneg (ite_nonneg (zero_le_one : (0 : ℝ) ≤ 1) le_rfl) hwG
      · exact 𝓁                 fun p' _ => mul_nonneg (ite_nonneg (zero_le_one : (0 : ℝ) ≤ 1) le_rfl) hwG
  have hTriples_card : (BadTriples.card : ℝ) ≤ (n : ℝ) ^ k := by
    have hsub : BadTriples.card ≤ ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard (k - 2 * m)).card :=
      𝓊                   (𝓓                    _ _)
    rw [𝓪                  , 𝓪                  ] at hsub
    have hmul : ((𝒞           : Finset (Fin n)).powersetCard m).card *
        (((𝒞           : Finset (Fin n)).powersetCard m).card *
        ((𝒞           : Finset (Fin n)).powersetCard (k - 2 * m)).card) ≤ n ^ k := by
      have h1 := card_powersetCard_le_pow n m hn1
      have h2 := card_powersetCard_le_pow n (k - 2 * m) hn1
      calc _ ≤ n ^ m * (n ^ m * n ^ (k - 2 * m)) := 𝓼              h1 (𝓼              h1 h2)
        _ = n ^ (m + (m + (k - 2 * m))) := by rw [← pow_add, ← pow_add]
        _ = n ^ k := by congr 1; omega
    exact_mod_cast hsub.trans hmul
  have hPairs_card : (BadPairs.card : ℝ) ≤ (n : ℝ) ^ k := by
    have hsub : BadPairs.card ≤ ((𝒞           : Finset (Fin n)).powersetCard m ×ˢ
        (𝒞           : Finset (Fin n)).powersetCard m).card :=
      𝓊                   (𝓓                    _ _)
    rw [𝓪                  ] at hsub
    have hmul : ((𝒞           : Finset (Fin n)).powersetCard m).card *
        ((𝒞           : Finset (Fin n)).powersetCard m).card ≤ n ^ k := by
      have h1 := card_powersetCard_le_pow n m hn1
      calc _ ≤ n ^ m * n ^ m := 𝓼              h1 h1
        _ = n ^ (m + m) := by rw [← pow_add]
        _ ≤ n ^ k := 𝓾                    hn1 (by omega)
    exact_mod_cast hsub.trans hmul
  have hnk_exp : (n : ℝ) ^ k = 𝒩        ((k : ℝ) * 𝒪        (n : ℝ)) := by
    rw [← 𝒶                 (n : ℝ) k, 𝓻                    hn_pos, mul_comm]
  have hsum_eq :
      (∑ G : SimpleGraph (Fin n),
        (if ∃ U : Finset (Fin n), U.card = k ∧
            (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
            (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
              k / (Nat.log 2 k + 1) ≤ (U.filter (· ≤ a)).card ∧
              k / (Nat.log 2 k + 1) ≤ (U.filter (b ≤ ·)).card)
          then (1 : ℝ) else 0) *
        (∏ e ∈ E,
          if G.Adj e.1 e.2
          then (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n))
          else 1 - (1 / 4 + (e.1 : ℝ) / (2 * n)) * (1 / 4 + (e.2 : ℝ) / (2 * n)))) =
      (∑ G : SimpleGraph (Fin n),
        (if ∃ U : Finset (Fin n), U.card = k ∧
            (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
            (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
              m ≤ (U.filter (· ≤ a)).card ∧ m ≤ (U.filter (b ≤ ·)).card)
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) := by
    refine 𝒰                rfl fun G _ => ?_
    congr 1
    rw [← 𝓉                    E]
  rw [hsum_eq]
  calc (∑ G : SimpleGraph (Fin n),
        (if ∃ U : Finset (Fin n), U.card = k ∧
            (∃ d : ℕ, ∀ u ∈ U, (U.filter (fun v => G.Adj u v)).card = d) ∧
            (∃ a b : Fin n, a < b ∧ c₂ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
              m ≤ (U.filter (· ≤ a)).card ∧ m ≤ (U.filter (b ≤ ·)).card)
          then (1 : ℝ) else 0) *
        (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e))
      ≤ (∑ p ∈ BadTriples, ∑ G : SimpleGraph (Fin n),
          (if Z1 p.1 p.2.1 p.2.2 G ≤
              c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
            then (1 : ℝ) else 0) *
          (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) +
        (∑ p ∈ BadPairs, ∑ G : SimpleGraph (Fin n),
          (if Z2 p.1 p.2 G ≤ -T₀ then (1 : ℝ) else 0) *
          (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) := by
        calc _ ≤ ∑ G : SimpleGraph (Fin n),
              ((∑ p ∈ BadTriples,
                  (if Z1 p.1 p.2.1 p.2.2 G ≤
                      c₂ * ((p.2.2.card : ℕ) : ℝ) * (m : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / (16 * (n : ℝ))
                    then (1 : ℝ) else 0) *
                  (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e)) +
                (∑ p ∈ BadPairs,
                  (if Z2 p.1 p.2 G ≤ -T₀ then (1 : ℝ) else 0) *
                  (∏ e : {p : Fin n × Fin n // p ∈ E}, if G.Adj e.1.1 e.1.2 then q e else 1 - q e))) :=
                𝒯                 fun G _ => hBad_pt G
          _ = _ := by
                rw [𝓀                     , 𝓏              , 𝓏               (s := 𝒞          ) (t := BadPairs)]
    _ ≤ (∑ _ ∈ BadTriples, 𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ))) +
          (∑ _ ∈ BadPairs, 𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ))) :=
        add_le_add (𝒯                 h1_bound) (𝒯                 h2_bound)
    _ = ((BadTriples.card : ℝ) + (BadPairs.card : ℝ)) * 𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by
        rw [𝒳               , 𝒳               , nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ (2 * (n : ℝ) ^ k) * 𝒩        (-4 * (k : ℝ) * 𝒪        (n : ℝ)) := by gcongr; linarith
    _ = 2 * 𝒩        (-3 * (k : ℝ) * 𝒪        (n : ℝ)) := by
        rw [hnk_exp, mul_assoc, ← 𝔙           ]; congr 2; ring
    _ ≤ 2 * 𝒩        (-3 * 𝒪        (n : ℝ)) := by
        gcongr
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
    _ = 2 / (n : ℝ) ^ 3 := by
        have h3 : -3 * 𝒪        (n : ℝ) = -(((3 : ℕ) : ℝ) * 𝒪        (n : ℝ)) := by push_cast; ring
        rw [h3, 𝕬           , 𝓵               , 𝕭            hn_pos, ← div_eq_mul_inv]
    _ < 1 / (2 * (n : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
        have hmul : 4 * (n : ℝ) ^ 2 < (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]

end E82H3

theorem OMA.solution : type_of% @Erdos82.erdos_82.variants.F_upper_bound :=
  OMA.R_Erdos82_erdos_82_variants_F_upper_bound_R1.main E82H1.proof E82H2.proof E82H3.proof
