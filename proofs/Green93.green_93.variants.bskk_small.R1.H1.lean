import OMAReductions.R_Green93_green_93_variants_bskk_small_R1
import Mathlib
open Algebra.IsAlgebraic renaming isAlgebraic → 𝔇
open Complex renaming norm_intCast → 𝔑,norm_natCast → ĉ
open Finset renaming univ → 𝒥,mem_filter → 𝒬,prod_congr → 𝒴,mem_univ → 𝒷,sum_const → 𝒸,sum_le_sum → 𝒻,sum_congr → 𝒽,card_univ → 𝒾,range → 𝓋,sum_filter_add_sum_filter_not → 𝓏,mem_range → 𝓓,mem_Icc → 𝓔,sum_eq_single → 𝓗,card_le_card → 𝓛,mul_sum → 𝓜,prod_pow → 𝓠,prod_pos → 𝓢,prod_eq_multiset_prod → 𝓣,Icc → 𝓨,sum_le_sum_of_subset_of_nonneg → 𝓩,prod_le_prod → 𝓭,Iio → 𝓯,subset_univ → 𝓰,prod_mul_distrib → 𝓲,prod_const → 𝓵,prod_pow_eq_pow_sum → 𝓾,mem_insert_of_mem → 𝔂,card_eq_sum_ones → 𝔅,sum_add_distrib → 𝔈,sum_mul → 𝔓,mem_coe → 𝔔,filter_subset → 𝔘,sum_coe_sort → 𝔚,prod_eq_zero → 𝔛,sum_eq_zero → 𝔢,prod_filter → 𝔣,mem_product → 𝔤,card_eq_sum_card_fiberwise → 𝔪,set_ncard_biUnion_le → 𝔴,filter_subset_filter → 𝔵,Ico → 𝔶,mem_Ico → 𝔸,sum_sub_distrib → 𝕏,mem_insert_self → 𝕐,card_filter_le → 𝕕,induction_on → 𝕞,prod_nonneg → 𝕡,sum_nonneg → 𝕥,sum_insert → 𝕦,mem_insert → 𝕧,card_range → 𝕨,sum_union → 𝕬,sum_boole → 𝕭,prod_comm → 𝕮,mem_sdiff → 𝕯,sum_nbij → 𝕲,mem_Iio → 𝕵,union_sdiff_of_subset → Ē,sup_lt_iff → ē,sum_subset → Ĕ,sum_sdiff_eq_sub → ĕ,sum_fiberwise_of_maps_to → Ė,single_le_sum → ė,prod_insert → Ę,prod_filter_mul_prod_filter_not → ę,prod_coe_sort → Ě,mem_union → ě,mem_powersetCard → Ĝ,mem_image → ĝ,inter_univ → Ğ,ext_iff → ğ,dvd_sum → Ġ,dvd_prod_of_mem → ġ,disjoint_sdiff → Ģ,disjoint_left → ģ,card_singleton → Ĥ,card_sdiff → ĥ,card_product → Ħ,card_powersetCard → ħ,card_insert_of_notMem → Ĩ,card_image_le → ĩ
open Fintype renaming card → 𝒦,card_fin → 𝒯,card_congr → 𝒳,card_coe → 𝒶,card_le_of_injective → 𝒿,card_fun → 𝓊,sum_equiv → 𝓿,equivFinOfCardEq → 𝔁,sum_option → 𝔞,card_prod → 𝔩,prod_prod_type → 𝕆,sum_prod_type → 𝕍,prod_sum_type → 𝕎,sum_sum_type → 𝕔,prod_sigma → 𝕜,card_sigma → 𝕝,sum_sigma → 𝕠,prod_option → Ă,ofFinite → ă,equivFin → Ą,card_sum → ą,card_subtype_compl → Ć,card_pi → ć,card_perm → Ĉ
open Function renaming Injective → 𝒢,comp_def → 𝓳,comp_apply → 𝔗
open Int renaming castRingHom → 𝒜,cast_injective → 𝓅,coe_castRingHom → 𝓒,cast_natCast → 𝔉,toNat_of_nonneg → 𝔨,cast_ne_zero → 𝔳,natCast_nonneg → 𝕰,natCast_natAbs → 𝕱,isUnit_iff → 𝕺,cast_zero → 𝕾,cast_abs → 𝖁
open Matrix renaming of → 𝕁,of_apply → ċ,mul_apply → Č,det_of_isLowerTriangular → č,det_mul → Ď,det_matrixOfPolynomials → ď,det_apply' → Đ,det → đ
open Multiset renaming mem_toFinset → 𝓉,map_map → 𝓚,mem_map → 𝔫,toFinset_card_of_nodup → 𝖙,toFinset_card_le → 𝖚,prod_map_pow → 𝖛,prod_map_nonneg → 𝖜,prod_add → 𝖝,one_le_prod_map → 𝖞,map_add → 𝖟,le_iff_subset → Ā
open Nat renaming totient → 𝒱,pow_le_pow_left → 𝒵,mul_le_mul → 𝒹,mul_le_mul_right → 𝓀,sqrt → 𝓂,mul_le_mul_left → 𝓆,choose → 𝓈,lt_succ_sqrt → 𝓌,pow_le_pow_right → 𝓍,cast_nonneg → 𝓐,div_add_mod → 𝓘,sqrt_le → 𝓪,cast_mul → 𝓮,cast_ofNat → 𝓷,choose_succ_succ → 𝓻,sub_add_cancel → 𝔀,cast_id → 𝔃,strong_induction_on → 𝔊,mul_comm → 𝔎,cast_one → 𝔏,cast_add → 𝔐,totient_mul → 𝔒,totient_prime_pow → 𝔙,le_ceil → 𝔜,ceil_lt_add_one → 𝔦,add_le_add_left → 𝔧,mod_lt → 𝔬,succ_pos → 𝔮,succ_le_of_lt → 𝔯,add_sub_of_le → 𝔰,succ_le_succ → 𝔱,mem_primesLE → 𝔲,prime_three → 𝔹,mul_lt_mul_of_pos_right → 𝕀,mul_lt_mul_of_pos_left → 𝕄,eq_of_mul_eq_mul_left → 𝕌,prime_two → 𝕒,cast_prod → 𝕓,primesLE → 𝕘,cast_pow → 𝕙,cast_pos → 𝕚,card_Icc → 𝕛,le_div_iff_mul_le → 𝕟,odd_mul → 𝕢,Coprime → 𝕣,choose_le_middle → 𝕤,succ_eq_add_one → 𝕫,succ_sub_one → 𝕶,totient_pos → 𝕷,even_or_odd → 𝕸,ceil → 𝕹,mul_assoc → 𝕼,le_of_dvd → 𝕽,cast_sum → 𝖀,div_pos → 𝖂
open Polynomial renaming cyclotomic → 𝒩,map_map → 𝓑,isCoprime_iff_aeval_ne_zero_of_isAlgClosed → 𝓸,C → 𝓹,mapRingHom → 𝔄,map_pow → 𝔖,natDegree_cyclotomic → 𝔟,map_X → 𝔡,map_comp → 𝕃,map_sub → 𝕊,prod_cyclotomic_eq_X_pow_sub_one → 𝖃,one_le_prod_max_one_norm_roots → 𝖄,modByMonic_eq_zero_iff_dvd → 𝖅,modByMonic_eq_self_iff → 𝖆,modByMonic_add_div → 𝖇,map_mul → 𝖈,map_id → 𝖉,map_frobenius_expand → 𝖊,map_dvd → 𝖋,map_C → 𝖌,mahlerMeasure_nonneg → 𝖍,mahlerMeasure_mul → 𝖎,mahlerMeasure_le_sum_norm_coeff → 𝖏,mahlerMeasure_eq_leadingCoeff_mul_prod_roots → 𝖐,expand_eq_comp_X_pow → 𝖑,eval_comp → 𝖒,degree_modByMonic_lt → 𝖓,cyclotomic_two → 𝖔,cyclotomic_one → 𝖕,coeff_zero → 𝖖,coeff_map → 𝖗,coe_mapRingHom → 𝖘
open Polynomial.SplittingField renaming instNormal → 𝓙
open Real renaming log → 𝒞,sqrt → 𝒪,log_le_log → 𝓁,log_pow → 𝓇,log_le_sub_one_of_pos → 𝓖,exp → 𝓧,log_pos → 𝓬,log_nonneg → 𝓱,sqrt_le_sqrt → 𝓶,sqrt_pos → 𝓺,log_mul → 𝓽,tendsto_log_atTop → 𝔍,log_prod → 𝔥,exp_log → 𝔭,exp_le_exp → 𝔷,isLittleO_log_id_atTop → 𝔾,sqrt_sq → 𝕖,norm_eq_abs → 𝕳,exp_nat_mul → 𝕴,sq_sqrt → 𝕻,tendsto_exp_neg_atTop_nhds_zero → į,sqrt_mul → İ,sqrt_le_left → ı,sqrt_eq_rpow → Ĳ,one_sub_inv_le_log_of_pos → ĳ,lt_pow_iff_log_lt → Ĵ,log_exp → ĵ,le_log_iff_exp_le → Ķ,isLittleO_pow_log_id_atTop → ķ,exp_pos → ĸ,exp_one_lt_three → Ĺ,exp_lt_exp → ĺ,exp_add → Ļ,dist_eq → ļ,circleAverage_mono_on_of_le_circle → Ľ
open Set renaming mem_toFinset → 𝒰,ncard_eq_toFinset_card' → 𝒲,ncard_le_ncard → 𝓃,mem_ofPred_eq → 𝓎,toFinite → 𝓥,ncard_union_le → 𝓦,InjOn → 𝓴,ncard_eq_toFinset_card → 𝕂


/-!
Reduction of `Green93.green_93.variants.bskk_small.R1.H1` (small-degree divisor bound
`1 <= deg g <= sqrt n` for random monic polynomials of degree `n` with coefficients in
`{0, ..., M}`, `1 <= M <= 33`, and nonzero constant term) to two decoupled, unconditionally true
Mahler-measure regimes for non-cyclotomic irreducible monic divisors of degree `2 <= deg q <= sqrt n`:

- `H1`: Breuillard-Varju (2019, *Acta Math.*, Proposition 38) small Mahler measure non-cyclotomic
  divisors (`M(q) <= 101 / 100`, where `log M(q) < 1 / 100 < tau / 10 = 1 / 20` for every uniform
  distribution on `{0, ..., M}` with `M >= 1`).
- `H2`: Bary-Soroker-Koukoulopoulos-Kozma (2023, *Invent. Math.* 233, Section 3) / Konyagin (1999)
  large Mahler measure small-degree non-cyclotomic divisors (`101 / 100 < M(q)` and
  `2 <= deg q <= sqrt n`).

In `main` and the private lemmas below, we prove completely from scratch in Lean 4:
1. Exact constant-term identity and exact denominator sample-space cardinality
   `|{a : Fin n -> Fin (M + 1) | (monicPoly a).coeff 0 != 0}| = M * (M + 1)^(n - 1)` for `n >= 1`,
   plus positivity at positive integers (`eval c >= 1` for `c >= 1`, ruling out `X - 1 = Phi_1`).
2. Irreducible monic factor extraction in `Z[X]` preserving `1 <= deg q <= deg g`.
3. Complete elimination of all linear non-cyclotomic divisors (`deg q = 1`, `q != X + 1`) via a
   modular quotient injection into `Fin n -> Fin (M / 2 + 1)`, proving an exponential bound
   `<= M * (2 / 3)^n * (M + 1)^n`.
4. Complete elimination of all cyclotomic divisors `Phi_m | monicPoly a` (`1 <= m`, `phi(m)^2 <= n`)
   via the elementary totient inequality `2 * m^2 <= 9 * phi(m)^3`, the uniform slice
   anti-concentration bound `p_max(L, M) <= 4 / sqrt L` (central binomial induction, parity-pair
   splitting for even `M + 1`, and integer second-moment Chebyshev bound plus conditioning for odd
   `M + 1`), monic polynomial remainder fiber decomposition modulo `Phi_m`, and an explicit
   asymptotic union bound over `2 <= m <= 31` and `32 <= m < 6 * u^6` (`u^8 <= n < (u + 1)^8`).
5. Assembly of the four-part union bound (`linear + cyclotomic + H1 + H2 <= epsilon`).
-/

namespace OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1

open Polynomial

/- Breuillard-Varju (2019, Acta Math., Prop. 38): vanishing probability of having a non-cyclotomic
irreducible monic divisor of degree 2 <= deg q <= sqrt n and small Mahler measure M(q) <= 101/100. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → M ≤ 33 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (({a : Fin n → Fin (M + 1) |
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 2 ≤ q.natDegree ∧ q.natDegree ^ 2 ≤ n ∧
          (∀ m : ℕ, 1 ≤ m → q ≠ 𝒩                     m ℤ) ∧
          (((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod ≤
            (101 : ℝ) / 100) ∧
          q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
      ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ))

/- BSKK23 (Invent. Math. 2023, Section 3) / Konyagin (1999): vanishing probability of having a
non-cyclotomic irreducible monic divisor of degree 2 <= deg q <= sqrt n and Mahler measure
M(q) > 101/100. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → M ≤ 33 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (({a : Fin n → Fin (M + 1) |
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 2 ≤ q.natDegree ∧ q.natDegree ^ 2 ≤ n ∧
          (∀ m : ℕ, 1 ≤ m → q ≠ 𝒩                     m ℤ) ∧
          ((101 : ℝ) / 100 <
            ((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod) ∧
          q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
      ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ))

section

/- ### Part 1: Basic properties of `Green93.monicPoly` and exact sample-space cardinality -/

private lemma monicPoly_coeff_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    (Green93.monicPoly a).coeff 0 = (a ⟨0, by omega⟩ : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  rw [𝓗                    (⟨0, by omega⟩ : Fin n)]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg]
    intro h0
    exact hj (Fin.ext h0.symm)
  · intro h
    exact False.elim (h (𝒷               _))

private lemma card_nonzero_constTerm (M n : ℕ) (hn : 1 ≤ n) :
    {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0}.ncard = M * (M + 1) ^ (n - 1) := by
  let S : Set (Fin n → Fin (M + 1)) :=
    {a : Fin n → Fin (M + 1) | (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0}
  have heq_mem : ∀ a : Fin n → Fin (M + 1), a ∈ S ↔ (a ⟨0, by omega⟩).1 ≠ 0 := by
    intro a
    dsimp only [S]
    rw [𝓎                , monicPoly_coeff_zero hn]
    exact Int.natCast_ne_zero
  let e : S ≃ Fin M × (Fin (n - 1) → Fin (M + 1)) :=
    { toFun := fun ⟨a, ha⟩ =>
        have hpos : 1 ≤ (a ⟨0, by omega⟩).1 := by
          have hne := (heq_mem a).mp ha
          omega
        (⟨(a ⟨0, by omega⟩).1 - 1, by have := (a ⟨0, by omega⟩).2; omega⟩,
         fun i => a ⟨i.1 + 1, by have := i.2; omega⟩)
      invFun := fun ⟨x, b⟩ =>
        ⟨fun j => if h0 : j.1 = 0 then ⟨x.1 + 1, by have := x.2; omega⟩
                  else b ⟨j.1 - 1, by have := j.2; omega⟩,
         (heq_mem _).mpr (by simp)⟩
      left_inv := by
        rintro ⟨a, ha⟩
        apply Subtype.ext
        ext j
        dsimp only
        by_cases h0 : j.1 = 0
        · rw [dif_pos h0]
          dsimp only
          have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          have hne := (heq_mem a).mp ha
          rw [hj]
          omega
        · rw [dif_neg h0]
          have hidx : (⟨j.1 - 1 + 1, by have := j.2; omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hidx]
      right_inv := by
        rintro ⟨x, b⟩
        ext
        · simp
        · simp }
  rw [𝒲                          ]
  have hcard : S.toFinset.card = 𝒦            S := by
    rw [← 𝒶               ]
    refine 𝒳                  ?_
    exact
      { toFun := fun ⟨a, ha⟩ => ⟨a, 𝒰.mp                ha⟩
        invFun := fun ⟨a, ha⟩ => ⟨a, 𝒰.mpr                ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, 𝒳                  e, 𝔩                , 𝓊               ,
    𝒯               , 𝒯               , 𝒯               ]

private lemma monicPoly_eval_pos {n : ℕ} (a : Fin n → ℕ) {c : ℤ} (hc : 1 ≤ c) :
    1 ≤ (Green93.monicPoly a).eval c := by
  unfold Green93.monicPoly
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  have hpow : (1 : ℤ) ≤ c ^ n := one_le_pow₀ hc
  have hsum : (0 : ℤ) ≤ ∑ j : Fin n, (a j : ℤ) * c ^ j.1 := by
    refine 𝕥                 fun j _ => ?_
    have hc0 : (0 : ℤ) ≤ c := by omega
    exact mul_nonneg (𝕰                  _) (pow_nonneg hc0 _)
  linarith

private lemma X_sub_C_not_dvd_monicPoly {n : ℕ} (a : Fin n → ℕ) {c : ℤ} (hc : 1 ≤ c) :
    ¬ (X - C c ∣ Green93.monicPoly a) := by
  intro hdvd
  have hev : (Green93.monicPoly a).eval c = 0 := by
    obtain ⟨h, hh⟩ := hdvd
    rw [hh, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hpos := monicPoly_eval_pos a hc
  omega

private lemma cyclotomic_one_not_dvd_monicPoly {n : ℕ} (a : Fin n → ℕ) :
    ¬ (𝒩                     1 ℤ ∣ Green93.monicPoly a) := by
  rw [𝖕                        , ← map_one C]
  exact X_sub_C_not_dvd_monicPoly a le_rfl

private lemma ncard_biUnion_finset_le {α β : Type*} [Finite α] (s : Finset β) (f : β → Set α) :
    (⋃ b ∈ s, f b).ncard ≤ ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using 𝕞                   with
  | empty =>
    simp
  | insert b t hbt ih =>
    rw [𝕦                 hbt]
    have hunion : (⋃ x ∈ insert b t, f x) = f b ∪ ⋃ x ∈ t, f x := by
      ext y
      simp
    rw [hunion]
    exact (𝓦                  _ _).trans (𝔧                   ih _)

private lemma pow_le_two_mul_denom {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    ((M + 1) ^ n : ℝ) ≤ 2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
  have hnat : (M + 1) ^ n ≤ 2 * (M * (M + 1) ^ (n - 1)) := by
    have hsplit : (M + 1) ^ n = (M + 1) * (M + 1) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    rw [hsplit]
    have hM2 : M + 1 ≤ 2 * M := by omega
    calc (M + 1) * (M + 1) ^ (n - 1)
        ≤ (2 * M) * (M + 1) ^ (n - 1) := 𝓀                    _ hM2
      _ = 2 * (M * (M + 1) ^ (n - 1)) := by ring
  exact_mod_cast hnat

/- ### Part 2: Irreducible monic factor extraction in `ℤ[X]` -/

private lemma exists_irreducible_monic_dvd_aux :
    ∀ d : ℕ, ∀ g : ℤ[X], g.Monic → 1 ≤ g.natDegree → g.natDegree ≤ d →
      ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ g.natDegree ∧ q ∣ g := by
  intro d
  induction d with
  | zero =>
    intro g _ h1 h0
    omega
  | succ d ih =>
    intro g hg h1 hd
    by_cases hirr : Irreducible g
    · exact ⟨g, hg, hirr, h1, le_rfl, dvd_rfl⟩
    · have hnu : ¬ IsUnit g := by
        rw [hg.isUnit_iff]
        intro h1g
        rw [h1g, natDegree_one] at h1
        omega
      have hfac : ∃ u v : ℤ[X], g = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
        rw [irreducible_iff] at hirr
        push Not at hirr
        exact hirr hnu
      obtain ⟨u, v, huv, hnu_u, hnu_v⟩ := hfac
      have hg0 : g ≠ 0 := hg.ne_zero
      have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hg0 huv
      have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hg0 huv
      have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← huv, hg.leadingCoeff]
      have hu_unit : IsUnit u.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨v.leadingCoeff, hlc⟩
      have hv_unit : IsUnit v.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨u.leadingCoeff, mul_comm u.leadingCoeff v.leadingCoeff ▸ hlc⟩
      have hu_sq : u.leadingCoeff * u.leadingCoeff = 1 := by
        rcases 𝕺.mp              hu_unit with h | h <;> simp [h]
      have hv_sq : v.leadingCoeff * v.leadingCoeff = 1 := by
        rcases 𝕺.mp              hv_unit with h | h <;> simp [h]
      let u' : ℤ[X] := C u.leadingCoeff * u
      let v' : ℤ[X] := C v.leadingCoeff * v
      have hu'_monic : u'.Monic := by
        dsimp only [u']
        rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, hu_sq]
      have hv'_monic : v'.Monic := by
        dsimp only [v']
        rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, hv_sq]
      have hmul' : g = u' * v' := by
        dsimp only [u', v']
        calc g = u * v := huv
          _ = C 1 * (u * v) := by simp
          _ = C (u.leadingCoeff * v.leadingCoeff) * (u * v) := by rw [hlc]
          _ = (C u.leadingCoeff * u) * (C v.leadingCoeff * v) := by rw [map_mul]; ring
      have hu'_deg1 : 1 ≤ u'.natDegree := by
        by_contra h0
        have hdeg0 : u'.natDegree = 0 := by omega
        have hu'1 : u' = 1 := by
          rw [eq_C_of_natDegree_eq_zero hdeg0]
          have hcoeff : u'.coeff 0 = 1 := by
            have := hu'_monic.leadingCoeff
            rw [leadingCoeff, hdeg0] at this
            exact this
          rw [hcoeff, map_one]
        exact hnu_u (isUnit_iff_exists_inv.mpr ⟨C u.leadingCoeff, by rw [mul_comm]; exact hu'1⟩)
      have hv'_deg1 : 1 ≤ v'.natDegree := by
        by_contra h0
        have hdeg0 : v'.natDegree = 0 := by omega
        have hv'1 : v' = 1 := by
          rw [eq_C_of_natDegree_eq_zero hdeg0]
          have hcoeff : v'.coeff 0 = 1 := by
            have := hv'_monic.leadingCoeff
            rw [leadingCoeff, hdeg0] at this
            exact this
          rw [hcoeff, map_one]
        exact hnu_v (isUnit_iff_exists_inv.mpr ⟨C v.leadingCoeff, by rw [mul_comm]; exact hv'1⟩)
      have hdeg_add : g.natDegree = u'.natDegree + v'.natDegree := by
        rw [hmul', natDegree_mul hu'_monic.ne_zero hv'_monic.ne_zero]
      have hu'_led : u'.natDegree ≤ d := by omega
      obtain ⟨q, hq_m, hq_i, hq_1, hq_le, hq_dvd⟩ := ih u' hu'_monic hu'_deg1 hu'_led
      exact ⟨q, hq_m, hq_i, hq_1, by omega, dvd_trans hq_dvd ⟨v', hmul'⟩⟩

private lemma exists_irreducible_monic_dvd (g : ℤ[X]) (hg : g.Monic) (h1 : 1 ≤ g.natDegree) :
    ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ g.natDegree ∧ q ∣ g :=
  exists_irreducible_monic_dvd_aux g.natDegree g hg h1 le_rfl

/- ### Part 3: Complete elimination of all linear non-cyclotomic divisors -/

private lemma monic_natDegree_one_eq_X_add_C (q : ℤ[X]) (hq : q.Monic) (hdeg : q.natDegree = 1) :
    q = X + C (q.coeff 0) := by
  have hdle : q.degree ≤ 1 := by
    calc q.degree ≤ (q.natDegree : WithBot ℕ) := degree_le_natDegree
      _ = 1 := by rw [hdeg]; rfl
  have heq := eq_X_add_C_of_degree_le_one hdle
  have hcoeff1 : q.coeff 1 = 1 := by
    have := hq.leadingCoeff
    rw [leadingCoeff, hdeg] at this
    exact this
  rw [hcoeff1, map_one, one_mul] at heq
  exact heq

private lemma linear_neg_eval_card_le (M n k : ℕ) (hk : 2 ≤ k) :
    {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0}.ncard ≤ (M / 2 + 1) ^ n := by
  let S : Set (Fin n → Fin (M + 1)) :=
    {a : Fin n → Fin (M + 1) | (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0}
  let φ : S → (Fin n → Fin (M / 2 + 1)) := fun ⟨a, _⟩ j =>
    ⟨(a j).1 / k, by
      have h1 : (a j).1 ≤ M := by have := (a j).2; omega
      have h2 : (a j).1 / k ≤ M / k := Nat.div_le_div_right h1
      have h3 : M / k ≤ M / 2 := Nat.div_le_div_left hk (by omega)
      omega⟩
  have hinj : 𝒢                  φ := by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ hφ
    apply Subtype.ext
    have hcoord : ∀ m : ℕ, ∀ (hm : m < n), a ⟨m, hm⟩ = a' ⟨m, hm⟩ := by
      intro m
      induction m using 𝔊                       with
      | _ m ih =>
        intro hm
        have hsum_zero : ∑ j : Fin n, (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ j.1 = 0 := by
          have ha0 : (-(k : ℤ)) ^ n + ∑ j : Fin n, ((a j).1 : ℤ) * (-(k : ℤ)) ^ j.1 = 0 := by
            have ha_ev : (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0 := ha
            unfold Green93.monicPoly at ha_ev
            simpa [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using ha_ev
          have ha'0 : (-(k : ℤ)) ^ n + ∑ j : Fin n, ((a' j).1 : ℤ) * (-(k : ℤ)) ^ j.1 = 0 := by
            have ha'_ev : (Green93.monicPoly fun j ↦ (a' j : ℕ)).eval (-(k : ℤ)) = 0 := ha'
            unfold Green93.monicPoly at ha'_ev
            simpa [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] using ha'_ev
          have hsub : (∑ j : Fin n, ((a j).1 : ℤ) * (-(k : ℤ)) ^ j.1) -
              (∑ j : Fin n, ((a' j).1 : ℤ) * (-(k : ℤ)) ^ j.1) = 0 := by linarith
          rw [← 𝕏                     ] at hsub
          convert hsub using 2 with j
          ring
        let jm : Fin n := ⟨m, hm⟩
        have hsplit : ∑ j : Fin n, (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ j.1 =
            ((((a jm).1 : ℤ) - ((a' jm).1 : ℤ)) +
              (-(k : ℤ)) * ∑ j ∈ 𝒥.filter           (fun j : Fin n => m < j.1),
                (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ (j.1 - (m + 1))) *
              (-(k : ℤ)) ^ m := by
          have hge : ∑ j : Fin n, (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ j.1 =
              ∑ j ∈ 𝒥.filter           (fun j : Fin n => m ≤ j.1),
                (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ j.1 := by
            symm
            refine Ĕ                 (𝔘                    _ _) fun j _ hj => ?_
            have hlt : j.1 < m := by
              simp only [𝒬                , 𝒷              , true_and] at hj
              omega
            have heq := ih j.1 hlt j.2
            have hj_eq : (⟨j.1, j.2⟩ : Fin n) = j := Fin.eta j j.2
            rw [hj_eq] at heq
            rw [heq, sub_self, zero_mul]
          rw [hge]
          have hpart : 𝒥.filter           (fun j : Fin n => m ≤ j.1) =
              insert jm (𝒥.filter           (fun j : Fin n => m < j.1)) := by
            ext j
            simp only [𝒬                , 𝒷              , true_and, 𝕧                , Fin.ext_iff, jm]
            omega
          have hnot : jm ∉ 𝒥.filter           (fun j : Fin n => m < j.1) := by
            simp [jm]
          rw [hpart, 𝕦                 hnot, add_mul, 𝓜             , 𝔓             ]
          congr 1
          refine 𝒽                rfl fun j hj => ?_
          have hgt : m < j.1 := (𝒬.mp                 hj).2
          have hexp : j.1 = (j.1 - (m + 1)) + 1 + m := by omega
          conv_lhs => rw [hexp]
          rw [pow_add, pow_add, pow_one]
          ring
        rw [hsplit] at hsum_zero
        have hpow_ne : (-(k : ℤ)) ^ m ≠ 0 := pow_ne_zero m (by omega)
        have hfac0 : (((a jm).1 : ℤ) - ((a' jm).1 : ℤ)) +
            (-(k : ℤ)) * ∑ j ∈ 𝒥.filter           (fun j : Fin n => m < j.1),
              (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ (j.1 - (m + 1)) = 0 :=
          (mul_eq_zero.mp hsum_zero).resolve_right hpow_ne
        have hdvd : (k : ℤ) ∣ ((a jm).1 : ℤ) - ((a' jm).1 : ℤ) := by
          refine ⟨∑ j ∈ 𝒥.filter           (fun j : Fin n => m < j.1),
            (((a j).1 : ℤ) - ((a' j).1 : ℤ)) * (-(k : ℤ)) ^ (j.1 - (m + 1)), ?_⟩
          linarith
        have hq_eq : (a jm).1 / k = (a' jm).1 / k := by
          have := congrArg (fun f => (f jm).1) hφ
          exact this
        have hrem_eq : (a jm).1 % k = (a' jm).1 % k := by
          have hda := 𝓘               (a jm).1 k
          have hda' := 𝓘               (a' jm).1 k
          have hma : (a jm).1 % k < k := 𝔬          _ (by omega)
          have hma' : (a' jm).1 % k < k := 𝔬          _ (by omega)
          obtain ⟨t, ht⟩ := hdvd
          have hdiff : (((a jm).1 % k : ℕ) : ℤ) - (((a' jm).1 % k : ℕ) : ℤ) = (k : ℤ) * t := by
            have h1 : ((a jm).1 : ℤ) = (k : ℤ) * (((a jm).1 / k : ℕ) : ℤ) + (((a jm).1 % k : ℕ) : ℤ) := by
              exact_mod_cast hda.symm
            have h2 : ((a' jm).1 : ℤ) = (k : ℤ) * (((a' jm).1 / k : ℕ) : ℤ) + (((a' jm).1 % k : ℕ) : ℤ) := by
              exact_mod_cast hda'.symm
            rw [hq_eq] at h1
            linarith
          have hmaZ : (((a jm).1 % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hma
          have hma'Z : (((a' jm).1 % k : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hma'
          have ht0 : t = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          rw [ht0, mul_zero] at hdiff
          omega
        apply Fin.ext
        change (a jm).1 = (a' jm).1
        have hda := 𝓘               (a jm).1 k
        have hda' := 𝓘               (a' jm).1 k
        rw [hq_eq, hrem_eq] at hda
        omega
    ext j
    have := hcoord j.1 j.2
    exact congrArg Fin.val this
  rw [𝒲                          ]
  have hcard : S.toFinset.card = 𝒦            S := by
    rw [← 𝒶               ]
    refine 𝒳                  ?_
    exact
      { toFun := fun ⟨a, ha⟩ => ⟨a, 𝒰.mp                ha⟩
        invFun := fun ⟨a, ha⟩ => ⟨a, 𝒰.mpr                ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard]
  calc 𝒦            S ≤ 𝒦            (Fin n → Fin (M / 2 + 1)) := 𝒿                            φ hinj
    _ = (M / 2 + 1) ^ n := by rw [𝓊               , 𝒯               , 𝒯               ]

private lemma linear_noncyc_divisors_small (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ q : ℤ[X], q.Monic ∧ q.natDegree = 1 ∧ q ≠ 𝒩                     2 ℤ ∧
            q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
        ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) := by
  have htend : Filter.Tendsto (fun n : ℕ => (2 * (M : ℝ)) * ((2 : ℝ) / 3) ^ n) Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)
    simpa using hpow.const_mul (2 * (M : ℝ))
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨max 1 n₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnn₁ : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hsub : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ q : ℤ[X], q.Monic ∧ q.natDegree = 1 ∧ q ≠ 𝒩                     2 ℤ ∧
        q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)} ⊆
      ⋃ k ∈ 𝓨          2 M,
        {a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0} := by
    intro a ⟨ha0, q, hq_m, hq_deg, hq_ne2, hq_dvd⟩
    have hq_eq : q = X + C (q.coeff 0) := monic_natDegree_one_eq_X_add_C q hq_m hq_deg
    have hc_ne0 : q.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨h, hh⟩ := hq_dvd
      have hc0 : (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 = q.coeff 0 * h.coeff 0 := by
        rw [hh, mul_coeff_zero]
      rw [h0, zero_mul] at hc0
      exact ha0 hc0
    have hc_pos : 0 < q.coeff 0 := by
      by_contra hle
      have hneg : 1 ≤ -(q.coeff 0) := by omega
      have hq_sub : q = X - C (-(q.coeff 0)) := by
        rw [map_neg, sub_neg_eq_add]
        exact hq_eq
      rw [hq_sub] at hq_dvd
      exact X_sub_C_not_dvd_monicPoly _ hneg hq_dvd
    have hc_ne1 : q.coeff 0 ≠ 1 := by
      intro h1
      rw [h1, map_one] at hq_eq
      exact hq_ne2 (by rw [hq_eq, 𝖔                        ])
    have hc_ge2 : 2 ≤ q.coeff 0 := by omega
    let k : ℕ := (q.coeff 0).toNat
    have hk_eq : (k : ℤ) = q.coeff 0 := 𝔨                   (by omega)
    have hk_ge2 : 2 ≤ k := by omega
    have hk_leM : k ≤ M := by
      obtain ⟨h, hh⟩ := hq_dvd
      have hc0 : (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 = (k : ℤ) * h.coeff 0 := by
        rw [hh, mul_coeff_zero, hk_eq]
      rw [monicPoly_coeff_zero hn1] at hc0
      have hdvd_nat : k ∣ (a ⟨0, by omega⟩).1 := by
        have hpos_a0 : 0 < ((a ⟨0, by omega⟩).1 : ℤ) := by
          have hne := ha0
          rw [monicPoly_coeff_zero hn1] at hne
          omega
        have hh_pos : 0 < h.coeff 0 := by nlinarith
        refine ⟨(h.coeff 0).toNat, ?_⟩
        have h1 : ((h.coeff 0).toNat : ℤ) = h.coeff 0 := 𝔨                   (by omega)
        rw [← h1] at hc0
        exact_mod_cast hc0
      have hpos_a : 0 < (a ⟨0, by omega⟩).1 := by
        have hne := ha0
        rw [monicPoly_coeff_zero hn1] at hne
        omega
      have hle_a := 𝕽             hpos_a hdvd_nat
      have hlt_M := (a ⟨0, by omega⟩).2
      omega
    refine Set.mem_iUnion₂.mpr ⟨k, 𝓔.mpr              ⟨hk_ge2, hk_leM⟩, ?_⟩
    obtain ⟨h, hh⟩ := hq_dvd
    rw [𝓎                , hh, eval_mul, hq_eq, ← hk_eq, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul]
  have hncard_nat : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ q : ℤ[X], q.Monic ∧ q.natDegree = 1 ∧ q ≠ 𝒩                     2 ℤ ∧
        q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard ≤ M * (M / 2 + 1) ^ n := by
    calc _ ≤ (⋃ k ∈ 𝓨          2 M,
          {a : Fin n → Fin (M + 1) |
            (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0}).ncard :=
          𝓃                  hsub (𝓥            _)
      _ ≤ ∑ k ∈ 𝓨          2 M,
          {a : Fin n → Fin (M + 1) |
            (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0}.ncard :=
          ncard_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ 𝓨          2 M, (M / 2 + 1) ^ n :=
          𝒻                 fun k hk => linear_neg_eval_card_le M n k (𝓔.mp              hk).1
      _ = (𝓨          2 M).card * (M / 2 + 1) ^ n := by rw [𝒸               , smul_eq_mul]
      _ ≤ M * (M / 2 + 1) ^ n := by
          refine 𝓀                    _ ?_
          rw [𝕛           ]
          omega
  have hratio : ((M / 2 + 1 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    have hnat : 3 * (M / 2 + 1) ≤ 2 * (M + 1) := by omega
    have hreal : (3 : ℝ) * ((M / 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : (((M / 2 + 1 : ℕ) : ℝ)) ^ n ≤ ((2 : ℝ) / 3) ^ n * ((M + 1 : ℕ) : ℝ) ^ n := by
    calc (((M / 2 + 1 : ℕ) : ℝ)) ^ n
        ≤ ((2 / 3 : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hratio n
      _ = ((2 : ℝ) / 3) ^ n * ((M + 1 : ℕ) : ℝ) ^ n := mul_pow _ _ n
  have hsmall : (2 * (M : ℝ)) * ((2 : ℝ) / 3) ^ n ≤ ε := by
    have hdist := hn₁ n hnn₁
    rw [ļ           , sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact le_of_lt hdist
  have hden := pow_le_two_mul_denom hM hn1
  calc (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ q : ℤ[X], q.Monic ∧ q.natDegree = 1 ∧ q ≠ 𝒩                     2 ℤ ∧
            q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ))
      ≤ ((M * (M / 2 + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hncard_nat
    _ = (M : ℝ) * (((M / 2 + 1 : ℕ) : ℝ)) ^ n := by push_cast; rfl
    _ ≤ (M : ℝ) * (((2 : ℝ) / 3) ^ n * ((M + 1 : ℕ) : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (M : ℝ) * (((2 : ℝ) / 3) ^ n * (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        simpa [𝔐           , 𝔏           ] using hden
    _ = ((2 * (M : ℝ)) * ((2 : ℝ) / 3) ^ n) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by ring
    _ ≤ ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)

/- ### Part 4: Complete elimination of all cyclotomic divisors up to degree `sqrt n` -/

private lemma strip_prime (p : ℕ) (hp : p.Prime) :
    ∀ r : ℕ, 1 ≤ r → ∃ k r' : ℕ, 1 ≤ r' ∧ ¬ p ∣ r' ∧ r = p ^ k * r' := by
  intro r
  induction r using 𝔊                       with
  | _ r ih =>
    intro hr
    by_cases hdvd : p ∣ r
    · have hlt : r / p < r := Nat.div_lt_self (by omega) hp.one_lt
      have hpos : 1 ≤ r / p := 𝖂           (𝕽             (by omega) hdvd) hp.pos
      obtain ⟨k, r', hr', hndvd, heq⟩ := ih (r / p) hlt hpos
      refine ⟨k + 1, r', hr', hndvd, ?_⟩
      have hmul : r = p * (r / p) := (Nat.mul_div_cancel' hdvd).symm
      rw [hmul, heq, pow_succ]
      ring
    · exact ⟨0, r, hr, hdvd, by simp⟩

private lemma prime_pow_sq_le_totient_cube {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    (p ^ k) ^ 2 ≤ (𝒱           (p ^ k)) ^ 3 := by
  rw [𝔙                     hp (by omega)]
  have h1 : p ^ 2 ≤ (p - 1) ^ 3 := by
    have hZ : ((p : ℤ)) ^ 2 ≤ ((p : ℤ) - 1) ^ 3 := by nlinarith
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [← hcast] at hZ
    exact_mod_cast hZ
  have h2 : p ^ (2 * k - 2) ≤ p ^ (3 * (k - 1)) :=
    𝓍                    hp.pos (by omega)
  have hlhs : (p ^ k) ^ 2 = p ^ (2 * k - 2) * p ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hrhs : (p ^ (k - 1) * (p - 1)) ^ 3 = p ^ (3 * (k - 1)) * (p - 1) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm (k - 1) 3]
  rw [hlhs, hrhs]
  exact 𝒹              h2 h1

private lemma coprime_two_three_sq_le_totient_cube :
    ∀ r : ℕ, 1 ≤ r → ¬ 2 ∣ r → ¬ 3 ∣ r → r ^ 2 ≤ (𝒱           r) ^ 3 := by
  intro r
  induction r using 𝔊                       with
  | _ r ih =>
    intro hr h2 h3
    by_cases hr1 : r = 1
    · subst hr1; simp
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpdvd : p ∣ r := Nat.minFac_dvd r
      have hp5 : 5 ≤ p := by
        have h2p : p ≠ 2 := by intro h; rw [h] at hpdvd; exact h2 hpdvd
        have h3p : p ≠ 3 := by intro h; rw [h] at hpdvd; exact h3 hpdvd
        have h4p : p ≠ 4 := by intro h; rw [h] at hp; exact (by norm_num : ¬ Nat.Prime 4) hp
        have hge2 := hp.two_le
        omega
      obtain ⟨k, r', hr', hndvd, heq⟩ := strip_prime p hp r hr
      have hk : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', pow_zero, one_mul] at heq
        rw [heq] at hpdvd
        exact hndvd hpdvd
      have hcop : 𝕣           (p ^ k) r' := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hr'lt : r' < r := by
        have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc r' = 1 * r' := (one_mul _).symm
          _ < p ^ k * r' := 𝕀                           hpk (by omega)
          _ = r := heq.symm
      have hr'2 : ¬ 2 ∣ r' := fun hd => h2 (dvd_trans hd ⟨p ^ k, by rw [heq, mul_comm]⟩)
      have hr'3 : ¬ 3 ∣ r' := fun hd => h3 (dvd_trans hd ⟨p ^ k, by rw [heq, mul_comm]⟩)
      have hih := ih r' hr'lt hr' hr'2 hr'3
      have hpk := prime_pow_sq_le_totient_cube hp hp5 hk
      rw [heq, mul_pow, 𝔒               hcop, mul_pow]
      exact 𝒹              hpk hih

private lemma two_mul_sq_le_nine_mul_totient_cube (m : ℕ) (hm : 1 ≤ m) :
    2 * m ^ 2 ≤ 9 * (𝒱           m) ^ 3 := by
  obtain ⟨a, m₁, hm₁, hndvd2, hm_eq⟩ := strip_prime 2 𝕒             m hm
  obtain ⟨b, r, hr, hndvd3, hm₁_eq⟩ := strip_prime 3 𝔹               m₁ hm₁
  have hr2 : ¬ 2 ∣ r := fun hd => hndvd2 (dvd_trans hd ⟨3 ^ b, by rw [hm₁_eq, mul_comm]⟩)
  have h2a : (2 ^ a) ^ 2 ≤ 4 * (𝒱           (2 ^ a)) ^ 3 := by
    cases a with
    | zero => norm_num
    | succ a' =>
      rw [𝔙                     𝕒             (𝔮            a'), 𝕶               ]
      simp only [show 2 - 1 = 1 from rfl, mul_one]
      have hlhs : (2 ^ (a' + 1)) ^ 2 = 4 * 2 ^ (2 * a') := by
        rw [← pow_mul, show (a' + 1) * 2 = 2 * a' + 2 by omega, pow_add]
        ring
      have hrhs : 4 * (2 ^ a') ^ 3 = 4 * 2 ^ (3 * a') := by
        rw [← pow_mul, mul_comm a' 3]
      rw [hlhs, hrhs]
      exact 𝓆                   4 (𝓍                    (by omega) (by omega))
  have h3b : 8 * (3 ^ b) ^ 2 ≤ 9 * (𝒱           (3 ^ b)) ^ 3 := by
    cases b with
    | zero => norm_num
    | succ b' =>
      rw [𝔙                     𝔹               (𝔮            b'), 𝕶               ]
      simp only [show 3 - 1 = 2 from rfl]
      have hlhs : 8 * (3 ^ (b' + 1)) ^ 2 = 72 * 3 ^ (2 * b') := by
        rw [← pow_mul, show (b' + 1) * 2 = 2 * b' + 2 by omega, pow_add]
        ring
      have hrhs : 9 * (3 ^ b' * 2) ^ 3 = 72 * 3 ^ (3 * b') := by
        rw [mul_pow, ← pow_mul, mul_comm b' 3]
        ring
      rw [hlhs, hrhs]
      exact 𝓆                   72 (𝓍                    (by omega) (by omega))
  have hr_le := coprime_two_three_sq_le_totient_cube r hr hr2 hndvd3
  have hcop2 : 𝕣           (2 ^ a) m₁ := (𝕒.coprime_iff_not_dvd.mpr             hndvd2).pow_left a
  have hcop3 : 𝕣           (3 ^ b) r := (𝔹.coprime_iff_not_dvd.mpr               hndvd3).pow_left b
  have htot : 𝒱           m = 𝒱           (2 ^ a) * 𝒱           (3 ^ b) * 𝒱           r := by
    rw [hm_eq, 𝔒               hcop2, hm₁_eq, 𝔒               hcop3, mul_assoc]
  have hmul8 : 8 * m ^ 2 ≤ 36 * (𝒱           m) ^ 3 := by
    calc 8 * m ^ 2 = (2 ^ a) ^ 2 * (8 * (3 ^ b) ^ 2) * r ^ 2 := by
          rw [hm_eq, hm₁_eq]; ring
      _ ≤ (4 * (𝒱           (2 ^ a)) ^ 3) * (9 * (𝒱           (3 ^ b)) ^ 3) * (𝒱           r) ^ 3 :=
          𝒹              (𝒹              h2a h3b) hr_le
      _ = 36 * (𝒱           m) ^ 3 := by rw [htot]; ring
  omega

private lemma add_one_mul_choose_eq :
    ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => norm_num
    | succ k =>
      have h0 : 𝓈          1 (k + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := 𝓻                    n k
      rw [𝓻                    (n + 1) (k + 1), 𝓻                    n k]
      simp only [𝕫                  ] at h1 h2 h3 ⊢
      calc (n + 1 + 1) * (n.choose k + n.choose (k + 1))
          = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1 + 1) * (k + 1 + 1) +
            (n + 1).choose (k + 1) := by rw [h1, h2, ← h3]
        _ = (n + 1).choose (k + 1) * (k + 1 + 1) + (n + 1).choose (k + 1 + 1) * (k + 1 + 1) := by ring
        _ = (n.choose k + n.choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by
            rw [h3]; ring

private lemma central_binom_sq_le (k : ℕ) :
    (𝓈          (2 * k) k) ^ 2 * (2 * k + 1) ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hrec : (k + 1) * 𝓈          (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * 𝓈          (2 * k) k := by
      have h1 := add_one_mul_choose_eq (2 * k + 1) k
      have h2 := add_one_mul_choose_eq (2 * k) k
      have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this.symm
      rw [hsym] at h1
      have hmul : (k + 1) * ((2 * k + 2).choose (k + 1) * (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
        calc (k + 1) * ((2 * k + 2).choose (k + 1) * (k + 1))
            = (k + 1) * ((2 * k + 2) * (2 * k + 1).choose (k + 1)) := by rw [← h1]
          _ = (2 * k + 2) * ((2 * k + 1).choose (k + 1) * (k + 1)) := by ring
          _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) := by rw [← h2]
          _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
      have hcancel := 𝕌                         (𝔮            k) hmul
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      linarith [hcancel]
    have hstep : (k + 1) ^ 2 * ((𝓈          (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
      have hlhs : (k + 1) ^ 2 * ((𝓈          (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) =
          (4 * (2 * k + 1) * (2 * k + 3)) * ((𝓈          (2 * k) k) ^ 2 * (2 * k + 1)) := by
        calc _ = ((k + 1) * 𝓈          (2 * (k + 1)) (k + 1)) ^ 2 * (2 * k + 3) := by ring
          _ = (2 * (2 * k + 1) * 𝓈          (2 * k) k) ^ 2 * (2 * k + 3) := by rw [hrec]
          _ = (4 * (2 * k + 1) * (2 * k + 3)) * ((𝓈          (2 * k) k) ^ 2 * (2 * k + 1)) := by ring
      have hquad : 4 * (2 * k + 1) * (2 * k + 3) ≤ 16 * (k + 1) ^ 2 := by nlinarith
      rw [hlhs]
      calc (4 * (2 * k + 1) * (2 * k + 3)) * ((𝓈          (2 * k) k) ^ 2 * (2 * k + 1))
          ≤ (16 * (k + 1) ^ 2) * 4 ^ (2 * k) := 𝒹              hquad ih
        _ = (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma choose_sq_mul_le_four_pow (L t : ℕ) (_hL : 1 ≤ L) :
    (𝓈          L t) ^ 2 * L ≤ 4 ^ L := by
  have hmid : L.choose t ≤ L.choose (L / 2) := 𝕤                    t L
  have hle1 : (L.choose t) ^ 2 * L ≤ (L.choose (L / 2)) ^ 2 * L :=
    𝓀                    L (𝒵                   hmid 2)
  refine le_trans hle1 ?_
  rcases 𝕸               L with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hL2 : L = 2 * k := by omega
    rw [hL2, show 2 * k / 2 = k by omega]
    exact le_trans (𝓆                   _ (by omega : 2 * k ≤ 2 * k + 1)) (central_binom_sq_le k)
  · rw [hk, show (2 * k + 1) / 2 = k by omega]
    cases k with
    | zero => norm_num
    | succ k' =>
      have hadd : (2 * (k' + 1) + 1).choose (k' + 1) ≤ 2 * (2 * (k' + 1)).choose (k' + 1) := by
        rw [𝓻                   , 𝕫                  ]
        have hle := 𝕤                    k' (2 * (k' + 1))
        rw [show 2 * (k' + 1) / 2 = k' + 1 by omega] at hle
        omega
      calc ((2 * (k' + 1) + 1).choose (k' + 1)) ^ 2 * (2 * (k' + 1) + 1)
          ≤ (2 * (2 * (k' + 1)).choose (k' + 1)) ^ 2 * (2 * (k' + 1) + 1) :=
            𝓀                    _ (𝒵                   hadd 2)
        _ = 4 * (((2 * (k' + 1)).choose (k' + 1)) ^ 2 * (2 * (k' + 1) + 1)) := by ring
        _ ≤ 4 * 4 ^ (2 * (k' + 1)) := 𝓆                   4 (central_binom_sq_le (k' + 1))
        _ = 4 ^ (2 * (k' + 1) + 1) := by rw [pow_succ, mul_comm]

private lemma slice_card_binary_le (L : ℕ) (hL : 1 ≤ L) (t : ℤ) :
    ({v : Fin L → Fin 2 | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ) ≤
      (2 : ℝ) ^ L / 𝒪         (L : ℝ) := by
  by_cases ht : 0 ≤ t
  · let k : ℕ := t.toNat
    have hk : (k : ℤ) = t := 𝔨                   ht
    let S : Set (Fin L → Fin 2) := {v : Fin L → Fin 2 | ∑ i : Fin L, ((v i).1 : ℤ) = t}
    let φ : S → (𝒥           : Finset (Fin L)).powersetCard k := fun ⟨v, hv⟩ =>
      ⟨𝒥.filter           (fun i : Fin L => (v i).1 = 1), by
        rw [Ĝ                      ]
        refine ⟨𝓰                  _, ?_⟩
        have hsum_nat : ∑ i : Fin L, (v i).1 = (𝒥.filter           (fun i : Fin L => (v i).1 = 1)).card := by
          rw [𝔅                      , ← 𝓏                                    𝒥          
            (fun i : Fin L => (v i).1 = 1)]
          have h1 : ∑ i ∈ 𝒥.filter           (fun i : Fin L => (v i).1 = 1), (v i).1 =
              ∑ _i ∈ 𝒥.filter           (fun i : Fin L => (v i).1 = 1), 1 :=
            𝒽                rfl fun i hi => (𝒬.mp                 hi).2
          have h2 : ∑ i ∈ 𝒥.filter           (fun i : Fin L => ¬ (v i).1 = 1), (v i).1 = 0 := by
            refine 𝔢                  fun i hi => ?_
            have hne := (𝒬.mp                 hi).2
            have hlt := (v i).2
            omega
          rw [h1, h2, add_zero]
        have hv' : (∑ i : Fin L, (v i).1 : ℤ) = (k : ℤ) := by
          have := hv
          rw [𝓎                , ← hk] at this
          simpa using this
        have hnat : ∑ i : Fin L, (v i).1 = k := by exact_mod_cast hv'
        omega⟩
    have hinj : 𝒢                  φ := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hφ
      apply Subtype.ext
      ext i
      dsimp only
      have hset : 𝒥.filter           (fun j : Fin L => (v₁ j).1 = 1) =
          𝒥.filter           (fun j : Fin L => (v₂ j).1 = 1) := congrArg Subtype.val hφ
      have hiff : (v₁ i).1 = 1 ↔ (v₂ i).1 = 1 := by
        have := ğ.mp              hset i
        simpa using this
      have h1 := (v₁ i).2
      have h2 := (v₂ i).2
      omega
    have hcard_le : S.ncard ≤ 𝓈          L k := by
      rw [𝒲                          ]
      have hcoe : S.toFinset.card = 𝒦            S := by
        rw [← 𝒶               ]
        refine 𝒳                  ?_
        exact
          { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcoe]
      calc 𝒦            S
          ≤ 𝒦            ((𝒥           : Finset (Fin L)).powersetCard k) :=
            𝒿                            φ hinj
        _ = ((𝒥           : Finset (Fin L)).powersetCard k).card := 𝒶                _
        _ = 𝓈          L k := by rw [ħ                       , 𝒾               , 𝒯               ]
    have hsq_nat := choose_sq_mul_le_four_pow L k hL
    have hsq_real : (S.ncard : ℝ) ^ 2 * (L : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := by
      have h1 : (S.ncard : ℝ) ^ 2 * (L : ℝ) ≤ ((𝓈          L k : ℝ)) ^ 2 * (L : ℝ) := by
        gcongr
      have h2 : ((𝓈          L k : ℝ)) ^ 2 * (L : ℝ) ≤ (4 : ℝ) ^ L := by exact_mod_cast hsq_nat
      have h4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      linarith
    have hsqrt_pos : 0 < 𝒪         (L : ℝ) := 𝓺.mpr             (by exact_mod_cast (by omega : 0 < L))
    rw [le_div_iff₀ hsqrt_pos]
    have hsq2 : ((S.ncard : ℝ) * 𝒪         (L : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := by
      rw [mul_pow, 𝕻            (by positivity)]
      exact hsq_real
    nlinarith [mul_nonneg (𝓐               S.ncard) (le_of_lt hsqrt_pos), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) L]
  · have hemp : {v : Fin L → Fin 2 | ∑ i : Fin L, ((v i).1 : ℤ) = t} = ∅ := by
      ext v
      simp only [𝓎                , Set.mem_empty_iff_false, iff_false]
      intro h
      have hnn : (0 : ℤ) ≤ ∑ i : Fin L, ((v i).1 : ℤ) :=
        𝕥                 fun i _ => 𝕰                  _
      omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity

private lemma slice_card_even_le (r L : ℕ) (_hr : 1 ≤ r) (hL : 1 ≤ L) (t : ℤ) :
    ({v : Fin L → Fin (2 * r) | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ) ≤
      ((2 * r : ℕ) : ℝ) ^ L / 𝒪         (L : ℝ) := by
  let S : Set (Fin L → Fin (2 * r)) := {v : Fin L → Fin (2 * r) | ∑ i : Fin L, ((v i).1 : ℤ) = t}
  let qOf : (Fin L → Fin (2 * r)) → (Fin L → Fin r) :=
    fun v i => ⟨(v i).1 / 2, by have := (v i).2; omega⟩
  let bOf : (Fin L → Fin (2 * r)) → (Fin L → Fin 2) :=
    fun v i => ⟨(v i).1 % 2, 𝔬          _ (by omega)⟩
  have hsub : S ⊆ ⋃ q ∈ (𝒥           : Finset (Fin L → Fin r)), {v | v ∈ S ∧ qOf v = q} := by
    intro v hv
    exact Set.mem_iUnion₂.mpr ⟨qOf v, 𝒷               _, hv, rfl⟩
  have hfiber : ∀ q : Fin L → Fin r,
      ({v | v ∈ S ∧ qOf v = q}.ncard : ℝ) ≤ (2 : ℝ) ^ L / 𝒪         (L : ℝ) := by
    intro q
    let t' : ℤ := t - 2 * ∑ i : Fin L, ((q i).1 : ℤ)
    let Fq : Set (Fin L → Fin (2 * r)) := {v | v ∈ S ∧ qOf v = q}
    let T : Set (Fin L → Fin 2) := {b : Fin L → Fin 2 | ∑ i : Fin L, ((b i).1 : ℤ) = t'}
    let ψ : Fq → T := fun ⟨v, hv, hq⟩ =>
      ⟨bOf v, by
        rw [𝓎                ]
        have hsum_v : ∑ i : Fin L, ((v i).1 : ℤ) = t := hv
        have hsplit : ∑ i : Fin L, ((v i).1 : ℤ) =
            2 * (∑ i : Fin L, ((q i).1 : ℤ)) + ∑ i : Fin L, ((bOf v i).1 : ℤ) := by
          rw [𝓜             , ← 𝔈                     ]
          refine 𝒽                rfl fun i _ => ?_
          have hqi : (q i).1 = (v i).1 / 2 := by
            have := congrArg (fun f => (f i).1) hq.symm
            exact this
          have hdm := 𝓘               (v i).1 2
          have hdmZ : (2 : ℤ) * (((v i).1 / 2 : ℕ) : ℤ) + (((v i).1 % 2 : ℕ) : ℤ) = ((v i).1 : ℤ) := by
            exact_mod_cast hdm
          dsimp only [bOf]
          rw [hqi]
          linarith
        dsimp only [t']
        linarith⟩
    have hψ_inj : 𝒢                  ψ := by
      rintro ⟨v₁, hv₁, hq₁⟩ ⟨v₂, hv₂, hq₂⟩ hψ
      apply Subtype.ext
      ext i
      dsimp only
      have hqeq : (v₁ i).1 / 2 = (v₂ i).1 / 2 := by
        have h1 : (qOf v₁ i).1 = (q i).1 := congrArg (fun f => (f i).1) hq₁
        have h2 : (qOf v₂ i).1 = (q i).1 := congrArg (fun f => (f i).1) hq₂
        exact h1.trans h2.symm
      have hbeq : (v₁ i).1 % 2 = (v₂ i).1 % 2 := congrArg (fun x => (x.1 i).1) hψ
      have h1 := 𝓘               (v₁ i).1 2
      have h2 := 𝓘               (v₂ i).1 2
      omega
    have hle_nat : Fq.ncard ≤ T.ncard := by
      rw [𝒲                          , 𝒲                          ]
      have h1 : Fq.toFinset.card = 𝒦            Fq := by
        rw [← 𝒶               ]
        refine 𝒳                  ?_
        exact
          { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have h2 : T.toFinset.card = 𝒦            T := by
        rw [← 𝒶               ]
        refine 𝒳                  ?_
        exact
          { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2]
      exact 𝒿                            ψ hψ_inj
    have hle_R : (Fq.ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hle_nat
    exact le_trans hle_R (slice_card_binary_le L hL t')
  have hnc : S.ncard ≤ ∑ q ∈ (𝒥           : Finset (Fin L → Fin r)), {v | v ∈ S ∧ qOf v = q}.ncard :=
    (𝓃                  hsub (𝓥            _)).trans (ncard_biUnion_finset_le _ _)
  calc (S.ncard : ℝ)
      ≤ ∑ q ∈ (𝒥           : Finset (Fin L → Fin r)), ({v | v ∈ S ∧ qOf v = q}.ncard : ℝ) := by
        exact_mod_cast hnc
    _ ≤ ∑ _q ∈ (𝒥           : Finset (Fin L → Fin r)), ((2 : ℝ) ^ L / 𝒪         (L : ℝ)) :=
        𝒻                 fun q _ => hfiber q
    _ = ((𝒥           : Finset (Fin L → Fin r)).card : ℝ) * ((2 : ℝ) ^ L / 𝒪         (L : ℝ)) := by
        rw [𝒸               , nsmul_eq_mul]
    _ = ((r : ℝ) ^ L) * ((2 : ℝ) ^ L / 𝒪         (L : ℝ)) := by
        rw [𝒾               , 𝓊               , 𝒯               , 𝒯               ]
        push_cast; rfl
    _ = ((2 * r : ℕ) : ℝ) ^ L / 𝒪         (L : ℝ) := by
        rw [𝓮           , 𝓷             , mul_pow]
        ring

private lemma sum_sq_zero_mean (M : ℕ) :
    ∀ L : ℕ,
      ∑ v : Fin L → Fin (M + 1),
        (∑ i : Fin L, (if (v i).1 = M then (M : ℝ) else (-1 : ℝ))) ^ 2 =
        (L : ℝ) * (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L := by
  let valX : Fin (M + 1) → ℝ := fun x => if x.1 = M then (M : ℝ) else (-1 : ℝ)
  have hmean : ∑ x : Fin (M + 1), valX x = 0 := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ x : Fin M, valX x.castSucc = ∑ _x : Fin M, (-1 : ℝ) := by
      refine 𝒽                rfl fun x _ => ?_
      dsimp only [valX]
      rw [if_neg (by have := x.2; simp; omega)]
    have h2 : valX (Fin.last M) = (M : ℝ) := by
      dsimp only [valX]
      simp
    rw [h1, h2, 𝒸               , 𝒾               , 𝒯               , nsmul_eq_mul]
    ring
  have hsq : ∑ x : Fin (M + 1), (valX x) ^ 2 = (M : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ x : Fin M, (valX x.castSucc) ^ 2 = ∑ _x : Fin M, (1 : ℝ) := by
      refine 𝒽                rfl fun x _ => ?_
      dsimp only [valX]
      rw [if_neg (by have := x.2; simp; omega)]
      norm_num
    have h2 : (valX (Fin.last M)) ^ 2 = (M : ℝ) ^ 2 := by
      dsimp only [valX]
      simp
    rw [h1, h2, 𝒸               , 𝒾               , 𝒯               , nsmul_eq_mul, mul_one]
    push_cast
    ring
  intro L
  induction L with
  | zero =>
    simp
  | succ L ih =>
    let e : (Fin (M + 1) × (Fin L → Fin (M + 1))) ≃ (Fin (L + 1) → Fin (M + 1)) :=
      Fin.consEquiv (fun _ => Fin (M + 1))
    rw [← 𝓿                 e
      (fun p => (valX p.1 + ∑ i : Fin L, valX (p.2 i)) ^ 2)
      (fun v => (∑ i : Fin (L + 1), valX (v i)) ^ 2)
      (by
        rintro ⟨x, w⟩
        dsimp only [e]
        rw [Fin.sum_univ_succ]
        rfl)]
    rw [𝕍                    ]
    have hexp : ∀ x : Fin (M + 1), ∀ w : Fin L → Fin (M + 1),
        (valX x + ∑ i : Fin L, valX (w i)) ^ 2 =
          (valX x) ^ 2 + 2 * valX x * (∑ i : Fin L, valX (w i)) + (∑ i : Fin L, valX (w i)) ^ 2 :=
      fun _ _ => by ring
    simp_rw [hexp, 𝔈                     ]
    have hterm1 : ∑ x : Fin (M + 1), ∑ _w : Fin L → Fin (M + 1), (valX x) ^ 2 =
        (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (L + 1) := by
      simp_rw [𝒸               , 𝒾               , 𝓊               , 𝒯               , nsmul_eq_mul]
      rw [← 𝓜             , hsq]
      push_cast
      rw [pow_succ]
      ring
    have hterm2 : ∑ x : Fin (M + 1), ∑ w : Fin L → Fin (M + 1),
        2 * valX x * (∑ i : Fin L, valX (w i)) = 0 := by
      simp_rw [← 𝓜             , ← 𝔓             ]
      have hfactor : ∑ x : Fin (M + 1), 2 * valX x = 0 := by
        rw [← 𝓜             , hmean, mul_zero]
      rw [hfactor, zero_mul]
    have hterm3 : ∑ _x : Fin (M + 1), ∑ w : Fin L → Fin (M + 1), (∑ i : Fin L, valX (w i)) ^ 2 =
        (L : ℝ) * (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (L + 1) := by
      rw [𝒸               , 𝒾               , 𝒯               , nsmul_eq_mul, ih]
      rw [pow_succ]
      ring
    rw [hterm1, hterm2, add_zero, hterm3]
    push_cast
    ring

private lemma chebyshev_top_digit_le (M L : ℕ) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    ({v : Fin L → Fin (M + 1) |
      3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card < L}.ncard : ℝ) ≤
      (9 / (4 * (L : ℝ))) * ((M + 1 : ℕ) : ℝ) ^ L := by
  let E : Set (Fin L → Fin (M + 1)) :=
    {v : Fin L → Fin (M + 1) | 3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card < L}
  let valX : Fin (M + 1) → ℝ := fun x => if x.1 = M then (M : ℝ) else (-1 : ℝ)
  have hpt : ∀ v ∈ E.toFinset,
      ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (∑ i : Fin L, valX (v i)) ^ 2 := by
    intro v hv
    have hvE_mem : v ∈ E := 𝒰.mp                hv
    have hvE : 3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card < L := hvE_mem
    let Slt := 𝒥.filter           (fun i : Fin L => (v i).1 < M)
    let Seq := 𝒥.filter           (fun i : Fin L => ¬ (v i).1 < M)
    have hsum_val : ∑ i : Fin L, valX (v i) = (Seq.card : ℝ) * (M : ℝ) - (Slt.card : ℝ) := by
      rw [← 𝓏                                    𝒥           (fun i : Fin L => (v i).1 < M)]
      have h1 : ∑ i ∈ Slt, valX (v i) = -(Slt.card : ℝ) := by
        have : ∑ i ∈ Slt, valX (v i) = ∑ _i ∈ Slt, (-1 : ℝ) := by
          refine 𝒽                rfl fun i hi => ?_
          have hlt := (𝒬.mp                 hi).2
          dsimp only [valX]
          rw [if_neg (by omega)]
        rw [this, 𝒸               , nsmul_eq_mul]
        ring
      have h2 : ∑ i ∈ Seq, valX (v i) = (Seq.card : ℝ) * (M : ℝ) := by
        have : ∑ i ∈ Seq, valX (v i) = ∑ _i ∈ Seq, (M : ℝ) := by
          refine 𝒽                rfl fun i hi => ?_
          have hge := (𝒬.mp                 hi).2
          have hlt := (v i).2
          dsimp only [valX]
          rw [if_pos (by omega)]
        rw [this, 𝒸               , nsmul_eq_mul]
      rw [h1, h2]
      ring
    have hcards : Slt.card + Seq.card = L := by
      dsimp only [Slt, Seq]
      rw [𝔅                      , 𝔅                      , 𝓏                                   ,
        𝒸               , 𝒾               , 𝒯               , smul_eq_mul, mul_one]
    have hcardsR : (Slt.card : ℝ) + (Seq.card : ℝ) = (L : ℝ) := by exact_mod_cast hcards
    have h3c : 3 * (Slt.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_of_lt hvE)
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hlin : (L : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ 3 * (∑ i : Fin L, valX (v i)) := by
      rw [hsum_val]
      push_cast
      nlinarith
    have hsq : ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * (∑ i : Fin L, valX (v i))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    linarith
  have hsum_le : (E.toFinset.card : ℝ) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2 ≤
      9 * ((L : ℝ) * (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L) := by
    calc (E.toFinset.card : ℝ) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2
        = ∑ _v ∈ E.toFinset, ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [𝒸               , nsmul_eq_mul]
      _ ≤ ∑ v ∈ E.toFinset, 9 * (∑ i : Fin L, valX (v i)) ^ 2 := 𝒻                 hpt
      _ ≤ ∑ v ∈ (𝒥           : Finset (Fin L → Fin (M + 1))), 9 * (∑ i : Fin L, valX (v i)) ^ 2 :=
          𝓩                                     (𝓰                  _) fun _ _ _ => by positivity
      _ = 9 * ∑ v : Fin L → Fin (M + 1), (∑ i : Fin L, valX (v i)) ^ 2 := by rw [← 𝓜             ]
      _ = 9 * ((L : ℝ) * (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L) := by rw [sum_sq_zero_mean M L]
  rw [𝒲                          ]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h4M : 4 * (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((M : ℝ) - 1)]
  have hden_pos : (0 : ℝ) < (L : ℝ) ^ 2 * ((M + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [show (9 / (4 * (L : ℝ))) * ((M + 1 : ℕ) : ℝ) ^ L =
      (9 * ((M + 1 : ℕ) : ℝ) ^ L) / (4 * (L : ℝ)) by ring, le_div_iff₀ (by positivity)]
  have hstep1 : (E.toFinset.card : ℝ) * (4 * (L : ℝ)) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2) ≤
      (9 * ((M + 1 : ℕ) : ℝ) ^ L) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2) := by
    calc (E.toFinset.card : ℝ) * (4 * (L : ℝ)) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2)
        = 4 * ((E.toFinset.card : ℝ) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ 4 * (9 * ((L : ℝ) * (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L)) := by linarith
      _ = 9 * (4 * (M : ℝ)) * (L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L := by ring
      _ ≤ 9 * (((M + 1 : ℕ) : ℝ) ^ 2) * (L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ L := by
          gcongr
      _ = (9 * ((M + 1 : ℕ) : ℝ) ^ L) * ((L : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_right hstep1 (by positivity)

private lemma sum_pow_card_finset (M L : ℕ) :
    ∑ S : Finset (Fin L), ((M : ℕ) : ℝ) ^ S.card = ((M + 1 : ℕ) : ℝ) ^ L := by
  have hnat : ∑ S : Finset (Fin L), M ^ S.card = (M + 1) ^ L := by
    have hcard := 𝓊                (α := Fin L) (β := Fin (M + 1))
    rw [𝒯               , 𝒯               ] at hcard
    rw [← hcard, ← 𝒾               ]
    rw [𝔪                                 (f := fun v : Fin L → Fin (M + 1) =>
        𝒥.filter           (fun i : Fin L => (v i).1 < M))
      (t := (𝒥           : Finset (Finset (Fin L)))) (fun _ _ => 𝒷               _)]
    refine 𝒽                rfl fun S _ => ?_
    let e : {v : Fin L → Fin (M + 1) // 𝒥.filter           (fun i : Fin L => (v i).1 < M) = S} ≃
        (S → Fin M) :=
      { toFun := fun ⟨v, hv⟩ i =>
          ⟨(v i.1).1, by
            have hi : i.1 ∈ 𝒥.filter           (fun j : Fin L => (v j).1 < M) := by
              rw [hv]; exact i.2
            exact (𝒬.mp                 hi).2⟩
        invFun := fun w =>
          ⟨fun i => if hi : i ∈ S then ⟨(w ⟨i, hi⟩).1, by have := (w ⟨i, hi⟩).2; omega⟩
                    else ⟨M, by omega⟩, by
            ext i
            simp only [𝒬                , 𝒷              , true_and]
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte, iff_true]
              exact (w ⟨i, hi⟩).2
            · simp [hi]⟩
        left_inv := by
          rintro ⟨v, hv⟩
          apply Subtype.ext
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have hnot : ¬ (v i).1 < M := by
              intro hlt
              apply hi
              rw [← hv]
              exact 𝒬.mpr                 ⟨𝒷               _, hlt⟩
            have hlt := (v i).2
            omega
        right_inv := by
          intro w
          ext i
          simp [i.2] }
    have hcoe : (𝒥.filter           (fun v : Fin L → Fin (M + 1) =>
        𝒥.filter           (fun i : Fin L => (v i).1 < M) = S)).card =
        𝒦            {v : Fin L → Fin (M + 1) // 𝒥.filter           (fun i : Fin L => (v i).1 < M) = S} := by
      rw [← 𝒶               ]
      refine 𝒳                  ?_
      exact
        { toFun := fun ⟨v, hv⟩ => ⟨v, (𝒬.mp                 hv).2⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, 𝒬.mpr                 ⟨𝒷               _, hv⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcoe, 𝒳                  e, 𝓊               , 𝒶               , 𝒯               ]
  exact_mod_cast hnat

private lemma slice_card_le (M L : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L) (t : ℤ) :
    ({v : Fin L → Fin (M + 1) | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ) ≤
      (4 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L := by
  rcases 𝕸               (M + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2r : M + 1 = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    have heven_gen : ∀ N : ℕ, N = 2 * r →
        ({v : Fin L → Fin N | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ) ≤
          (4 / 𝒪         (L : ℝ)) * ((N : ℕ) : ℝ) ^ L := by
      rintro N rfl
      have hle := slice_card_even_le r L hr1 hL t
      have h1 : ((2 * r : ℕ) : ℝ) ^ L / 𝒪         (L : ℝ) =
          (1 / 𝒪         (L : ℝ)) * ((2 * r : ℕ) : ℝ) ^ L := by ring
      rw [h1] at hle
      have h4 : (1 / 𝒪         (L : ℝ)) ≤ 4 / 𝒪         (L : ℝ) := by
        gcongr
        norm_num
      exact le_trans hle (mul_le_mul_of_nonneg_right h4 (by positivity))
    exact heven_gen (M + 1) h2r
  · have hM2 : 2 ≤ M := by omega
    have hM2r : M = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    let Ebad : Set (Fin L → Fin (M + 1)) :=
      {v : Fin L → Fin (M + 1) | 3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card < L}
    let Egood : Set (Fin L → Fin (M + 1)) :=
      {v : Fin L → Fin (M + 1) |
        ∑ i : Fin L, ((v i).1 : ℤ) = t ∧
        L ≤ 3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card}
    have hsplit : {v : Fin L → Fin (M + 1) | ∑ i : Fin L, ((v i).1 : ℤ) = t} ⊆ Ebad ∪ Egood := by
      intro v hv
      by_cases hlt : 3 * (𝒥.filter           (fun i : Fin L => (v i).1 < M)).card < L
      · exact Or.inl hlt
      · exact Or.inr ⟨hv, by omega⟩
    have hgood_sub : Egood ⊆
        ⋃ S ∈ (𝒥           : Finset (Finset (Fin L))).filter (fun S => L ≤ 3 * S.card),
          {v : Fin L → Fin (M + 1) |
            ∑ i : Fin L, ((v i).1 : ℤ) = t ∧
            𝒥.filter           (fun i : Fin L => (v i).1 < M) = S} := by
      intro v ⟨hvsum, hvcard⟩
      exact Set.mem_iUnion₂.mpr ⟨𝒥.filter           (fun i : Fin L => (v i).1 < M),
        𝒬.mpr                 ⟨𝒷               _, hvcard⟩, hvsum, rfl⟩
    have hgood_fiber : ∀ S : Finset (Fin L), L ≤ 3 * S.card →
        ({v : Fin L → Fin (M + 1) |
            ∑ i : Fin L, ((v i).1 : ℤ) = t ∧
            𝒥.filter           (fun i : Fin L => (v i).1 < M) = S}.ncard : ℝ) ≤
          (𝒪         3 / 𝒪         (L : ℝ)) * ((M : ℕ) : ℝ) ^ S.card := by
      intro S hS
      have hS1 : 1 ≤ S.card := by omega
      have hcard_S : 𝒦            S = S.card := 𝒶                S
      let eS' : Fin S.card ≃ S := (𝔁                        hcard_S).symm
      let tS : ℤ := t - ((L - S.card : ℕ) : ℤ) * (M : ℤ)
      let TS : Set (Fin S.card → Fin (2 * r)) :=
        {w : Fin S.card → Fin (2 * r) | ∑ j : Fin S.card, ((w j).1 : ℤ) = tS}
      let FS : Set (Fin L → Fin (M + 1)) :=
        {v : Fin L → Fin (M + 1) |
          ∑ i : Fin L, ((v i).1 : ℤ) = t ∧
          𝒥.filter           (fun i : Fin L => (v i).1 < M) = S}
      let ψ : FS → TS := fun ⟨v, hvsum, hvS⟩ =>
        ⟨fun j => ⟨(v (eS' j).1).1, by
            have hmem : (eS' j).1 ∈ 𝒥.filter           (fun i : Fin L => (v i).1 < M) := by
              rw [hvS]; exact (eS' j).2
            have hlt := (𝒬.mp                 hmem).2
            omega⟩, by
          rw [𝓎                ]
          have hsum_all : ∑ i : Fin L, ((v i).1 : ℤ) =
              (∑ i ∈ S, ((v i).1 : ℤ)) + ∑ i ∈ 𝒥           \ S, ((v i).1 : ℤ) := by
            rw [← 𝕬                Ģ                    , Ē                            (𝓰                  S)]
          have houtside : ∑ i ∈ 𝒥           \ S, ((v i).1 : ℤ) = ((L - S.card : ℕ) : ℤ) * (M : ℤ) := by
            have hconst : ∑ i ∈ 𝒥           \ S, ((v i).1 : ℤ) = ∑ _i ∈ 𝒥           \ S, (M : ℤ) := by
              refine 𝒽                rfl fun i hi => ?_
              have hnot : i ∉ S := (𝕯.mp                hi).2
              have hge : ¬ (v i).1 < M := by
                intro hlt
                apply hnot
                rw [← hvS]
                exact 𝒬.mpr                 ⟨𝒷               _, hlt⟩
              have hlt := (v i).2
              omega
            rw [hconst, 𝒸               , ĥ                , Ğ                ,
              𝒾               , 𝒯               , nsmul_eq_mul]
          have hinside : ∑ j : Fin S.card, ((v (eS' j).1).1 : ℤ) = ∑ i ∈ S, ((v i).1 : ℤ) := by
            rw [𝓿                 eS' _ (fun i : S => ((v i.1).1 : ℤ)) (fun _ => rfl)]
            exact 𝔚                   S (fun i => ((v i).1 : ℤ))
          dsimp only [tS]
          linarith⟩
      have hψ_inj : 𝒢                  ψ := by
        rintro ⟨v₁, hv₁sum, hv₁S⟩ ⟨v₂, hv₂sum, hv₂S⟩ hψ
        apply Subtype.ext
        ext i
        dsimp only
        by_cases hi : i ∈ S
        · let j : Fin S.card := eS'.symm ⟨i, hi⟩
          have hj : (eS' j).1 = i := by simp [j]
          have hval : (v₁ (eS' j).1).1 = (v₂ (eS' j).1).1 := congrArg (fun x => (x.1 j).1) hψ
          rw [hj] at hval
          exact hval
        · have h1 : ¬ (v₁ i).1 < M := by
            intro hlt; apply hi; rw [← hv₁S]; exact 𝒬.mpr                 ⟨𝒷               _, hlt⟩
          have h2 : ¬ (v₂ i).1 < M := by
            intro hlt; apply hi; rw [← hv₂S]; exact 𝒬.mpr                 ⟨𝒷               _, hlt⟩
          have hlt1 := (v₁ i).2
          have hlt2 := (v₂ i).2
          omega
      have hcard_le : FS.ncard ≤ TS.ncard := by
        rw [𝒲                          , 𝒲                          ]
        have h1 : FS.toFinset.card = 𝒦            FS := by
          rw [← 𝒶               ]
          refine 𝒳                  ?_
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have h2 : TS.toFinset.card = 𝒦            TS := by
          rw [← 𝒶               ]
          refine 𝒳                  ?_
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h1, h2]
        exact 𝒿                            ψ hψ_inj
      have heven := slice_card_even_le r S.card hr1 hS1 tS
      have hsqrt_cmp : 1 / 𝒪         (S.card : ℝ) ≤ 𝒪         3 / 𝒪         (L : ℝ) := by
        have hSpos : 0 < 𝒪         (S.card : ℝ) := 𝓺.mpr             (by exact_mod_cast (by omega : 0 < S.card))
        have hLpos : 0 < 𝒪         (L : ℝ) := 𝓺.mpr             (by exact_mod_cast (by omega : 0 < L))
        rw [div_le_div_iff₀ hSpos hLpos, one_mul, ← İ             (by norm_num : (0 : ℝ) ≤ 3)]
        exact 𝓶                 (by exact_mod_cast hS)
      calc (FS.ncard : ℝ)
          ≤ (TS.ncard : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((2 * r : ℕ) : ℝ) ^ S.card / 𝒪         (S.card : ℝ) := heven
        _ = (1 / 𝒪         (S.card : ℝ)) * ((M : ℕ) : ℝ) ^ S.card := by rw [← hM2r]; ring
        _ ≤ (𝒪         3 / 𝒪         (L : ℝ)) * ((M : ℕ) : ℝ) ^ S.card :=
            mul_le_mul_of_nonneg_right hsqrt_cmp (by positivity)
    have hgood_le : (Egood.ncard : ℝ) ≤ (𝒪         3 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L := by
      have hnc := (𝓃                  hgood_sub (𝓥            _)).trans (ncard_biUnion_finset_le _ _)
      calc (Egood.ncard : ℝ)
          ≤ ∑ S ∈ (𝒥           : Finset (Finset (Fin L))).filter (fun S => L ≤ 3 * S.card),
              ({v : Fin L → Fin (M + 1) |
                ∑ i : Fin L, ((v i).1 : ℤ) = t ∧
                𝒥.filter           (fun i : Fin L => (v i).1 < M) = S}.ncard : ℝ) := by
            exact_mod_cast hnc
        _ ≤ ∑ S ∈ (𝒥           : Finset (Finset (Fin L))).filter (fun S => L ≤ 3 * S.card),
              (𝒪         3 / 𝒪         (L : ℝ)) * ((M : ℕ) : ℝ) ^ S.card :=
            𝒻                 fun S hS => hgood_fiber S (𝒬.mp                 hS).2
        _ ≤ ∑ S : Finset (Fin L), (𝒪         3 / 𝒪         (L : ℝ)) * ((M : ℕ) : ℝ) ^ S.card :=
            𝓩                                     (𝔘                    _ _) fun _ _ _ => by positivity
        _ = (𝒪         3 / 𝒪         (L : ℝ)) * ∑ S : Finset (Fin L), ((M : ℕ) : ℝ) ^ S.card := by
            rw [← 𝓜             ]
        _ = (𝒪         3 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L := by
            rw [sum_pow_card_finset M L]
    have hbad_le := chebyshev_top_digit_le M L hM2 hL
    have hunion : ({v : Fin L → Fin (M + 1) | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ) ≤
        (Ebad.ncard : ℝ) + (Egood.ncard : ℝ) := by
      have hnat := (𝓃                  hsplit (𝓥            _)).trans (𝓦                  Ebad Egood)
      exact_mod_cast hnat
    have hL_ge_sqrt : 𝒪         (L : ℝ) ≤ (L : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      calc 𝒪         (L : ℝ) ≤ 𝒪         ((L : ℝ) ^ 2) := 𝓶                 hsq
        _ = (L : ℝ) := 𝕖            (by positivity)
    have hsqrt_pos : 0 < 𝒪         (L : ℝ) := 𝓺.mpr             (by exact_mod_cast (by omega : 0 < L))
    have hinv_le : 9 / (4 * (L : ℝ)) ≤ (9 / 4 : ℝ) / 𝒪         (L : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hsqrt3 : 𝒪         3 ≤ 7 / 4 := by
      rw [ı                 (by norm_num)]
      norm_num
    have hconst_le : 9 / (4 * (L : ℝ)) + 𝒪         3 / 𝒪         (L : ℝ) ≤ 4 / 𝒪         (L : ℝ) := by
      calc 9 / (4 * (L : ℝ)) + 𝒪         3 / 𝒪         (L : ℝ)
          ≤ (9 / 4 : ℝ) / 𝒪         (L : ℝ) + (7 / 4 : ℝ) / 𝒪         (L : ℝ) :=
            add_le_add hinv_le (div_le_div_of_nonneg_right hsqrt3 (le_of_lt hsqrt_pos))
        _ = 4 / 𝒪         (L : ℝ) := by ring
    calc ({v : Fin L → Fin (M + 1) | ∑ i : Fin L, ((v i).1 : ℤ) = t}.ncard : ℝ)
        ≤ (Ebad.ncard : ℝ) + (Egood.ncard : ℝ) := hunion
      _ ≤ (9 / (4 * (L : ℝ))) * ((M + 1 : ℕ) : ℝ) ^ L +
          (𝒪         3 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L := add_le_add hbad_le hgood_le
      _ = (9 / (4 * (L : ℝ)) + 𝒪         3 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L := by ring
      _ ≤ (4 / 𝒪         (L : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)

private lemma X_pow_sub_X_pow_mod_dvd (m j : ℕ) :
    (X ^ m - 1 : ℤ[X]) ∣ X ^ j - X ^ (j % m) := by
  have hdiv : j = j % m + m * (j / m) := by
    have := 𝓘               j m
    omega
  conv_lhs => skip
  have hfac : (X ^ j - X ^ (j % m) : ℤ[X]) = X ^ (j % m) * ((X ^ m) ^ (j / m) - 1 ^ (j / m)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, ← hdiv]
  rw [hfac]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ m : ℤ[X]) 1 (j / m)) _

private lemma cyclotomic_dvd_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    𝒩                     m ℤ ∣ X ^ m - 1 := by
  rw [← 𝖃                                           (by omega : 0 < m) ℤ]
  exact ġ                      _ (Nat.mem_divisors_self m (by omega))

private lemma cyclotomic_dvd_card_le (M n m : ℕ) (hM : 1 ≤ M) (hm : 2 ≤ m) (hmn : m ≤ n) :
    ({a : Fin n → Fin (M + 1) |
      𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
      (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ (𝒱           m) * ((M + 1 : ℕ) : ℝ) ^ n := by
  let Φ : ℤ[X] := 𝒩                     m ℤ
  let d : ℕ := 𝒱           m
  have hΦ_monic : Φ.Monic := 𝒩.monic                     m ℤ
  have hΦ_deg : Φ.natDegree = d := 𝔟                               m ℤ
  have hd_pos : 1 ≤ d := 𝕷.mpr               (by omega)
  have hd_lt : d < m := Nat.totient_lt m (by omega)
  have hΦ_dvd_Xm : Φ ∣ X ^ m - 1 := cyclotomic_dvd_X_pow_sub_one (by omega)
  let B_rest := {j : Fin n // d ≤ j.1 % m}
  let B_mod : Fin d → Type := fun r => {j : Fin n // j.1 % m = r.1}
  let splitEquiv : (Fin n → Fin (M + 1)) ≃
      (B_rest → Fin (M + 1)) × (∀ r : Fin d, B_mod r → Fin (M + 1)) :=
    { toFun := fun a => (fun j => a j.1, fun r j => a j.1)
      invFun := fun ⟨a_rest, a_mod⟩ j =>
        if h : d ≤ j.1 % m then a_rest ⟨j, h⟩
        else a_mod ⟨j.1 % m, by omega⟩ ⟨j, rfl⟩
      left_inv := by
        intro a
        ext j
        by_cases h : d ≤ j.1 % m <;> simp [h]
      right_inv := by
        rintro ⟨a_rest, a_mod⟩
        refine Prod.ext (funext fun j => by dsimp only; rw [dif_pos j.2])
          (funext fun r => funext fun j => ?_)
        rcases r with ⟨rv, hrlt⟩
        rcases j with ⟨j0, hj0⟩
        dsimp only at hj0 ⊢
        have hnot : ¬ d ≤ j0.1 % m := by omega
        rw [dif_neg hnot]
        subst hj0
        rfl }
  let P_hi_of : (B_rest → Fin (M + 1)) → ℤ[X] := fun a_rest =>
    ∑ r ∈ 𝔶          d m,
      C ((∑ j ∈ 𝒥.filter           (fun j : B_rest => j.1.1 % m = r), ((a_rest j).1 : ℤ)) +
        (if n % m = r then (1 : ℤ) else 0)) * X ^ r
  let target_of : (B_rest → Fin (M + 1)) → Fin d → ℤ := fun a_rest r =>
    -((P_hi_of a_rest %ₘ Φ).coeff r.1) - (if n % m = r.1 then (1 : ℤ) else 0)
  have hdvd_imp : ∀ a : Fin n → Fin (M + 1),
      Φ ∣ Green93.monicPoly (fun j ↦ (a j : ℕ)) →
      ∀ r : Fin d,
        ∑ j : B_mod r, ((a j.1).1 : ℤ) = target_of (splitEquiv a).1 r := by
    intro a hdvd
    let S_sum : ℕ → ℤ := fun r =>
      (∑ j ∈ 𝒥.filter           (fun j : Fin n => j.1 % m = r), ((a j).1 : ℤ)) +
        (if n % m = r then (1 : ℤ) else 0)
    let P_lo : ℤ[X] := ∑ r ∈ 𝓋            d, C (S_sum r) * X ^ r
    let P_hi : ℤ[X] := ∑ r ∈ 𝔶          d m, C (S_sum r) * X ^ r
    have hP_hi_eq : P_hi = P_hi_of (splitEquiv a).1 := by
      dsimp only [P_hi, P_hi_of, S_sum, splitEquiv]
      refine 𝒽                rfl fun r hr => ?_
      have hrd : d ≤ r := (𝔸.mp              hr).1
      refine congrArg (fun c => C (c + if n % m = r then (1 : ℤ) else 0) * X ^ r) ?_
      symm
      refine 𝕲               (fun j : B_rest => j.1) ?_ ?_ ?_ ?_
      · intro j hj
        exact 𝒬.mpr                 ⟨𝒷               _, (𝒬.mp                 hj).2⟩
      · intro j₁ _ j₂ _ heq
        exact Subtype.ext heq
      · intro j hj
        have hjr : j.1 % m = r := (𝒬.mp                 (𝔔.mp              hj)).2
        refine ⟨⟨j, by omega⟩, 𝔔.mpr              (𝒬.mpr                 ⟨𝒷               _, hjr⟩), rfl⟩
      · intro _ _; rfl
    have hcong : Φ ∣ Green93.monicPoly (fun j ↦ (a j : ℕ)) - (P_lo + P_hi) := by
      have hP_tot : P_lo + P_hi = ∑ r ∈ 𝓋            m, C (S_sum r) * X ^ r := by
        dsimp only [P_lo, P_hi]
        have hunion : 𝓋            m = 𝓋            d ∪ 𝔶          d m := by
          ext r; simp only [𝓓               , ě               , 𝔸             ]; omega
        have hdisj : Disjoint (𝓋            d) (𝔶          d m) := by
          rw [ģ                   ]; intro r h1 h2
          simp only [𝓓               , 𝔸             ] at h1 h2; omega
        rw [hunion, 𝕬                hdisj]
      have hdecomp : P_lo + P_hi =
          X ^ (n % m) + ∑ j : Fin n, C ((a j).1 : ℤ) * X ^ (j.1 % m) := by
        rw [hP_tot]
        have hterm1 : ∑ r ∈ 𝓋            m, C (if n % m = r then (1 : ℤ) else 0) * X ^ r =
            X ^ (n % m) := by
          rw [𝓗                    (n % m)]
          · simp
          · intro r _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot (𝓓.mpr                (𝔬          n (by omega))))
        have hterm2 : ∑ r ∈ 𝓋            m,
            C (∑ j ∈ 𝒥.filter           (fun j : Fin n => j.1 % m = r), ((a j).1 : ℤ)) * X ^ r =
            ∑ j : Fin n, C ((a j).1 : ℤ) * X ^ (j.1 % m) := by
          have hfiber := Ė                              
            (s := (𝒥           : Finset (Fin n))) (t := 𝓋            m)
            (g := fun j : Fin n => j.1 % m)
            (fun j _ => 𝓓.mpr                (𝔬          j.1 (by omega)))
            (fun j => C ((a j).1 : ℤ) * X ^ (j.1 % m))
          rw [← hfiber]
          refine 𝒽                rfl fun r _ => ?_
          rw [map_sum, 𝔓             ]
          refine 𝒽                rfl fun j hj => ?_
          rw [(𝒬.mp                 hj).2]
        have hsum_add : ∑ r ∈ 𝓋            m, C (S_sum r) * X ^ r =
            (∑ r ∈ 𝓋            m,
              C (∑ j ∈ 𝒥.filter           (fun j : Fin n => j.1 % m = r), ((a j).1 : ℤ)) * X ^ r) +
            (∑ r ∈ 𝓋            m, C (if n % m = r then (1 : ℤ) else 0) * X ^ r) := by
          rw [← 𝔈                     ]
          refine 𝒽                rfl fun r _ => ?_
          dsimp only [S_sum]
          rw [map_add, add_mul]
        rw [hsum_add, hterm1, hterm2, add_comm]
      rw [hdecomp]
      unfold Green93.monicPoly
      have hdiff_eq : (X ^ n + ∑ j : Fin n, C ((a j).1 : ℤ) * X ^ j.1) -
          (X ^ (n % m) + ∑ j : Fin n, C ((a j).1 : ℤ) * X ^ (j.1 % m)) =
          (X ^ n - X ^ (n % m)) +
            ∑ j : Fin n, C ((a j).1 : ℤ) * (X ^ j.1 - X ^ (j.1 % m)) := by
        have hsub : (∑ j : Fin n, C ((a j).1 : ℤ) * X ^ j.1) -
            (∑ j : Fin n, C ((a j).1 : ℤ) * X ^ (j.1 % m)) =
            ∑ j : Fin n, C ((a j).1 : ℤ) * (X ^ j.1 - X ^ (j.1 % m)) := by
          rw [← 𝕏                     ]
          refine 𝒽                rfl fun j _ => ?_
          ring
        rw [← hsub]
        abel
      rw [hdiff_eq]
      refine dvd_add (dvd_trans hΦ_dvd_Xm (X_pow_sub_X_pow_mod_dvd m n)) ?_
      refine Ġ              fun j _ => ?_
      exact dvd_mul_of_dvd_right (dvd_trans hΦ_dvd_Xm (X_pow_sub_X_pow_mod_dvd m j.1)) _
    have hΦ_dvd_sum : Φ ∣ P_lo + P_hi := by
      have hsub := dvd_sub hdvd hcong
      simpa using hsub
    have hΦ_dvd_rem : Φ ∣ P_lo - (-(P_hi %ₘ Φ)) := by
      have hrem : P_hi - P_hi %ₘ Φ = Φ * (P_hi /ₘ Φ) := by
        have := 𝖇                             P_hi Φ
        linear_combination -this
      have h1 : Φ ∣ P_hi - P_hi %ₘ Φ := ⟨P_hi /ₘ Φ, hrem⟩
      have h2 := dvd_sub hΦ_dvd_sum h1
      convert h2 using 1
      ring
    have hPlo_deg : P_lo.degree < Φ.degree := by
      have hΦ_deg_eq : Φ.degree = (d : WithBot ℕ) := by
        rw [degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg]
      rw [hΦ_deg_eq]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (ē                 (WithBot.bot_lt_coe d)).mpr fun r hr => ?_
      have hrd : r < d := 𝓓.mp                hr
      calc (C (S_sum r) * X ^ r).degree
          ≤ (C (S_sum r)).degree + (X ^ r).degree := degree_mul_le _ _
        _ ≤ 0 + (r : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
        _ = (r : WithBot ℕ) := zero_add _
        _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hrd
    have hrem_deg : (-(P_hi %ₘ Φ)).degree < Φ.degree := by
      rw [degree_neg]
      exact 𝖓                               P_hi hΦ_monic
    have hdiff_deg : (P_lo - (-(P_hi %ₘ Φ))).degree < Φ.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hPlo_deg hrem_deg)
    have hPlo_eq : P_lo = -(P_hi %ₘ Φ) := by
      have hmod0 : (P_lo - (-(P_hi %ₘ Φ))) %ₘ Φ = 0 :=
        (𝖅                                     hΦ_monic).mpr hΦ_dvd_rem
      have hmodself : (P_lo - (-(P_hi %ₘ Φ))) %ₘ Φ = P_lo - (-(P_hi %ₘ Φ)) :=
        (𝖆                                 hΦ_monic).mpr hdiff_deg
      have h0 : P_lo - (-(P_hi %ₘ Φ)) = 0 := hmodself.symm.trans hmod0
      exact sub_eq_zero.mp h0
    intro r
    have hcoeff_lo : P_lo.coeff r.1 = S_sum r.1 := by
      dsimp only [P_lo]
      rw [finsetSum_coeff, 𝓗                    r.1]
      · simp
      · intro k _ hne; rw [coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
      · intro hnot; exact False.elim (hnot (𝓓.mpr                r.2))
    have hcoeff_eq : S_sum r.1 = -((P_hi_of (splitEquiv a).1 %ₘ Φ).coeff r.1) := by
      rw [← hcoeff_lo, hPlo_eq, coeff_neg, hP_hi_eq]
    have hsum_mod : ∑ j : B_mod r, ((a j.1).1 : ℤ) =
        ∑ j ∈ 𝒥.filter           (fun j : Fin n => j.1 % m = r.1), ((a j).1 : ℤ) := by
      refine 𝕲               (fun j : B_mod r => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact 𝒬.mpr                 ⟨𝒷               _, j.2⟩
      · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
      · intro j hj
        have hjr := (𝒬.mp                 (𝔔.mp              hj)).2
        exact ⟨⟨j, hjr⟩, 𝔔.mpr              (𝒷               _), rfl⟩
      · intro _ _; rfl
    rw [hsum_mod]
    dsimp only [S_sum, target_of] at hcoeff_eq ⊢
    linarith
  have hB_ge : ∀ r : Fin d, n / m ≤ 𝒦            (B_mod r) := by
    intro r
    let ι : Fin (n / m) → B_mod r := fun q =>
      ⟨⟨q.1 * m + r.1, by
        have hq : q.1 + 1 ≤ n / m := q.2
        have hr : r.1 < m := lt_trans r.2 hd_lt
        have hmul : (q.1 + 1) * m ≤ (n / m) * m := 𝓀                    m hq
        have hle : (n / m) * m ≤ n := Nat.div_mul_le_self n m
        calc q.1 * m + r.1 < q.1 * m + m := Nat.add_lt_add_left hr _
          _ = (q.1 + 1) * m := by ring
          _ ≤ n := le_trans hmul hle⟩, by
        simp only [Nat.mul_add_mod_self_right]
        exact Nat.mod_eq_of_lt (lt_trans r.2 hd_lt)⟩
    have hι_inj : 𝒢                  ι := by
      intro q₁ q₂ h
      have hval : q₁.1 * m + r.1 = q₂.1 * m + r.1 := congrArg (fun x => x.1.1) h
      have hmul : q₁.1 * m = q₂.1 * m := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hmul)
    calc n / m = 𝒦            (Fin (n / m)) := (𝒯                _).symm
      _ ≤ 𝒦            (B_mod r) := 𝒿                            ι hι_inj
  have hcard_sum_eq : 𝒦            B_rest + ∑ r : Fin d, 𝒦            (B_mod r) = n := by
    let e_idx : Fin n ≃ Sum B_rest (Σ r : Fin d, B_mod r) :=
      { toFun := fun j => if h : d ≤ j.1 % m then Sum.inl ⟨j, h⟩
                          else Sum.inr ⟨⟨j.1 % m, by omega⟩, ⟨j, rfl⟩⟩
        invFun := fun x => match x with
          | Sum.inl j => j.1
          | Sum.inr ⟨_, j⟩ => j.1
        left_inv := fun j => by by_cases h : d ≤ j.1 % m <;> simp [h]
        right_inv := by
          rintro (j | ⟨⟨rv, hrlt⟩, ⟨j0, hj0⟩⟩)
          · simp [j.2]
          · dsimp only at hj0 ⊢
            have hnot : ¬ d ≤ j0.1 % m := by omega
            rw [dif_neg hnot]
            subst hj0
            rfl }
    have h := 𝒳                  e_idx
    rw [𝒯               , ą               , 𝕝                 ] at h
    exact h.symm
  let Target : Set ((B_rest → Fin (M + 1)) × (∀ r : Fin d, B_mod r → Fin (M + 1))) :=
    {p | ∀ r : Fin d, ∑ j : B_mod r, ((p.2 r j).1 : ℤ) = target_of p.1 r}
  have hcard_le_target :
      {a : Fin n → Fin (M + 1) | Φ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard ≤ Target.ncard := by
    classical
    let S := {a : Fin n → Fin (M + 1) | Φ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}
    let ψ : S → Target := fun ⟨a, ha⟩ => ⟨splitEquiv a, hdvd_imp a ha⟩
    have hψ_inj : 𝒢                  ψ := by
      rintro ⟨a₁, _⟩ ⟨a₂, _⟩ h
      exact Subtype.ext (splitEquiv.injective (congrArg Subtype.val h))
    rw [𝒲                          , 𝒲                          ]
    have h1 : S.toFinset.card = 𝒦            S := by
      rw [← 𝒶               ]
      refine 𝒳                  ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h2 : Target.toFinset.card = 𝒦            Target := by
      rw [← 𝒶               ]
      refine 𝒳                  ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, h2]
    exact 𝒿                            ψ hψ_inj
  have hTarget_card : (Target.ncard : ℝ) ≤
      (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ d * ((M + 1 : ℕ) : ℝ) ^ n := by
    have hfiber_nat : Target.ncard =
        ∑ a_rest : B_rest → Fin (M + 1),
          ∏ r : Fin d,
            {w : B_mod r → Fin (M + 1) |
              ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}.ncard := by
      classical
      rw [𝒲                          ]
      rw [𝔪                                 (f := Prod.fst)
        (t := (𝒥           : Finset (B_rest → Fin (M + 1)))) (fun _ _ => 𝒷               _)]
      refine 𝒽                rfl fun a_rest _ => ?_
      let F_r : ∀ r : Fin d, Set (B_mod r → Fin (M + 1)) := fun r =>
        {w : B_mod r → Fin (M + 1) | ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}
      let T_fib := Target.toFinset.filter (fun p => p.1 = a_rest)
      let e_fib : T_fib ≃ ∀ r : Fin d, F_r r :=
        { toFun := fun ⟨p, hp⟩ r =>
            ⟨p.2 r, by
              have hmem := 𝒬.mp                 hp
              have hT : ∀ r' : Fin d, ∑ j : B_mod r', ((p.2 r' j).1 : ℤ) = target_of p.1 r' :=
                𝒰.mp                hmem.1
              rw [hmem.2] at hT
              exact hT r⟩
          invFun := fun w =>
            ⟨(a_rest, fun r => (w r).1),
             𝒬.mpr                 ⟨𝒰.mpr                (fun r => (w r).2), rfl⟩⟩
          left_inv := by
            rintro ⟨⟨p1, p2⟩, hp⟩
            have hp1 : p1 = a_rest := (𝒬.mp                 hp).2
            subst hp1
            rfl
          right_inv := fun _ => rfl }
      have h1 : T_fib.card = 𝒦            T_fib := (𝒶                T_fib).symm
      change T_fib.card = _
      rw [h1, 𝒳                  e_fib, ć              ]
      refine 𝒴                 rfl fun r _ => ?_
      rw [𝒲                          ]
      rw [← 𝒶               ]
      refine 𝒳                  ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hslice_r : ∀ (a_rest : B_rest → Fin (M + 1)) (r : Fin d),
        ({w : B_mod r → Fin (M + 1) |
          ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}.ncard : ℝ) ≤
          (4 / 𝒪         ((n / m : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ 𝒦            (B_mod r) := by
      intro a_rest r
      let eB : B_mod r ≃ Fin (𝒦            (B_mod r)) := Ą                (B_mod r)
      have hcard_eq : {w : B_mod r → Fin (M + 1) |
          ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}.ncard =
          {v : Fin (𝒦            (B_mod r)) → Fin (M + 1) |
            ∑ i : Fin (𝒦            (B_mod r)), ((v i).1 : ℤ) = target_of a_rest r}.ncard := by
        let S1 := {w : B_mod r → Fin (M + 1) | ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}
        let S2 := {v : Fin (𝒦            (B_mod r)) → Fin (M + 1) |
          ∑ i : Fin (𝒦            (B_mod r)), ((v i).1 : ℤ) = target_of a_rest r}
        let eS : S1 ≃ S2 :=
          { toFun := fun ⟨w, hw⟩ =>
              ⟨fun i => w (eB.symm i), by
                rw [𝓎                , ← hw]
                exact 𝓿                 eB.symm _ _ (fun _ => rfl)⟩
            invFun := fun ⟨v, hv⟩ =>
              ⟨fun j => v (eB j), by
                rw [𝓎                , ← hv]
                exact 𝓿                 eB _ _ (fun _ => rfl)⟩
            left_inv := fun ⟨w, _⟩ => by apply Subtype.ext; ext j; simp
            right_inv := fun ⟨v, _⟩ => by apply Subtype.ext; ext i; simp }
        rw [𝒲                          , 𝒲                          ]
        have h1 : S1.toFinset.card = 𝒦            S1 := by
          rw [← 𝒶               ]
          refine 𝒳                  ?_
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have h2 : S2.toFinset.card = 𝒦            S2 := by
          rw [← 𝒶               ]
          refine 𝒳                  ?_
          exact
            { toFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mp                hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, 𝒰.mpr                hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [h1, h2]
        exact 𝒳                  eS
      rw [hcard_eq]
      have hnm1 : 1 ≤ n / m := 𝖂           hmn (by omega)
      have hBr1 : 1 ≤ 𝒦            (B_mod r) := le_trans hnm1 (hB_ge r)
      have hle := slice_card_le M (𝒦            (B_mod r)) hM hBr1 (target_of a_rest r)
      have hsqrt_le : 𝒪         ((n / m : ℕ) : ℝ) ≤ 𝒪         ((𝒦            (B_mod r) : ℕ) : ℝ) :=
        𝓶                 (by exact_mod_cast hB_ge r)
      have hsqrt_pos : 0 < 𝒪         ((n / m : ℕ) : ℝ) :=
        𝓺.mpr             (by exact_mod_cast (by omega : 0 < n / m))
      have hdiv_le : 4 / 𝒪         ((𝒦            (B_mod r) : ℕ) : ℝ) ≤
          4 / 𝒪         ((n / m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
      exact le_trans hle (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
    rw [hfiber_nat]
    push_cast
    calc ∑ a_rest : B_rest → Fin (M + 1),
          ∏ r : Fin d,
            ({w : B_mod r → Fin (M + 1) |
              ∑ j : B_mod r, ((w j).1 : ℤ) = target_of a_rest r}.ncard : ℝ)
        ≤ ∑ _a_rest : B_rest → Fin (M + 1),
          ∏ r : Fin d,
            ((4 / 𝒪         ((n / m : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ 𝒦            (B_mod r)) := by
          refine 𝒻                 fun a_rest _ => ?_
          refine 𝓭                   (fun _ _ => by positivity) fun r _ => hslice_r a_rest r
      _ = ((M + 1 : ℕ) : ℝ) ^ 𝒦            B_rest *
          ((4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ d *
            ((M + 1 : ℕ) : ℝ) ^ (∑ r : Fin d, 𝒦            (B_mod r))) := by
          rw [𝒸               , 𝒾               , 𝓊               , 𝒯               , nsmul_eq_mul,
            𝓲                      , 𝓵                , 𝒾               , 𝒯               ,
            𝓾                         ]
          push_cast
          rfl
      _ = (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ d * ((M + 1 : ℕ) : ℝ) ^ n := by
          rw [← mul_assoc, mul_comm (((M + 1 : ℕ) : ℝ) ^ 𝒦            B_rest), mul_assoc,
            ← pow_add, hcard_sum_eq]
      _ = (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ d * ((M : ℝ) + 1) ^ n := by
          push_cast
          rfl
  exact le_trans (by exact_mod_cast hcard_le_target) hTarget_card

private lemma eighth_root_bounds (n : ℕ) :
    let u := 𝓂        (𝓂        (𝓂        n))
    u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := by
  let a := 𝓂        n
  let b := 𝓂        a
  let u := 𝓂        b
  have hu1 : u * u ≤ b := 𝓪           b
  have hu2 : b < (u + 1) * (u + 1) := 𝓌                b
  have hb1 : b * b ≤ a := 𝓪           a
  have hb2 : a < (b + 1) * (b + 1) := 𝓌                a
  have ha1 : a * a ≤ n := 𝓪           n
  have ha2 : n < (a + 1) * (a + 1) := 𝓌                n
  have h1 : u ^ 4 ≤ a := by
    calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ b * b := 𝒹              hu1 hu1
      _ ≤ a := hb1
  have h2 : a < (u + 1) ^ 4 := by
    have hb_le : b + 1 ≤ (u + 1) * (u + 1) := hu2
    calc a < (b + 1) * (b + 1) := hb2
      _ ≤ ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) := 𝒹              hb_le hb_le
      _ = (u + 1) ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ a * a := 𝒹              h1 h1
      _ ≤ n := ha1
  · have ha_le : a + 1 ≤ (u + 1) ^ 4 := h2
    calc n < (a + 1) * (a + 1) := ha2
      _ ≤ (u + 1) ^ 4 * (u + 1) ^ 4 := 𝒹              ha_le ha_le
      _ = (u + 1) ^ 8 := by ring

private lemma cyclotomic_divisors_small (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
            𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) ≤
        ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) := by
  let C : ℝ := 2 * (120 + 6 * (16 : ℝ) ^ 7)
  let u₀ : ℕ := max 20 (𝕹        (C / ε) + 1)
  refine ⟨u₀ ^ 8, fun n hn => ?_⟩
  have hu₀20 : 20 ≤ u₀ := le_max_left _ _
  have hn1 : 1 ≤ n := by
    have : 1 ≤ u₀ ^ 8 := one_le_pow₀ (by omega)
    omega
  let u : ℕ := 𝓂        (𝓂        (𝓂        n))
  have hub := eighth_root_bounds n
  have hub1 : u ^ 8 ≤ n := hub.1
  have hub2 : n < (u + 1) ^ 8 := hub.2
  have hu_ge : u₀ ≤ u := by
    by_contra hlt
    have hle : u + 1 ≤ u₀ := by omega
    have hpow : (u + 1) ^ 8 ≤ u₀ ^ 8 := 𝒵                   hle 8
    omega
  have hu20 : 20 ≤ u := le_trans hu₀20 hu_ge
  have hu1_6 : (u + 1) ^ 6 ≤ 2 * u ^ 6 := by
    have hZ : ((u : ℤ) + 1) ^ 6 ≤ 2 * (u : ℤ) ^ 6 := by
      have hu20Z : (20 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu20
      have h1 : ((u : ℤ) + 1) ^ 6 = (u : ℤ) ^ 6 + 6 * (u : ℤ) ^ 5 + 15 * (u : ℤ) ^ 4 +
          20 * (u : ℤ) ^ 3 + 15 * (u : ℤ) ^ 2 + 6 * (u : ℤ) + 1 := by ring
      have hp1 : 20 * (u : ℤ) ^ 5 ≤ (u : ℤ) ^ 6 := by nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ u) 5]
      have hp2 : 400 * (u : ℤ) ^ 4 ≤ (u : ℤ) ^ 6 := by nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ u) 4]
      have hp3 : 8000 * (u : ℤ) ^ 3 ≤ (u : ℤ) ^ 6 := by nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ u) 3]
      have hp4 : 160000 * (u : ℤ) ^ 2 ≤ (u : ℤ) ^ 6 := by nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ u) 2]
      have hp5 : 3200000 * (u : ℤ) ≤ (u : ℤ) ^ 6 := by nlinarith
      have hp6 : (64000000 : ℤ) ≤ (u : ℤ) ^ 6 := by nlinarith
      nlinarith
    exact_mod_cast hZ
  have hm_lt : ∀ m : ℕ, 1 ≤ m → (𝒱           m) ^ 2 ≤ n → m < 6 * u ^ 6 := by
    intro m hm hφn
    have htot := two_mul_sq_le_nine_mul_totient_cube m hm
    have h4 : 4 * m ^ 4 ≤ 81 * n ^ 3 := by
      calc 4 * m ^ 4 = (2 * m ^ 2) ^ 2 := by ring
        _ ≤ (9 * (𝒱           m) ^ 3) ^ 2 := 𝒵                   htot 2
        _ = 81 * ((𝒱           m) ^ 2) ^ 3 := by ring
        _ ≤ 81 * n ^ 3 := 𝓆                   81 (𝒵                   hφn 3)
    have hlt3 : n ^ 3 < ((u + 1) ^ 8) ^ 3 := Nat.pow_lt_pow_left hub.2 (by omega)
    have h4lt : 4 * m ^ 4 < 4 * (3 * (u + 1) ^ 6) ^ 4 := by
      calc 4 * m ^ 4 ≤ 81 * n ^ 3 := h4
        _ < 81 * ((u + 1) ^ 8) ^ 3 := 𝕄                          hlt3 (by omega)
        _ = 81 * (u + 1) ^ 24 := by rw [← pow_mul]
        _ < 324 * (u + 1) ^ 24 := 𝕀                           (by omega) (by positivity)
        _ = 4 * (3 * (u + 1) ^ 6) ^ 4 := by ring
    have hmlt3 : m < 3 * (u + 1) ^ 6 := by
      by_contra hge
      have hpow : (3 * (u + 1) ^ 6) ^ 4 ≤ m ^ 4 := 𝒵                   (by omega) 4
      omega
    omega
  let SmallM : Finset ℕ := (𝓨          2 31).filter (fun m => (𝒱           m) ^ 2 ≤ n)
  let LargeM : Finset ℕ := (𝓨          2 (6 * u ^ 6)).filter
    (fun m => 7 ≤ 𝒱           m ∧ (𝒱           m) ^ 2 ≤ n)
  have hsub : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
        𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)} ⊆
      (⋃ m ∈ SmallM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}) ∪
      (⋃ m ∈ LargeM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}) := by
    intro a ⟨_, m, hm1, hφn, hdvd⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_eq : m = 1 := by omega
      rw [hm_eq] at hdvd
      exact cyclotomic_one_not_dvd_monicPoly _ hdvd
    by_cases hφ7 : 7 ≤ 𝒱           m
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨m, ?_, hdvd⟩)
      exact 𝒬.mpr                 ⟨𝓔.mpr              ⟨hm2, le_of_lt (hm_lt m hm1 hφn)⟩, hφ7, hφn⟩
    · refine Or.inl (Set.mem_iUnion₂.mpr ⟨m, ?_, hdvd⟩)
      have hφ6 : 𝒱           m ≤ 6 := by omega
      have htot := two_mul_sq_le_nine_mul_totient_cube m hm1
      have h2m : 2 * m ^ 2 ≤ 9 * 6 ^ 3 := le_trans htot (𝓆                   9 (𝒵                   hφ6 3))
      have hm31 : m ≤ 31 := by nlinarith
      exact 𝒬.mpr                 ⟨𝓔.mpr              ⟨hm2, hm31⟩, hφn⟩
  have hSmall_bound :
      ((⋃ m ∈ SmallM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}).ncard : ℝ) ≤
        (120 / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := by
    have hnc := ncard_biUnion_finset_le SmallM (fun m =>
      {a : Fin n → Fin (M + 1) | 𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)})
    calc ((⋃ m ∈ SmallM, _).ncard : ℝ)
        ≤ ∑ m ∈ SmallM, ({a : Fin n → Fin (M + 1) |
            𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) := by
          exact_mod_cast hnc
      _ ≤ ∑ _m ∈ SmallM, ((4 / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n) := by
          refine 𝒻                 fun m hm => ?_
          have hmIcc := (𝒬.mp                 hm).1
          have hm2 : 2 ≤ m := (𝓔.mp              hmIcc).1
          have hm31 : m ≤ 31 := (𝓔.mp              hmIcc).2
          have hu2_le : u ^ 2 ≤ n / m := by
            refine (𝕟                     (by omega : 0 < m)).mpr ?_
            have h31 : 31 ≤ u ^ 6 := by
              have : 20 ^ 6 ≤ u ^ 6 := 𝒵                   hu20 6
              omega
            calc u ^ 2 * m ≤ u ^ 2 * 31 := 𝓆                   _ hm31
              _ ≤ u ^ 2 * u ^ 6 := 𝓆                   _ h31
              _ = u ^ 8 := by ring
              _ ≤ n := hub.1
          have hmn : m ≤ n := by
            have : 31 ≤ u ^ 8 := le_trans (by norm_num : 31 ≤ 20 ^ 8) (𝒵                   hu20 8)
            omega
          have hcyc := cyclotomic_dvd_card_le M n m hM hm2 hmn
          have hsqrt : (u : ℝ) ≤ 𝒪         ((n / m : ℕ) : ℝ) := by
            rw [← 𝕖            (by positivity : (0 : ℝ) ≤ u)]
            exact 𝓶                 (by exact_mod_cast hu2_le)
          have hratio : 4 / 𝒪         ((n / m : ℕ) : ℝ) ≤ 4 / (u : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
          have h4u_le1 : 4 / (u : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : 4 ≤ u)
          have hφ1 : 1 ≤ 𝒱           m := 𝕷.mpr               (by omega)
          have hpow_le : (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ (𝒱           m) ≤ 4 / (u : ℝ) := by
            calc (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ (𝒱           m)
                ≤ (4 / (u : ℝ)) ^ (𝒱           m) := pow_le_pow_left₀ (by positivity) hratio _
              _ ≤ (4 / (u : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) h4u_le1 hφ1
              _ = 4 / (u : ℝ) := pow_one _
          exact le_trans hcyc (mul_le_mul_of_nonneg_right hpow_le (by positivity))
      _ = (SmallM.card : ℝ) * ((4 / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n) := by
          rw [𝒸               , nsmul_eq_mul]
      _ ≤ 30 * ((4 / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : SmallM.card ≤ 30 := by
            calc SmallM.card ≤ (𝓨          2 31).card := 𝕕                     _ _
              _ = 30 := by rw [𝕛           ]
          exact_mod_cast hcard
      _ = (120 / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := by ring
  have hLarge_bound :
      ((⋃ m ∈ LargeM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}).ncard : ℝ) ≤
        ((6 * (16 : ℝ) ^ 7) / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := by
    have hnc := ncard_biUnion_finset_le LargeM (fun m =>
      {a : Fin n → Fin (M + 1) | 𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)})
    calc ((⋃ m ∈ LargeM, _).ncard : ℝ)
        ≤ ∑ m ∈ LargeM, ({a : Fin n → Fin (M + 1) |
            𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ) := by
          exact_mod_cast hnc
      _ ≤ ∑ _m ∈ LargeM, (((16 : ℝ) / (u : ℝ)) ^ 7 * ((M + 1 : ℕ) : ℝ) ^ n) := by
          refine 𝒻                 fun m hm => ?_
          have hmF := 𝒬.mp                 hm
          have hm2 : 2 ≤ m := (𝓔.mp              hmF.1).1
          have hm_ub : m ≤ 6 * u ^ 6 := (𝓔.mp              hmF.1).2
          have hφ7 : 7 ≤ 𝒱           m := hmF.2.1
          have hmn : m ≤ n := by
            have h6 : 6 ≤ u ^ 2 := by nlinarith
            calc m ≤ 6 * u ^ 6 := hm_ub
              _ ≤ u ^ 2 * u ^ 6 := 𝓀                    _ h6
              _ = u ^ 8 := by ring
              _ ≤ n := hub.1
          have hdiv_ge : u ^ 2 / 8 ≤ n / m := by
            refine (𝕟                     (by omega : 0 < m)).mpr ?_
            have h8 : 8 * (u ^ 2 / 8) ≤ u ^ 2 := Nat.mul_div_le (u ^ 2) 8
            have h6 : 6 * (u ^ 2 / 8) ≤ u ^ 2 := by omega
            calc (u ^ 2 / 8) * m ≤ (u ^ 2 / 8) * (6 * u ^ 6) := 𝓆                   _ hm_ub
              _ = (6 * (u ^ 2 / 8)) * u ^ 6 := by ring
              _ ≤ u ^ 2 * u ^ 6 := 𝓀                    _ h6
              _ = u ^ 8 := by ring
              _ ≤ n := hub.1
          have h16_ge : u ^ 2 ≤ 16 * (n / m) := by
            have h8 : u ^ 2 ≤ 8 * (u ^ 2 / 8) + 7 := by omega
            have h400 : 400 ≤ u ^ 2 := by nlinarith
            omega
          have hsqrt : (u : ℝ) / 4 ≤ 𝒪         ((n / m : ℕ) : ℝ) := by
            rw [← 𝕖            (by positivity : (0 : ℝ) ≤ (u : ℝ) / 4)]
            refine 𝓶                 ?_
            have hR : ((u : ℝ) ^ 2) ≤ 16 * ((n / m : ℕ) : ℝ) := by exact_mod_cast h16_ge
            linarith
          have hratio : 4 / 𝒪         ((n / m : ℕ) : ℝ) ≤ 16 / (u : ℝ) := by
            have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) < (u : ℝ) / 4) hsqrt
            calc 4 / 𝒪         ((n / m : ℕ) : ℝ) ≤ 4 / ((u : ℝ) / 4) := h1
              _ = 16 / (u : ℝ) := by ring
          have h16u_le1 : 16 / (u : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : 16 ≤ u)
          have hpow_le : (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ (𝒱           m) ≤ (16 / (u : ℝ)) ^ 7 := by
            calc (4 / 𝒪         ((n / m : ℕ) : ℝ)) ^ (𝒱           m)
                ≤ (16 / (u : ℝ)) ^ (𝒱           m) := pow_le_pow_left₀ (by positivity) hratio _
              _ ≤ (16 / (u : ℝ)) ^ 7 := pow_le_pow_of_le_one (by positivity) h16u_le1 hφ7
          exact le_trans (cyclotomic_dvd_card_le M n m hM hm2 hmn)
            (mul_le_mul_of_nonneg_right hpow_le (by positivity))
      _ = (LargeM.card : ℝ) * (((16 : ℝ) / (u : ℝ)) ^ 7 * ((M + 1 : ℕ) : ℝ) ^ n) := by
          rw [𝒸               , nsmul_eq_mul]
      _ ≤ (6 * (u : ℝ) ^ 6) * (((16 : ℝ) / (u : ℝ)) ^ 7 * ((M + 1 : ℕ) : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : LargeM.card ≤ 6 * u ^ 6 := by
            calc LargeM.card ≤ (𝓨          2 (6 * u ^ 6)).card := 𝕕                     _ _
              _ ≤ 6 * u ^ 6 := by rw [𝕛           ]; omega
          exact_mod_cast hcard
      _ = ((6 * (16 : ℝ) ^ 7) / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := by
          have hu_ne : (u : ℝ) ≠ 0 := by positivity
          rw [div_pow]
          field_simp [hu_ne]
  have hunion : (({a : Fin n → Fin (M + 1) |
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ)) ≤
      ((120 / (u : ℝ)) + (6 * (16 : ℝ) ^ 7) / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := by
    have hnat := (𝓃                  hsub (𝓥            _)).trans (𝓦                  _ _)
    have hR : (({a : Fin n → Fin (M + 1) |
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ)) ≤
        ((⋃ m ∈ SmallM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}).ncard : ℝ) +
        ((⋃ m ∈ LargeM, {a : Fin n → Fin (M + 1) |
          𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}).ncard : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hCu : C / (u : ℝ) ≤ ε := by
    have h1 : C / ε ≤ (u₀ : ℝ) := by
      have hceil : C / ε ≤ (𝕹        (C / ε) : ℝ) := 𝔜           _
      have hle : 𝕹        (C / ε) ≤ u₀ := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans hceil (by exact_mod_cast hle)
    have h2 : C / ε ≤ (u : ℝ) := le_trans h1 (by exact_mod_cast hu_ge)
    rw [div_le_iff₀ (by positivity)]
    have h3 : C ≤ (u : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp h2
      linarith
    linarith
  have hden := pow_le_two_mul_denom hM hn1
  calc (({a : Fin n → Fin (M + 1) |
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
            𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ))
      ≤ ((120 / (u : ℝ)) + (6 * (16 : ℝ) ^ 7) / (u : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ n := hunion
    _ ≤ ((120 / (u : ℝ)) + (6 * (16 : ℝ) ^ 7) / (u : ℝ)) *
          (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [𝔐           , 𝔏           ] using hden
    _ = (C / (u : ℝ)) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by dsimp only [C]; ring
    _ ≤ ε * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hCu (by positivity)

end

/- ### Part 5: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Green93_green_93_variants_bskk_small_R1.H1 := by
  intro hH1 hH2 M hM1 hM33 ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨n₁, hn₁⟩ := linear_noncyc_divisors_small M hM1 (ε / 4) hε4
  obtain ⟨n₂, hn₂⟩ := cyclotomic_divisors_small M hM1 (ε / 4) hε4
  obtain ⟨n₃, hn₃⟩ := hH1 M hM1 hM33 (ε / 4) hε4
  obtain ⟨n₄, hn₄⟩ := hH2 M hM1 hM33 (ε / 4) hε4
  refine ⟨max 1 (max n₁ (max n₂ (max n₃ n₄))), fun n hn => ?_⟩
  have hn_ge1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h_n1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h_n2 : n₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have h_n3 : n₃ ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have h_n4 : n₄ ≤ n :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hsample := card_nonzero_constTerm M n hn_ge1
  let S_lin : Set (Fin n → Fin (M + 1)) :=
    {a | (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ q : ℤ[X], q.Monic ∧ q.natDegree = 1 ∧ q ≠ 𝒩                     2 ℤ ∧
        q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}
  let S_cyc : Set (Fin n → Fin (M + 1)) :=
    {a | (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ m : ℕ, 1 ≤ m ∧ (𝒱           m) ^ 2 ≤ n ∧
        𝒩                     m ℤ ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}
  let S_smallM : Set (Fin n → Fin (M + 1)) :=
    {a | (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 2 ≤ q.natDegree ∧ q.natDegree ^ 2 ≤ n ∧
        (∀ m : ℕ, 1 ≤ m → q ≠ 𝒩                     m ℤ) ∧
        (((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod ≤
          (101 : ℝ) / 100) ∧
        q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}
  let S_largeM : Set (Fin n → Fin (M + 1)) :=
    {a | (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ 2 ≤ q.natDegree ∧ q.natDegree ^ 2 ≤ n ∧
        (∀ m : ℕ, 1 ≤ m → q ≠ 𝒩                     m ℤ) ∧
        ((101 : ℝ) / 100 <
          ((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod) ∧
        q ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}
  have hcover : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree ^ 2 ≤ n ∧
        g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)} ⊆
      S_lin ∪ (S_cyc ∪ (S_smallM ∪ S_largeM)) := by
    intro a ⟨ha0, g, hg_m, hg_1, hg_sq, hg_dvd⟩
    obtain ⟨q, hq_m, hq_irr, hq_1, hq_le, hq_dvd_g⟩ := exists_irreducible_monic_dvd g hg_m hg_1
    have hq_dvd : q ∣ Green93.monicPoly fun j ↦ (a j : ℕ) := dvd_trans hq_dvd_g hg_dvd
    have hq_sq : q.natDegree ^ 2 ≤ n := le_trans (𝒵                   hq_le 2) hg_sq
    by_cases hcyc : ∃ m : ℕ, 1 ≤ m ∧ q = 𝒩                     m ℤ
    · obtain ⟨m, hm1, hqm⟩ := hcyc
      refine Or.inr (Or.inl ⟨ha0, m, hm1, ?_, hqm ▸ hq_dvd⟩)
      have hdeg_m : q.natDegree = 𝒱           m := by
        rw [hqm, 𝔟                               m ℤ]
      rwa [← hdeg_m]
    · push Not at hcyc
      by_cases hdeg1 : q.natDegree = 1
      · exact Or.inl ⟨ha0, q, hq_m, hdeg1, hcyc 2 (by omega), hq_dvd⟩
      · have hdeg2 : 2 ≤ q.natDegree := by omega
        rcases le_or_gt (((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod)
            ((101 : ℝ) / 100) with hle | hgt
        · exact Or.inr (Or.inr (Or.inl ⟨ha0, q, hq_m, hq_irr, hdeg2, hq_sq, hcyc, hle, hq_dvd⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨ha0, q, hq_m, hq_irr, hdeg2, hq_sq, hcyc, hgt, hq_dvd⟩))
  have hnc_nat : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree ^ 2 ≤ n ∧
        g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard ≤
      S_lin.ncard + S_cyc.ncard + S_smallM.ncard + S_largeM.ncard := by
    have h1 := 𝓃                  hcover (𝓥            _)
    have h2 := 𝓦                  S_lin (S_cyc ∪ (S_smallM ∪ S_largeM))
    have h3 := 𝓦                  S_cyc (S_smallM ∪ S_largeM)
    have h4 := 𝓦                  S_smallM S_largeM
    omega
  have hnc_real : (({a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ g : ℤ[X], g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree ^ 2 ≤ n ∧
        g ∣ Green93.monicPoly fun j ↦ (a j : ℕ)}.ncard : ℝ)) ≤
      (S_lin.ncard : ℝ) + (S_cyc.ncard : ℝ) + (S_smallM.ncard : ℝ) + (S_largeM.ncard : ℝ) := by
    exact_mod_cast hnc_nat
  have hb1 : (S_lin.ncard : ℝ) ≤ (ε / 4) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := hn₁ n h_n1
  have hb2 : (S_cyc.ncard : ℝ) ≤ (ε / 4) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := hn₂ n h_n2
  have hb3 : (S_smallM.ncard : ℝ) ≤ (ε / 4) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := hn₃ n h_n3
  have hb4 : (S_largeM.ncard : ℝ) ≤ (ε / 4) * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := hn₄ n h_n4
  have _ : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0}.ncard = M * (M + 1) ^ (n - 1) := hsample
  linarith

end OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1

/-!
# The low-Mahler-measure branch for small divisors in Green93

This is the exact hypothesis `H1` of the merged Left to Solve reduction #31861,
credited to the reduction author. Breuillard and Varjú, Acta Math. 223 (2019),
Proposition 38 gives a stronger estimate in this regime. We combine the
quantitative Mahler bound from the accepted proof author's accepted binary proof #6565 with
the coefficient height and alphabet-wide sparse count from the high-Mahler
branch of that reduction. These reused blocks are identified in the comments.
-/

open Polynomial Filter Asymptotics
open scoped Topology

namespace Green93LowMahler

/-
Extracted from the accepted Green93 proof in PR #6565.
https://github.com/lefttosolve2/open-math-agents/pull/6565
Original file: proofs/Green93.green_93.lean (Apache-2.0).
Git blob: 70cda63cc338e7d190a7f6408d7e9d461aaab39c.
SHA-256: d1615033e5728a6acd3778d78db4984eec7aded07979886cb802588706c582b1.

The original header credits reuse from Steven Enamakel's Green93 Breuillard–Varju
sibling proof (5c57b0f), adapted there from the odlyzko-poonen-lean project at
e79540e23d591907eed55268f1ada10340d1de69, (c) 2026 Constantin Kogler, 0BSD.
-/

namespace OdlyzkoPoonen
open Polynomial
def HasCyclotomicDivisor (p : ℤ[X]) : Prop :=
  ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ p
lemma cyclotomic_dvd_iff_rational (k : ℕ) (p : ℤ[X]) :
    cyclotomic k ℤ ∣ p ↔ cyclotomic k ℚ ∣ p.map (𝒜               ℚ) := by
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (cyclotomic.isPrimitive k ℤ),
    map_cyclotomic_int]
end OdlyzkoPoonen

section
open scoped Classical
namespace OdlyzkoPoonen
lemma mahler_log_lower_of_parameter_budget {L k n s S B m : ℝ}
    (hL : 1 ≤ L) (hlog : 3040 ≤ 𝒞        L)
    (hk : L ≤ k) (hkup : k ≤ 2 * L)
    (hn : L ^ 2 * 𝒞        L ≤ n)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2)
    (hS : S ≤ 256 * L ^ 4 * 𝒞        L)
    (hB : 0 ≤ B) (hBup : B ≤ 20 * L) (hm : 0 ≤ m)
    (hmain : k * n / 2 ≤ (k ^ 2 + k + 2 * s) * B + (k + s) * (k + S) * m) :
    1 / (18576 * L ^ 3) ≤ m := by
  have hL0 : 0 < L := by linarith
  have hl1 : 1 ≤ 𝒞        L := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hA : k ^ 2 + k + 2 * s ≤ 38 * L ^ 2 := by
    have hk2 : k ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hk0 hkup 2
    nlinarith
  have hks : k + s ≤ 18 * L ^ 2 := by linarith
  have hL4 : L ≤ L ^ 4 * 𝒞        L := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl1
  have hkS : k + S ≤ 258 * L ^ 4 * 𝒞        L := by linarith
  have hcost : (k ^ 2 + k + 2 * s) * B ≤ 760 * L ^ 3 := by
    calc
      _ ≤ (38 * L ^ 2) * (20 * L) := mul_le_mul hA hBup hB (by positivity)
      _ = _ := by ring
  have hcoeff : (k + s) * (k + S) ≤ 4644 * L ^ 6 * 𝒞        L := by
    calc
      _ ≤ (k + s) * (258 * L ^ 4 * 𝒞        L) :=
        mul_le_mul_of_nonneg_left hkS (by linarith)
      _ ≤ (18 * L ^ 2) * (258 * L ^ 4 * 𝒞        L) :=
        mul_le_mul_of_nonneg_right hks (by positivity)
      _ = _ := by ring
  have hlower : L ^ 3 * 𝒞        L / 2 ≤ k * n / 2 := by
    have hnn : 0 ≤ n := (by positivity : 0 ≤ L ^ 2 * 𝒞        L).trans hn
    have h := mul_le_mul hk hn (by positivity : 0 ≤ L ^ 2 * 𝒞        L) hk0
    nlinarith
  have hmain' : L ^ 3 * 𝒞        L / 2 ≤
      760 * L ^ 3 + (4644 * L ^ 6 * 𝒞        L) * m := by
    exact hlower.trans (hmain.trans (add_le_add hcost (mul_le_mul_of_nonneg_right hcoeff hm)))
  have hquarter : 760 * L ^ 3 ≤ L ^ 3 * 𝒞        L / 4 := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ L ^ 3)
    nlinarith
  apply (div_le_iff₀ (show 0 < 18576 * L ^ 3 by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < L ^ 3 * 𝒞        L by positivity)).mp
  nlinarith [hmain', hquarter]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma mahler_parameter_ceil_bounds {L : ℝ} (hL : 1 ≤ L)
    (hlog : 3040 ≤ 𝒞        L) :
    L ≤ (⌈L⌉₊ : ℝ) ∧ (⌈L⌉₊ : ℝ) ≤ 2 * L ∧
      L ^ 2 * 𝒞        L ≤ (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ∧
      (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ≤ 2 * L ^ 2 * 𝒞        L ∧
      L ≤ (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ∧
      1 < (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog1 : 1 ≤ 𝒞        L := by linarith
  have hsq : L ≤ L ^ 2 := by nlinarith
  have hscale : L ≤ L ^ 2 * 𝒞        L :=
    hsq.trans (le_mul_of_one_le_right (sq_nonneg L) hlog1)
  have hn := 𝔜           (L ^ 2 * 𝒞        L)
  have hkupper := 𝔦                   hL0
  have hnupper := 𝔦                   (hL0.trans hscale)
  have hlarge : 2 ≤ L ^ 2 * 𝒞        L := by
    have := mul_le_mul_of_nonneg_left hlog (sq_nonneg L)
    nlinarith
  exact ⟨𝔜           L, by linarith, hn, by linarith,
    hscale.trans hn, by linarith⟩
lemma mahler_prime_scale_log_lower {L n : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hn : L ^ 2 * 𝒞        L ≤ n) :
    2 * 𝒞        L ≤ 𝒞        n := by
  have hL0 : 0 < L := by linarith
  have hsq : L ^ 2 ≤ n := (le_mul_of_one_le_right (sq_nonneg L) hlog).trans hn
  simpa only [𝓇           , 𝓷             ] using
    𝓁               (sq_pos_of_pos hL0) hsq
lemma mahler_prime_card_budget {L n s : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hn : L ^ 2 * 𝒞        L ≤ n)
    (hnup : n ≤ 2 * L ^ 2 * 𝒞        L)
    (hs : s ≤ 16 * n / 𝒞        n) : s ≤ 16 * L ^ 2 := by
  have hlogn := mahler_prime_scale_log_lower hL hlog hn
  have hpos : 0 < 𝒞        n := by linarith
  apply hs.trans
  apply (div_le_iff₀ hpos).mpr
  have h := mul_le_mul_of_nonneg_left hlogn (show 0 ≤ 16 * L ^ 2 by positivity)
  nlinarith
lemma mahler_prime_sum_budget {L n s S : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hnup : n ≤ 2 * L ^ 2 * 𝒞        L)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2) (hS : S ≤ s * (8 * n)) :
    S ≤ 256 * L ^ 4 * 𝒞        L := by
  calc
    S ≤ s * (8 * n) := hS
    _ ≤ s * (8 * (2 * L ^ 2 * 𝒞        L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnup (by norm_num)) hs
    _ ≤ (16 * L ^ 2) * (8 * (2 * L ^ 2 * 𝒞        L)) :=
      mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = _ := by ring
lemma mahler_bad_prime_log_budget {d L n : ℝ} (hd : 0 < d)
    (hLd : 𝒞        d = L) (hL : 1 ≤ L) (hlog : 3040 ≤ 𝒞        L)
    (hn : L ^ 2 * 𝒞        L ≤ n) : 𝒞        (2 * d ^ 4) ≤ n / 2 := by
  rw [𝓽            (by norm_num) (pow_ne_zero _ hd.ne'), 𝓇           , hLd]
  have htwo := 𝓖                          (by norm_num : (0 : ℝ) < 2)
  have hsq : L ≤ L ^ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hlog (sq_nonneg L)
  norm_num at htwo ⊢
  nlinarith
lemma mahler_node_log_budget {d L k s : ℝ} (hd : 1 ≤ d)
    (hLd : 𝒞        d = L) (hL : 1 ≤ L) (hk : L ≤ k) (hkup : k ≤ 2 * L)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2) :
    0 ≤ 𝒞        (d * (k + s)) ∧ 𝒞        (d * (k + s)) ≤ 20 * L := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  have hks : 1 ≤ k + s := by linarith
  have hks0 : 0 < k + s := by linarith
  have hsq : L ≤ L ^ 2 := by nlinarith
  have hksup : k + s ≤ 18 * L ^ 2 := by linarith
  refine ⟨𝓱               (by nlinarith), ?_⟩
  rw [𝓽            hd0.ne' hks0.ne', hLd]
  have hb := 𝓁               hks0 hksup
  rw [𝓽            (by norm_num) (pow_ne_zero _ hL0.ne'), 𝓇           ] at hb
  have h18 := 𝓖                          (by norm_num : (0 : ℝ) < 18)
  have hl := 𝓖                          hL0
  norm_num at hb h18
  linarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma taylor_X_sub_C_self {R : Type*} [CommRing R] (a : R) :
    taylor a (X - C a) = X := by simp
lemma taylor_coeff_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r k : ℕ) (Q : R[X]) :
    (taylor a ((X - C a) ^ r * Q)).coeff k =
      if r ≤ k then (taylor a Q).coeff (k - r) else 0 := by
  rw [taylor_mul, taylor_pow, taylor_X_sub_C_self, coeff_X_pow_mul']
lemma hasseDeriv_eval_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r : ℕ) (Q : R[X]) :
    (hasseDeriv r ((X - C a) ^ r * Q)).eval a = Q.eval a := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul]
  simp
lemma hasseDeriv_eval_pow_X_sub_C_mul_of_lt {R : Type*} [CommRing R]
    (a : R) {r k : ℕ} (hkr : k < r) (Q : R[X]) :
    (hasseDeriv k ((X - C a) ^ r * Q)).eval a = 0 := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul, if_neg (not_le.mpr hkr)]
lemma prod_X_sub_C_factor_at {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (∏ i ∈ s, (X - C (x i))) =
      (X - C a) ^ (s.filter (fun i ↦ x i = a)).card *
        ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (X - C (x i)) := by
  conv_lhs => rw [← ę                                      s (fun i ↦ x i = a)
    (fun i ↦ (X - C (x i) : R[X]))]
  congr 1
  calc
    _ = ∏ _i ∈ s.filter (fun i ↦ x i = a), (X - C a : R[X]) := by
      apply 𝒴                 rfl
      intro i hi
      rw [(𝒬.mp                 hi).2]
    _ = _ := by rw [𝓵                ]
lemma hasseDeriv_prod_X_sub_C_eval_multiplicity {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (hasseDeriv (s.filter (fun i ↦ x i = a)).card
      (∏ i ∈ s, (X - C (x i)))).eval a =
      ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (a - x i) := by
  rw [prod_X_sub_C_factor_at s x a, hasseDeriv_eval_pow_X_sub_C_mul]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
lemma hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) {k : ℕ}
    (hk : k < (s.filter (fun i ↦ x i = a)).card) :
    (hasseDeriv k (∏ i ∈ s, (X - C (x i)))).eval a = 0 := by
  rw [prod_X_sub_C_factor_at s x a]
  exact hasseDeriv_eval_pow_X_sub_C_mul_of_lt a hk _
end OdlyzkoPoonen

noncomputable section
namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
def rootPrefixPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : R[X] := ∏ i ∈ 𝓯          j, (X - C (x i))
def rootPrefixMultiplicity {R : Type*} {n : ℕ} (x : Fin n → R) (i : Fin n) : ℕ :=
  ((𝓯          i).filter (fun j ↦ x j = x i)).card
def confluentVandermonde {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ (j.val.choose (rootPrefixMultiplicity x i) : R) *
    x i ^ (j.val - rootPrefixMultiplicity x i)
lemma rootPrefixPolynomial_monic {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).Monic := by
  exact monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))
lemma rootPrefixPolynomial_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).natDegree = j.val := by
  rw [rootPrefixPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Fin.card_Iio]
lemma rootPrefixMultiplicity_lt_later_count {R : Type*} {n : ℕ}
    (x : Fin n → R) {i j : Fin n} (hij : i < j) :
    rootPrefixMultiplicity x i < ((𝓯          j).filter (fun k ↦ x k = x i)).card := by
  have hi : i ∉ (𝓯          i).filter (fun k ↦ x k = x i) := by simp
  have hsub : insert i ((𝓯          i).filter (fun k ↦ x k = x i)) ⊆
      (𝓯          j).filter (fun k ↦ x k = x i) := by
    intro k hk
    rcases 𝕧.mp                 hk with rfl | hk
    · simp [hij]
    · obtain ⟨hk, he⟩ := 𝒬.mp                 hk
      exact 𝒬.mpr                 ⟨𝕵.mpr              ((𝕵.mp              hk).trans hij), he⟩
  have hc := 𝓛                   hsub
  rw [Ĩ                            hi] at hc
  exact hc
lemma hasseDeriv_eval_eq_sum_fin {R : Type*} [CommRing R] (a : R) (k : ℕ)
    {n : ℕ} (P : R[X]) (hP : P.natDegree < n) :
    (hasseDeriv k P).eval a =
      ∑ j : Fin n, (j.val.choose k : R) * a ^ (j.val - k) * P.coeff j.val := by
  conv_lhs => rw [P.as_sum_range' n hP]
  rw [map_sum, eval_finsetSum, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (j.choose k : R) * a ^ (j - k) * P.coeff j)]
  apply 𝒽                rfl
  intro j hj
  simp only [hasseDeriv_monomial, eval_monomial]
  ring
lemma confluentVandermonde_mul_coefficients {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (P : Fin n → R[X]) (hP : ∀ j, (P j).natDegree < n) :
    confluentVandermonde x * 𝕁         (fun i j : Fin n ↦ (P j).coeff i.val) =
      𝕁         (fun i j ↦ (hasseDeriv (rootPrefixMultiplicity x i) (P j)).eval (x i)) := by
  ext i j
  simp only [Č               , ċ              ]
  rw [hasseDeriv_eval_eq_sum_fin _ _ _ (hP j)]
  rfl
lemma confluentVandermonde_newton_lowerTriangular {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) :
    (𝕁         (fun i j : Fin n ↦ (hasseDeriv (rootPrefixMultiplicity x i)
      (rootPrefixPolynomial x j)).eval (x i))).IsLowerTriangular := by
  intro i j hij
  exact hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt _ _ _
    (rootPrefixMultiplicity_lt_later_count x hij)
lemma confluentVandermonde_newton_diagonal {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (hasseDeriv (rootPrefixMultiplicity x i) (rootPrefixPolynomial x i)).eval (x i) =
      ∏ j ∈ (𝓯          i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  exact hasseDeriv_prod_X_sub_C_eval_multiplicity _ _ _
lemma det_confluentVandermonde {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) :
    (confluentVandermonde x).det =
      ∏ i : Fin n, ∏ j ∈ (𝓯          i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  have hc : (𝕁         (fun i j : Fin n ↦ (rootPrefixPolynomial x j).coeff i.val)).det = 1 :=
    ď                              _ (rootPrefixPolynomial_natDegree x) (rootPrefixPolynomial_monic x)
  have he := congrArg đ          (confluentVandermonde_mul_coefficients x
    (rootPrefixPolynomial x) (fun j ↦ (rootPrefixPolynomial_natDegree x j).trans_lt j.isLt))
  rw [Ď             , hc, mul_one,
    č                               _ (confluentVandermonde_newton_lowerTriangular x)] at he
  rw [he]
  exact 𝒴                 rfl (fun i _ ↦ confluentVandermonde_newton_diagonal x i)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma norm_det_le_factorial_mul_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * ∏ i, b i := by
  classical
  rw [Đ                ]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, b i := by
      apply 𝒻                
      intro σ hσ
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [norm_mul, hs, one_mul, norm_prod]
      calc
        _ ≤ ∏ i, b (σ i) := 𝓭                   (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
        _ = _ := Equiv.prod_comp σ b
    _ = _ := by simp [Ĉ                ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma norm_confluentVandermonde_entry_le {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    ‖confluentVandermonde x i j‖ ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n := by
  have hc : ((j.val.choose (rootPrefixMultiplicity x i) : ℕ) : ℝ) ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i := by
    exact_mod_cast (Nat.choose_le_pow j.val (rootPrefixMultiplicity x i)).trans
      (𝒵                   j.isLt.le _)
  have hm : ‖x i‖ ^ (j.val - rootPrefixMultiplicity x i) ≤ (max 1 ‖x i‖) ^ n := by
    calc
      _ ≤ (max 1 ‖x i‖) ^ (j.val - rootPrefixMultiplicity x i) :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans j.isLt.le)
  simp only [confluentVandermonde, norm_mul, ĉ                   , norm_pow]
  exact mul_le_mul hc hm (by positivity) (by positivity)
lemma norm_det_confluentVandermonde_le {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by
  have h := norm_det_le_factorial_mul_prod (confluentVandermonde x)
    (fun i ↦ (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n)
    (norm_confluentVandermonde_entry_le x)
  simpa only [𝓲                      , ← 𝓾                         , ← 𝓠              , mul_assoc] using h
lemma norm_det_confluentVandermonde_le_power {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n : ℝ) ^ (n + ∑ i, rootPrefixMultiplicity x i) * (∏ i, max 1 ‖x i‖) ^ n := by
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := norm_det_confluentVandermonde_le x
    _ ≤ (n : ℝ) ^ n * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by gcongr
    _ = _ := by rw [pow_add]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators Classical
lemma card_repeated_family {ι β : Type*} [Fintype ι] [Fintype β] (w : ι → ℕ) :
    𝒦            (Σ t, Fin (w t) × β) = 𝒦            β * ∑ t, w t := by
  simp only [𝕝                 , 𝔩                , 𝒯               ]
  rw [← 𝔓             , 𝔎           ]
lemma repeated_root_fiber_count {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2)) (t : ι) (a : β) :
    (𝒥.filter           (fun j : (Σ t, Fin (w t) × β) ↦ x j.1 j.2.2 = x t a)).card = w t := by
  have hxy (u : ι) (b : β) : x u b = x t a ↔ u = t ∧ b = a := by
    constructor
    · intro he
      exact Prod.mk.inj (hx he)
    · rintro ⟨rfl, rfl⟩
      rfl
  have he := 𝕭                (R := ℕ)
    (fun j : (Σ t, Fin (w t) × β) ↦ x j.1 j.2.2 = x t a) 𝒥          
  simp only [𝔃          ] at he
  rw [← he]
  simp only [𝕠                , 𝕍                    , hxy]
  rw [𝓗                    t]
  · simp
  · intro u hu hut
    simp [hut]
  · simp
lemma rootPrefixMultiplicity_repeated_le {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2))
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β)) (i : Fin n) :
    rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i ≤ w (e i).1 := by
  have he := e.sum_comp (fun j : (Σ t, Fin (w t) × β) ↦
    if x j.1 j.2.2 = x (e i).1 (e i).2.2 then (1 : ℕ) else 0)
  simp only [𝕭               , 𝔃          ] at he
  rw [repeated_root_fiber_count w x hx] at he
  calc
    _ ≤ (𝒥.filter           (fun j ↦ x (e j).1 (e j).2.2 = x (e i).1 (e i).2.2)).card :=
      𝓛                   (𝔵                           _ (𝓰                  _))
    _ = _ := he
lemma sum_rootPrefixMultiplicity_repeated_le {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2))
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β)) :
    (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      𝒦            β * ∑ t, w t ^ 2 := by
  calc
    _ ≤ ∑ i : Fin n, w (e i).1 :=
      𝒻                 (fun i _ ↦ rootPrefixMultiplicity_repeated_le w x hx e i)
    _ = ∑ j : (Σ t, Fin (w t) × β), w j.1 := e.sum_comp (fun j ↦ w j.1)
    _ = _ := by
      simp only [𝕠                , 𝒸               ,
        𝒾               , 𝔩                , 𝒯               , nsmul_eq_mul, 𝔃          ]
      rw [𝓜             ]
      apply 𝒽                rfl
      intro t ht
      ring
lemma card_repeated_option_family {ι β : Type*} [Fintype ι] [Fintype β] (k : ℕ) :
    𝒦            (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β) =
      𝒦            β * (k + 𝒦            ι) := by
  rw [card_repeated_family]
  simp [𝔞                 ]
end OdlyzkoPoonen

open Polynomial
namespace OdlyzkoPoonen
noncomputable def polynomialRootPowers {R : Type*} [CommRing R]
    (p : R[X]) (k : ℕ) : R[X] :=
  (p.map (𝓹            : R →+* R[X])).resultant
    (𝓹            (X : R[X]) - X ^ k) p.natDegree k
theorem polynomialRootPowers_eq_prod_of_splits {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) (hp : p.Splits) (k : ℕ) :
    polynomialRootPowers p k = C (p.leadingCoeff ^ k) *
      (p.roots.map (fun z ↦ X - C (z ^ k))).prod := by
  have hs := hp.map (𝓹            : R →+* R[X])
  have hd : (C (X : R[X]) - X ^ k).natDegree ≤ k := by
    exact (natDegree_sub_le _ _).trans (by simp)
  have h := resultant_eq_prod_eval (p.map (𝓹            : R →+* R[X]))
    (C (X : R[X]) - X ^ k) k hd hs
  rw [natDegree_map_eq_of_injective C_injective] at h
  rw [polynomialRootPowers, h]
  rw [leadingCoeff_map_of_injective C_injective,
    hp.roots_map_of_injective C_injective]
  simp only [← map_pow, 𝓚               , 𝔗                  ,
    eval_sub, eval_C, eval_pow, eval_X]
theorem polynomialRootPowers_eq_prod (p : ℂ[X]) (k : ℕ) :
    polynomialRootPowers p k = C (p.leadingCoeff ^ k) *
      (p.roots.map (fun z ↦ X - C (z ^ k))).prod :=
  polynomialRootPowers_eq_prod_of_splits p (IsAlgClosed.splits p) k
theorem polynomialRootPowers_leadingCoeff_of_splits {R : Type*}
    [CommRing R] [IsDomain R] (p : R[X]) (hp : p.Splits) (k : ℕ) :
    (polynomialRootPowers p k).leadingCoeff = p.leadingCoeff ^ k := by
  rw [polynomialRootPowers_eq_prod_of_splits p hp k, leadingCoeff_mul, leadingCoeff_C,
    (monic_multiset_prod_of_monic p.roots (fun z ↦ X - C (z ^ k))
      (fun z _ ↦ monic_X_sub_C (z ^ k))).leadingCoeff, mul_one]
theorem polynomialRootPowers_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : 𝒢                  φ) (p : R[X]) (k : ℕ) :
    (polynomialRootPowers p k).map φ = polynomialRootPowers (p.map φ) k := by
  unfold polynomialRootPowers
  change (𝔄                     φ)
    ((p.map C).resultant (C (X : R[X]) - X ^ k) p.natDegree k) = _
  rw [← resultant_map_map _ _ _ _ (𝔄                     φ),
    natDegree_map_eq_of_injective hφ]
  have hc : (𝔄                     φ).comp (𝓹            : R →+* R[X]) =
      (𝓹            : S →+* S[X]).comp φ := by
    ext a
    simp
  congr 1
  · rw [𝓑                 , 𝓑                 , hc]
  · simp only [𝕊                 , 𝔖                 ,
      𝖌               , 𝔡               , 𝖘                        ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma max_one_norm_pow (z : ℂ) (q : ℕ) :
    max 1 ‖z ^ q‖ = (max 1 ‖z‖) ^ q := by
  rw [norm_pow]
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg z) h), one_pow]
  · have h' : 1 ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (one_le_pow₀ h')]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
lemma prod_max_norm_root_powers {β : Type*} [Fintype β] (α : β → ℂ) (r : ℕ) :
    (∏ a, max 1 ‖α a ^ r‖) = (∏ a, max 1 ‖α a‖) ^ r := by
  simp only [max_one_norm_pow, 𝓠              ]
lemma prod_max_norm_eq_mahler_of_factorization {β : Type*} [Fintype β]
    (α : β → ℂ) {f : ℂ[X]} (hf : f = ∏ a, (X - C (α a))) :
    (∏ a, max 1 ‖α a‖) = f.mahlerMeasure := by
  rw [hf]
  simp only [𝓣                           ]
  rw [prod_mahlerMeasure_eq_mahlerMeasure_prod]
  simp only [𝓚               , 𝓳                , mahlerMeasure_X_sub_C]
lemma prod_max_norm_repeated_root_powers {ι β : Type*} [Fintype ι] [Fintype β]
    (w r : ι → ℕ) (α : β → ℂ) {f : ℂ[X]}
    (hf : f = ∏ a, (X - C (α a))) {n : ℕ}
    (e : Fin n ≃ (Σ t, Fin (w t) × β)) :
    (∏ i, max 1 ‖α (e i).2.2 ^ r (e i).1‖) =
      f.mahlerMeasure ^ (∑ t, r t * w t) := by
  calc
    _ = ∏ j : (Σ t, Fin (w t) × β), max 1 ‖α j.2.2 ^ r j.1‖ :=
      e.prod_comp (fun j ↦ max 1 ‖α j.2.2 ^ r j.1‖)
    _ = ∏ t, (∏ a, max 1 ‖α a ^ r t‖) ^ w t := by
      simp only [𝕜                 , 𝕆                     , 𝓵                ,
        𝒾               , 𝒯               ]
    _ = ∏ t, f.mahlerMeasure ^ (r t * w t) := by
      simp only [prod_max_norm_root_powers, prod_max_norm_eq_mahler_of_factorization α hf,
        ← pow_mul]
    _ = _ := 𝓾                          _ _ _
lemma prod_max_norm_option_root_powers {ι β : Type*} [Fintype ι] [Fintype β]
    (k : ℕ) (p : ι → ℕ) (α : β → ℂ) {f : ℂ[X]}
    (hf : f = ∏ a, (X - C (α a))) {n : ℕ}
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β)) :
    (∏ i, max 1 ‖α (e i).2.2 ^ (e i).1.elim 1 p‖) =
      f.mahlerMeasure ^ (k + ∑ i, p i) := by
  rw [prod_max_norm_repeated_root_powers (fun t : Option ι ↦ t.elim k (fun _ ↦ 1))
    (fun t ↦ t.elim 1 p) α hf e]
  simp [𝔞                 ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma exists_injective_complex_root_family {f : ℂ[X]} (hf : f.Monic)
    (hn : f.roots.Nodup) :
    ∃ x : Fin f.natDegree → ℂ, 𝒢                  x ∧
      (∀ i, x i ∈ f.roots) ∧ f = ∏ i, (X - C (x i)) := by
  let S := f.roots.toFinset
  have hc : 𝒦            S = f.natDegree := by
    rw [𝒶               , 𝖙                               hn,
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
  let e : Fin f.natDegree ≃ S := (𝔁                        hc).symm
  refine ⟨(fun i ↦ (e i : ℂ)), Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro i
    exact 𝓉.mp                     (e i).property
  · calc
      f = (f.roots.map (fun z ↦ X - C z)).prod :=
        (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
      _ = ∏ z ∈ S, (X - C z) := by
        rw [𝓣                           ]
        dsimp [S]
        rw [hn.dedup]
      _ = ∏ z : S, (X - C (z : ℂ)) := (Ě                    _ _).symm
      _ = ∏ i : Fin f.natDegree, (X - C (e i : ℂ)) :=
        (e.prod_comp (fun z : S ↦ (X - C (z : ℂ)))).symm
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma root_ne_zero_of_constant_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hP : P.coeff 0 ≠ 0) {x : K}
    (hx : x ∈ P.rootSet K) : x ≠ 0 := by
  intro hx0
  have he := aeval_eq_zero_of_mem_rootSet hx
  rw [hx0] at he
  apply hP
  apply (algebraMap F K).injective
  rw [map_zero (algebraMap F K), coeff_zero_eq_aeval_zero']
  exact he
lemma exists_algEquiv_map_root {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) {x y : K} (hx : x ∈ P.rootSet K)
    (hy : y ∈ P.rootSet K) : ∃ σ : K ≃ₐ[F] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (𝔇                               y)
  rw [← minpoly.eq_of_irreducible_of_monic hirr
    (aeval_eq_zero_of_mem_rootSet hy) hmonic]
  exact aeval_eq_zero_of_mem_rootSet hx
lemma algEquiv_map_mem_rootSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {x : K}
    (hx : x ∈ P.rootSet K) : σ x ∈ P.rootSet K :=
  rootSet_mapsTo σ.toAlgHom hx
lemma exists_algEquiv_map_primitiveRoot {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {r : ℕ} (hr : 0 < r) {x y : K}
    (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y r) :
    ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (𝔇                               y)
  rw [← cyclotomic_eq_minpoly_rat hy hr, cyclotomic_eq_minpoly_rat hx hr]
  exact minpoly.aeval ℚ x
lemma rootSet_nonempty_of_splits_of_irreducible {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hmonic : P.Monic) (hirr : Irreducible P)
    (hsplit : (P.map (algebraMap F K)).Splits) : (P.rootSet K).Nonempty := by
  have hdegree : (P.map (algebraMap F K)).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap F K).injective]
    exact hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdegree)
  refine ⟨x, hmonic.mem_rootSet.mpr ?_⟩
  simpa only [eval_map, aeval_def] using hx
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma pow_injective_of_no_positive_power_eq_one {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) :
    𝒢                  (fun k : ℕ ↦ a ^ k) := by
  intro m n he
  change a ^ m = a ^ n at he
  wlog hmn : m ≤ n generalizing m n
  · exact (this he.symm (le_of_not_ge hmn)).symm
  by_contra hne
  have hlt : m < n := lt_of_le_of_ne hmn hne
  have hpow : a ^ m * a ^ (n - m) = a ^ m * 1 := by
    rw [← pow_add, 𝔰                 hmn, ← he, mul_one]
  exact hno (n - m) (Nat.sub_pos_of_lt hlt) (mul_left_cancel₀ (pow_ne_zero _ ha) hpow)
lemma algEquiv_iterated_power_relation {F K : Type*} [Field F] [Field K]
    [Algebra F K] (σ : K ≃ₐ[F] K) {a : K} {r s : ℕ}
    (h : (σ a) ^ s = a ^ r) (m : ℕ) :
    ((σ ^ m) a) ^ (s ^ m) = a ^ (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (σ (((σ ^ m) a) ^ (s ^ m))) ^ s := by
        rw [pow_succ' σ, AlgEquiv.mul_apply, pow_succ s, pow_mul, map_pow]
      _ = (σ (a ^ (r ^ m))) ^ s := by rw [ih]
      _ = ((σ a) ^ s) ^ (r ^ m) := by rw [map_pow, pow_right_comm]
      _ = a ^ (r ^ (m + 1)) := by rw [h, ← pow_mul, pow_succ']
lemma exists_positive_algEquiv_power_fix_root {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {a : K} (ha : a ∈ P.rootSet K) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a := by
  classical
  let ρ : (K ≃ₐ[F] K) →* Equiv.Perm (P.rootSet K) :=
    MulAction.toPermHom _ _
  refine ⟨orderOf (ρ σ), orderOf_pos _, ?_⟩
  have h : ρ (σ ^ orderOf (ρ σ)) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  have hx := congrArg (fun τ : Equiv.Perm (P.rootSet K) ↦ (τ ⟨a, ha⟩).val) h
  exact hx
lemma eq_exponents_of_periodic_algEquiv_power_relation {F K : Type*} [Field F]
    [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) {a : K} (ha : a ≠ 0)
    (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) {r s m : ℕ} (hm : 0 < m)
    (hperiod : (σ ^ m) a = a) (h : (σ a) ^ s = a ^ r) : r = s := by
  have he := algEquiv_iterated_power_relation σ h m
  rw [hperiod] at he
  have hnat := pow_injective_of_no_positive_power_eq_one ha hno he
  exact (Nat.pow_left_injective hm.ne' hnat).symm
lemma eq_exponents_of_conjugate_root_powers {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {a b : K}
    (ha : a ∈ P.rootSet K) (hb : b ∈ P.rootSet K)
    (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) {r s : ℕ} (he : a ^ r = b ^ s) : r = s := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_root hmonic hirr ha hb
  obtain ⟨m, hm, hperiod⟩ := exists_positive_algEquiv_power_fix_root σ ha
  exact eq_exponents_of_periodic_algEquiv_power_relation σ
    (root_ne_zero_of_constant_ne_zero hconst ha) hno hm hperiod (by rw [hσ]; exact he.symm)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma root_pow_ne_one_of_no_cyclotomic {K : Type*} [Field K] [CharZero K]
    {J : ℤ[X]} (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hcyc : ¬ HasCyclotomicDivisor J) {a : K}
    (ha : a ∈ (J.map (𝒜               ℚ)).rootSet K) {r : ℕ} (hr : 0 < r) :
    a ^ r ≠ 1 := by
  intro he
  have hfinite : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, he⟩
  have horder := hfinite.orderOf_pos
  have hmin : J.map (𝒜               ℚ) = minpoly ℚ a :=
    minpoly.eq_of_irreducible_of_monic hirr (aeval_eq_zero_of_mem_rootSet ha) (hmonic.map _)
  have heq : cyclotomic (orderOf a) ℚ = J.map (𝒜               ℚ) :=
    (cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf a) horder).trans hmin.symm
  apply hcyc
  refine ⟨orderOf a, horder, (cyclotomic_dvd_iff_rational _ _).mpr ?_⟩
  rw [heq]
lemma eq_exponents_of_noncyclotomic_root_powers {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {a b : K}
    (ha : a ∈ (J.map (𝒜               ℚ)).rootSet K)
    (hb : b ∈ (J.map (𝒜               ℚ)).rootSet K) {r s : ℕ}
    (he : a ^ r = b ^ s) : r = s := by
  apply eq_exponents_of_conjugate_root_powers (hmonic.map _) hirr ?_ ha hb
    (fun k hk ↦ root_pow_ne_one_of_no_cyclotomic hmonic hirr hcyc ha hk) he
  simpa only [coeff_map, 𝓒                  , 𝔳               ] using hconst
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma eq_exponents_of_noncyclotomic_complex_root_powers {J : ℤ[X]}
    (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hconst : J.coeff 0 ≠ 0) (hcyc : ¬ HasCyclotomicDivisor J) {a b : ℂ}
    (ha : a ∈ (J.map (𝒜               ℂ)).roots)
    (hb : b ∈ (J.map (𝒜               ℂ)).roots) {r s : ℕ}
    (he : a ^ r = b ^ s) : r = s := by
  let P : ℚ[X] := J.map (𝒜               ℚ)
  have : Normal ℚ P.SplittingField := by
    convert (𝓙                                    P) using 1
    exact Subsingleton.elim _ _
  have hmap : P.map (algebraMap ℚ ℂ) = J.map (𝒜               ℂ) := by
    dsimp [P]
    rw [𝓑                 ]
    congr 1
  have ha' : a ∈ P.rootSet ℂ := by
    change a ∈ (P.map (algebraMap ℚ ℂ)).roots.toFinset
    rw [hmap]
    exact 𝓉.mpr                     ha
  have hb' : b ∈ P.rootSet ℂ := by
    change b ∈ (P.map (algebraMap ℚ ℂ)).roots.toFinset
    rw [hmap]
    exact 𝓉.mpr                     hb
  let j : P.SplittingField →ₐ[ℚ] ℂ := SplittingField.lift P (IsAlgClosed.splits _)
  have himage := (SplittingField.splits P).image_rootSet j
  rw [← himage] at ha' hb'
  obtain ⟨x, hx, rfl⟩ := ha'
  obtain ⟨y, hy, rfl⟩ := hb'
  apply eq_exponents_of_noncyclotomic_root_powers hmonic hirr hconst hcyc hx hy
  apply j.injective
  change j (x ^ r) = j (y ^ s)
  rw [map_pow, map_pow]
  exact he
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma polynomialRootPowers_complex_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (r : ℕ) :
    polynomialRootPowers P r ≠ 0 := by
  intro hz
  have hl := polynomialRootPowers_leadingCoeff_of_splits P (IsAlgClosed.splits P) r
  rw [hz, leadingCoeff_zero] at hl
  exact (pow_ne_zero r (leadingCoeff_ne_zero.mpr hP)) hl.symm
lemma polynomialRootPowers_complex_roots {P : ℂ[X]} (hP : P ≠ 0) (r : ℕ) :
    (polynomialRootPowers P r).roots = P.roots.map (fun a ↦ a ^ r) := by
  rw [polynomialRootPowers_eq_prod, roots_C_mul _ (pow_ne_zero r (leadingCoeff_ne_zero.mpr hP))]
  have he : P.roots.map (fun a ↦ X - C (a ^ r)) =
      (P.roots.map (fun a ↦ a ^ r)).map (fun a ↦ X - C a) := by
    rw [𝓚               ]
    rfl
  rw [he, roots_multiset_prod_X_sub_C]
lemma rootPowers_isCoprime_of_distinct_exponents {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {r s : ℕ} (hrs : r ≠ s) :
    IsCoprime (polynomialRootPowers (J.map (𝒜               ℂ)) r)
      (polynomialRootPowers (J.map (𝒜               ℂ)) s) := by
  have hJ : J.map (𝒜               ℂ) ≠ 0 := (hmonic.map _).ne_zero
  rw [𝓸                                                     ℂ ℂ]
  intro z
  by_contra! h
  have hz₁ : z ∈ (polynomialRootPowers (J.map (𝒜               ℂ)) r).roots := by
    apply (mem_roots (polynomialRootPowers_complex_ne_zero hJ r)).mpr
    exact h.1
  have hz₂ : z ∈ (polynomialRootPowers (J.map (𝒜               ℂ)) s).roots := by
    apply (mem_roots (polynomialRootPowers_complex_ne_zero hJ s)).mpr
    exact h.2
  rw [polynomialRootPowers_complex_roots hJ] at hz₁ hz₂
  obtain ⟨a, ha, he₁⟩ := 𝔫.mp                hz₁
  obtain ⟨b, hb, he₂⟩ := 𝔫.mp                hz₂
  exact hrs (eq_exponents_of_noncyclotomic_complex_root_powers
    hmonic hirr hconst hcyc ha hb (he₁.trans he₂.symm))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma comp_X_pow_eq_pow_zmod {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X]) :
    f.comp (X ^ p) = f ^ p := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [ZMod.frobenius_zmod, 𝖉                ,
    𝖑                              ] using 𝖊                               p f
lemma prime_C_dvd_comp_X_pow_sub_pow (J : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    C (p : ℤ) ∣ J.comp (X ^ p) - J ^ p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hz : (J.comp (X ^ p) - J ^ p).map (𝒜               (ZMod p)) = 0 := by
    simp only [𝕊                 , 𝕃                  , 𝔖                 ,
      𝔡               , comp_X_pow_eq_pow_zmod hp, sub_self]
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) hz
  simpa only [𝖗                   , 𝖖                    , 𝓒                  ] using hc
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma resultant_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : 𝒢                  φ) (f g : R[X]) :
    resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map]
lemma monic_resultant_right_degree {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (g : R[X]) {n : ℕ} (hn : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  have he : n = g.natDegree + (n - g.natDegree) := by omega
  rw [he, resultant_add_right_deg _ _ _ _ _ le_rfl]
  simp [hf.coeff_natDegree]
lemma pow_dvd_resultant_of_C_dvd_sub_mul {R : Type*} [CommRing R]
    {f g h : R[X]} (hf : f.Monic) {c : R} (hc : C c ∣ g - f * h) :
    c ^ f.natDegree ∣ resultant f g := by
  let N := g.natDegree + (h.natDegree + f.natDegree)
  have hpad := monic_resultant_right_degree hf g (n := N) (by dsimp [N]; omega)
  have he := resultant_add_mul_right f (g - f * h) h f.natDegree N
    (by dsimp [N]; omega) le_rfl
  rw [sub_add_cancel] at he
  rw [← hpad, he]
  obtain ⟨v, hv⟩ := hc
  rw [hv, resultant_C_mul_right]
  exact dvd_mul_right _ _
lemma prime_pow_degree_dvd_resultant_comp_X_pow {J : ℤ[X]} (hJ : J.Monic)
    {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ J.natDegree ∣ resultant J (J.comp (X ^ p)) := by
  apply pow_dvd_resultant_of_C_dvd_sub_mul (h := J ^ (p - 1)) hJ
  have he : J * J ^ (p - 1) = J ^ p := by
    rw [← pow_succ', 𝔀                  hp.one_le]
  rw [he]
  exact prime_C_dvd_comp_X_pow_sub_pow J hp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma polynomialRootPowers_complex_monic {f : ℂ[X]} (hf : f.Monic) (r : ℕ) :
    (polynomialRootPowers f r).Monic := by
  rw [Monic, polynomialRootPowers_leadingCoeff_of_splits f (IsAlgClosed.splits f)]
  simp [hf.leadingCoeff]
lemma polynomialRootPowers_one_complex {f : ℂ[X]} (hf : f.Monic) :
    polynomialRootPowers f 1 = f := by
  rw [polynomialRootPowers_eq_prod]
  simp only [pow_one, hf.leadingCoeff, map_one, one_mul]
  exact ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).symm
lemma resultant_rootPowers_eq_comp_complex {f : ℂ[X]} (hf : f.Monic)
    (g : ℂ[X]) (r : ℕ) :
    resultant (polynomialRootPowers f r) g = resultant f (g.comp (X ^ r)) := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (polynomialRootPowers_complex_monic hf r).leadingCoeff, hf.leadingCoeff,
    polynomialRootPowers_complex_roots hf.ne_zero]
  simp [𝓚               , 𝖒                   ]
lemma resultant_rootPowers_eq_comp_int {J : ℤ[X]} (hJ : J.Monic)
    (Q : ℤ[X]) (r : ℕ) :
    resultant (polynomialRootPowers J r) Q = resultant J (Q.comp (X ^ r)) := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝓅                 
  apply hinj
  rw [← resultant_map_injective _ hinj, ← resultant_map_injective _ hinj,
    polynomialRootPowers_map _ hinj, 𝕃                  ,
    𝔖                 , 𝔡               ]
  exact resultant_rootPowers_eq_comp_complex (hJ.map _) _ r
lemma prime_pow_degree_dvd_rootPower_resultant {J : ℤ[X]} (hJ : J.Monic)
    {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ J.natDegree ∣ resultant (polynomialRootPowers J p) J := by
  rw [resultant_rootPowers_eq_comp_int hJ]
  exact prime_pow_degree_dvd_resultant_comp_X_pow hJ hp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma complex_roots_nodup_of_rational_irreducible {J : ℤ[X]}
    (hJ : Irreducible (J.map (𝒜               ℚ))) :
    (J.map (𝒜               ℂ)).roots.Nodup := by
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝓑                 ]
    congr 1
  rw [← heq]
  exact nodup_roots hJ.separable.map
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma polynomialRootPowers_prod_X_sub_C {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (r : ℕ) :
    polynomialRootPowers (∏ i, (X - C (x i))) r = ∏ i, (X - C (x i ^ r)) := by
  have hm : (∏ i, (X - C (x i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)
  have hr : (∏ i, (X - C (x i))).roots = 𝒥.val.map           x := by
    convert roots_multiset_prod_X_sub_C (𝒥.val.map           x) using 1
    ·
      simp only [𝓚               , 𝓳                , 𝓣                           ]
  rw [polynomialRootPowers_eq_prod, hm.leadingCoeff, one_pow, map_one, one_mul, hr]
  simp only [𝓚               , 𝓳                , 𝓣                           ]
lemma exists_integer_root_family {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) :
    ∃ x : Fin J.natDegree → ℂ, 𝒢                  x ∧
      (∀ i, x i ∈ (J.map (𝒜               ℂ)).roots) ∧
      J.map (𝒜               ℂ) = ∏ i, (X - C (x i)) := by
  have h := exists_injective_complex_root_family (hJ.map (𝒜               ℂ))
    (complex_roots_nodup_of_rational_irreducible hirr)
  rwa [hJ.natDegree_map] at h
lemma root_power_family_factorization {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (x : ι → ℂ)
    (hf : J.map (𝒜               ℂ) = ∏ i, (X - C (x i))) (r : ℕ) :
    (polynomialRootPowers J r).map (𝒜               ℂ) =
      ∏ i, (X - C (x i ^ r)) := by
  rw [polynomialRootPowers_map _ (show 𝒢                  (𝒜               ℂ)
    from 𝓅                 ), hf, polynomialRootPowers_prod_X_sub_C]
lemma root_power_family_injective {ι : Type*} {J : ℤ[X]} (x : ι → ℂ)
    (hx : 𝒢                  x) (hmem : ∀ i, x i ∈ (J.map (𝒜               ℂ)).roots)
    {r : ℕ} (hr : ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ r = b ^ r → a = b) :
    𝒢                  (fun i ↦ x i ^ r) := by
  intro i j he
  exact hx (hr _ (hmem i) _ (hmem j) he)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma option_prime_exponents_injective {ι : Type*} (p : ι → ℕ)
    (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime) :
    𝒢                  (fun t : Option ι ↦ t.elim 1 p) := by
  intro t u he
  cases t with
  | none =>
    cases u with
    | none => rfl
    | some i => exact False.elim ((hp i).ne_one he.symm)
  | some i =>
    cases u with
    | none => exact False.elim ((hp i).ne_one he)
    | some j => exact congrArg some (hpinj he)
lemma root_power_pair_injective {ι β : Type*} {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) (r : ι → ℕ) (hr : 𝒢                  r)
    (α : β → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ a, α a ∈ (J.map (𝒜               ℂ)).roots)
    (hsep : ∀ t, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ r t = b ^ r t → a = b) :
    𝒢                  (fun z : ι × β ↦ α z.2 ^ r z.1) := by
  rintro ⟨t, a⟩ ⟨u, b⟩ he
  have htu : t = u := hr (eq_exponents_of_noncyclotomic_complex_root_powers
    hJ hirr hconst hcyc (hmem a) (hmem b) he)
  subst u
  have hab : a = b := hα (hsep t _ (hmem a) _ (hmem b) he)
  subst b
  rfl
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma root_power_determinant_upper_bound {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (α : Fin J.natDegree → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ j, α j ∈ (J.map (𝒜               ℂ)).roots)
    (hfac : J.map (𝒜               ℂ) = ∏ j, (X - C (α j)))
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree)) :
    ‖(confluentVandermonde (fun i ↦ α (e i).2.2 ^ ((e i).1.elim 1 p))).det‖ ≤
      (n : ℝ) ^ (J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι)) *
        (J.map (𝒜               ℂ)).mahlerMeasure ^ (n * (k + ∑ i, p i)) := by
  let w (t : Option ι) := t.elim k (fun _ ↦ 1)
  let r (t : Option ι) := t.elim 1 p
  let x (t : Option ι) (a : Fin J.natDegree) := α a ^ r t
  have hx : 𝒢                  (fun z : Option ι × Fin J.natDegree ↦ x z.1 z.2) := by
    apply root_power_pair_injective hJ hirr hconst hcyc r
      (option_prime_exponents_injective p hpinj hp) α hα hmem
    intro t
    cases t with
    | none => simp [r]
    | some i => exact hsep i
  have hdim : n = J.natDegree * (k + 𝒦            ι) := by
    have h := (𝒳                  e).trans (card_repeated_option_family k)
    simpa only [𝒯               ] using h
  have hcount : (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      J.natDegree * (k ^ 2 + 𝒦            ι) := by
    simpa only [w, 𝒯               , 𝔞                 , Option.elim_none,
      Option.elim_some, one_pow, 𝒸               , 𝒾               ,
      nsmul_eq_mul, mul_one, 𝔃          ] using sum_rootPrefixMultiplicity_repeated_le w x hx e
  have hexp : n + (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι) := by
    calc
      _ ≤ n + J.natDegree * (k ^ 2 + 𝒦            ι) := 𝔧                   hcount n
      _ = _ := by rw [hdim]; ring
  have hupper := norm_det_confluentVandermonde_le_power
    (fun i ↦ α (e i).2.2 ^ (e i).1.elim 1 p)
  rw [prod_max_norm_option_root_powers k p α hfac e, ← pow_mul,
    𝔎            (k + ∑ i, p i) n] at hupper
  exact hupper.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hn) hexp)
    (pow_nonneg (mahlerMeasure_nonneg _) _))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma prod_symmetric_eq_lower_sq {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [CommMonoid M] (f : ι → ι → M) (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = (∏ i, ∏ j ∈ 𝓯          i, f i j) ^ 2 := by
  classical
  have hf (i j : ι) : f i j =
      (if j < i then f i j else 1) * (if i < j then f i j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h]
  have he : (∏ i, ∏ j, if i < j then f i j else 1) =
      ∏ i, ∏ j, if j < i then f i j else 1 := by
    rw [𝕮               ]
    apply 𝒴                 rfl
    intro i hi
    apply 𝒴                 rfl
    intro j hj
    rw [hsym j i]
  calc
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j,
        ((if j < i then f i j else 1) * (if i < j then f i j else 1)) := by
      exact 𝒴                 rfl (fun i _ ↦ 𝒴                 rfl (fun j _ ↦ hf i j))
    _ = (∏ i, ∏ j, if j < i then f i j else 1) *
        (∏ i, ∏ j, if i < j then f i j else 1) := by
      simp only [𝓲                      ]
    _ = (∏ i, ∏ j, if j < i then f i j else 1) ^ 2 := by rw [he, pow_two]
    _ = _ := by
      congr 1
      apply 𝒴                 rfl
      intro i hi
      simp only [← 𝔣                 ]
      congr 1
      ext j
      simp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators Classical
lemma norm_det_confluentVandermonde_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [prod_symmetric_eq_lower_sq _
    (fun i j ↦ by
      by_cases h : x i = x j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev])
    (fun i ↦ by simp), det_confluentVandermonde, norm_prod]
  congr 1
  apply 𝒴                 rfl
  intro i hi
  rw [norm_prod, 𝔣                 ]
  apply 𝒴                 rfl
  intro j hj
  by_cases h : x j = x i
  · rw [if_neg (not_not_intro h), if_pos h.symm]
  · rw [if_pos h, if_neg (Ne.symm h)]
lemma norm_det_confluentVandermonde_sq_equiv {ι : Type*} [Fintype ι]
    {n : ℕ} (e : Fin n ≃ ι) (x : ι → ℂ) :
    ‖(confluentVandermonde (x ∘ e)).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [norm_det_confluentVandermonde_sq]
  simp only [𝔗                  ]
  calc
    _ = ∏ i : Fin n, ∏ j : ι,
        if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖ := by
      apply 𝒴                 rfl
      intro i hi
      exact e.prod_comp (fun j : ι ↦ if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖)
    _ = _ := e.prod_comp (fun i : ι ↦ ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma prod_repeated_pairs {ι M : Type*} [Fintype ι] [CommMonoid M]
    {β : ι → Type*} [∀ t, Fintype (β t)] (w : ι → ℕ)
    (F : ∀ t, β t → ∀ u, β u → M) :
    (∏ i : (Σ t, Fin (w t) × β t), ∏ j : (Σ t, Fin (w t) × β t),
      F i.1 i.2.2 j.1 j.2.2) =
      ∏ t, ∏ u, (∏ a, ∏ b, F t a u b) ^ (w t * w u) := by
  simp only [𝕜                 , 𝕆                     , 𝓵                ,
    𝒾               , 𝒯               ]
  apply 𝒴                 rfl
  intro t ht
  rw [𝕮               , ← 𝓠              ]
  apply 𝒴                 rfl
  intro u hu
  rw [𝓠              , ← pow_mul, 𝔎           ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma nat_le_norm_intCast_of_dvd {a : ℕ} {z : ℤ} (hd : (a : ℤ) ∣ z) (hz : z ≠ 0) :
    (a : ℝ) ≤ ‖(z : ℂ)‖ := by
  have h := Int.natAbs_le_of_dvd_ne_zero hd hz
  have he : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
    rw [𝔑                   , ← 𝖁           , ← 𝕱                 , 𝔉               ]
  rw [he]
  exact_mod_cast h
lemma one_le_norm_resultant_int {J Q : ℤ[X]}
    (hc : IsCoprime (J.map (𝒜               ℂ)) (Q.map (𝒜               ℂ))) :
    1 ≤ ‖resultant (J.map (𝒜               ℂ)) (Q.map (𝒜               ℂ))‖ := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝓅                 
  have hne := resultant_ne_zero _ _ hc
  rw [resultant_map_injective _ hinj] at hne ⊢
  have hz : resultant J Q ≠ 0 := by
    intro hz
    exact hne (by rw [hz, map_zero])
  simpa only [𝓒                  , 𝔏           ] using
    nat_le_norm_intCast_of_dvd (a := 1) (by simp) hz
lemma prime_pow_degree_le_norm_rootPower_resultant {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ J.natDegree ≤
      ‖resultant (polynomialRootPowers (J.map (𝒜               ℂ)) p)
        (J.map (𝒜               ℂ))‖ := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝓅                 
  have hc := rootPowers_isCoprime_of_distinct_exponents hJ hirr hconst hcyc hp.ne_one
  rw [polynomialRootPowers_one_complex (hJ.map _)] at hc
  have hne := resultant_ne_zero _ _ hc
  rw [← polynomialRootPowers_map _ hinj, resultant_map_injective _ hinj] at hne ⊢
  have hz : resultant (polynomialRootPowers J p) J ≠ 0 := by
    intro hz
    exact hne (by rw [hz, map_zero])
  have hd : ((p ^ J.natDegree : ℕ) : ℤ) ∣ resultant (polynomialRootPowers J p) J := by
    simpa only [𝕙           ] using prime_pow_degree_dvd_rootPower_resultant hJ hp
  simpa only [𝓒                  , 𝕙           ] using nat_le_norm_intCast_of_dvd hd hz
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma resultant_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    (x : ι → R) (Q : R[X]) :
    resultant (∏ i, (X - C (x i))) Q = ∏ i, Q.eval (x i) := by
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
lemma norm_resultant_eq_root_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) {f g : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) (hg : g = ∏ j, (X - C (y j))) :
    ‖resultant f g‖ = ∏ i, ∏ j, ‖x i - y j‖ := by
  rw [hf, resultant_prod_X_sub_C, hg, norm_prod]
  simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod]
lemma eval_derivative_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) (hx : 𝒢                  x) (i : ι) :
    (derivative (∏ j, (X - C (x j)))).eval (x i) =
      ∏ j, if x i = x j then (1 : R) else x i - x j := by
  have hc : (𝒥.filter           (fun j ↦ x j = x i)).card = 1 := by
    have he : 𝒥.filter           (fun j ↦ x j = x i) = {i} := by
      ext j
      simp [hx.eq_iff]
    rw [he, Ĥ                    ]
  have h := hasseDeriv_prod_X_sub_C_eval_multiplicity 𝒥           x (x i)
  rw [hc, hasseDeriv_one, 𝔣                 ] at h
  rw [h]
  apply 𝒴                 rfl
  intro j hj
  by_cases he : x j = x i
  · rw [if_neg (not_not_intro he), if_pos he.symm]
  · rw [if_pos he, if_neg (Ne.symm he)]
lemma norm_resultant_derivative_eq_root_product {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (hx : 𝒢                  x) {f : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) :
    ‖resultant f f.derivative‖ =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [hf, resultant_prod_X_sub_C, norm_prod]
  apply 𝒴                 rfl
  intro i hi
  rw [eval_derivative_prod_X_sub_C x hx, norm_prod]
  apply 𝒴                 rfl
  intro j hj
  split_ifs <;> simp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma norm_det_confluent_eq_resultant_product {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ t, Fintype (β t)] (w : ι → ℕ)
    (x : ∀ t, β t → ℂ) (f : ι → ℂ[X])
    (hf : ∀ t, f t = ∏ a, (X - C (x t a)))
    (hx : ∀ t, 𝒢                  (x t))
    (hdisj : ∀ t u, t ≠ u → ∀ a b, x t a ≠ x u b)
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β t)) :
    ‖(confluentVandermonde (fun i ↦ x (e i).1 (e i).2.2)).det‖ ^ 2 =
      ∏ t, ∏ u, (if t = u then ‖resultant (f t) (f t).derivative‖
        else ‖resultant (f t) (f u)‖) ^ (w t * w u) := by
  have he := norm_det_confluentVandermonde_sq_equiv e (fun i ↦ x i.1 i.2.2)
  simp only [𝓳                ] at he
  rw [he, prod_repeated_pairs w (fun t a u b ↦
      if x t a = x u b then (1 : ℝ) else ‖x t a - x u b‖)]
  apply 𝒴                 rfl
  intro t ht
  apply 𝒴                 rfl
  intro u hu
  congr 1
  by_cases htu : t = u
  · subst u
    rw [if_pos rfl, norm_resultant_derivative_eq_root_product _ (hx t) (hf t)]
  · rw [if_neg htu, norm_resultant_eq_root_product _ _ (hf t) (hf u)]
    apply 𝒴                 rfl
    intro a ha
    apply 𝒴                 rfl
    intro b hb
    exact if_neg (hdisj t u htu a b)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma option_symmetric_prod_lower {ι : Type*} [Fintype ι]
    (A : Option ι → Option ι → ℝ) (hA : ∀ t u, 1 ≤ A t u)
    (hsym : ∀ t u, A t u = A u t) (c : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ A (some i) none) :
    (∏ i, c i) ^ 2 ≤ ∏ t, ∏ u, A t u := by
  classical
  let B : Option ι → Option ι → ℝ := fun t u ↦
    match t, u with
    | none, some i => c i
    | some i, none => c i
    | _, _ => 1
  have hB0 (t u : Option ι) : 0 ≤ B t u := by
    cases t <;> cases u <;> simp [B, hc0]
  have hBA (t u : Option ι) : B t u ≤ A t u := by
    cases t with
    | none =>
      cases u with
      | none => exact hA _ _
      | some i => simpa only [B, hsym none (some i)] using hc i
    | some i =>
      cases u with
      | none => exact hc i
      | some j => exact hA _ _
  have h : (∏ t, ∏ u, B t u) ≤ ∏ t, ∏ u, A t u := 𝓭                   (fun t _ ↦ 𝕡                  (fun u _ ↦ hB0 t u))
    (fun t _ ↦ 𝓭                   (fun u _ ↦ hB0 t u) (fun u _ ↦ hBA t u))
  have he : (∏ t, ∏ u, B t u) = (∏ i, c i) ^ 2 := by
    simp [Ă                  , B, pow_two]
  rwa [he] at h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma one_le_norm_derivative_resultant_of_integer_root_family
    {ι : Type*} [Fintype ι] (J : ℤ[X]) (x : ι → ℂ)
    (hx : 𝒢                  x)
    (hJ : J.map (𝒜               ℂ) = ∏ i, (X - C (x i))) :
    1 ≤ ‖resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative‖ := by
  have hpos : 0 < ‖resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative‖ := by
    rw [norm_resultant_derivative_eq_root_product x hx hJ]
    apply 𝓢              
    intro i hi
    apply 𝓢              
    intro j hj
    split_ifs with he
    · exact zero_lt_one
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hinj : 𝒢                  (𝒜               ℂ) := 𝓅                 
  have he : resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative = ((resultant J J.derivative : ℤ) : ℂ) := by
    rw [derivative_map, resultant_map_injective _ hinj]
    rfl
  rw [he] at hpos ⊢
  have hz : resultant J J.derivative ≠ 0 := by
    intro hz
    simp only [hz, 𝕾            , norm_zero, lt_self_iff_false] at hpos
  simpa only [𝔏           ] using nat_le_norm_intCast_of_dvd (a := 1) (by simp) hz
lemma root_families_disjoint_of_isCoprime {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) {f g : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) (hg : g = ∏ j, (X - C (y j)))
    (hc : IsCoprime f g) (i : ι) (j : κ) : x i ≠ y j := by
  intro he
  have hfz : f.eval (x i) = 0 := by
    rw [hf, eval_prod]
    apply 𝔛                   (𝒷               i)
    simp
  have hgz : g.eval (x i) = 0 := by
    rw [hg, eval_prod]
    apply 𝔛                   (𝒷               j)
    simp [he]
  have h := (𝓸                                                     ℂ ℂ f g).mp hc (x i)
  exact h.elim (fun h ↦ h hfz) (fun h ↦ h hgz)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma norm_resultant_comm (f g : ℂ[X]) : ‖resultant f g‖ = ‖resultant g f‖ := by
  rw [resultant_comm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
lemma norm_det_confluent_ge_cross_product {ι : Type*} [Fintype ι]
    {β : Option ι → Type*} [∀ t, Fintype (β t)] (k : ℕ)
    (J : Option ι → ℤ[X]) (x : ∀ t, β t → ℂ)
    (hf : ∀ t, (J t).map (𝒜               ℂ) = ∏ a, (X - C (x t a)))
    (hx : ∀ t, 𝒢                  (x t))
    (hcop : ∀ t u, t ≠ u → IsCoprime ((J t).map (𝒜               ℂ))
      ((J u).map (𝒜               ℂ)))
    {n : ℕ} (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β t)) :
    (∏ i : ι, ‖resultant ((J (some i)).map (𝒜               ℂ))
      ((J none).map (𝒜               ℂ))‖) ^ (2 * k) ≤
      ‖(confluentVandermonde (fun i ↦ x (e i).1 (e i).2.2)).det‖ ^ 2 := by
  let f (t : Option ι) := (J t).map (𝒜               ℂ)
  let w (t : Option ι) := t.elim k (fun _ ↦ 1)
  let A (t u : Option ι) : ℝ :=
    (if t = u then ‖resultant (f t) (f t).derivative‖
      else ‖resultant (f t) (f u)‖) ^ (w t * w u)
  have hA (t u : Option ι) : 1 ≤ A t u := by
    apply one_le_pow₀
    by_cases htu : t = u
    · subst u
      rw [if_pos rfl]
      exact one_le_norm_derivative_resultant_of_integer_root_family (J t) (x t) (hx t) (hf t)
    · rw [if_neg htu]
      exact one_le_norm_resultant_int (hcop t u htu)
  have hsym (t u : Option ι) : A t u = A u t := by
    by_cases htu : t = u
    · subst u; rfl
    · simp only [A, if_neg htu, if_neg (Ne.symm htu)]
      rw [norm_resultant_comm, 𝔎           ]
  have h := option_symmetric_prod_lower A hA hsym
    (fun i ↦ ‖resultant (f (some i)) (f none)‖ ^ k)
    (fun i ↦ pow_nonneg (norm_nonneg _) _)
    (fun i ↦ by simp [A, w])
  have he := norm_det_confluent_eq_resultant_product w x f hf hx
    (fun t u htu a b ↦ root_families_disjoint_of_isCoprime
      (x t) (x u) (hf t) (hf u) (hcop t u htu) a b) e
  rw [he]
  simpa only [𝓠              , ← pow_mul, 𝔎            k 2, A, f] using h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma root_power_determinant_lower_bound {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (α : Fin J.natDegree → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ j, α j ∈ (J.map (𝒜               ℂ)).roots)
    (hfac : J.map (𝒜               ℂ) = ∏ j, (X - C (α j)))
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    (k : ℕ) {n : ℕ}
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree)) :
    (∏ i, (p i : ℝ)) ^ (2 * J.natDegree * k) ≤
      ‖(confluentVandermonde (fun i ↦
        α (e i).2.2 ^ ((e i).1.elim 1 p))).det‖ ^ 2 := by
  let r (t : Option ι) := t.elim 1 p
  let f (t : Option ι) := polynomialRootPowers J (r t)
  let x (t : Option ι) (a : Fin J.natDegree) := α a ^ r t
  have hr : 𝒢                  r := by
    intro t u he
    cases t with
    | none =>
      cases u with
      | none => rfl
      | some i => exact False.elim ((hp i).ne_one he.symm)
    | some i =>
      cases u with
      | none => exact False.elim ((hp i).ne_one he)
      | some j => exact congrArg some (hpinj he)
  have hf (t : Option ι) : (f t).map (𝒜               ℂ) =
      ∏ a, (X - C (x t a)) := root_power_family_factorization α hfac (r t)
  have hx (t : Option ι) : 𝒢                  (x t) := by
    cases t with
    | none => simpa only [x, r, Option.elim_none, pow_one] using hα
    | some i => exact root_power_family_injective α hα hmem (hsep i)
  have hcop (t u : Option ι) (htu : t ≠ u) :
      IsCoprime ((f t).map (𝒜               ℂ)) ((f u).map (𝒜               ℂ)) := by
    simp only [f, polynomialRootPowers_map _
      (show 𝒢                  (𝒜               ℂ) from 𝓅                 )]
    exact rootPowers_isCoprime_of_distinct_exponents hJ hirr hconst hcyc
      (fun he ↦ htu (hr he))
  have hdet := norm_det_confluent_ge_cross_product k f x hf hx hcop e
  have hpbound (i : ι) : (p i : ℝ) ^ J.natDegree ≤
      ‖resultant ((f (some i)).map (𝒜               ℂ))
        ((f none).map (𝒜               ℂ))‖ := by
    change (p i : ℝ) ^ J.natDegree ≤
      ‖resultant ((polynomialRootPowers J (p i)).map (𝒜               ℂ))
        ((polynomialRootPowers J 1).map (𝒜               ℂ))‖
    rw [polynomialRootPowers_map _ (show 𝒢                  (𝒜               ℂ)
      from 𝓅                 ), polynomialRootPowers_map _
      (show 𝒢                  (𝒜               ℂ) from 𝓅                 ),
      polynomialRootPowers_one_complex (hJ.map _)]
    exact prime_pow_degree_le_norm_rootPower_resultant hJ hirr hconst hcyc (hp i)
  have hprod : (∏ i, (p i : ℝ) ^ J.natDegree) ≤
      ∏ i, ‖resultant ((f (some i)).map (𝒜               ℂ))
        ((f none).map (𝒜               ℂ))‖ :=
    𝓭                   (fun i _ ↦ by positivity) (fun i _ ↦ hpbound i)
  have hpow := pow_le_pow_left₀ (𝕡                  (fun i _ ↦ by positivity)) hprod (2 * k)
  rw [𝓠              , ← pow_mul] at hpow
  have he : J.natDegree * (2 * k) = 2 * J.natDegree * k := by ring
  rw [he] at hpow
  exact hpow.trans hdet
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma prime_family_mahler_power_inequality {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    {k : ℕ} (hk : 0 < k) :
    (∏ i, (p i : ℝ)) ^ (2 * J.natDegree * k) ≤
      (((J.natDegree * (k + 𝒦            ι) : ℕ) : ℝ) ^
          (J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι)) *
        (J.map (𝒜               ℂ)).mahlerMeasure ^
          (J.natDegree * (k + 𝒦            ι) * (k + ∑ i, p i))) ^ 2 := by
  obtain ⟨α, hα, hmem, hfac⟩ := exists_integer_root_family hJ hirr
  let n := J.natDegree * (k + 𝒦            ι)
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  have hn : 1 ≤ n := Nat.mul_pos hd (Nat.add_pos_left hk _)
  have hc : 𝒦            (Σ t : Option ι,
      Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree) = n := by
    simpa only [𝒯               ] using card_repeated_option_family (β := Fin J.natDegree) k
  let e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree) :=
    (𝔁                        hc).symm
  have hl := root_power_determinant_lower_bound hJ hirr hconst hcyc p hpinj hp
    α hα hmem hfac hsep k e
  have hu := root_power_determinant_upper_bound hJ hirr hconst hcyc p hpinj hp
    α hα hmem hfac hsep k hn e
  exact hl.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
lemma prime_family_mahler_log_inequality {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (∑ i, 𝒞        (p i : ℝ)) ≤
      ((k : ℝ) ^ 2 + k + 2 * (𝒦            ι : ℝ)) *
          𝒞        ((J.natDegree : ℝ) * (k + (𝒦            ι : ℝ))) +
        ((k : ℝ) + 𝒦            ι) * (k + ∑ i, (p i : ℝ)) *
          𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  have hd : 0 < (J.natDegree : ℝ) := by
    have h := hirr.natDegree_pos
    rw [hJ.natDegree_map] at h
    exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hprod : 0 < ∏ i, (p i : ℝ) :=
    𝓢               (fun i _ ↦ by exact_mod_cast (hp i).pos)
  have hM : 0 < (J.map (𝒜               ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero (hJ.map _).ne_zero
  have hN : 0 < (J.natDegree : ℝ) * (k + (𝒦            ι : ℝ)) := by positivity
  have hNcast : (0 : ℝ) < ((J.natDegree * (k + 𝒦            ι) : ℕ) : ℝ) := by
    simpa only [𝓮           , 𝔐           ] using hN
  have hbound := prime_family_mahler_power_inequality hJ hirr hconst hcyc p hpinj hp hsep hk
  have hlog := 𝓁               (pow_pos hprod _) hbound
  simp only [𝓇           ] at hlog
  rw [𝓽            (pow_ne_zero _ hNcast.ne') (pow_ne_zero _ hM.ne'), 𝓇           , 𝓇           ] at hlog
  rw [𝔥             (fun i _ ↦ by exact_mod_cast (hp i).ne_zero)] at hlog
  simp only [𝓮           , 𝔐           , 𝕙           , 𝓷             ,
    𝖀           ] at hlog
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (J.natDegree : ℝ) by positivity)).mp
  convert! hlog using 1 <;> ring
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma primitiveRoot_mul_of_coprime {M : Type*} [CommMonoid M]
    {x y : M} {r s : ℕ} (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y s)
    (hrs : r.Coprime s) : IsPrimitiveRoot (x * y) (r * s) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hc : (orderOf x).Coprime (orderOf y) := by
    rwa [← hx.eq_orderOf, ← hy.eq_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hc,
    ← hx.eq_orderOf, ← hy.eq_orderOf]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma coprime_odd_or_odd {a b : ℕ} (h : a.Coprime b) : Odd a ∨ Odd b := by
  by_cases ha : Odd a
  · exact Or.inl ha
  · right
    have he : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
    exact (h.of_dvd_left he).odd_of_left
lemma order_le_totient_sq_with_odd (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p e hp
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      by_cases hp2 : p = 2
      · subst p
        simp only [Nat.reduceSub, mul_one, pow_succ]
        constructor
        · nlinarith
        · intro ho
          have ht := 𝕢.mp           ho
          norm_num at ht
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hs : p ≤ (p - 1) ^ 2 := by
          have he : p - 1 + 1 = p := 𝔀                  (by omega)
          nlinarith
        have hx2 : p ^ e ≤ (p ^ e) ^ 2 := by nlinarith
        have hstrong : p ^ (e + 1) ≤ (p ^ e * (p - 1)) ^ 2 := by
          rw [pow_succ, mul_pow]
          exact 𝒹              hx2 hs
        exact ⟨by omega, fun _ ↦ hstrong⟩
  · intro a b _ _ hab ha hb
    rw [𝔒               hab, mul_pow]
    constructor
    · rcases coprime_odd_or_odd hab with hoa | hob
      · have h := 𝒹              (ha.2 hoa) hb.1
        nlinarith
      · have h := 𝒹              ha.1 (hb.2 hob)
        nlinarith
    · intro ho
      exact 𝒹              (ha.2 (𝕢.mp           ho).1) (hb.2 (𝕢.mp           ho).2)
lemma order_le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (order_le_totient_sq_with_odd n).1
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
def polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : Finset K := by
  classical
  exact ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).image (fun ab ↦ ab.1 / ab.2)
lemma mem_polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} {z : K} : z ∈ polynomialRootRatios P ↔
      ∃ a ∈ P.rootSet K, ∃ b ∈ P.rootSet K, a / b = z := by
  classical
  rw [polynomialRootRatios, ĝ               ]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    exact ⟨a, (𝔤.mp                  hab).1, b, (𝔤.mp                  hab).2, he⟩
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨(a, b), 𝔤.mpr                  ⟨ha, hb⟩, he⟩
lemma card_polynomialRootRatios_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : (polynomialRootRatios (K := K) P).card ≤ P.natDegree ^ 2 := by
  classical
  have hcard : (P.aroots K).toFinset.card ≤ P.natDegree :=
    (𝖚                         _).trans P.card_roots_map_le_natDegree
  calc
    _ ≤ ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).card := ĩ                   
    _ = ((P.aroots K).toFinset.card) ^ 2 := by rw [Ħ                  ]; ring
    _ ≤ _ := 𝒵                   hcard 2
lemma algEquiv_map_mem_polynomialRootRatios {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {z : K}
    (hz : z ∈ polynomialRootRatios P) : σ z ∈ polynomialRootRatios P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  exact mem_polynomialRootRatios.mpr ⟨σ a, algEquiv_map_mem_rootSet σ ha,
    σ b, algEquiv_map_mem_rootSet σ hb, (map_div₀ σ a b).symm⟩
lemma primitiveRoots_subset_polynomialRootRatios {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    primitiveRoots r K ⊆ polynomialRootRatios P := by
  intro y hy
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_primitiveRoot hr hprim
    ((mem_primitiveRoots hr).mp hy)
  rw [← hσ]
  exact algEquiv_map_mem_polynomialRootRatios σ hz
lemma totient_le_degree_sq_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r.totient ≤ P.natDegree ^ 2 := by
  rw [← hprim.card_primitiveRoots]
  exact (𝓛                   (primitiveRoots_subset_polynomialRootRatios hr hz hprim)).trans
    (card_polynomialRootRatios_le P)
lemma order_le_two_degree_four_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r ≤ 2 * P.natDegree ^ 4 := by
  have ht := totient_le_degree_sq_of_primitive_root_ratio hr hz hprim
  have hsq := 𝒵                   ht 2
  have ho := order_le_two_totient_sq r
  nlinarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
def HasRootRatioOrder {F : Type*} [Field F] (P : F[X]) (K : Type*) [Field K]
    [Algebra F K] (r : ℕ) : Prop :=
  ∃ z ∈ polynomialRootRatios (K := K) P, IsPrimitiveRoot z r
lemma hasRootRatioOrder_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} (hconst : P.coeff 0 ≠ 0) (hne : (P.rootSet K).Nonempty) :
    HasRootRatioOrder P K 1 := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨1, mem_polynomialRootRatios.mpr ⟨a, ha, a, ha, ?_⟩, IsPrimitiveRoot.one⟩
  exact div_self (root_ne_zero_of_constant_ne_zero hconst ha)
lemma HasRootRatioOrder.mul_of_coprime {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {r s : ℕ}
    (hr : HasRootRatioOrder P K r) (hs : HasRootRatioOrder P K s)
    (hrs : r.Coprime s) : HasRootRatioOrder P K (r * s) := by
  obtain ⟨z, hz, hzr⟩ := hr
  obtain ⟨w, hw, hws⟩ := hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_polynomialRootRatios.mp hw
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_root hmonic hirr hc ha
  have hds := algEquiv_map_mem_rootSet σ hd
  have hs' : IsPrimitiveRoot (a / σ d) s := by
    simpa only [map_div₀, hσ] using hws.map_of_injective σ.injective
  have hm := primitiveRoot_mul_of_coprime hzr.inv hs' hrs
  have ha0 := root_ne_zero_of_constant_ne_zero hconst ha
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  have hd0 := root_ne_zero_of_constant_ne_zero hconst hds
  have he : (a / b)⁻¹ * (a / σ d) = b / σ d := by field_simp
  rw [he] at hm
  exact ⟨b / σ d, mem_polynomialRootRatios.mpr ⟨b, hb, σ d, hds, rfl⟩, hm⟩
lemma hasRootRatioOrder_prod_primes {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ)
    (hprime : ∀ p ∈ t, p.Prime) (horder : ∀ p ∈ t, HasRootRatioOrder P K p) :
    HasRootRatioOrder P K (∏ p ∈ t, p) := by
  classical
  induction t using 𝕞                   with
  | empty => simpa using hasRootRatioOrder_one hconst hne
  | @insert p t hp ih =>
    rw [Ę                  hp]
    apply HasRootRatioOrder.mul_of_coprime hmonic hirr hconst
      (horder p (𝕐                      _ _))
      (ih (fun q hq ↦ hprime q (𝔂                        hq))
        (fun q hq ↦ horder q (𝔂                        hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hprime p (𝕐                      _ _))
      (hprime q (𝔂                        hq))).mpr
    intro he
    exact hp (he ▸ hq)
lemma prime_bad_power_hasRootRatioOrder {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hconst : P.coeff 0 ≠ 0) {p : ℕ}
    (hp : p.Prime) (hbad : ¬ 𝓴         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    HasRootRatioOrder P K p := by
  classical
  simp only [𝓴        , not_forall] at hbad
  obtain ⟨a, ha, b, hb, he, hne⟩ := hbad
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  refine ⟨a / b, mem_polynomialRootRatios.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp
  · apply (mem_nthRootsFinset hp.pos 1).mpr
    rw [div_pow, he, div_self (pow_ne_zero _ hb0)]
  · intro h
    exact hne (((div_eq_iff hb0).mp h).trans (one_mul b))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
open scoped Topology
lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ 𝒞        x / 𝒪         x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simpa only [← Ĳ                ] using h
lemma eventually_theta_ge_half_log_two_mul :
    ∀ᶠ x : ℝ in atTop, (𝒞        2 / 2) * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < 𝒞        2 := 𝓬            (by norm_num)
  have hc : Tendsto (fun x : ℝ ↦ (𝒞        2 + 𝒞        3) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul
        (𝒞        2 + 𝒞        3)
  have hl : Tendsto (fun x : ℝ ↦ 𝒞        x / x) atTop (𝓝 0) :=
    𝔾.tendsto_div_nhds_zero                          
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hc.eventually_le_const (by positivity : 0 < 𝒞        2 / 6),
    hl.eventually_le_const (by positivity : 0 < 𝒞        2 / 6),
    tendsto_log_div_sqrt_atTop.eventually_le_const (by positivity : 0 < 𝒞        2 / 12)]
    with x hx hcx hlx hsx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < 𝒪         x := 𝓺.mpr             hx0
  have hc' := (div_le_iff₀ hx0).mp hcx
  have hl' := (div_le_iff₀ hx0).mp hlx
  have hs' := (div_le_iff₀ hs0).mp hsx
  have hsbound : 2 * 𝒪         x * 𝒞        x ≤ (𝒞        2 / 6) * x := by
    calc
      _ ≤ 2 * 𝒪         x * ((𝒞        2 / 12) * 𝒪         x) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (𝒞        2 / 6) * (𝒪         x) ^ 2 := by ring
      _ = _ := by rw [𝕻            hx0.le]
  have hshift : 𝒞        (x + 2) ≤ 𝒞        3 + 𝒞        x := by
    have h := 𝓁               (by linarith : 0 < x + 2)
      (by linarith : x + 2 ≤ 3 * x)
    rwa [𝓽            (by norm_num : (3 : ℝ) ≠ 0) hx0.ne'] at h
  have htheta := Chebyshev.theta_ge' hx
  nlinarith
lemma eventually_theta_eight_mul_sub_ge :
    ∀ᶠ x : ℝ in atTop, x ≤ Chebyshev.theta (8 * x) - Chebyshev.theta x := by
  have ht : Tendsto (fun x : ℝ ↦ 8 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 8)).mpr tendsto_id
  have hlog : (1 / 2 : ℝ) ≤ 𝒞        2 := by
    have h := ĳ                              (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hlog4 : 𝒞        4 = 2 * 𝒞        2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓇           ]
    norm_num
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ht.eventually eventually_theta_ge_half_log_two_mul] with x hx hlower
  have hupper := Chebyshev.theta_le_log4_mul_x hx
  rw [hlog4] at hupper
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hx]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
def primesInInterval (a b : ℕ) : Finset ℕ := 𝕘            b \ 𝕘            a
def primeIntervalProduct (a b : ℕ) : ℕ := ∏ p ∈ primesInInterval a b, p
lemma mem_primesInInterval {a b p : ℕ} :
    p ∈ primesInInterval a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primesInInterval, 𝕯               , 𝔲               ]
  constructor
  · rintro ⟨⟨hb, hp⟩, ha⟩
    exact ⟨hp, lt_of_not_ge (fun hpa ↦ ha ⟨hpa, hp⟩), hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb, hp⟩, by omega⟩
lemma primeIntervalProduct_pos (a b : ℕ) : 0 < primeIntervalProduct a b := by
  apply 𝓢              
  intro p hp
  exact (mem_primesInInterval.mp hp).1.pos
lemma log_primeIntervalProduct {a b : ℕ} (hab : a ≤ b) :
    𝒞        (primeIntervalProduct a b : ℝ) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  rw [primeIntervalProduct, 𝕓            , 𝔥            ]
  · rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact ĕ                       (Nat.primesLE_mono hab)
  · intro p hp
    exact_mod_cast (mem_primesInInterval.mp hp).1.ne_zero
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
lemma eventually_exp_le_primeIntervalProduct :
    ∀ᶠ n : ℕ in atTop, 𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  filter_upwards [eventually_theta_eight_mul_sub_ge.natCast_atTop] with n hn
  have hp : (0 : ℝ) < (primeIntervalProduct n (8 * n) : ℝ) :=
    𝕚.mpr            (primeIntervalProduct_pos _ _)
  apply (𝔷.mpr               ?_).trans_eq (𝔭            hp)
  rw [log_primeIntervalProduct (by omega : n ≤ 8 * n)]
  simpa only [𝓮           , 𝓷             ] using hn
lemma exists_threshold_exp_le_primeIntervalProduct :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_exp_le_primeIntervalProduct
  exact ⟨max 1 n₀, le_max_left _ _, fun n hn ↦ hn₀ n ((le_max_right _ _).trans hn)⟩
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
lemma exists_prime_separating_root_powers_of_product_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hlarge : 2 * P.natDegree ^ 4 < ∏ p ∈ t, p) :
    ∃ p ∈ t, 𝓴         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  classical
  by_contra! hbad
  have horder : HasRootRatioOrder P K (∏ p ∈ t, p) :=
    hasRootRatioOrder_prod_primes hmonic hirr hconst hne t hprime
      (fun p hp ↦ prime_bad_power_hasRootRatioOrder hconst (hprime p hp) (hbad p hp))
  obtain ⟨z, hz, hprim⟩ := horder
  have hpos : 0 < ∏ p ∈ t, p := 𝓢               (fun p hp ↦ (hprime p hp).pos)
  exact (not_lt_of_ge (order_le_two_degree_four_of_primitive_root_ratio hpos hz hprim)) hlarge
lemma exists_prime_in_interval_separating_root_powers {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) {a b : ℕ}
    (hlarge : 2 * P.natDegree ^ 4 < primeIntervalProduct a b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b ∧
      𝓴         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  obtain ⟨p, hp, hinj⟩ := exists_prime_separating_root_powers_of_product_lt
    hmonic hirr hconst hne (primesInInterval a b)
    (fun p hp ↦ (mem_primesInInterval.mp hp).1) hlarge
  exact ⟨p, (mem_primesInInterval.mp hp).1, (mem_primesInInterval.mp hp).2.1,
    (mem_primesInInterval.mp hp).2.2, hinj⟩
lemma exists_prime_separating_root_powers_of_log_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hsplit : (P.map (algebraMap ℚ K)).Splits) {n : ℕ}
    (hgrowth : 𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      𝓴         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  apply exists_prime_in_interval_separating_root_powers hmonic hirr hconst
    (rootSet_nonempty_of_splits_of_irreducible hmonic hirr hsplit)
  have hd : (0 : ℝ) < (P.natDegree : ℝ) := 𝕚.mpr            hirr.natDegree_pos
  have hlt : 2 * (P.natDegree : ℝ) ^ 4 < (primeIntervalProduct n (8 * n) : ℝ) := by
    calc
      _ = 𝓧        (𝒞        (2 * (P.natDegree : ℝ) ^ 4)) :=
        (𝔭            (by positivity)).symm
      _ < 𝓧        (n : ℝ) := ĺ.mpr               hlog
      _ ≤ _ := hgrowth
  exact_mod_cast hlt
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma exists_prime_separating_complex_roots_of_log_lt {P : ℚ[X]}
    (hmonic : P.Monic) (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : 𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      𝓴         (fun x : ℂ ↦ x ^ p) (P.rootSet ℂ) := by
  have : Normal ℚ P.SplittingField := by
    convert (𝓙                                    P) using 1
    exact Subsingleton.elim _ _
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_root_powers_of_log_lt
    (K := P.SplittingField) hmonic hirr hconst (SplittingField.splits P) hgrowth hlog
  refine ⟨p, hp, hnp, hpn, ?_⟩
  let j : P.SplittingField →ₐ[ℚ] ℂ := SplittingField.lift P (IsAlgClosed.splits _)
  have himage := (SplittingField.splits P).image_rootSet j
  intro z hz w hw he
  rw [← himage] at hz hw
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  apply congrArg j
  apply hinj ha hb
  apply j.injective
  change j (a ^ p) = j (b ^ p)
  rw [map_pow, map_pow]
  exact he
lemma exists_prime_separating_integer_polynomial_roots_of_log_lt {J : ℤ[X]}
    (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hconst : J.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : 𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      ∀ z ∈ (J.map (𝒜               ℂ)).roots,
      ∀ w ∈ (J.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w := by
  have hconstQ : (J.map (𝒜               ℚ)).coeff 0 ≠ 0 := by
    simpa only [coeff_map, 𝓒                  , 𝔳               ] using hconst
  have hlogQ : 𝒞        (2 * ((J.map (𝒜               ℚ)).natDegree : ℝ) ^ 4) < n := by
    rwa [natDegree_map_eq_of_injective (𝓅                  : 𝒢                 
      (𝒜               ℚ))]
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_complex_roots_of_log_lt
    (hmonic.map _) hirr hconstQ hgrowth hlogQ
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝓑                 ]
    congr 1
  refine ⟨p, hp, hnp, hpn, ?_⟩
  intro z hz w hw he
  apply hinj ?_ ?_ he
  · change z ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact 𝓉.mpr                     hz
  · change w ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact 𝓉.mpr                     hw
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
def RootPowerSeparates (J : ℤ[X]) (p : ℕ) : Prop :=
  ∀ a ∈ (J.map (𝒜               ℂ)).roots,
    ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p = b ^ p → a = b
lemma prod_bad_root_power_primes_le {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic) (hirr : Irreducible P)
    (hconst : P.coeff 0 ≠ 0) (hne : (P.rootSet K).Nonempty)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ 𝓴         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    (∏ p ∈ t, p) ≤ 2 * P.natDegree ^ 4 := by
  have ho := hasRootRatioOrder_prod_primes hmonic hirr hconst hne t hprime
    (fun p hp ↦ prime_bad_power_hasRootRatioOrder hconst (hprime p hp) (hbad p hp))
  obtain ⟨z, hz, hprim⟩ := ho
  exact order_le_two_degree_four_of_primitive_root_ratio
    (𝓢               (fun p hp ↦ (hprime p hp).pos)) hz hprim
lemma root_power_injOn_transfer {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] {P : F[X]}
    (hs : (P.map (algebraMap F K)).Splits) (j : K →ₐ[F] L) {p : ℕ}
    (hinj : 𝓴         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    𝓴         (fun x : L ↦ x ^ p) (P.rootSet L) := by
  have himage := hs.image_rootSet j
  intro z hz w hw he
  rw [← himage] at hz hw
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  apply congrArg j
  apply hinj ha hb
  apply j.injective
  change j (a ^ p) = j (b ^ p)
  rw [map_pow, map_pow]
  exact he
lemma prod_bad_complex_root_power_primes_le {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ 𝓴         (fun x : ℂ ↦ x ^ p) (P.rootSet ℂ)) :
    (∏ p ∈ t, p) ≤ 2 * P.natDegree ^ 4 := by
  have : Normal ℚ P.SplittingField := by
    convert (𝓙                                    P) using 1
    exact Subsingleton.elim _ _
  apply prod_bad_root_power_primes_le (K := P.SplittingField) hmonic hirr hconst
    (rootSet_nonempty_of_splits_of_irreducible hmonic hirr (SplittingField.splits P)) t hprime
  intro p hp hinj
  exact hbad p hp (root_power_injOn_transfer (SplittingField.splits P)
    (SplittingField.lift P (IsAlgClosed.splits _)) hinj)
lemma prod_bad_integer_root_power_primes_le {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ RootPowerSeparates J p) :
    (∏ p ∈ t, p) ≤ 2 * J.natDegree ^ 4 := by
  have hconstQ : (J.map (𝒜               ℚ)).coeff 0 ≠ 0 := by
    simpa only [coeff_map, 𝓒                  , 𝔳               ] using hconst
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝓑                 ]
    congr 1
  have h := prod_bad_complex_root_power_primes_le (hmonic.map _) hirr hconstQ t hprime
    (fun p hp hinj ↦ hbad p hp (fun a ha b hb he ↦ hinj
      (by change a ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
          rw [heq]; exact 𝓉.mpr                     ha)
      (by change b ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
          rw [heq]; exact 𝓉.mpr                     hb) he))
  rwa [hmonic.natDegree_map] at h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma card_mul_log_lower_le_prime_weight {a b : ℕ} (ha : 0 < a) {t : Finset ℕ}
    (ht : t ⊆ primesInInterval a b) :
    (t.card : ℝ) * 𝒞        (a : ℝ) ≤ ∑ p ∈ t, 𝒞        (p : ℝ) := by
  calc
    _ = ∑ _p ∈ t, 𝒞        (a : ℝ) := by simp
    _ ≤ _ := 𝒻                 (fun p hp ↦ 𝓁               (by exact_mod_cast ha)
      (by exact_mod_cast (mem_primesInInterval.mp (ht hp)).2.1.le))
lemma sum_primes_le_card_mul_upper {a b : ℕ} {t : Finset ℕ}
    (ht : t ⊆ primesInInterval a b) :
    (∑ p ∈ t, p) ≤ t.card * b := by
  calc
    _ ≤ ∑ _p ∈ t, b := 𝒻                 (fun p hp ↦ (mem_primesInInterval.mp (ht hp)).2.2)
    _ = _ := by simp
lemma prime_weight_le_sixteen_mul {n : ℕ} {t : Finset ℕ}
    (ht : t ⊆ primesInInterval n (8 * n)) :
    (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ 16 * (n : ℝ) := by
  have hsub : t ⊆ 𝕘            (8 * n) := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := mem_primesInInterval.mp (ht hp)
    exact 𝔲.mpr                ⟨hhi, hprime⟩
  have hweight : (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ Chebyshev.theta (8 * n : ℕ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply 𝓩                                     hsub
    intro p hp hpt
    exact 𝓱               (by exact_mod_cast (𝔲.mp                hp).2.one_le)
  have htheta := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ (8 * n : ℕ))
  have hlog4 : 𝒞        (4 : ℝ) ≤ 2 := by
    have hlog2 := 𝓖                          (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝓇           ]
    norm_num at hlog2 ⊢
    linarith
  calc
    _ ≤ Chebyshev.theta (8 * n : ℕ) := hweight
    _ ≤ 𝒞        4 * (8 * n : ℕ) := htheta
    _ ≤ 2 * (8 * n : ℕ) := mul_le_mul_of_nonneg_right hlog4 (by positivity)
    _ = _ := by push_cast; ring
lemma card_prime_family_le {n : ℕ} (hn : 1 < n) {t : Finset ℕ}
    (ht : t ⊆ primesInInterval n (8 * n)) :
    (t.card : ℝ) ≤ 16 * (n : ℝ) / 𝒞        (n : ℝ) := by
  apply (le_div_iff₀ (𝓬            (by exact_mod_cast hn))).mpr
  exact (card_mul_log_lower_le_prime_weight (by omega) ht).trans (prime_weight_le_sixteen_mul ht)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
def goodRootPowerPrimes (J : ℤ[X]) (a b : ℕ) : Finset ℕ :=
  (primesInInterval a b).filter (RootPowerSeparates J)
lemma mem_goodRootPowerPrimes {J : ℤ[X]} {a b p : ℕ} :
    p ∈ goodRootPowerPrimes J a b ↔
      p.Prime ∧ a < p ∧ p ≤ b ∧ RootPowerSeparates J p := by
  simp only [goodRootPowerPrimes, 𝒬                , mem_primesInInterval]
  tauto
lemma goodRootPowerPrimes_subset (J : ℤ[X]) (a b : ℕ) :
    goodRootPowerPrimes J a b ⊆ primesInInterval a b := 𝔘                    _ _
lemma sum_log_bad_root_power_primes_le {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ RootPowerSeparates J p) :
    (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ 𝒞        (2 * (J.natDegree : ℝ) ^ 4) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ t, p : ℕ) : ℝ) := by
    exact_mod_cast 𝓢               (fun p hp ↦ (hprime p hp).pos)
  have hbound : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ 2 * (J.natDegree : ℝ) ^ 4 := by
    exact_mod_cast prod_bad_integer_root_power_primes_le hJ hirr hconst t hprime hbad
  have h := 𝓁               hpos hbound
  rw [𝕓            , 𝔥             (fun p hp ↦ by exact_mod_cast (hprime p hp).ne_zero)] at h
  exact h
lemma good_root_power_prime_weight_lower {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    {n : ℕ} (hgrowth : 𝓧        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ)) :
    (n : ℝ) - 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤
      ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ) := by
  have hfull : (n : ℝ) ≤ ∑ p ∈ primesInInterval n (8 * n), 𝒞        (p : ℝ) := by
    have h := 𝓁               (ĸ            _) hgrowth
    rw [ĵ           , primeIntervalProduct, 𝕓            ,
      𝔥             (fun p hp ↦ by exact_mod_cast (mem_primesInInterval.mp hp).1.ne_zero)] at h
    exact h
  have hbad := sum_log_bad_root_power_primes_le hJ hirr hconst
    ((primesInInterval n (8 * n)).filter (fun p ↦ ¬ RootPowerSeparates J p))
    (fun p hp ↦ (mem_primesInInterval.mp (𝒬.mp                 hp).1).1)
    (fun p hp ↦ (𝒬.mp                 hp).2)
  have he := 𝓏                                    (primesInInterval n (8 * n))
    (RootPowerSeparates J) (fun p ↦ 𝒞        (p : ℝ))
  change _ ≤ ∑ p ∈ (primesInInterval n (8 * n)).filter (RootPowerSeparates J), 𝒞        (p : ℝ)
  linarith
lemma card_goodRootPowerPrimes_le (J : ℤ[X]) {n : ℕ} (hn : 1 < n) :
    ((goodRootPowerPrimes J n (8 * n)).card : ℝ) ≤
      16 * (n : ℝ) / 𝒞        (n : ℝ) :=
  card_prime_family_le hn (goodRootPowerPrimes_subset J n (8 * n))
lemma sum_goodRootPowerPrimes_le (J : ℤ[X]) (n : ℕ) :
    (∑ p ∈ goodRootPowerPrimes J n (8 * n), p) ≤
      (goodRootPowerPrimes J n (8 * n)).card * (8 * n) :=
  sum_primes_le_card_mul_upper (goodRootPowerPrimes_subset J n (8 * n))
lemma exists_threshold_good_root_power_prime_weight :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ n : ℕ, N ≤ n → 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 →
        (n : ℝ) / 2 ≤ ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ) := by
  obtain ⟨N, hN, hgrowth⟩ := exists_threshold_exp_le_primeIntervalProduct
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst n hn hlog
  have h := good_root_power_prime_weight_lower hJ hirr hconst
    (hgrowth n ((le_max_right _ _).trans hn))
  linarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma one_lt_mahlerMeasure_of_no_cyclotomic {J : ℤ[X]}
    (hdegree : 0 < J.natDegree) (hX : ¬ X ∣ J)
    (hcyclotomic : ¬ HasCyclotomicDivisor J) :
    1 < (J.map (𝒜               ℂ)).mahlerMeasure := by
  have hJ : J ≠ 0 := by intro h; simp [h] at hdegree
  have hle := one_le_mahlerMeasure_of_ne_zero hJ
  apply lt_of_le_of_ne hle
  intro heq
  exact hcyclotomic (cyclotomic_dvd_of_mahlerMeasure_eq_one heq.symm hX
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdegree)))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial Filter
open scoped BigOperators Classical Topology
lemma quantitative_mahler_of_large_log_degree {N : ℕ}
    (hweight : ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ n : ℕ, N ≤ n → 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 →
        (n : ℝ) / 2 ≤ ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ))
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (hL : 1 ≤ 𝒞        (J.natDegree : ℝ))
    (hlog : 3040 ≤ 𝒞        (𝒞        (J.natDegree : ℝ)))
    (hNL : (N : ℝ) ≤ 𝒞        (J.natDegree : ℝ)) :
    1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) ≤
      𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  let L := 𝒞        (J.natDegree : ℝ)
  let k : ℕ := ⌈L⌉₊
  let n : ℕ := ⌈L ^ 2 * 𝒞        L⌉₊
  let t := goodRootPowerPrimes J n (8 * n)
  obtain ⟨hklo, hkup, hnlo, hnup, hLn, hn1⟩ := mahler_parameter_ceil_bounds hL hlog
  have hk : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by dsimp [k, L]; linarith
    exact_mod_cast this
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ (n : ℝ) := hNL.trans hLn
    exact_mod_cast this
  have hn : 1 < n := by exact_mod_cast hn1
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  have hdreal : 0 < (J.natDegree : ℝ) := by exact_mod_cast hd
  have hbad : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 :=
    mahler_bad_prime_log_budget hdreal rfl hL hlog hnlo
  have hw : (n : ℝ) / 2 ≤ ∑ p ∈ t, 𝒞        (p : ℝ) :=
    hweight hJ hirr hconst n hnN hbad
  have hlog1 : 1 ≤ 𝒞        L := by dsimp [L]; linarith
  have hs : (t.card : ℝ) ≤ 16 * L ^ 2 :=
    mahler_prime_card_budget hL hlog1 hnlo hnup (card_goodRootPowerPrimes_le J hn)
  have hsum : (∑ p ∈ t, (p : ℝ)) ≤ (t.card : ℝ) * (8 * (n : ℝ)) := by
    have h : ((∑ p ∈ t, p : ℕ) : ℝ) ≤ ((t.card * (8 * n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_goodRootPowerPrimes_le J n)
    simpa only [𝖀           , 𝓮           , 𝓷             ] using h
  have hS : (∑ p ∈ t, (p : ℝ)) ≤ 256 * L ^ 4 * 𝒞        L :=
    mahler_prime_sum_budget hL hlog1 hnup (𝓐               _) hs hsum
  have hd1 : (1 : ℝ) ≤ J.natDegree := by exact_mod_cast hd
  obtain ⟨hB, hBup⟩ := mahler_node_log_budget hd1 rfl hL hklo hkup (𝓐               _) hs
  have hp : ∀ p : t, (p : ℕ).Prime :=
    fun p ↦ (mem_goodRootPowerPrimes.mp p.property).1
  have hsep : ∀ p : t, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ (p : ℕ) = b ^ (p : ℕ) → a = b :=
    fun p ↦ (mem_goodRootPowerPrimes.mp p.property).2.2.2
  have hmain := prime_family_mahler_log_inequality hJ hirr hconst hcyc
    (fun p : t ↦ (p : ℕ)) Subtype.val_injective hp hsep hk
  have hwcoe : (∑ p : t, 𝒞        ((p : ℕ) : ℝ)) = ∑ p ∈ t, 𝒞        (p : ℝ) := by
    exact 𝔚                   t (fun p : ℕ ↦ 𝒞        (p : ℝ))
  rw [hwcoe] at hmain
  simp only [𝒶               , 𝔚                  ] at hmain
  have hlower : (k : ℝ) * (n : ℝ) / 2 ≤ (k : ℝ) * ∑ p ∈ t, 𝒞        (p : ℝ) := by
    have := mul_le_mul_of_nonneg_left hw (𝓐               k : (0 : ℝ) ≤ k)
    linarith
  exact mahler_log_lower_of_parameter_budget hL hlog hklo hkup hnlo
    (𝓐               _) hs hS hB hBup
    (𝓱               (one_le_mahlerMeasure_of_ne_zero hJ.ne_zero)) (hlower.trans hmain)
lemma exists_threshold_quantitative_mahler_large_degree :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      (¬ HasCyclotomicDivisor J) → D ≤ J.natDegree →
        1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) ≤
          𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨N, _hN, hw⟩ := exists_threshold_good_root_power_prime_weight
  have ht : Tendsto (fun d : ℕ ↦ 𝒞        (d : ℝ)) atTop atTop :=
    𝔍.comp                      tendsto_natCast_atTop_atTop
  have htt : Tendsto (fun d : ℕ ↦ 𝒞        (𝒞        (d : ℝ))) atTop atTop :=
    𝔍.comp                      ht
  have he : ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ 1 ≤ 𝒞        (d : ℝ) ∧
      3040 ≤ 𝒞        (𝒞        (d : ℝ)) ∧ (N : ℝ) ≤ 𝒞        (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
      htt.eventually_ge_atTop 3040, ht.eventually_ge_atTop (N : ℝ)] with d hd hl hll hn
    exact ⟨hd, hl, hll, hn⟩
  obtain ⟨D, hD⟩ := eventually_atTop.mp he
  refine ⟨max 2 D, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst hcyc hdeg
  obtain ⟨_, hl, hll, hn⟩ := hD J.natDegree ((le_max_right _ _).trans hdeg)
  exact quantitative_mahler_of_large_log_degree hw hJ hirr hconst hcyc hl hll hn
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped NNReal
lemma exists_pos_le_on_finite {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (hpos : ∀ a ∈ s, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ f a := by
  by_cases hn : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image s f hs hn
    exact ⟨f a, hpos a ha, hmin⟩
  · exact ⟨1, zero_lt_one, fun a ha ↦ (hn ⟨a, ha⟩).elim⟩
lemma exists_pos_log_mahler_gap_bounded_degree (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℤ[X], J.natDegree ≤ d →
      1 < (J.map (𝒜               ℂ)).mahlerMeasure →
      ε ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  let s : Set ℤ[X] := {J | J.natDegree ≤ d ∧
    (J.map (𝒜               ℂ)).mahlerMeasure ≤ 2 ∧
      1 < (J.map (𝒜               ℂ)).mahlerMeasure}
  have hs : s.Finite := (finite_mahlerMeasure_le d (2 : ℝ≥0)).subset
    (fun J h ↦ ⟨h.1, h.2.1⟩)
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on_finite hs
    (fun J ↦ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure)
    (fun _ h ↦ 𝓬            h.2.2)
  refine ⟨min δ (𝒞        2), lt_min hδ (𝓬            (by norm_num)), ?_⟩
  intro J hdeg hM
  by_cases hsmall : (J.map (𝒜               ℂ)).mahlerMeasure ≤ 2
  · exact (min_le_left _ _).trans (hδle J ⟨hdeg, hsmall, hM⟩)
  · exact (min_le_right _ _).trans (𝓁               (by norm_num) (le_of_not_ge hsmall))
lemma exists_pos_noncyclotomic_log_mahler_gap_bounded_degree (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℤ[X], 0 < J.natDegree → J.natDegree ≤ d →
      (¬ X ∣ J) → (¬ HasCyclotomicDivisor J) →
      ε ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_log_mahler_gap_bounded_degree d
  exact ⟨ε, hε, fun J hpos hdeg hX hcyc ↦
    hgap J hdeg (one_lt_mahlerMeasure_of_no_cyclotomic hpos hX hcyc)⟩
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial Filter
open scoped Topology
lemma exists_uniform_quantitative_log_mahler_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      (¬ HasCyclotomicDivisor J) → ∀ n : ℕ, N ≤ n → J.natDegree ≤ n →
        c / 𝒞        (n : ℝ) ^ 3 ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨D, hD, hlarge⟩ := exists_threshold_quantitative_mahler_large_degree
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_noncyclotomic_log_mahler_gap_bounded_degree D
  have ht : Tendsto (fun n : ℕ ↦ 𝒞        (n : ℝ)) atTop atTop :=
    𝔍.comp                      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨min (1 / 18576) ε, lt_min (by norm_num) hε, max 2 N, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst hcyc n hn hdn
  have hlogn : 1 ≤ 𝒞        (n : ℝ) := hN n ((le_max_right _ _).trans hn)
  have hlogn0 : 0 < 𝒞        (n : ℝ) := by linarith
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  by_cases hbig : D ≤ J.natDegree
  · have hd2 : 2 ≤ J.natDegree := hD.trans hbig
    have hlogd : 0 < 𝒞        (J.natDegree : ℝ) := 𝓬            (by exact_mod_cast hd2)
    have hlogs : 𝒞        (J.natDegree : ℝ) ≤ 𝒞        (n : ℝ) :=
      𝓁               (by exact_mod_cast hd) (by exact_mod_cast hdn)
    calc
      min (1 / 18576) ε / 𝒞        (n : ℝ) ^ 3 ≤
          (1 / 18576) / 𝒞        (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 / 18576) / 𝒞        (J.natDegree : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hlogd.le hlogs 3)
      _ = 1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) := by rw [div_div]
      _ ≤ _ := hlarge hJ hirr hconst hcyc hbig
  · have hX : ¬ X ∣ J := fun h ↦ hconst (X_dvd_iff.mp h)
    have hgap := hsmall J hd (by omega) hX hcyc
    apply le_trans _ hgap
    apply (div_le_iff₀ (pow_pos hlogn0 3)).mpr
    exact (min_le_right _ _).trans
      (le_mul_of_one_le_right hε.le (one_le_pow₀ hlogn))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma exists_uniform_logarithmic_root_power_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ s : ℝ, C * (1 + 𝒞        (J.natDegree : ℝ)) ≤ s →
      ∃ p : ℕ, p.Prime ∧ s < (p : ℝ) ∧ (p : ℝ) ≤ 16 * s ∧
        ∀ z ∈ (J.map (𝒜               ℂ)).roots,
        ∀ w ∈ (J.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w := by
  obtain ⟨n₀, hn₀, hgrowth⟩ := exists_threshold_exp_le_primeIntervalProduct
  refine ⟨max 5 (n₀ : ℝ), by positivity, ?_⟩
  intro J hmonic hirr hconst s hs
  have hdegree : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rw [natDegree_map_eq_of_injective (𝓅                  : 𝒢                 
      (𝒜               ℚ))] at h
    exact h
  have hd : (0 : ℝ) < (J.natDegree : ℝ) := 𝕚.mpr            hdegree
  have hlogd : 0 ≤ 𝒞        (J.natDegree : ℝ) :=
    𝓱               (by exact_mod_cast hdegree)
  have hC : (5 : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_left _ _
  have hN : (n₀ : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_right _ _
  have hsC : max 5 (n₀ : ℝ) ≤ s := by nlinarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hceil : s ≤ (⌈s⌉₊ : ℝ) := 𝔜           s
  have hn : n₀ ≤ ⌈s⌉₊ := by exact_mod_cast hN.trans (hsC.trans hceil)
  have hlog2 : 𝒞        2 ≤ 1 := by
    have h := 𝓖                          (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) < (⌈s⌉₊ : ℝ) := by
    rw [𝓽            (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hd.ne'), 𝓇           ]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ 1 + 𝒞        (J.natDegree : ℝ))]
  obtain ⟨p, hp, hnp, hpn, hsep⟩ :=
    exists_prime_separating_integer_polynomial_roots_of_log_lt
      hmonic hirr hconst (hgrowth _ hn) hlog
  refine ⟨p, hp, hceil.trans_lt (by exact_mod_cast hnp), ?_, hsep⟩
  have hceilupper := 𝔦                   hs0
  have hpn' : (p : ℝ) ≤ 8 * (⌈s⌉₊ : ℝ) := by exact_mod_cast hpn
  nlinarith
end OdlyzkoPoonen
end
end

/-
Code extracted and adapted from the Apache-2.0 Left to Solve repository.

The confluent Vandermonde, root-family, and integral resultant lemmas below
are extracted from the accepted proof author's accepted Green93 proof (PR #6565, blob
70cda63cc338e7d190a7f6408d7e9d461aaab39c).
Source: https://github.com/lefttosolve2/open-math-agents/pull/6565
Its header also credits Steven Enamakel's sibling proof at 5c57b0f and
Constantin Kogler's odlyzko-poonen-lean at e79540e23d591907eed55268f1ada10340d1de69
(copyright 2026 Constantin Kogler, 0BSD).

The coefficient bound specializes the repeated-node method to the height
estimate used in Bary-Soroker, Koukoulopoulos and Kozma, Lemma 3.4.
-/

noncomputable section
namespace Green93Height
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/- Specialization to the roots of a polynomial and one repeated test point. -/

private lemma multiplicity_sum_le {d k : ℕ} (x : Fin d → ℂ)
    (hx : 𝒢                  x) (z : ℂ) (hz : ∀ i, x i ≠ z)
    (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    (∑ i, rootPrefixMultiplicity ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e) i) ≤ d + k ^ 2 := by
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  let b : Fin d ⊕ Fin k → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ k)
  have hcount (t : Fin d ⊕ Fin k) :
      (𝒥.filter           (fun j : Fin (d + k) ↦ v (e j) = v t)).card = b t := by
    calc
      _ = ∑ j : Fin (d + k), if v (e j) = v t then 1 else 0 := by simp
      _ = ∑ j : Fin d ⊕ Fin k, if v j = v t then 1 else 0 :=
        e.sum_comp (fun j ↦ if v j = v t then 1 else 0)
      _ = _ := by
        cases t <;> simp [v, b, 𝕔                   , hx.eq_iff, hz, fun i ↦ (hz i).symm]
  calc
    _ ≤ ∑ i : Fin (d + k), b (e i) := by
      apply 𝒻                
      intro i _
      rw [← hcount]
      exact 𝓛                   (𝔵                           _ (𝓰                  _))
    _ = ∑ t : Fin d ⊕ Fin k, b t := e.sum_comp b
    _ = _ := by simp [b, 𝕔                   , pow_two]

private lemma norm_eval_pow_le_norm_det {d k : ℕ} (q : ℤ[X]) (x : Fin d → ℂ)
    (hx : 𝒢                  x) (hQ : q.map (𝒜               ℂ) = ∏ i, (X - C (x i)))
    (z : ℂ) (hz : ∀ i, x i ≠ z) (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    ‖(q.map (𝒜               ℂ)).eval z‖ ^ k ≤
      ‖(confluentVandermonde ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e)).det‖ := by
  let Q := q.map (𝒜               ℂ)
  have he : (∏ i, ‖z - x i‖) = ‖Q.eval z‖ := by
    dsimp [Q]
    simp only [hQ, eval_prod, eval_sub, eval_X, eval_C, norm_prod]
  have her : (∏ i, ‖x i - z‖) = ‖Q.eval z‖ := by
    simpa only [norm_sub_rev z] using he
  have hdisc := one_le_norm_derivative_resultant_of_integer_root_family q x hx hQ
  have hd := norm_resultant_derivative_eq_root_product x hx hQ
  rw [hd] at hdisc
  have hs := norm_det_confluentVandermonde_sq_equiv e (Sum.elim x (fun _ : Fin k ↦ z))
  simp only [𝕎                    , Sum.elim_inl, Sum.elim_inr, hz, fun i ↦ (hz i).symm,
    if_false, if_true, 𝓵                , 𝒾               , 𝒯               , one_pow, mul_one,
    𝓲                      , 𝓠              , he, her] at hs
  apply (sq_le_sq₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).mp
  rw [hs]
  change (‖Q.eval z‖ ^ k) ^ 2 ≤ _
  rw [pow_two, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hdisc

private lemma eval_power_bound {q : ℤ[X]} (hq : q.Monic) (hirr : Irreducible q)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(q.map (𝒜               ℂ)).eval z‖ ^ k ≤
      ((q.natDegree + k : ℕ) : ℝ) ^ (q.natDegree + k + (q.natDegree + k ^ 2)) *
        (q.map (𝒜               ℂ)).mahlerMeasure ^ (q.natDegree + k) := by
  let Q := q.map (𝒜               ℂ)
  change ‖Q.eval z‖ ^ k ≤ _ * Q.mahlerMeasure ^ _
  by_cases hzero : Q.eval z = 0
  · rw [hzero, norm_zero, zero_pow hk.ne']
    exact mul_nonneg (by positivity) (pow_nonneg Q.mahlerMeasure_nonneg _)
  obtain ⟨x, hx, _, hfactor⟩ := exists_integer_root_family hq
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hirr)
  have hdisj (i) : x i ≠ z := by
    intro hi
    apply hzero
    dsimp [Q]
    rw [← hi, hfactor, eval_prod]
    exact 𝔛                   (𝒷               i) (by simp)
  let e : Fin (q.natDegree + k) ≃ Fin q.natDegree ⊕ Fin k := finSumFinEquiv.symm
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  have hprod : (∏ i, max 1 ‖(v ∘ e) i‖) = Q.mahlerMeasure := by
    calc
      _ = ∏ t, max 1 ‖v t‖ := e.prod_comp (fun t ↦ max 1 ‖v t‖)
      _ = _ := by
        simpa [v, 𝕎                    , hz] using prod_max_norm_eq_mahler_of_factorization x hfactor
  have hupper := norm_det_confluentVandermonde_le_power (v ∘ e)
  rw [hprod] at hupper
  have hexponent := 𝔧                   (multiplicity_sum_le x hx z hdisj e) (q.natDegree + k)
  exact (norm_eval_pow_le_norm_det q x hx hfactor z hdisj e).trans
    (hupper.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q.natDegree + k by omega)) hexponent)
      (pow_nonneg Q.mahlerMeasure_nonneg _)))

private lemma coeff_le_of_eval_bound (Q : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ B) (j : ℕ) : ‖Q.coeff j‖ ≤ B := by
  by_cases hj : j ∈ Q.support
  · apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    calc
      _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ ^ 2 := ė                    (fun i _ ↦ sq_nonneg _) hj
      _ = _ := Q.sum_sq_norm_coeff_eq_circleAverage
      _ ≤ _ := Ľ                                      
        ((Q.continuous.norm.pow 2).continuousOn.circleIntegrable') (fun z hz ↦
          pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) 2)
  · simpa [notMem_support_iff.mp hj] using hB

private lemma budget {U d : ℕ} (hU : 1 ≤ U) (hd : d ≤ U ^ 4) {M H : ℝ}
    (hM : 0 ≤ M) (hle : M ≤ ((100 * U : ℕ) : ℝ) ^ 8)
    (h : H ^ (U ^ 2) ≤ ((d + U ^ 2 : ℕ) : ℝ) ^ (d + U ^ 2 + (d + (U ^ 2) ^ 2)) *
      M ^ (d + U ^ 2)) : H ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) := by
  let B : ℝ := ((100 * U : ℕ) : ℝ)
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ 100 * U by omega)
  have h24 : U ^ 2 ≤ U ^ 4 := 𝓍                    hU (by decide)
  have hn : ((d + U ^ 2 : ℕ) : ℝ) ≤ B ^ 4 := by
    dsimp [B]
    exact_mod_cast (show d + U ^ 2 ≤ (100 * U) ^ 4 by rw [mul_pow]; omega)
  have he : 4 * (d + U ^ 2 + (d + (U ^ 2) ^ 2)) + 8 * (d + U ^ 2) ≤
      (32 * U ^ 2) * U ^ 2 := by nlinarith only [hd, h24]
  apply le_of_pow_le_pow_left₀ (n := U ^ 2) (by positivity) (by positivity)
  change H ^ (U ^ 2) ≤ (B ^ (32 * U ^ 2)) ^ (U ^ 2)
  refine h.trans <| le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn _)
    (pow_le_pow_left₀ hM hle _) (pow_nonneg hM _) (by positivity)) ?_
  change (B ^ 4) ^ _ * (B ^ 8) ^ _ ≤ _
  rw [← pow_mul B 4, ← pow_mul B 8, ← pow_add, ← pow_mul B (32 * U ^ 2)]
  exact pow_le_pow_right₀ hB he

theorem exists_bound : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic →
    Irreducible q → q.natDegree ≤ U ^ 4 →
    (q.map (𝒜               ℂ)).mahlerMeasure ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
    ∀ j : ℕ, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2) := by
  refine ⟨32, ?_⟩
  intro U q hU hq hirr hd hM j
  let Q := q.map (𝒜               ℂ)
  have he (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) :=
    budget hU hd Q.mahlerMeasure_nonneg hM
      (eval_power_bound hq hirr (k := U ^ 2) (by positivity) hz)
  have hc := coeff_le_of_eval_bound Q (by positivity) he j
  dsimp only [Q] at hc
  rw [coeff_map, 𝓒                  , 𝔑                   , ← 𝖁           ,
    ← 𝕱                 , 𝔉               ] at hc
  exact_mod_cast hc

end Green93Height

end

/-
Copyright 2026 The Formal Conjectures Authors (definition Green93.monicPoly).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Sparse divisibility argument from Bary-Soroker, Koukoulopoulos and Kozma,
"Irreducibility of random polynomials: general measures", Claim 7.4.
The root-power and contraction lemmas adapt the accepted proof author's Green93 proof,
https://github.com/lefttosolve2/open-math-agents/pull/6565 (Apache-2.0).
The proof reuses Steven Enamakel's sibling proof at 5c57b0f, which credits
Constantin Kogler's odlyzko-poonen-lean
at e79540e23d591907eed55268f1ada10340d1de69 (0BSD).
-/

namespace Green93Sparse

private lemma max_one_norm_pow (z : ℂ) (p : ℕ) :
    max 1 ‖z ^ p‖ = (max 1 ‖z‖) ^ p := by
  rw [norm_pow]
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg z) h), one_pow]
  · have h' : 1 ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (one_le_pow₀ h')]

private lemma prod_max_one_norm_mono {s t : Multiset ℂ} (hst : s ≤ t) :
    (s.map (fun z ↦ max 1 ‖z‖)).prod ≤ (t.map (fun z ↦ max 1 ‖z‖)).prod := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  rw [𝖟               , 𝖝                ]
  exact le_mul_of_one_le_right
    (𝖜                        (fun _ _ ↦ by positivity))
    (𝖞                        (fun z _ ↦ le_max_left 1 ‖z‖))

private lemma roots_pow_le_of_dvd_expand {Q R : ℂ[X]} {p : ℕ}
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.roots.map (fun z ↦ z ^ p) ≤ R.roots := by
  apply (Ā                      (Multiset.Nodup.map_on hsep hsimple)).mpr
  intro a ha
  obtain ⟨z, hz, rfl⟩ := 𝔫.mp                ha
  apply (mem_roots hR).mpr
  have hzero := ((mem_roots hQ).mp hz).dvd hdvd
  simpa only [IsRoot.def, expand_eval] using hzero

private lemma mahlerMeasure_pow_le_of_dvd_expand {Q R : ℂ[X]} (p : ℕ)
    (hQ : Q.Monic) (hR : 1 ≤ ‖R.leadingCoeff‖) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.mahlerMeasure ^ p ≤ R.mahlerMeasure := by
  have hR0 : R ≠ 0 := by intro h; norm_num [h] at hR
  have hle := roots_pow_le_of_dvd_expand hQ.ne_zero hR0 hsimple hsep hdvd
  calc
    Q.mahlerMeasure ^ p = (Q.roots.map (fun z ↦ max 1 ‖z ^ p‖)).prod := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hQ.leadingCoeff, norm_one, one_mul]
      simp_rw [max_one_norm_pow]
      exact 𝖛.symm                    
    _ = ((Q.roots.map (fun z ↦ z ^ p)).map (fun z ↦ max 1 ‖z‖)).prod := by
      simp only [𝓚               , 𝓳                ]
    _ ≤ (R.roots.map (fun z ↦ max 1 ‖z‖)).prod := prod_max_one_norm_mono hle
    _ ≤ R.mahlerMeasure :=
      prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hR

private lemma complex_roots_nodup_of_rational_irreducible {Q : ℤ[X]}
    (hQ : Irreducible (Q.map (𝒜               ℚ))) :
    (Q.map (𝒜               ℂ)).roots.Nodup := by
  have heq : (Q.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      Q.map (𝒜               ℂ) := by
    rw [𝓑                 ]
    congr 1
  rw [← heq]
  exact nodup_roots hQ.separable.map

private lemma one_le_norm_leadingCoeff_int_map {P : ℤ[X]} (hP : P ≠ 0) :
    1 ≤ ‖(P.map (𝒜               ℂ)).leadingCoeff‖ := by
  rw [leadingCoeff_map_of_injective (𝒜               ℂ).injective_int, eq_intCast]
  norm_cast
  exact Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)

private lemma expand_contract_of_coeff_eq_zero {R : Type*} [CommSemiring R]
    {p : ℕ} (hp : 0 < p) (P : R[X])
    (hs : ∀ k, ¬ p ∣ k → P.coeff k = 0) :
    expand R p (contract p P) = P := by
  ext k
  rw [coeff_expand hp, coeff_contract (ne_of_gt hp)]
  split_ifs with hk
  · rw [Nat.div_mul_cancel hk]
  · exact (hs k hk).symm

private lemma coeff_monicPoly {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (Green93.monicPoly a).coeff k =
      (X ^ n : ℤ[X]).coeff k + if h : k < n then (a ⟨k, h⟩ : ℤ) else 0 := by
  rw [Green93.monicPoly, coeff_add, finsetSum_coeff]
  congr 1
  split
  next hk =>
    rw [𝓗                    (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hi
      rw [coeff_C_mul_X_pow, if_neg (fun h => hi (Fin.ext h.symm))]
    · simp
  next hk =>
    exact 𝔢                  (fun i _ => by
      rw [coeff_C_mul_X_pow, if_neg (fun (h : k = (i : ℕ)) => hk (h.symm ▸ i.isLt))])

private lemma coeff_monicPoly_sub {M n : ℕ} (a b : Fin n → Fin (M + 1)) (k : ℕ) :
    (Green93.monicPoly (fun i => (a i : ℕ)) -
      Green93.monicPoly (fun i => (b i : ℕ))).coeff k =
    if h : k < n then ((a ⟨k, h⟩ : ℕ) : ℤ) - ((b ⟨k, h⟩ : ℕ) : ℤ) else 0 := by
  rw [coeff_sub, coeff_monicPoly, coeff_monicPoly, add_sub_add_left_eq_sub]
  split <;> simp [*]

private lemma mahlerMeasure_le_of_coeff_norm_le {P : ℂ[X]} {n : ℕ}
    (hcoeff : ∀ k, ‖P.coeff k‖ ≤ 34) (hzero : ∀ k, n ≤ k → P.coeff k = 0) :
    P.mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
  have hs : P.support ⊆ 𝓋            n := by
    intro k hk
    exact 𝓓.mpr               
      (lt_of_not_ge (fun h => (mem_support_iff.mp hk) (hzero k h)))
  have hcard : P.support.card ≤ n := by
    simpa only [𝕨                ] using 𝓛                   hs
  calc
    _ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ := P.mahlerMeasure_le_sum_norm_coeff
    _ ≤ ∑ _k ∈ P.support, (34 : ℝ) := 𝒻                 fun k _ => hcoeff k
    _ = 34 * (P.support.card : ℝ) := by simp [mul_comm]
    _ ≤ 34 * ((n : ℝ) + 1) := by
      have hcardR : (P.support.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith

private lemma eq_of_sparse_divisibility {M n p : ℕ} {q : ℤ[X]}
    (hM : M ≤ 33) (hp0 : 0 < p) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (𝒜               ℂ)).roots,
      ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (𝒜               ℂ)).mahlerMeasure ^ p)
    (a b : Fin n → Fin (M + 1))
    (ha : q ∣ Green93.monicPoly (fun i => (a i : ℕ)))
    (hb : q ∣ Green93.monicPoly (fun i => (b i : ℕ)))
    (hfixed : ∀ i : Fin n, ¬ p ∣ i.val → a i = b i) : a = b := by
  by_contra hne
  let D := Green93.monicPoly (fun i => (a i : ℕ)) -
    Green93.monicPoly (fun i => (b i : ℕ))
  let R := contract p D
  have hcoeff (k : ℕ) :
      (R.map (𝒜               ℂ)).coeff k = (D.coeff (k * p) : ℂ) := by
    rw [coeff_map, coeff_contract hp0.ne', eq_intCast]
  have hexpand : expand ℤ p R = D := by
    apply expand_contract_of_coeff_eq_zero hp0
    intro k hk
    dsimp only [D]
    rw [coeff_monicPoly_sub]
    split
    next hkn => rw [hfixed ⟨k, hkn⟩ hk, sub_self]
    next => rfl
  have hR : R ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hexpand
    apply hne
    funext i
    apply Fin.ext
    have hi := congrArg (fun P : ℤ[X] => P.coeff (i : ℕ)) hexpand.symm
    simp only [D, coeff_monicPoly_sub, dif_pos i.isLt, coeff_zero] at hi
    exact_mod_cast sub_eq_zero.mp hi
  have hdvd : q ∣ expand ℤ p R := by
    rw [hexpand]
    exact dvd_sub ha hb
  have hmap : q.map (𝒜               ℂ) ∣ expand ℂ p (R.map (𝒜               ℂ)) := by
    simpa only [map_expand] using 𝖋                  (𝒜               ℂ) hdvd
  have hqiQ : Irreducible (q.map (𝒜               ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hlow := mahlerMeasure_pow_le_of_dvd_expand p (hq.map _)
    (one_le_norm_leadingCoeff_int_map hR)
    (complex_roots_nodup_of_rational_irreducible hqiQ) hsep hmap
  have hupp : (R.map (𝒜               ℂ)).mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
    apply mahlerMeasure_le_of_coeff_norm_le
    · intro k
      rw [hcoeff, 𝔑                   ]
      dsimp only [D]
      rw [coeff_monicPoly_sub]
      split
      next hk =>
        rw [Int.cast_sub, 𝔉               , 𝔉               , abs_le]
        have hbound (v : Fin (M + 1)) : (v : ℕ) ≤ 33 :=
          (Nat.lt_succ_iff.mp v.isLt).trans hM
        have ha33 : ((a ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (a _)
        have hb33 : ((b ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (b _)
        constructor <;> linarith [𝓐               (α := ℝ) (a ⟨k * p, hk⟩ : ℕ),
          𝓐               (α := ℝ) (b ⟨k * p, hk⟩ : ℕ)]
      next => norm_num
    · intro k hk
      rw [hcoeff]
      dsimp only [D]
      have hkp : n ≤ k * p := hk.trans (Nat.le_mul_of_pos_right k hp0)
      rw [coeff_monicPoly_sub, dif_neg (not_lt_of_ge hkp), 𝕾            ]
  exact (not_lt_of_ge (hlow.trans hupp)) hlarge

/-- A factor whose powered roots stay distinct and have sufficiently large Mahler
measure determines the coefficient vector from its coordinates outside the multiples
of the power. -/
theorem card_le {M n u p : ℕ} {q : ℤ[X]} (hM : M ≤ 33) (hu : u ^ 8 ≤ n)
    (hp0 : 0 < p) (hpu : p ≤ u) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (𝒜               ℂ)).roots,
      ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (𝒜               ℂ)).mahlerMeasure ^ p) :
    {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}.ncard ≤
      (M + 1) ^ (n - u ^ 7) := by
  classical
  let S := {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}
  let Fixed := {i : Fin n // ¬ p ∣ i.val}
  have hr : 𝒢                  (fun (a : S) (i : Fixed) => a.val i.val) := by
    intro a b he
    apply Subtype.ext
    exact eq_of_sparse_divisibility hM hp0 hq hqi hsep hlarge _ _ a.property b.property
      (fun i hi => congrFun he ⟨i, hi⟩)
  have hvary : u ^ 7 ≤ 𝒦            {i : Fin n // p ∣ i.val} := by
    let e : Fin (u ^ 7) → {i : Fin n // p ∣ i.val} := fun i =>
      ⟨⟨p * i.val, calc
        p * i.val < p * u ^ 7 := 𝕄                          i.isLt hp0
        _ ≤ u * u ^ 7 := 𝓀                    _ hpu
        _ = u ^ 8 := (pow_succ' u 7).symm
        _ ≤ n := hu⟩, dvd_mul_right _ _⟩
    have he : 𝒢                  e := by
      intro i j hij
      apply Fin.ext
      exact 𝕌                         hp0 (congrArg (fun x => x.val.val) hij)
    simpa only [𝒯               ] using 𝒿                            e he
  change S.ncard ≤ _
  rw [← Set.fintypeCard_eq_ncard]
  calc
    _ ≤ 𝒦            (Fixed → Fin (M + 1)) := 𝒿                            _ hr
    _ = (M + 1) ^ (n - 𝒦            {i : Fin n // p ∣ i.val}) := by
      dsimp only [Fixed]
      rw [𝓊               , Ć                         , 𝒯               , 𝒯               ]
    _ ≤ _ := 𝓍                    (𝔮            M) (Nat.sub_le_sub_left hvary _)

end Green93Sparse

noncomputable abbrev measure (q : ℤ[X]) := (q.map (𝒜               ℂ)).mahlerMeasure

private theorem measure_monic {q : ℤ[X]} (hq : q.Monic) :
    measure q = ((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod := by
  unfold measure
  rw [𝖐                                                      , (hq.map _).leadingCoeff,
    norm_one, one_mul]

private def factorGrid (D H : ℕ) : Set ℤ[X] :=
  {q | q.natDegree ≤ D ∧ ∀ j : ℕ, (q.coeff j).natAbs ≤ H}

private theorem factorGrid_card (D H : ℕ) :
    (factorGrid D H).Finite ∧ (factorGrid D H).ncard ≤ (2 * H + 1) ^ (D + 1) := by
  classical
  let enc (q : factorGrid D H) : Fin (D + 1) → (𝓨          (-(H : ℤ)) (H : ℤ)) :=
    fun j ↦ ⟨q.val.coeff j, by
      have hj := q.property.2 j
      exact 𝓔.mpr              (by omega)⟩
  have henc : 𝒢                  enc := by
    intro q p h
    apply Subtype.ext
    ext j
    by_cases hj : j < D + 1
    · exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (by omega))]
  have hfinite : Finite (factorGrid D H) := Finite.of_injective _ henc
  let : Fintype (factorGrid D H) := ă                _
  refine ⟨𝓥            _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (𝒿                            _ henc).trans_eq ?_
  simp only [𝓊               , 𝒯               , 𝒶               , Int.card_Icc]
  congr 1
  omega

/-- The logarithm grows more slowly than the natural parameter. -/
private theorem logLinear (A t : ℝ) (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ u : ℕ in atTop, 𝒞        (A * (u : ℝ)) ≤ t * u := by
  have h := 𝔾.comp_tendsto                          
    (tendsto_const_mul_atTop_of_pos hA |>.mpr tendsto_natCast_atTop_atTop)
  have hbound := h.bound (show 0 < t / A by positivity)
  filter_upwards [hbound] with u hu
  calc
    _ ≤ ‖𝒞        (A * (u : ℝ))‖ := le_abs_self _
    _ ≤ (t / A) * ‖A * (u : ℝ)‖ := hu
    _ = t * u := by
      rw [𝕳               , abs_of_nonneg (by positivity)]
      field_simp

private theorem grid_bound_eventually (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℕ in atTop,
      (((2 * (100 * (u + 1)) ^ (C * (u + 1) ^ 2) + 1) ^ ((u + 1) ^ 4 + 1) : ℕ) : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
  let A : ℝ := 128 * ((C : ℝ) + 1)
  have hA : 0 < A := by positivity
  have hlog2 : 0 < 𝒞        2 := 𝓬            (by norm_num)
  have hb := logLinear 200 (𝒞        2 / (2 * A)) (by norm_num) (by positivity)
  have hexp : Tendsto (fun u : ℕ ↦ 𝓧        (-(𝒞        2 / 2 * (u : ℝ)))) atTop (𝓝 0) :=
    į.comp                                   
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 𝒞        2 / 2)).mpr
        tendsto_natCast_atTop_atTop)
  have hsmall := (tendsto_order.mp hexp).2 _ (show 0 < ε / 2 by linarith)
  filter_upwards [hb, hsmall, eventually_ge_atTop 1] with u hu hsmallu hu1
  let U : ℕ := u + 1
  let B : ℝ := (100 * U : ℕ)
  let T : ℕ := C * U ^ 2
  let D : ℕ := U ^ 4 + 1
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast 𝔱                (Nat.zero_le u)
  have hU2 : (U : ℝ) ≤ 2 * u := by dsimp [U]; push_cast; linarith
  have hB : 3 ≤ B := by dsimp [B, U]; push_cast; linarith
  have hBpos : 0 < B := by linarith
  have hstab : 2 * B ^ T + 1 ≤ B ^ (T + 1) := by
    rw [pow_succ]
    have hpow : (1 : ℝ) ≤ B ^ T := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ B - 3 by linarith) (pow_nonneg hBpos.le T)]
  have hT : ((T + 1 : ℕ) : ℝ) ≤ ((C : ℝ) + 1) * (U : ℝ) ^ 2 := by
    dsimp [T]
    push_cast
    nlinarith
  have hD : (D : ℝ) ≤ 2 * (U : ℝ) ^ 4 := by
    dsimp [D]
    push_cast
    have hpow : (1 : ℝ) ≤ (U : ℝ) ^ 4 := one_le_pow₀ hU
    linarith
  have htD : ((T + 1 : ℕ) : ℝ) * D ≤ A * (u : ℝ) ^ 6 := by
    calc
      _ ≤ (((C : ℝ) + 1) * (U : ℝ) ^ 2) * (2 * (U : ℝ) ^ 4) :=
        mul_le_mul hT hD (by positivity) (by positivity)
      _ = (2 * ((C : ℝ) + 1)) * (U : ℝ) ^ 6 := by ring
      _ ≤ (2 * ((C : ℝ) + 1)) * (2 * (u : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU2 6) (by positivity)
      _ = A * (u : ℝ) ^ 6 := by dsimp [A]; ring
  have hlB : 𝒞        B ≤ (𝒞        2 / (2 * A)) * u := by
    apply le_trans _ hu
    apply 𝓁               hBpos
    dsimp [B]
    push_cast
    linarith
  have hExpo : ((T + 1 : ℕ) : ℝ) * D * 𝒞        B ≤ (𝒞        2 / 2) * (u : ℝ) ^ 7 := by
    calc
      _ ≤ (A * (u : ℝ) ^ 6) * ((𝒞        2 / (2 * A)) * u) :=
        mul_le_mul htD hlB (𝓱               (by linarith)) (by positivity)
      _ = (𝒞        2 / 2) * (u : ℝ) ^ 7 := by field_simp
  let E : ℝ := 𝒞        2 / 2 * (u : ℝ) ^ 7
  have hexpNeg : 𝓧        (-E) ≤ ε / 2 := by
    have hau : (u : ℝ) ≤ (u : ℝ) ^ 7 := by
      simpa using (pow_le_pow_right₀ huR (show 1 ≤ 7 by decide))
    refine le_trans (𝔷.mpr               ?_) hsmallu.le
    dsimp [E]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hau (by positivity))
  push_cast
  have hfinal : (2 * B ^ T + 1) ^ D ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
    calc
      _ ≤ (B ^ (T + 1)) ^ D := pow_le_pow_left₀ (by positivity) hstab _
      _ = 𝓧        (((T + 1 : ℕ) : ℝ) * D * 𝒞        B) := by
        rw [← pow_mul, ← 𝓮           , 𝕴               , 𝔭            hBpos]
      _ ≤ 𝓧        E := 𝔷.mpr               hExpo
      _ = 𝓧        (-E) * (2 : ℝ) ^ (u ^ 7) := by
        have hpow2 : (2 : ℝ) ^ (u ^ 7) = 𝓧        (2 * E) := by
          rw [show 2 * E = (↑(u ^ 7) : ℝ) * 𝒞        2 by dsimp [E]; push_cast; ring,
            𝕴               , 𝔭            (by norm_num : (0 : ℝ) < 2)]
        rw [hpow2, ← Ļ           , show -E + 2 * E = E by ring]
      _ ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) :=
        mul_le_mul_of_nonneg_right hexpNeg (by positivity)
  simpa only [B, D, T, U, 𝓮           , 𝔐           , 𝓷             , 𝔏           ] using hfinal

/-- Eighth-root bounds from the accepted reduction #31861. -/
private lemma eighth_root_bounds (n : ℕ) :
    let u := 𝓂        (𝓂        (𝓂        n))
    u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := by
  let a := 𝓂        n
  let b := 𝓂        a
  let u := 𝓂        b
  have hu1 : u * u ≤ b := 𝓪           b
  have hu2 : b < (u + 1) * (u + 1) := 𝓌                b
  have hb1 : b * b ≤ a := 𝓪           a
  have hb2 : a < (b + 1) * (b + 1) := 𝓌                a
  have ha1 : a * a ≤ n := 𝓪           n
  have ha2 : n < (a + 1) * (a + 1) := 𝓌                n
  have h1 : u ^ 4 ≤ a := by
    calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ b * b := 𝒹              hu1 hu1
      _ ≤ a := hb1
  have h2 : a < (u + 1) ^ 4 := by
    have hb_le : b + 1 ≤ (u + 1) * (u + 1) := hu2
    calc a < (b + 1) * (b + 1) := hb2
      _ ≤ ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) := 𝒹              hb_le hb_le
      _ = (u + 1) ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ a * a := 𝒹              h1 h1
      _ ≤ n := ha1
  · have ha_le : a + 1 ≤ (u + 1) ^ 4 := h2
    calc n < (a + 1) * (a + 1) := ha2
      _ ≤ (u + 1) ^ 4 * (u + 1) ^ 4 := 𝒹              ha_le ha_le
      _ = (u + 1) ^ 8 := by ring

private theorem measure_bound_at_scale {u n : ℕ} (hn : n < (u + 1) ^ 8) :
    34 * ((n : ℝ) + 1) ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 := by
  have hn' : (n : ℝ) + 1 ≤ (↑(u + 1 : ℕ) : ℝ) ^ 8 := by exact_mod_cast 𝔯                 hn
  rw [𝓮           , mul_pow]
  exact mul_le_mul (by norm_num) hn' (by positivity) (by positivity)

/-- Combining the coefficient count and the count for a fixed factor. -/
private theorem exact_from_counts
    (hHeight : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic → Irreducible q →
      q.natDegree ≤ U ^ 4 → measure q ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
      ∀ j, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2))
    (hSparse : ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7)) : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H1 := by
  classical
  intro M hM1 hM33 ε hε
  obtain ⟨C, hC⟩ := hHeight
  obtain ⟨uₛ, hsparse⟩ := hSparse
  obtain ⟨uₑ, he⟩ := eventually_atTop.mp (grid_bound_eventually C ε hε)
  let u₀ := max 1 (max uₛ uₑ)
  refine ⟨u₀ ^ 8, fun n hn ↦ ?_⟩
  let u := 𝓂        (𝓂        (𝓂        n))
  obtain ⟨hu8, hn8⟩ : u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := eighth_root_bounds n
  have hu₀ : u₀ ≤ u := by
    by_contra! hf
    exact (not_le_of_gt hn8) ((𝒵                   (𝔯                 hf) 8).trans hn)
  have hu : 1 ≤ u := (le_max_left _ _).trans hu₀
  have hun7 : u ^ 7 ≤ n := (pow_le_pow_right₀ hu (by decide : 7 ≤ 8)).trans hu8
  have hn1 : 1 ≤ n := (one_le_pow₀ (n := 8) hu).trans hu8
  have huₛ : uₛ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu₀)
  have huₑ : uₑ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu₀)
  let D := (u + 1) ^ 4
  let B := (100 * (u + 1)) ^ (C * (u + 1) ^ 2)
  let factors : Set ℤ[X] := {q ∈ factorGrid D B |
    q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 ∧ (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ)}
  have hfsub : factors ⊆ factorGrid D B := fun _ h ↦ h.1
  obtain ⟨hgf, hgc⟩ := factorGrid_card D B
  have hf : factors.Finite := hgf.subset hfsub
  let divides (q : ℤ[X]) : Set (Fin n → Fin (M + 1)) :=
    {a | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}
  have hdiv (q : ℤ[X]) (hq : q ∈ hf.toFinset) :
      (divides q).ncard ≤ (M + 1) ^ (n - u ^ 7) := by
    have hqf : q ∈ factors := hf.mem_toFinset.mp hq
    exact hsparse u huₛ n hu8 hn8 M hM33 q hqf.2.1 hqf.2.2.1 hqf.1.1 hqf.2.2.2.1 hqf.2.2.2.2
  have hcount : (⋃ q ∈ hf.toFinset, divides q).ncard ≤
      (2 * B + 1) ^ (D + 1) * (M + 1) ^ (n - u ^ 7) := by
    calc
      _ ≤ ∑ q ∈ hf.toFinset, (divides q).ncard := 𝔴                           _ _
      _ ≤ ∑ _q ∈ hf.toFinset, (M + 1) ^ (n - u ^ 7) :=
        𝒻                 fun q hq ↦ hdiv q hq
      _ = factors.ncard * (M + 1) ^ (n - u ^ 7) := by
        rw [𝒸               , nsmul_eq_mul, 𝔃          , 𝕂                          factors hf]
      _ ≤ _ := 𝓀                    _ ((𝓃                  hfsub hgf).trans hgc)
  refine le_trans (b := ((⋃ q ∈ hf.toFinset, divides q).ncard : ℝ)) ?_ ?_
  · norm_cast
    refine 𝓃                  ?_ (𝓥            _)
    intro a
    rintro ⟨ha, q, hmq, hiq, -, hd, hcyclo, hsmall, hdv⟩
    have hdeg : q.natDegree ≤ D := by
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      calc
        q.natDegree ^ 2 ≤ n := hd
        _ < (u + 1) ^ 8 := hn8
        _ = D ^ 2 := by dsimp [D]; rw [← pow_mul]
    have hq0 : q.coeff 0 ≠ 0 := by
      obtain ⟨Q, hQ⟩ := hdv
      rw [hQ, mul_coeff_zero] at ha
      exact left_ne_zero_of_mul ha
    have hsmall' : measure q ≤ (101 : ℝ) / 100 := by rwa [measure_monic hmq]
    have hmq' : measure q ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 := by
      refine hsmall'.trans (le_trans (show (101 : ℝ) / 100 ≤ 34 * ((n : ℝ) + 1) by
        nlinarith [𝓐               (α := ℝ) n]) (measure_bound_at_scale hn8))
    have hq : q ∈ factors :=
      ⟨⟨hdeg, hC (u + 1) q (by omega) hmq hiq hdeg hmq'⟩, hmq, hiq, hq0, hcyclo⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hf.mem_toFinset.mpr hq, hdv⟩
  have hbase : (2 : ℝ) ≤ (↑(M + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔱                hM1
  let m : ℝ := (M + 1 : ℕ)
  have hcondition_nat : (M + 1) ^ n ≤ 2 * (M * (M + 1) ^ (n - 1)) := by
    calc
      _ = (M + 1) * (M + 1) ^ (n - 1) := by rw [← pow_succ', 𝔀                  hn1]
      _ ≤ (2 * M) * (M + 1) ^ (n - 1) := 𝓀                    _ (by omega)
      _ = _ := 𝕼             _ _ _
  have hcondition : m ^ n ≤ 2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hcondition_nat
  have hpow : (2 : ℝ) ^ (u ^ 7) * m ^ (n - u ^ 7) ≤ m ^ n := by
    calc
      _ ≤ m ^ (u ^ 7) * m ^ (n - u ^ 7) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
      _ = m ^ n := by rw [← pow_add, 𝔰                 hun7]
  calc
    _ ≤ (↑((2 * B + 1) ^ (D + 1)) : ℝ) * m ^ (n - u ^ 7) := by
      dsimp [m]
      exact_mod_cast hcount
    _ ≤ ((ε / 2) * (2 : ℝ) ^ (u ^ 7)) * m ^ (n - u ^ 7) :=
      mul_le_mul_of_nonneg_right (he u huₑ) (by positivity)
    _ ≤ (ε / 2) * m ^ n := by rw [mul_assoc]; gcongr
    _ ≤ (ε / 2) * (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcondition (by positivity)
    _ = _ := by ring

theorem no_cyclotomic_divisor {q : ℤ[X]} (hq : q.Monic) (hirr : Irreducible q)
    (hneq : ∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) :
    ¬ ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ q := by
  rintro ⟨k, hk, r, hqr⟩
  have hr := (cyclotomic.monic k ℤ).of_mul_monic_left (hqr ▸ hq)
  have hu := (hirr.isUnit_or_isUnit hqr).resolve_left (cyclotomic.irreducible hk).not_isUnit
  apply hneq k hk
  rw [hqr, hr.eq_one_of_isUnit hu, mul_one]

theorem log_four_small (A K : ℝ) (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ u : ℕ in atTop, K * 𝒞        (A * (u : ℝ)) ^ 4 ≤ (u : ℝ) := by
  have ht : Tendsto (fun u : ℕ ↦ A * (u : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr tendsto_natCast_atTop_atTop
  have ho := (ķ                               (n := 4)).comp_tendsto ht
  filter_upwards [ho.bound (show 0 < 1 / (A * K) by positivity)] with u hu
  have hl : 0 ≤ 𝒞        (A * (u : ℝ)) ^ 4 := by positivity
  simp only [𝔗                  , id_eq,
    𝕳               , abs_of_nonneg hl,
    abs_of_nonneg (show 0 ≤ A * (u : ℝ) by positivity)] at hu
  calc
    _ ≤ K * (1 / (A * K) * (A * (u : ℝ))) := mul_le_mul_of_nonneg_left hu hK.le
    _ = _ := by field_simp

theorem gap_implies_power {B q c K : ℝ} {p : ℕ}
    (hB : 1 < B) (hq : 0 < q) (hc : 0 < c) (hK : 1 ≤ K * c)
    (hp : K * 𝒞        B ^ 4 < (p : ℝ))
    (hm : c / 𝒞        B ^ 3 ≤ 𝒞        q) : B < q ^ p := by
  have hL := 𝓬            hB
  apply (Ĵ                      (by linarith) hq).mpr
  calc
    𝒞        B ≤ (K * c) * 𝒞        B :=
      le_mul_of_one_le_left hL.le hK
    _ = (K * 𝒞        B ^ 4) * (c / 𝒞        B ^ 3) := by
      field_simp
    _ < (p : ℝ) * (c / 𝒞        B ^ 3) := mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ (p : ℝ) * 𝒞        q := mul_le_mul_of_nonneg_left hm (𝓐               _)

/-- The accepted logarithmic Mahler gap gives a sparse restriction for the full alphabet. -/
private theorem sparse_at_scale
    (prime_exists : ∃ C : ℝ, 0 < C ∧ ∀ q : ℤ[X], q.Monic →
      Irreducible (q.map (𝒜               ℚ)) → q.coeff 0 ≠ 0 →
      ∀ s : ℝ, C * (1 + 𝒞        (q.natDegree : ℝ)) ≤ s →
      ∃ p : ℕ, p.Prime ∧ s < (p : ℝ) ∧ (p : ℝ) ≤ 16 * s ∧
        ∀ z ∈ (q.map (𝒜               ℂ)).roots,
        ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (gap_exists : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ {q : ℤ[X]}, q.Monic →
      Irreducible (q.map (𝒜               ℚ)) → q.coeff 0 ≠ 0 →
      (¬ ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ q) →
      ∀ B : ℕ, N ≤ B → q.natDegree ≤ B →
        c / 𝒞        (B : ℝ) ^ 3 ≤ 𝒞        (measure q)) :
    ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7) := by
  obtain ⟨C, hC, hprime⟩ := prime_exists
  obtain ⟨c, hc, N₀, _, hgap⟩ := gap_exists
  let K := max (2 * C) (1 / c)
  have hK : 0 < K := (show 0 < 2 * C by positivity).trans_le (le_max_left _ _)
  have hKC : 2 * C ≤ K := le_max_left _ _
  have hKc : 1 ≤ K * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (log_four_small 200 (16 * K * 8 ^ 4) (by norm_num) (by positivity))
  let u₀ := max 1 (max N N₀)
  refine ⟨u₀, fun u hu n hun hn M hM q hq hqi hdeg hq0 hcyc ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huN : N ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huN₀ : N₀ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  let A : ℕ := 200 * u
  let B : ℕ := A ^ 8
  let L := 𝒞        (B : ℝ)
  have hA : 0 < A := by dsimp [A]; omega
  have hUA : u + 1 ≤ A := by dsimp [A]; omega
  have hAB : A ≤ B := by
    dsimp [B]
    simpa using 𝓍                    hA (show 1 ≤ 8 by decide)
  have hNB : N₀ ≤ B := huN₀.trans ((by omega : u ≤ u + 1).trans (hUA.trans hAB))
  have hB3 : (3 : ℝ) ≤ B := by
    exact_mod_cast (show 3 ≤ B from (by dsimp [A]; omega : 3 ≤ A).trans hAB)
  have hB1 : (1 : ℝ) < B := by linarith
  have hL1 : 1 ≤ L := (Ķ                      (by linarith : (0 : ℝ) < B)).mpr
    (Ĺ.le.trans                     hB3)
  have hLlog : L = 8 * 𝒞        (200 * (u : ℝ)) := by
    dsimp [L, B, A]
    push_cast
    rw [𝓇           ]
    norm_num
  have hscale : 16 * K * L ^ 4 ≤ (u : ℝ) := by
    calc
      _ = (16 * K * 8 ^ 4) * 𝒞        (200 * (u : ℝ)) ^ 4 := by
        rw [hLlog, mul_pow]
        ring
      _ ≤ _ := hN u huN
  have hdegB : q.natDegree ≤ B := hdeg.trans
    ((𝒵                   hUA 4).trans (𝓍                    hA (by decide : 4 ≤ 8)))
  have hqiQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hd : 0 < q.natDegree := by
    have h := hqiQ.natDegree_pos
    rwa [hq.natDegree_map] at h
  have hlogs : 𝒞        (q.natDegree : ℝ) ≤ L :=
    𝓁               (by exact_mod_cast hd) (by exact_mod_cast hdegB)
  have hs : C * (1 + 𝒞        (q.natDegree : ℝ)) ≤ K * L ^ 4 := by
    calc
      _ ≤ C * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = (2 * C) * L := by ring
      _ ≤ K * L := mul_le_mul_of_nonneg_right hKC (by linarith)
      _ ≤ K * L ^ 4 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 4 by decide)) hK.le
  obtain ⟨p, hp, hlo, hhi, hsep⟩ := hprime q hq hqiQ hq0 (K * L ^ 4) hs
  have hpuR : (p : ℝ) ≤ (u : ℝ) := hhi.trans (by simpa only [mul_assoc] using hscale)
  have hpu : p ≤ u := by exact_mod_cast hpuR
  have hbound := hgap hq hqiQ hq0 (no_cyclotomic_divisor hq hqi hcyc) B hNB hdegB
  have hBsize : ((100 * (u + 1) : ℕ) : ℝ) ^ 8 ≤ (B : ℝ) := by
    have hcoarse : (100 * (u + 1) : ℕ) ≤ A := by dsimp [A]; omega
    exact_mod_cast (show (100 * (u + 1)) ^ 8 ≤ B from 𝒵                   hcoarse 8)
  have hBpow : (B : ℝ) < measure q ^ p :=
    gap_implies_power hB1 (mahlerMeasure_pos_of_ne_zero (hq.map _).ne_zero) hc hKc hlo hbound
  have hlarge : 34 * ((n : ℝ) + 1) < measure q ^ p :=
    ((measure_bound_at_scale hn).trans hBsize).trans_lt hBpow
  exact Green93Sparse.card_le hM hun hp.pos hpu hq hqi hsep hlarge

theorem proof : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H1 :=
  exact_from_counts Green93Height.exists_bound
    (sparse_at_scale OdlyzkoPoonen.exists_uniform_logarithmic_root_power_prime
      OdlyzkoPoonen.exists_uniform_quantitative_log_mahler_bound)

end Green93LowMahler

/-!
# The large-Mahler-measure branch for small divisors in Green93

The proof combines a confluent Vandermonde coefficient bound with a count for
each divisor based on sparse coefficient restrictions. The exact statement is
the hypothesis `H2` of Left to Solve reduction #31861.
-/

noncomputable section

/-
The definition monicPoly is from FormalConjectures/GreensOpenProblems/93.lean,
copyright 2026 The Formal Conjectures Authors, Apache-2.0.
H2 is the exact hypothesis from the reduction author's merged reduction #31861.
-/

open Polynomial Filter Asymptotics
open scoped Topology

namespace Green93Proof
open Green93LowMahler hiding exact_from_counts sparse_at_scale proof

/-
Copyright 2026 The Formal Conjectures Authors (definition Green93.monicPoly).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Sparse divisibility argument from Bary-Soroker, Koukoulopoulos and Kozma,
"Irreducibility of random polynomials: general measures", Claim 7.4.
The root-power and contraction lemmas adapt the accepted Green93 proof,
https://github.com/lefttosolve2/open-math-agents/pull/6565 (Apache-2.0).
The proof reuses Steven Enamakel's sibling proof at 5c57b0f, which credits
Constantin Kogler's odlyzko-poonen-lean
at e79540e23d591907eed55268f1ada10340d1de69 (0BSD).
-/

private theorem monicPoly_coeff {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (Green93.monicPoly a).coeff k =
      if k = n then 1 else if h : k < n then (a ⟨k, h⟩ : ℤ) else 0 := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases h : k < n
  · rw [if_neg h.ne, if_neg h.ne, dif_pos h, zero_add]
    rw [𝓗                    (⟨k, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg]
      intro e
      exact hj (Fin.ext e.symm)
    · simp
  · have hz : (∑ j : Fin n, (C (a j : ℤ) * X ^ (j : ℕ)).coeff k) = 0 := by
      apply 𝔢                 
      intro j _
      rw [coeff_C_mul_X_pow, if_neg]
      exact fun e => h (e ▸ j.isLt)
    rw [hz, add_zero, dif_neg h]

private theorem monicPoly_monic {n : ℕ} (a : Fin n → ℕ) :
    (Green93.monicPoly a).Monic := by
  have hdeg : (Green93.monicPoly a).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [monicPoly_coeff, (ne_of_gt hk), (not_lt_of_ge hk.le)]
    · simp [monicPoly_coeff]
  rw [Monic, leadingCoeff, hdeg, monicPoly_coeff, if_pos rfl]

private theorem measure_le_of_dvd {M n : ℕ} {q : ℤ[X]} (hM : M ≤ 33)
    (a : Fin n → Fin (M + 1)) (hq : q.Monic)
    (hdvd : q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))) :
    Green93LowMahler.measure q ≤ 34 * ((n : ℝ) + 1) := by
  let P := Green93.monicPoly (fun j ↦ (a j : ℕ))
  have hP : P.Monic := monicPoly_monic _
  obtain ⟨Q, hPQ : P = q * Q⟩ := hdvd
  have hQ : Q.Monic := hq.of_mul_monic_left (hPQ ▸ hP)
  have hQ₁ : 1 ≤ Green93LowMahler.measure Q := by
    rw [measure_monic hQ]
    exact 𝖄                                         _
  have hle : Green93LowMahler.measure q ≤ Green93LowMahler.measure P := by
    unfold Green93LowMahler.measure
    rw [hPQ, 𝖈                 , 𝖎                           ]
    exact le_mul_of_one_le_right (𝖍                               _) hQ₁
  apply hle.trans
  apply (𝖏                                          _).trans
  let p := P.map (𝒜               ℂ)
  change (∑ k ∈ p.support, ‖p.coeff k‖) ≤ _
  have hcoeff (k : ℕ) : ‖p.coeff k‖ ≤ 34 := by
    simp only [p, coeff_map, P, monicPoly_coeff]
    split_ifs with e h
    · norm_num
    · have hk : (a ⟨k, h⟩ : ℕ) ≤ 33 := (Nat.le_of_lt_succ (a ⟨k, h⟩).isLt).trans hM
      simpa using (show ((a ⟨k, h⟩ : ℕ) : ℝ) ≤ 34 by exact_mod_cast hk.trans (by decide))
    · simp
  have hcard : p.support.card ≤ n + 1 := by
    rw [← 𝕨                 (n + 1)]
    apply 𝓛                  
    intro k hk
    rw [𝓓               ]
    by_contra! h
    have hz : p.coeff k = 0 := by
      simp [p, P, monicPoly_coeff, (show k ≠ n by omega), (show ¬ k < n by omega)]
    exact (mem_support_iff.mp hk) hz
  calc
    _ ≤ ∑ _k ∈ p.support, (34 : ℝ) := 𝒻                 fun k _ ↦ hcoeff k
    _ = (p.support.card : ℝ) * 34 := by simp
    _ ≤ 34 * ((n : ℝ) + 1) := by
      rw [mul_comm 34]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)

/-- Eighth-root bounds from the accepted reduction #31861. -/
private lemma eighth_root_bounds (n : ℕ) :
    let u := 𝓂        (𝓂        (𝓂        n))
    u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := by
  let a := 𝓂        n
  let b := 𝓂        a
  let u := 𝓂        b
  have hu1 : u * u ≤ b := 𝓪           b
  have hu2 : b < (u + 1) * (u + 1) := 𝓌                b
  have hb1 : b * b ≤ a := 𝓪           a
  have hb2 : a < (b + 1) * (b + 1) := 𝓌                a
  have ha1 : a * a ≤ n := 𝓪           n
  have ha2 : n < (a + 1) * (a + 1) := 𝓌                n
  have h1 : u ^ 4 ≤ a := by
    calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ b * b := 𝒹              hu1 hu1
      _ ≤ a := hb1
  have h2 : a < (u + 1) ^ 4 := by
    have hb_le : b + 1 ≤ (u + 1) * (u + 1) := hu2
    calc a < (b + 1) * (b + 1) := hb2
      _ ≤ ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) := 𝒹              hb_le hb_le
      _ = (u + 1) ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ a * a := 𝒹              h1 h1
      _ ≤ n := ha1
  · have ha_le : a + 1 ≤ (u + 1) ^ 4 := h2
    calc n < (a + 1) * (a + 1) := ha2
      _ ≤ (u + 1) ^ 4 * (u + 1) ^ 4 := 𝒹              ha_le ha_le
      _ = (u + 1) ^ 8 := by ring

/-- Combining the coefficient count and the count for a fixed factor. -/
private theorem exact_from_counts
    (hHeight : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic → Irreducible q →
      q.natDegree ≤ U ^ 4 → Green93LowMahler.measure q ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
      ∀ j, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2))
    (hSparse : ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (101 : ℝ) / 100 < Green93LowMahler.measure q →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7)) : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H2 := by
  classical
  intro M hM1 hM33 ε hε
  obtain ⟨C, hC⟩ := hHeight
  obtain ⟨uₛ, hsparse⟩ := hSparse
  obtain ⟨uₑ, he⟩ := eventually_atTop.mp (grid_bound_eventually C ε hε)
  let u₀ := max 1 (max uₛ uₑ)
  refine ⟨u₀ ^ 8, fun n hn ↦ ?_⟩
  let u := 𝓂        (𝓂        (𝓂        n))
  obtain ⟨hu8, hn8⟩ : u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := eighth_root_bounds n
  have hu₀ : u₀ ≤ u := by
    by_contra! hf
    exact (not_le_of_gt hn8) ((𝒵                   (𝔯                 hf) 8).trans hn)
  have hu : 1 ≤ u := (le_max_left _ _).trans hu₀
  have hun7 : u ^ 7 ≤ n := (pow_le_pow_right₀ hu (by decide : 7 ≤ 8)).trans hu8
  have hn1 : 1 ≤ n := (one_le_pow₀ (n := 8) hu).trans hu8
  have huₛ : uₛ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu₀)
  have huₑ : uₑ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu₀)
  let D := (u + 1) ^ 4
  let B := (100 * (u + 1)) ^ (C * (u + 1) ^ 2)
  let factors : Set ℤ[X] := {q ∈ factorGrid D B |
    q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 ∧ (101 : ℝ) / 100 < Green93LowMahler.measure q}
  have hfsub : factors ⊆ factorGrid D B := fun _ h ↦ h.1
  obtain ⟨hgf, hgc⟩ := factorGrid_card D B
  have hf : factors.Finite := hgf.subset hfsub
  let divides (q : ℤ[X]) : Set (Fin n → Fin (M + 1)) :=
    {a | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}
  have hdiv (q : ℤ[X]) (hq : q ∈ hf.toFinset) :
      (divides q).ncard ≤ (M + 1) ^ (n - u ^ 7) := by
    have hqf : q ∈ factors := hf.mem_toFinset.mp hq
    exact hsparse u huₛ n hu8 hn8 M hM33 q hqf.2.1 hqf.2.2.1 hqf.1.1 hqf.2.2.2.1 hqf.2.2.2.2
  have hcount : (⋃ q ∈ hf.toFinset, divides q).ncard ≤
      (2 * B + 1) ^ (D + 1) * (M + 1) ^ (n - u ^ 7) := by
    calc
      _ ≤ ∑ q ∈ hf.toFinset, (divides q).ncard := 𝔴                           _ _
      _ ≤ ∑ _q ∈ hf.toFinset, (M + 1) ^ (n - u ^ 7) :=
        𝒻                 fun q hq ↦ hdiv q hq
      _ = factors.ncard * (M + 1) ^ (n - u ^ 7) := by
        rw [𝒸               , nsmul_eq_mul, 𝔃          , 𝕂                          factors hf]
      _ ≤ _ := 𝓀                    _ ((𝓃                  hfsub hgf).trans hgc)
  refine le_trans (b := ((⋃ q ∈ hf.toFinset, divides q).ncard : ℝ)) ?_ ?_
  · norm_cast
    refine 𝓃                  ?_ (𝓥            _)
    intro a
    rintro ⟨ha, q, hmq, hiq, -, hd, -, hlarge, hdv⟩
    have hdeg : q.natDegree ≤ D := by
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      calc
        q.natDegree ^ 2 ≤ n := hd
        _ < (u + 1) ^ 8 := hn8
        _ = D ^ 2 := by dsimp [D]; rw [← pow_mul]
    have hq0 : q.coeff 0 ≠ 0 := by
      obtain ⟨Q, hQ⟩ := hdv
      rw [hQ, mul_coeff_zero] at ha
      exact left_ne_zero_of_mul ha
    have hmq' : Green93LowMahler.measure q ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 :=
      (measure_le_of_dvd hM33 a hmq hdv).trans (measure_bound_at_scale hn8)
    have hlarge' : (101 : ℝ) / 100 < Green93LowMahler.measure q := by rwa [measure_monic hmq]
    have hq : q ∈ factors :=
      ⟨⟨hdeg, hC (u + 1) q (by omega) hmq hiq hdeg hmq'⟩, hmq, hiq, hq0, hlarge'⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hf.mem_toFinset.mpr hq, hdv⟩
  have hbase : (2 : ℝ) ≤ (↑(M + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔱                hM1
  let m : ℝ := (M + 1 : ℕ)
  have hcondition_nat : (M + 1) ^ n ≤ 2 * (M * (M + 1) ^ (n - 1)) := by
    calc
      _ = (M + 1) * (M + 1) ^ (n - 1) := by rw [← pow_succ', 𝔀                  hn1]
      _ ≤ (2 * M) * (M + 1) ^ (n - 1) := 𝓀                    _ (by omega)
      _ = _ := 𝕼             _ _ _
  have hcondition : m ^ n ≤ 2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hcondition_nat
  have hpow : (2 : ℝ) ^ (u ^ 7) * m ^ (n - u ^ 7) ≤ m ^ n := by
    calc
      _ ≤ m ^ (u ^ 7) * m ^ (n - u ^ 7) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
      _ = m ^ n := by rw [← pow_add, 𝔰                 hun7]
  calc
    _ ≤ (↑((2 * B + 1) ^ (D + 1)) : ℝ) * m ^ (n - u ^ 7) := by
      dsimp [m]
      exact_mod_cast hcount
    _ ≤ ((ε / 2) * (2 : ℝ) ^ (u ^ 7)) * m ^ (n - u ^ 7) :=
      mul_le_mul_of_nonneg_right (he u huₑ) (by positivity)
    _ ≤ (ε / 2) * m ^ n := by rw [mul_assoc]; gcongr
    _ ≤ (ε / 2) * (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcondition (by positivity)
    _ = _ := by ring

/-- A fixed positive Mahler gap permits a separating prime below the eighth-root scale. -/
private theorem sparse_at_scale :
    ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (101 : ℝ) / 100 < Green93LowMahler.measure q →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7) := by
  obtain ⟨C, hC, hsep⟩ := OdlyzkoPoonen.exists_uniform_logarithmic_root_power_prime
  let L := 𝒞        ((101 : ℝ) / 100)
  have hL : 0 < L := 𝓬            (by norm_num)
  let K := 4 * C + 8 / L
  have hK : 0 < K := by positivity
  have hKC : 4 * C ≤ K := le_add_of_nonneg_right (by positivity)
  have hKL : 8 ≤ K * L := by
    dsimp [K]
    rw [add_mul, div_mul_cancel₀ _ hL.ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (logLinear 200 (1 / (32 * K))
    (by norm_num) (by positivity))
  let u₀ := max 1 (max N ⌈32 * K⌉₊)
  refine ⟨u₀, fun u hu n hun hn M hM q hq hqi hdeg hq0 hm ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have huN : N ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hKu : 32 * K ≤ (u : ℝ) := (𝔜           _).trans
    (by exact_mod_cast (le_max_right N ⌈32 * K⌉₊).trans ((le_max_right 1 _).trans hu))
  let l := 𝒞        (200 * (u : ℝ))
  let s := K * (1 + l)
  have hl : 0 ≤ l := 𝓱               (by linarith)
  have hsmall : 16 * s ≤ (u : ℝ) := by
    have hle : (32 * K) * l ≤ u := by
      calc
        _ ≤ (32 * K) * (1 / (32 * K) * u) :=
          mul_le_mul_of_nonneg_left (hN u huN) (by positivity)
        _ = _ := by field_simp
    dsimp [s]
    linarith
  have hU : (↑(u + 1 : ℕ) : ℝ) ≤ 2 * u := by push_cast; linarith
  have hqiQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hd : 0 < q.natDegree := by
    have h := hqiQ.natDegree_pos
    rwa [natDegree_map_eq_of_injective (𝒜               ℚ).injective_int] at h
  have hlogd : 𝒞        (q.natDegree : ℝ) ≤ 4 * l := by
    calc
      _ ≤ 𝒞        ((200 * (u : ℝ)) ^ 4) := by
        apply 𝓁               (by exact_mod_cast hd)
        refine (show (q.natDegree : ℝ) ≤ (↑(u + 1 : ℕ) : ℝ) ^ 4 by exact_mod_cast hdeg).trans ?_
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by dsimp [l]; rw [𝓇           ]; norm_num
  have hs : C * (1 + 𝒞        (q.natDegree : ℝ)) ≤ s := by
    calc
      _ ≤ C * (1 + 4 * l) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ ≤ (4 * C) * (1 + l) := by linarith
      _ ≤ s := mul_le_mul_of_nonneg_right hKC (by positivity)
  obtain ⟨p, hp, hsp, hps, hroot⟩ := hsep q hq hqiQ hq0 s hs
  have hp_le : p ≤ u := by exact_mod_cast hps.trans hsmall
  have hlogn : 𝒞        (34 * ((n : ℝ) + 1)) ≤ 8 * l := by
    calc
      _ ≤ 𝒞        ((200 * (u : ℝ)) ^ 8) := by
        apply 𝓁               (by positivity)
        refine (measure_bound_at_scale hn).trans ?_
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        push_cast at hU
        linarith
      _ = _ := by dsimp [l]; rw [𝓇           ]; norm_num
  have hlarge : 34 * ((n : ℝ) + 1) < Green93LowMahler.measure q ^ p := by
    have hlarge_log : 𝒞        (34 * ((n : ℝ) + 1)) < 𝒞        (Green93LowMahler.measure q ^ p) := by
      calc
        _ ≤ 8 * l := hlogn
        _ ≤ 8 * (1 + l) := by linarith
        _ ≤ (K * L) * (1 + l) := mul_le_mul_of_nonneg_right hKL (by positivity)
        _ = s * L := by dsimp [s]; ring
        _ < (p : ℝ) * L := mul_lt_mul_of_pos_right hsp hL
        _ ≤ (p : ℝ) * 𝒞        (Green93LowMahler.measure q) :=
          mul_le_mul_of_nonneg_left (𝓁               (by norm_num) hm.le) (by positivity)
        _ = _ := by rw [𝓇           ]
    by_contra! h
    have hmpos : 0 < Green93LowMahler.measure q := (by norm_num : (0 : ℝ) < 101 / 100).trans hm
    exact (not_le_of_gt hlarge_log) (𝓁               (pow_pos hmpos _) h)
  exact Green93Sparse.card_le hM hun hp.pos hp_le hq hqi hroot hlarge

/-- The exact high-Mahler-measure leaf of the small-divisor bound. -/
theorem proof : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H2 :=
  exact_from_counts Green93Height.exists_bound sparse_at_scale

end Green93Proof

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1.H1 :=
  OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.main Green93LowMahler.proof Green93Proof.proof
