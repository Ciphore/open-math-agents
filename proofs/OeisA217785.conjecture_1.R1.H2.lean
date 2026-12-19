import OMAReductions.R_OeisA217785_conjecture_1_R1
open Algebra renaming smul_def → 𝔫
open Bool renaming false_eq_true → 𝓅,and_eq_true → 𝔉,false_ne_true → 𝕵
open Complex renaming exp → 𝒲,norm_mul_exp_arg_mul_I → 𝓀,normSq_apply → 𝓁,sq_norm → 𝓐,norm_intCast → 𝓖,ofReal_re → 𝓠,neg_pi_lt_arg → 𝓭,sin_arg → 𝓲,sub_re → 𝓵,sub_im → 𝓶,mul_re → 𝓷,natCast_re → 𝓺,natCast_im → 𝓻,ofReal_im → 𝓾,exp_two_pi_mul_I → 𝔂,mul_im → 𝔒,ofReal_sub → 𝔤,ofReal_pow → 𝔥,norm_real → 𝔩,exp_sub → 𝔱,exp_add → 𝔲,exp_ofReal_mul_I_re → 𝔵,exp_ofReal_mul_I_im → 𝔶,ext → 𝕙,norm_natCast → 𝕝,re → 𝕣,re_le_norm → 𝕨,norm_conj → 𝕬,cos_arg → 𝕴,one_re → 𝕹,one_im → 𝕺,re_sum → ğ,ofReal_natCast → Ġ,ofReal_mul → ġ,ofReal_eq_zero → Ģ,normSq_eq_norm_sq → ģ,mul_conj → Ĥ,im → ĥ,exp_nat_mul → Ħ,exp_conj → ħ,conj_ofReal → Ĩ,arg_ofReal_of_neg → ĩ,arg_le_pi → Ī,arg_conj → ī
open Filter renaming Tendsto → 𝕂,eventually_atTop → 𝕕,tendsto_atTop → Ń
open Finset renaming range → 𝒜,sum_congr → 𝒱,mem_range → 𝒶,sum_le_sum → 𝒷,mul_sum → 𝓂,univ → 𝓎,sum_range_succ' → 𝓏,mem_Ico → 𝓣,sum_sub_distrib → 𝓨,sum_range_succ → 𝓯,ne_of_mem_erase → 𝔊,mem_coe → 𝔖,sum_le_sum_of_subset_of_nonneg → 𝔙,Ico → 𝔦,sum_range_id_mul_two → 𝔹,sum_mul → 𝕀,dvd_sum → 𝕁,sum_range_reflect → 𝕌,mem_of_mem_erase → 𝕔,erase_subset → 𝕦,card_le_card → 𝕧,Icc → 𝕪,mem_filter → 𝕯,sum_const → 𝕳,sum_comm → 𝕸,mem_Icc → 𝕻,sum_nonneg → Ĭ,sum_neg_distrib → ĭ,sum_nbij' → Į,sum_ite_eq' → į,sum_ite_eq → İ,sum_image → ı,sum_fiberwise_of_maps_to → Ĳ,sum_eq_zero → ĳ,sum_eq_multiset_sum → Ĵ,sum_empty → ĵ,sum_attach → Ķ,sum_add_distrib → ķ,sum_Icc_succ_top → ĸ,range_zero → Ĺ,mem_univ → ĺ,mem_singleton → Ļ,mem_insert → ļ,mem_image → Ľ,mem_erase → ľ,filter_subset_filter → Ŀ,coe_subset → ŀ,card_le_two → Ł,add_sum_erase → ł
open Function renaming comp_apply → 𝕜
open Int renaming castRingHom → 𝒩,cast_injective → 𝓆,natCast_dvd_natCast → 𝓧,cast_natCast → 𝔎,toNat_of_nonneg → 𝔨,cast_one → 𝕢,natAbs_natCast → 𝕷,cast_sub → 𝖊,cast_pow → 𝖋,cast_neg → 𝖌,cast_mul → 𝖍,cast_add → 𝖎
open Multiset renaming induction_on → 𝓒,map_const' → 𝓗,prod_replicate → 𝓚,prod_map_mul → 𝓩,mem_toFinset → 𝓪,map_map → 𝓫,mem_cons_of_mem → 𝓿,mem_cons_self → 𝕊,prod_cons → 𝕠,map_cons → 𝕥,mem_map → 𝕫,toFinset_card_of_nodup → Đ,sum_replicate → đ,sum_add → Ē,prod_nonneg → ē,prod → Ĕ,nodup_of_le → ĕ,nodup_iff_count_le_one → Ė,mem_of_le → ė,map_id' → Ę,map_congr → ę,map_add → Ě,dedup_eq_self → ě,count_pos → Ĝ,card_zero → ĝ,card_cons → Ğ
open Nat renaming mod_eq_of_lt → 𝒪,add_mod_right → 𝒹,cast_sub → 𝓃,zero_le → 𝓑,strong_induction_on → 𝓦,sub_add_cancel → 𝔀,add_sub_cancel → 𝔁,lt_succ_of_le → 𝔅,mod_lt → 𝔑,mod_eq_zero_of_dvd → 𝔓,lt_succ_iff → 𝔔,pow_mod → 𝔟,Coprime → 𝔡,one_le_pow → 𝔢,pow_le_pow_right → 𝔣,sub_zero → 𝔮,sub_self → 𝔯,dvd_add_right → 𝔰,mul_mod → 𝔾,mul_add_mod → 𝕄,mul_le_mul → 𝕍,coprime_iff_gcd_eq_one → 𝕓,cast_one → 𝕡,dvd_of_mod_eq_zero → 𝕤,mod_mod → 𝕭,pow_lt_pow_left → 𝕱,pow_le_pow_left → 𝕲,pos_of_ne_zero → 𝕶,even_iff → 𝖈,cast_mul → 𝖉,dvd_one → 𝖏,Prime → 𝖑
open Polynomial renaming aeval → 𝒞,map_mul → 𝒬,eval → 𝒯,eval_map_algebraMap → 𝒰,derivative → 𝒳,aeval_def → 𝒴,natDegree_map_eq_of_injective → 𝒽,coeff_eq_zero_of_natDegree_lt → 𝒾,coeff_reverse → 𝒿,map_C → 𝓉,leadingCoeff → 𝓊,aeval_eq_sum_range' → 𝓋,map_pow → 𝓌,map_add → 𝓍,coeff_map → 𝓓,map_sub → 𝓘,coeff_zero_eq_eval_zero → 𝓙,mem_roots' → 𝓢,map_X → 𝓥,eval_multiset_prod → 𝓮,eval_mul → 𝓰,derivative_X_pow → 𝓱,derivative_sub → 𝓳,derivative_mul → 𝓴,IsRoot → 𝓹,coeff_C_mul → 𝔃,natDegree_le_iff_coeff_eq_zero → 𝔄,map → 𝔈,natDegree_eq_zero_of_isUnit → 𝔍,eval_sub → 𝔐,le_natDegree_of_ne_zero → 𝔘,eval_X → 𝔚,eval_C → 𝔛,reverse_mul_of_domain → 𝔜,irreducible_X_sub_C → 𝔧,eval_eq_sum_range → 𝔪,finsetSum_coeff → 𝔭,natDegree_mul → 𝔳,monic_X_sub_C → 𝔴,derivative_X → 𝔷,derivative_C → 𝔸,coeff_X_pow → 𝕃,coeff_neg → 𝕆,eval_pow → 𝕎,eval_one → 𝕏,eval_map → 𝕐,eval_add → 𝕒,map_one → 𝕗,Monic → 𝕟,tendsto_atTop_of_leadingCoeff_nonneg → 𝖒,roots_mul → 𝖓,roots_X_sub_C → 𝖔,natDegree_pow → 𝖕,natDegree_multiset_prod_of_monic → 𝖖,natDegree_X_sub_C → 𝖗,mul_coeff_zero → 𝖘,monomial_pow → 𝖙,map_sum → 𝖚,leadingCoeff_zero → 𝖛,leadingCoeff_neg → 𝖜,leadingCoeff_ne_zero → 𝖝,leadingCoeff_mul → 𝖞,leadingCoeff_map_of_injective → 𝖟,le_rootMultiplicity_iff → Ā,induction_on' → ā,expand_monomial → Ă,expand → ă,eval_neg → Ą,eq_C_of_natDegree_eq_zero → ą,derivative_pow → Ć,derivative_one → ć,derivative_add → Ĉ,derivative_C_mul_X → ĉ,degree_neg → Ċ,degree_eq_natDegree → ċ,count_roots → Č,coeff_sub → č,coeff_expand → Ď,X_sub_C_ne_zero → ď
open Real renaming sin → 𝒢,log → 𝒥,cos → 𝒦,exp → 𝒵,pi_pos → 𝒻,arctan → 𝓈,sin_pos_of_pos_of_lt_pi → 𝓔,sin_nonneg_of_nonneg_of_le_pi → 𝓜,sin_sq_add_cos_sq → 𝓬,add_one_le_exp → 𝓸,log_pos → 𝓼,exp_pos → 𝓽,exp_nat_mul → 𝔇,exp_neg → 𝔏,strictAntiOn_cos → 𝔗,sqrt → 𝔞,log_pow → 𝔬,sin_zero → 𝕖,tan_pi_div_two_sub → 𝕚,tan_eq_sin_div_cos → 𝕛,arctan_strictMono → 𝕞,sin_pi → 𝕩,norm_of_nonneg → 𝕮,log_two_lt_d9 → 𝕰,log_lt_log → 𝕽,cos_le_one → 𝕾,arctan_tan → 𝕿,cos_zero → 𝖂,log_mul → 𝖃,log_div → 𝖄,exp_log → 𝖅,exp_add → 𝖆,dist_eq → 𝖇,tan → 𝖐,tendsto_arctan_atTop → Ņ,sum_le_exp_of_nonneg → ņ,sqrt_sq → Ň,sqrt_nonneg → ň,sqrt_le_sqrt → ŉ,sq_sqrt → Ŋ,sin_sub_pi → ŋ,sin_neg → Ō,sin_add_nat_mul_two_pi → ō,rpow_pos_of_pos → Ŏ,rpow_one → ŏ,rpow_natCast → Ő,rpow_mul → ő,rpow_def_of_pos → Œ,one_sub_inv_le_log_of_pos → œ,norm_eq_abs → Ŕ,mul_le_sin → ŕ,log_two_gt_d9 → Ŗ,log_nonneg → ŗ,log_le_sub_one_of_pos → Ř,log_le_log → ř,log_exp → Ś,hasDerivAt_sin → ś,hasDerivAt_cos → Ŝ,hasDerivAt_arctan → ŝ,exp_one_lt_d9 → Ş,exp_one_gt_d9 → ş,exp_lt_one_iff → Š
open Set renaming InjOn → 𝕼
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → 𝓇,natCast_eq_zero_iff → 𝓛,pow_card → 𝖁,natCast_zmod_val → ń


/-!
# Irreducibility of `s_n(x) = 1 + 2x + ... + (n + 1)x^n` when `n + 2` is squarefree

We prove Borisov's theorem (1998) for composite squarefree `m = n + 2`:
`s_n(x) = ∑_{k=0}^n (k + 1) x^k` is irreducible over `ℚ`.

Suppose `s_n = A * B` is a nontrivial factorization in `ℤ[X]` with `A(0) = B(0) = 1`,
and let `f = A.reverse`, `g = B.reverse` be the monic reciprocal factors of degrees `d₁, d₂ ≥ 1`
(`d₁ + d₂ = m - 2`), with `(X - 1)^2 * f * g = X^m - m X + (m - 1)` and `a = f(0) ≥ 2`,
`b = g(0) ≥ 2`, `a * b = m - 1`.

1. **Modulus window and congruences:** Every complex root `β` of `f * g` satisfies `‖β‖ > 1`
   and `β^m = m β - (m - 1)`, whence `‖m β - (m - 1)‖ > (m - 1) ‖β - 1‖`. Taking products
   over the roots of `f` and `g` gives
   `(m - 1)^d₁ f(1) < a^m < 2 (m - 1)^d₁ f(1)` (hence `2^m < m^(d₁ + 2)`), as well as the
   exact identity `m^d₁ f((m - 1)/m) = a^m`, yielding `Nat.Coprime a b`,
   `a^(m - 1) ≡ 1 (mod b)`, `b^(m - 1) ≡ 1 (mod a)`, and `a^m ≡ ±1 (mod m)`.

2. **Modulo `p^2` Hensel step and Newton power sums:** For every prime `p ∣ m` (`m = p r`,
   `p ∤ r`), `(X - 1)^2 f g ≡ (X^r - 1)^p (mod p)` with `X^r - 1` separable mod `p`.
   A one-step Hensel lift modulo `p^2` shows no irreducible factor of `(X^r - 1)/(X - 1)`
   divides both `f` and `g` mod `p`, and `p^2 ∤ m(m - 1)/2 = f(1) g(1)` separates `X - 1`.
   Hence at least one of `f, g` is a `p`-th power mod `p`, so `m ∣ d₁ (d₁ + 2)` and by
   Newton's identities `p_k(f) ≡ d₁ (mod m)` for all `0 ≤ k ≤ m - 2`. Assuming WLOG
   `d₁ ≤ d₂`, this forces `|p_k(f)| ≥ d₁` for all `0 ≤ k ≤ m - 2`.

3. **Small `m < 4200`:** A finite decision procedure checks that no composite squarefree
   `6 ≤ m < 4200` admits integers `(a, d₁)` satisfying the congruences, `m ∣ d₁ (d₁ + 2)`,
   and `(m - 1)^d₁ < a^m < 2 (m - 1)^(d₁ + 2)`.

4. **Large `m ≥ 4200`:** Root separation for `X^m - m X + (m - 1)` places the `m - 2` simple
   roots of `f * g` into distinct angular slots of `Fin m` with circular angular separation
   at least `π t / m`. Weighting `∑_{k=0}^{m-2} r^(-2k) |p_k(f)|^2` with `r = (4m)^(1/(m-1))`
   gives an upper bound on `d₁` of order `(log m)^2`, contradicting `d₁ + 2 > m log 2 / log m`.
-/

namespace OMA.BorisovSquarefree

open Polynomial
open OMA.R_OeisA217785_conjecture_1_R1

/- ### Section 1: Basic polynomial identities and reciprocal factors -/

/-- The trinomial `Q_m(X) = X^m - m X + (m - 1)`. -/
noncomputable def polyQ (m : ℕ) : ℤ[X] :=
  X ^ m - C (m : ℤ) * X + C ((m : ℤ) - 1)

/-- The reverse of `s_n(X)` satisfies `(X - 1)^2 * (polyS n).reverse = polyQ (n + 2)`. -/
lemma X_sub_one_sq_mul_reverse_polyS (n : ℕ) :
    (X - 1) ^ 2 * (OeisA217785.polyS n).reverse = polyQ (n + 2) := by
  ext j
  have h1 : ((X - 1 : ℤ[X]) ^ 2 * (OeisA217785.polyS n).reverse).coeff j =
      ((X ^ 2 - C 2 * X + 1) * (OeisA217785.polyS n).reverse).coeff j := by
    congr 1
    simp only [map_ofNat]
    ring
  rw [h1]
  have hrev (k : ℕ) : (OeisA217785.polyS n).reverse.coeff k =
      if k ≤ n then ((n + 1 - k : ℕ) : ℤ) else 0 := by
    rw [𝒿                       , natDegree_polyS]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, coeff_polyS, if_pos (Nat.sub_le n k)]
      have : n - k + 1 = n + 1 - k := by omega
      exact_mod_cast this
    · rw [if_neg hk]
      have hgt : n < revAt n k := by
        rw [revAt_eq_self_of_lt (by omega)]
        omega
      rw [coeff_polyS, if_neg (by omega)]
  have hmul : ∀ (p : ℤ[X]) (k : ℕ),
      ((X ^ 2 - C 2 * X + 1) * p).coeff k =
        (if 2 ≤ k then p.coeff (k - 2) else 0) - 2 * (if 1 ≤ k then p.coeff (k - 1) else 0) +
          p.coeff k := by
    intro p k
    rw [add_mul, sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul]
    have hX2 : (X ^ 2 * p).coeff k = if 2 ≤ k then p.coeff (k - 2) else 0 := by
      rw [mul_comm, coeff_mul_X_pow']
    have hX1 : (X * p).coeff k = if 1 ≤ k then p.coeff (k - 1) else 0 := by
      rw [mul_comm, show (X : ℤ[X]) = X ^ 1 from (pow_one X).symm, coeff_mul_X_pow']
    rw [hX2, hX1]
  rw [hmul, polyQ, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  simp only [hrev]
  by_cases hj0 : j = 0
  · subst hj0; simp; omega
  by_cases hj1 : j = 1
  · subst hj1
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [show 1 ≤ n by omega]; omega
  by_cases hjn : j ≤ n
  · simp [show 2 ≤ j by omega, show 1 ≤ j by omega, hjn,
      show j - 1 ≤ n by omega, show j - 2 ≤ n by omega,
      show j ≠ n + 2 by omega, show j ≠ 1 by omega, show j ≠ 0 by omega]
    omega
  by_cases hjn1 : j = n + 1
  · subst hjn1
    simp [show 2 ≤ n + 1 by omega, show 1 ≤ n + 1 by omega,
      show ¬ (n + 1 ≤ n) by omega, show n + 1 - 1 ≤ n by omega,
      show n + 1 - 2 ≤ n by omega, show n + 1 ≠ n + 2 by omega]
    omega
  by_cases hjn2 : j = n + 2
  · subst hjn2
    simp [show 2 ≤ n + 2 by omega, show 1 ≤ n + 2 by omega,
      show ¬ (n + 2 ≤ n) by omega]
  · simp [show 2 ≤ j by omega, show 1 ≤ j by omega, hjn,
      show ¬ (j - 1 ≤ n) by omega, show ¬ (j - 2 ≤ n) by omega,
      show j ≠ n + 2 by omega, show 1 ≠ j by omega, hj0]

/-- Evaluation of `s_n` at `1` is `(n + 1) * (n + 2) / 2` (doubled form). -/
lemma two_mul_eval_one_polyS (n : ℕ) :
    2 * (OeisA217785.polyS n).eval (1 : ℤ) = ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) := by
  induction n with
  | zero =>
    unfold OeisA217785.polyS
    simp
  | succ n ih =>
    have hstep : OeisA217785.polyS (n + 1) =
        OeisA217785.polyS n + C ((n + 2 : ℕ) : ℤ) * X ^ (n + 1) := by
      unfold OeisA217785.polyS
      rw [𝓯                    ]
      congr 1
    rw [hstep, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_add, ih]
    push_cast
    ring

/-- For nonnegative real `x`, `s_n(x) ≥ 1 > 0`. -/
lemma one_le_aeval_real_polyS (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 ≤ 𝒞                x (OeisA217785.polyS n) := by
  unfold OeisA217785.polyS
  rw [map_sum, 𝓏                     ]
  simp only [map_mul, map_add, map_pow, map_natCast, map_one, pow_zero, mul_one, aeval_X,
    Nat.cast_add, 𝕡           , Nat.cast_zero, zero_add, one_mul]
  have hnn : 0 ≤ ∑ k ∈ 𝒜            n, ((k : ℝ) + 1 + 1) * x ^ (k + 1) := by
    refine Ĭ                 fun k _ => ?_
    positivity
  linarith

/-- If `A * B = polyS n` with `A.coeff 0 = 1`, then `A(x) > 0` for all real `x ≥ 0`. -/
lemma aeval_real_pos_of_dvd_polyS (n : ℕ) (A B : ℤ[X]) (hAB : A * B = OeisA217785.polyS n)
    (hA0 : A.coeff 0 = 1) (x : ℝ) (hx : 0 ≤ x) :
    0 < 𝒞                x A := by
  by_contra hle
  push Not at hle
  have h0 : 𝒞                (0 : ℝ) A = 1 := by
    rw [𝒴                   , Polynomial.eval₂_at_zero, hA0]
    simp
  have hne : ∀ t : ℝ, 0 ≤ t → 𝒞                t A ≠ 0 := by
    intro t ht hAt
    have hprod : 𝒞                t (OeisA217785.polyS n) = 0 := by
      rw [← hAB, map_mul, hAt, zero_mul]
    linarith [one_le_aeval_real_polyS n t ht]
  have hcont : ContinuousOn (fun t : ℝ => 𝒞                t A) (Set.Icc 0 x) := by
    have : (fun t : ℝ => 𝒞                t A) = fun t : ℝ => (A.map (algebraMap ℤ ℝ)).eval t := by
      ext t; exact (𝒰                              A t).symm
    rw [this]
    exact (A.map (algebraMap ℤ ℝ)).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (𝒞                x A) (𝒞                0 A) :=
    ⟨hle, by linarith⟩
  obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hx hcont hmem
  exact hne c hcIcc.1 hc0

/-- If `A * B = polyS n` with `A.coeff 0 = 1`, then `0 < A.leadingCoeff`. -/
lemma leadingCoeff_pos_of_dvd_polyS (n : ℕ) (A B : ℤ[X]) (hAB : A * B = OeisA217785.polyS n)
    (hA0 : A.coeff 0 = 1) : 0 < A.leadingCoeff := by
  by_contra hle
  push Not at hle
  have hAne : A ≠ 0 := by
    intro h; rw [h, coeff_zero] at hA0; omega
  have hlt : A.leadingCoeff < 0 := lt_of_le_of_ne hle (𝖝.mpr                               hAne)
  let AR : ℝ[X] := A.map (algebraMap ℤ ℝ)
  have hreal : AR.leadingCoeff < 0 := by
    dsimp [AR]
    rw [𝖟                                        𝓆                 , eq_intCast]
    exact_mod_cast hlt
  have hdeg : 1 ≤ A.natDegree := by
    by_contra hd0
    have h0 : A.natDegree = 0 := by omega
    rw [𝓊                      , h0, hA0] at hlt
    omega
  let q : ℝ[X] := -AR
  have hAR_ne : AR ≠ 0 := by
    intro h0
    rw [h0, 𝖛                           ] at hreal
    linarith
  have hq_lc : 0 ≤ q.leadingCoeff := by
    dsimp [q]
    rw [𝖜                          ]
    linarith
  have hq_deg : 0 < q.degree := by
    dsimp [q]
    rw [Ċ                    , ċ                              hAR_ne]
    dsimp [AR]
    rw [𝒽                                        𝓆                 ]
    exact_mod_cast hdeg
  have htend := 𝖒                                               q hq_deg hq_lc
  rw [Ń                   ] at htend
  obtain ⟨M, hM⟩ := 𝕕.mp                       (htend 1)
  let x : ℝ := max M 0
  have hx1 : 1 ≤ -(AR.eval x) := by
    have := hM x (le_max_left M 0)
    dsimp [q] at this
    rwa [Ą                  ] at this
  have hx2 : 0 < AR.eval x := by
    have := aeval_real_pos_of_dvd_polyS n A B hAB hA0 x (le_max_right M 0)
    rwa [← 𝒰                             ] at this
  linarith

/-- Degree of `p.reverse` is at most `p.natDegree`. -/
lemma natDegree_reverse_le_self (p : ℤ[X]) : p.reverse.natDegree ≤ p.natDegree := by
  rw [𝔄                                        ]
  intro k hk
  rw [𝒿                       , revAt_eq_self_of_lt hk]
  exact 𝒾                                        hk

/-- If `A.coeff 0 = 1`, then `A.reverse` is monic with the same `natDegree`, constant term
`A.leadingCoeff`, and value at `1` equal to `A.eval 1`. -/
lemma reverse_monic_props (A : ℤ[X]) (hA0 : A.coeff 0 = 1) :
    A.reverse.Monic ∧ A.reverse.natDegree = A.natDegree ∧
      A.reverse.eval 0 = A.leadingCoeff ∧ A.reverse.eval 1 = A.eval 1 := by
  have hrev_lc : A.reverse.coeff A.natDegree = 1 := by
    rw [𝒿                       , revAt_le le_rfl, 𝔯           , hA0]
  have hdeg : A.reverse.natDegree = A.natDegree :=
    le_antisymm (natDegree_reverse_le_self A)
      (𝔘                                  (by rw [hrev_lc]; omega))
  have hmon : A.reverse.Monic := by
    rw [𝕟               , 𝓊                      , hdeg, hrev_lc]
  have hev0 : A.reverse.eval 0 = A.leadingCoeff := by
    rw [← 𝓙                                 , 𝒿                       ,
      revAt_le (𝓑           _), 𝔮           , 𝓊                      ]
  have hev1 : A.reverse.eval 1 = A.eval 1 := by
    rw [𝔪                           , 𝔪                           , hdeg]
    simp only [one_pow, mul_one]
    rw [← 𝕌                        (fun i => A.coeff i) (A.natDegree + 1)]
    refine 𝒱                rfl fun i hi => ?_
    have hi' : i ≤ A.natDegree := 𝔔.mp               (𝒶.mp                hi)
    rw [𝒿                       , revAt_le hi']
    congr 1
  exact ⟨hmon, hdeg, hev0, hev1⟩

/-- Evaluation relation between `p` and `p.reverse` over a field `K`. -/
lemma pow_mul_aeval_inv_eq_aeval_reverse {K : Type*} [Field K] [Algebra ℤ K]
    (p : ℤ[X]) (β : K) (hβ : β ≠ 0) :
    β ^ p.natDegree * 𝒞                β⁻¹ p = 𝒞                β p.reverse := by
  have hdeg : p.reverse.natDegree ≤ p.natDegree := natDegree_reverse_le_self p
  rw [𝓋                              (𝔅                 le_rfl),
    𝓋                              (𝔅                 hdeg), 𝓂             ]
  simp_rw [𝔫               ]
  rw [← 𝕌                        (fun k => β ^ p.natDegree * (algebraMap ℤ K (p.coeff k) * β⁻¹ ^ k))
    (p.natDegree + 1)]
  refine 𝒱                rfl fun k hk => ?_
  have hk' : k ≤ p.natDegree := 𝔔.mp               (𝒶.mp                hk)
  have hsub : p.natDegree + 1 - 1 - k = p.natDegree - k := by omega
  rw [hsub, 𝒿                       , revAt_le hk']
  have hpow : β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k) = β ^ k := by
    calc β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k)
        = (β ^ k * β ^ (p.natDegree - k)) * β⁻¹ ^ (p.natDegree - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk']
      _ = β ^ k * (β * β⁻¹) ^ (p.natDegree - k) := by rw [mul_assoc, mul_pow]
      _ = β ^ k := by rw [mul_inv_cancel₀ hβ, one_pow, mul_one]
  calc β ^ p.natDegree * (algebraMap ℤ K (p.coeff (p.natDegree - k)) * β⁻¹ ^ (p.natDegree - k))
      = algebraMap ℤ K (p.coeff (p.natDegree - k)) * (β ^ p.natDegree * β⁻¹ ^ (p.natDegree - k)) := by
          ring
    _ = algebraMap ℤ K (p.coeff (p.natDegree - k)) * β ^ k := by rw [hpow]

/- ### Section 2: Complex modulus window and modular congruences -/

/-- Every complex root `β` of `(polyS n).reverse` satisfies `1 < ‖β‖`,
`β^(n + 2) = (n + 2) β - (n + 1)`, and `‖β‖^(n + 1) < 2 * (n + 2)`. -/
lemma root_props_of_reverse (n : ℕ) (β : ℂ)
    (hβ : 𝒞                β (OeisA217785.polyS n).reverse = 0) :
    1 < ‖β‖ ∧ β ^ (n + 2) = ((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ) ∧
      ‖β‖ ^ (n + 1) < 2 * ((n + 2 : ℕ) : ℝ) := by
  have hQ0 : 𝒞                β (polyQ (n + 2)) = 0 := by
    rw [← X_sub_one_sq_mul_reverse_polyS, map_mul, hβ, mul_zero]
  have hQeq : β ^ (n + 2) = ((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ) := by
    unfold polyQ at hQ0
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_natCast, map_one,
      eq_intCast, 𝔎               , 𝖊           , 𝕢           ] at hQ0
    push_cast at hQ0 ⊢
    linear_combination hQ0
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero, zero_sub] at hQeq
    have h1 : ((n + 1 : ℕ) : ℂ) = 0 := neg_eq_zero.mp hQeq.symm
    exact absurd (Nat.cast_eq_zero.mp h1) (by omega)
  have hs0 : ∑ k ∈ 𝒜            (n + 1), ((k : ℂ) + 1) * β⁻¹ ^ k = 0 := by
    rw [← aeval_polyS]
    have hmul := pow_mul_aeval_inv_eq_aeval_reverse (OeisA217785.polyS n) β hβ0
    rw [hβ] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hβ0)
  have hinv : ‖β⁻¹‖ < 1 := norm_lt_one_of_root n β⁻¹ hs0
  rw [norm_inv] at hinv
  have hgt1 : 1 < ‖β‖ := (inv_lt_one_iff₀.mp hinv).resolve_left (not_le.mpr (norm_pos_iff.mpr hβ0))
  have hub : ‖β‖ ^ (n + 1) < 2 * ((n + 2 : ℕ) : ℝ) := by
    have h1 : ‖β‖ ^ (n + 2) ≤ ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) := by
      calc ‖β‖ ^ (n + 2) = ‖β ^ (n + 2)‖ := (norm_pow β (n + 2)).symm
        _ = ‖((n + 2 : ℕ) : ℂ) * β - ((n + 1 : ℕ) : ℂ)‖ := by rw [hQeq]
        _ ≤ ‖((n + 2 : ℕ) : ℂ) * β‖ + ‖((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
        _ = ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) := by
            rw [norm_mul, 𝕝                   , 𝕝                   ]
    have h2 : ((n + 2 : ℕ) : ℝ) * ‖β‖ + ((n + 1 : ℕ) : ℝ) < (2 * ((n + 2 : ℕ) : ℝ)) * ‖β‖ := by
      have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hn12 : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
      nlinarith
    have h3 : ‖β‖ ^ (n + 1) * ‖β‖ < (2 * ((n + 2 : ℕ) : ℝ)) * ‖β‖ := by
      rw [← pow_succ]; linarith
    exact lt_of_mul_lt_mul_right h3 (norm_nonneg β)
  exact ⟨hgt1, hQeq, hub⟩

/-- Key root inequality: for `1 < ‖β‖` and `2 ≤ m`, `(m - 1) ‖β - 1‖ < ‖m β - (m - 1)‖`. -/
lemma norm_m_mul_sub_gt (m : ℕ) (hm : 2 ≤ m) (β : ℂ) (hβ : 1 < ‖β‖) :
    ((m - 1 : ℕ) : ℝ) * ‖β - 1‖ < ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ := by
  have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hsq : (((m - 1 : ℕ) : ℝ) * ‖β - 1‖) ^ 2 < ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 := by
    have hL : ‖β - 1‖ ^ 2 = ‖β‖ ^ 2 - 2 * β.re + 1 := by
      rw [𝓐              , 𝓁                   , 𝓐              , 𝓁                   ]
      simp only [𝓵             , 𝕹             , 𝓶             , 𝕺             , sub_zero]
      ring
    have hR : ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 =
        (m : ℝ) ^ 2 * ‖β‖ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * β.re + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      rw [𝓐              , 𝓁                   , 𝓐              , 𝓁                   ]
      simp only [𝓵             , 𝓷             , 𝓺                 , 𝓻                 ,
        zero_mul, sub_zero, 𝓶             , 𝔒             , add_zero]
      ring
    rw [mul_pow, hL, hR, hm_eq]
    have hre : β.re ≤ ‖β‖ := 𝕨                  β
    have h1 : 2 * ((m - 1 : ℕ) : ℝ) * β.re ≤ 2 * ((m - 1 : ℕ) : ℝ) * ‖β‖ := by nlinarith
    have h2 : 0 < ‖β‖ * (‖β‖ - 1) := by nlinarith
    have h3 : 0 < 2 * ((m - 1 : ℕ) : ℝ) * (‖β‖ * (‖β‖ - 1)) := by nlinarith
    nlinarith [sq_nonneg (‖β‖ - 1)]
  have hnn : 0 ≤ ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ := norm_nonneg _
  nlinarith [norm_nonneg (β - 1)]

/-- Helper: product of `‖x‖` over a multiset `R` vs strict inequality per element. -/
lemma multiset_prod_lt_prod {α : Type*} (s : Multiset α) (hs : s ≠ 0) (u v : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hlt : ∀ x ∈ s, u x < v x) :
    (s.map u).prod < (s.map v).prod := by
  induction s using 𝓒                     with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [𝕥                , 𝕠                 , 𝕥                , 𝕠                 ]
    have ha0 : 0 ≤ u a := hu a (𝕊                      a s)
    have halt : u a < v a := hlt a (𝕊                      a s)
    by_cases hs0 : s = 0
    · subst hs0; simpa using halt
    · have ih' := ih hs0 (fun x hx => hu x (𝓿                        hx))
        (fun x hx => hlt x (𝓿                        hx))
      have hsu : 0 ≤ (s.map u).prod := ē                    fun y hy => by
        obtain ⟨x, hx, rfl⟩ := 𝕫.mp                hy
        exact hu x (𝓿                        hx)
      have hsv : 0 < (s.map v).prod := lt_of_le_of_lt hsu ih'
      nlinarith

/-- For a monic factor `f` of `(polyS n).reverse` of degree `d₁ ≥ 1` with `f.eval 0 = a > 0`:
1. `((m - 1) ^ d₁) * f(1) < a ^ m` (with `m = n + 2`),
2. Exact integer identity `∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m`. -/
lemma factor_eval_identities (n : ℕ) (hn : 1 ≤ n) (A B : ℤ[X])
    (hAB : A * B = OeisA217785.polyS n) (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1)
    (hdA : 1 ≤ A.natDegree) :
    let f := A.reverse
    let m := n + 2
    let d₁ := f.natDegree
    let a := f.eval 0
    (((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) < (a : ℝ) ^ m) ∧
      (∑ j ∈ 𝒜            (d₁ + 1), f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) =
        a ^ m) := by
  intro f m d₁ a
  have hrevA := reverse_monic_props A hA0
  have hrevB := reverse_monic_props B hB0
  have hfg : f * B.reverse = (OeisA217785.polyS n).reverse := by
    rw [← 𝔜                               , hAB]
  have hf_mon : f.Monic := hrevA.1
  have hd1_pos : 1 ≤ d₁ := by rw [show d₁ = A.natDegree from hrevA.2.1]; exact hdA
  have ha_pos : 0 < a := by
    rw [show a = A.leadingCoeff from hrevA.2.2.1]
    exact leadingCoeff_pos_of_dvd_polyS n A B hAB hA0
  have hf1_pos : 0 < f.eval (1 : ℤ) := by
    have h1 := aeval_real_pos_of_dvd_polyS n A B hAB hA0 1 (by norm_num)
    have h2 : ((f.eval (1 : ℤ) : ℤ) : ℝ) = 𝒞                (1 : ℝ) A := by
      rw [show f.eval (1 : ℤ) = A.eval (1 : ℤ) from hrevA.2.2.2]
      simp [𝒴                   , Polynomial.eval₂_at_apply]
    have : (0 : ℝ) < ((f.eval (1 : ℤ) : ℤ) : ℝ) := h2 ▸ h1
    exact_mod_cast this
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hfC_mon : fC.Monic := hf_mon.map _
  have hsplit : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = d₁ := by
    rw [← hsplit.natDegree_eq_card_roots, 𝒽                                        𝓆                 ]
  have hroots_ne : fC.roots ≠ 0 := by
    intro h0; rw [h0, ĝ                 ] at hcard; omega
  have hfC_eq : fC = (fC.roots.map fun r => X - C r).prod := by
    have h := hsplit.eq_prod_roots
    rw [hfC_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hroot_prop : ∀ r ∈ fC.roots,
      1 < ‖r‖ ∧ r ^ m = (m : ℂ) * r - ((m - 1 : ℕ) : ℂ) := by
    intro r hr
    have hr0 : 𝒞                r f = 0 := by
      have := (𝓢.mp                     hr).2
      rw [𝓹.def                , 𝒰                             ] at this
      exact this
    have hrS : 𝒞                r (OeisA217785.polyS n).reverse = 0 := by
      rw [← hfg, map_mul, hr0, zero_mul]
    have hp := root_props_of_reverse n r hrS
    exact ⟨hp.1, hp.2.1⟩
  have hprod_roots : fC.roots.prod = (-1 : ℂ) ^ d₁ * (a : ℂ) := by
    have h0 := congrArg (𝒯               (0 : ℂ)) hfC_eq
    rw [𝒰                             , 𝓮                            ] at h0
    have hlhs : 𝒞                (0 : ℂ) f = (a : ℂ) := by
      change 𝒞                (0 : ℂ) f = ((f.eval (0 : ℤ) : ℤ) : ℂ)
      rw [← 𝓙                                 , 𝒴                   , Polynomial.eval₂_at_zero]
      simp [eq_intCast]
    have hrhs : ((fC.roots.map fun r => X - C r).map (𝒯               (0 : ℂ))).prod =
        (-1 : ℂ) ^ d₁ * fC.roots.prod := by
      rw [𝓫               ]
      have hfn : (𝒯               (0 : ℂ) ∘ fun r : ℂ => X - C r) = fun r => (-1 : ℂ) * r := by
        ext r; simp
      rw [hfn, 𝓩                    , 𝓗                  , 𝓚                      ,
        Ę               , hcard]
    rw [hlhs, hrhs] at h0
    have hsign : (-1 : ℂ) ^ d₁ * (-1 : ℂ) ^ d₁ = 1 := by
      rw [← mul_pow]; norm_num
    calc fC.roots.prod = 1 * fC.roots.prod := (one_mul _).symm
      _ = (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ d₁ * fC.roots.prod) := by rw [← mul_assoc, hsign]
      _ = (-1 : ℂ) ^ d₁ * (a : ℂ) := by rw [← h0]
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s =>
    𝓒                     s (by simp) (fun x s ih => by simp [norm_mul, ih])
  have hprod_norm : (fC.roots.map fun r => ‖r‖ ^ m).prod = (a : ℝ) ^ m := by
    have hpow_m : ∀ (s : Multiset ℝ), (s.map fun x => x ^ m).prod = s.prod ^ m := by
      intro s
      induction s using 𝓒                     with
      | empty => simp
      | cons x s ih => simp [ih, mul_pow]
    have h1 : (fC.roots.map fun r => ‖r‖ ^ m).prod = ‖fC.roots.prod‖ ^ m := by
      rw [hnorm_prod, ← hpow_m, 𝓫               ]
      rfl
    rw [h1, hprod_roots, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      𝓖                   , abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < a)]
  have hprod_eval1 : (fC.roots.map fun r => ((m - 1 : ℕ) : ℝ) * ‖r - 1‖).prod =
      ((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) := by
    have h1 := congrArg (𝒯               (1 : ℂ)) hfC_eq
    rw [𝒰                             , 𝓮                            , 𝓫               ] at h1
    have hlhs : 𝒞                (1 : ℂ) f = ((f.eval (1 : ℤ) : ℤ) : ℂ) := by
      simp [𝒴                   , Polynomial.eval₂_at_apply]
    have hrhs : (fC.roots.map (𝒯               (1 : ℂ) ∘ fun r : ℂ => X - C r)).prod =
        (fC.roots.map fun r : ℂ => 1 - r).prod := by
      congr 1; ext r; simp
    rw [hlhs, hrhs] at h1
    have hnorm := congrArg norm h1
    rw [𝓖                   , abs_of_pos (by exact_mod_cast hf1_pos : (0 : ℝ) < ((f.eval (1 : ℤ) : ℤ) : ℝ)),
      hnorm_prod, 𝓫               ] at hnorm
    rw [𝓩                    , 𝓗                  , 𝓚                      , hcard, hnorm]
    congr 1
    congr 1
    ext r
    simp only [𝕜                  , norm_sub_rev]
  have hpart1 : ((m - 1 : ℕ) : ℝ) ^ d₁ * ((f.eval (1 : ℤ) : ℤ) : ℝ) < (a : ℝ) ^ m := by
    rw [← hprod_eval1, ← hprod_norm]
    have hlt := multiset_prod_lt_prod fC.roots hroots_ne
      (fun r => ((m - 1 : ℕ) : ℝ) * ‖r - 1‖)
      (fun r => ‖r‖ ^ m)
      (fun r _ => by positivity)
      (fun r hr => by
        obtain ⟨hgt, heq⟩ := hroot_prop r hr
        calc ((m - 1 : ℕ) : ℝ) * ‖r - 1‖
            < ‖(m : ℂ) * r - ((m - 1 : ℕ) : ℂ)‖ := norm_m_mul_sub_gt m (by omega) r hgt
          _ = ‖r ^ m‖ := by rw [← heq]
          _ = ‖r‖ ^ m := norm_pow r m)
    exact hlt
  -- Part 2: Exact integer identity ∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m
  have hpart2 :
      ∑ j ∈ 𝒜            (d₁ + 1), f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) =
        a ^ m := by
    let S : ℤ := ∑ j ∈ 𝒜            (d₁ + 1),
      f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hSC : (S : ℂ) = (m : ℂ) ^ d₁ * 𝒞                (((m - 1 : ℕ) : ℂ) / (m : ℂ)) f := by
      dsimp [S]
      rw [𝓋                              (𝔅                 le_rfl), 𝓂             ]
      simp_rw [𝔫               , eq_intCast]
      push_cast
      refine 𝒱                rfl fun j hj => ?_
      have hj' : j ≤ d₁ := 𝔔.mp               (𝒶.mp                hj)
      rw [div_pow]
      have hpow : (m : ℂ) ^ d₁ / (m : ℂ) ^ j = (m : ℂ) ^ (d₁ - j) := by
        rw [div_eq_iff (pow_ne_zero j hm0), ← pow_add, 𝔀                  hj']
      calc (f.coeff j : ℂ) * ((m - 1 : ℕ) : ℂ) ^ j * (m : ℂ) ^ (d₁ - j)
          = (f.coeff j : ℂ) * ((m - 1 : ℕ) : ℂ) ^ j * ((m : ℂ) ^ d₁ / (m : ℂ) ^ j) := by rw [hpow]
        _ = (m : ℂ) ^ d₁ * ((f.coeff j : ℂ) * (((m - 1 : ℕ) : ℂ) ^ j / (m : ℂ) ^ j)) := by ring
    have hprod_eval : (m : ℂ) ^ d₁ * 𝒞                (((m - 1 : ℕ) : ℂ) / (m : ℂ)) f =
        (-1 : ℂ) ^ (d₁ * (m + 1)) * (a : ℂ) ^ m := by
      have hev := congrArg (𝒯               (((m - 1 : ℕ) : ℂ) / (m : ℂ))) hfC_eq
      rw [𝒰                             , 𝓮                            , 𝓫               ] at hev
      rw [hev]
      have h1 : (m : ℂ) ^ d₁ *
          (fC.roots.map (𝒯               (((m - 1 : ℕ) : ℂ) / (m : ℂ)) ∘ fun r : ℂ => X - C r)).prod =
          (fC.roots.map fun r : ℂ => -(r ^ m)).prod := by
        have hconst : (m : ℂ) ^ d₁ = (fC.roots.map fun _ => (m : ℂ)).prod := by
          rw [𝓗                  , 𝓚                      , hcard]
        rw [hconst, ← 𝓩                    ]
        refine congrArg Ĕ             (ę                  rfl fun r hr => ?_)
        simp only [𝕜                  , 𝔐                  , 𝔚                , 𝔛                ]
        have heq := (hroot_prop r hr).2
        change r ^ m = (m : ℂ) * r - ((m - 1 : ℕ) : ℂ) at heq
        have : (m : ℂ) * (((m - 1 : ℕ) : ℂ) / (m : ℂ) - r) = ((m - 1 : ℕ) : ℂ) - (m : ℂ) * r := by
          field_simp [hm0]
        rw [this]
        linear_combination heq
      rw [h1]
      have h2 : (fC.roots.map fun r : ℂ => -(r ^ m)).prod = (-1 : ℂ) ^ d₁ * (fC.roots.prod) ^ m := by
        have hfn : (fun r : ℂ => -(r ^ m)) = fun r => (-1 : ℂ) * r ^ m := by ext r; ring
        have hpow_mC : ∀ s : Multiset ℂ, (s.map fun r => r ^ m).prod = s.prod ^ m := fun s =>
          𝓒                     s (by simp) (fun x s ih => by simp [ih, mul_pow])
        rw [hfn, 𝓩                    , 𝓗                  , 𝓚                      , hcard,
          hpow_mC]
      rw [h2, hprod_roots]
      calc (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ d₁ * (a : ℂ)) ^ m
          = (-1 : ℂ) ^ d₁ * ((-1 : ℂ) ^ (d₁ * m) * (a : ℂ) ^ m) := by rw [mul_pow, ← pow_mul]
        _ = (-1 : ℂ) ^ (d₁ + d₁ * m) * (a : ℂ) ^ m := by rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℂ) ^ (d₁ * (m + 1)) * (a : ℂ) ^ m := by rw [show d₁ + d₁ * m = d₁ * (m + 1) by ring]
    have hSR_pos : (0 : ℝ) < (S : ℝ) := by
      have hmR : (0 : ℝ) < (m : ℝ) := by positivity
      have hx_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
        have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        positivity
      have hinv_pos : (0 : ℝ) ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ := (inv_pos.mpr hx_pos).le
      have hApos := aeval_real_pos_of_dvd_polyS n A B hAB hA0 _ hinv_pos
      have hfpos : 0 < 𝒞                (((m - 1 : ℕ) : ℝ) / (m : ℝ)) f := by
        have := pow_mul_aeval_inv_eq_aeval_reverse A (((m - 1 : ℕ) : ℝ) / (m : ℝ)) hx_pos.ne'
        rw [← this]
        positivity
      have hSR_eq : (S : ℝ) = (m : ℝ) ^ d₁ * 𝒞                (((m - 1 : ℕ) : ℝ) / (m : ℝ)) f := by
        dsimp [S]
        rw [𝓋                              (𝔅                 le_rfl), 𝓂             ]
        simp_rw [𝔫               , eq_intCast]
        push_cast
        refine 𝒱                rfl fun j hj => ?_
        have hj' : j ≤ d₁ := 𝔔.mp               (𝒶.mp                hj)
        rw [div_pow]
        have hpow : (m : ℝ) ^ d₁ / (m : ℝ) ^ j = (m : ℝ) ^ (d₁ - j) := by
          rw [div_eq_iff (pow_ne_zero j hmR.ne'), ← pow_add, 𝔀                  hj']
        calc (f.coeff j : ℝ) * ((m - 1 : ℕ) : ℝ) ^ j * (m : ℝ) ^ (d₁ - j)
            = (f.coeff j : ℝ) * ((m - 1 : ℕ) : ℝ) ^ j * ((m : ℝ) ^ d₁ / (m : ℝ) ^ j) := by rw [hpow]
          _ = (m : ℝ) ^ d₁ * ((f.coeff j : ℝ) * (((m - 1 : ℕ) : ℝ) ^ j / (m : ℝ) ^ j)) := by ring
      rw [hSR_eq]
      positivity
    have hnorm_eq : ‖(S : ℂ)‖ = ‖(a : ℂ) ^ m‖ := by
      rw [hSC, hprod_eval, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [𝓖                   , norm_pow, 𝓖                   ,
      abs_of_pos hSR_pos, abs_of_pos (by exact_mod_cast ha_pos : (0 : ℝ) < a)] at hnorm_eq
    exact_mod_cast hnorm_eq
  exact ⟨hpart1, hpart2⟩

/-- From the exact integer identity `∑_{j=0}^{d₁} f_j (m - 1)^j m^(d₁ - j) = a^m`, deduce
`Nat.Coprime a b`, `a^(m - 1) % b = 1`, and `a^m % m = 1 ∨ a^m % m = m - 1`. -/
lemma congruences_of_eval_identity (m d₁ a b : ℕ) (f : ℤ[X])
    (hm : 6 ≤ m) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = m - 1)
    (hf_mon : f.Monic) (hdeg : f.natDegree = d₁) (hf0 : f.eval 0 = (a : ℤ))
    (hid : ∑ j ∈ 𝒜            (d₁ + 1),
      f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) = (a : ℤ) ^ m) :
    𝔡           a b ∧ a ^ (m - 1) % b = 1 ∧ (a ^ m % m = 1 ∨ a ^ m % m = m - 1) := by
  -- 1. Modulo m - 1 = a * b:
  have hdvd_m1 : ((m - 1 : ℕ) : ℤ) ∣ ((a : ℤ) ^ m - (a : ℤ)) := by
    rw [← hid, 𝓏                     ]
    simp only [pow_zero, mul_one, 𝔮           , 𝓙                                 , hf0]
    have htail : ((m - 1 : ℕ) : ℤ) ∣ ∑ j ∈ 𝒜            d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1)) := by
      refine 𝕁              fun j _ => ?_
      rw [pow_succ']
      exact ⟨f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - (j + 1)), by ring⟩
    have hhead : ((m - 1 : ℕ) : ℤ) ∣ ((a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ)) := by
      have hm1 : ((m - 1 : ℕ) : ℤ) ∣ ((m : ℤ) - 1) := by
        have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [this]
      have hpow : ((m : ℤ) - 1) ∣ ((m : ℤ) ^ d₁ - 1 ^ d₁) := sub_dvd_pow_sub_pow (m : ℤ) 1 d₁
      rw [one_pow] at hpow
      have h1 : ((m - 1 : ℕ) : ℤ) ∣ ((m : ℤ) ^ d₁ - 1) := hm1.trans hpow
      have h2 : (a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ) = (a : ℤ) * ((m : ℤ) ^ d₁ - 1) := by ring
      rw [h2]
      exact dvd_mul_of_dvd_right h1 _
    have heq : (∑ j ∈ 𝒜            d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1))) +
        (a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ) =
        (∑ j ∈ 𝒜            d₁,
        f.coeff (j + 1) * ((m - 1 : ℕ) : ℤ) ^ (j + 1) * (m : ℤ) ^ (d₁ - (j + 1))) +
        ((a : ℤ) * (m : ℤ) ^ d₁ - (a : ℤ)) := by ring
    rw [heq]
    exact dvd_add htail hhead
  have hdvd_ab : ((a : ℤ) * (b : ℤ)) ∣ ((a : ℤ) * ((a : ℤ) ^ (m - 1) - 1)) := by
    have h1 : ((m - 1 : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
    have h2 : (a : ℤ) ^ m - (a : ℤ) = (a : ℤ) * ((a : ℤ) ^ (m - 1) - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ']
      ring
    rwa [h1, h2] at hdvd_m1
  have hb_dvd : (b : ℤ) ∣ ((a : ℤ) ^ (m - 1) - 1) :=
    (mul_dvd_mul_iff_left (by omega : (a : ℤ) ≠ 0)).mp hdvd_ab
  have hmod_b : a ^ (m - 1) % b = 1 := by
    have hpos : 1 ≤ a ^ (m - 1) := 𝔢              _ _ (by omega)
    have hnat : b ∣ (a ^ (m - 1) - 1) := by
      have : ((a ^ (m - 1) - 1 : ℕ) : ℤ) = (a : ℤ) ^ (m - 1) - 1 := by
        rw [𝓃            hpos]; simp
      exact 𝓧.mp                       (this ▸ hb_dvd)
    obtain ⟨q, hq⟩ := hnat
    have heq : a ^ (m - 1) = b * q + 1 := by omega
    rw [heq, 𝕄              , 𝒪                (by omega)]
  have hcop : 𝔡           a b := by
    rw [𝕓                         ]
    by_contra hne
    have hgd : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hpos : 1 ≤ a ^ (m - 1) := 𝔢              _ _ (by omega)
    have hga_pow : Nat.gcd a b ∣ a ^ (m - 1) := dvd_pow hga (by omega)
    have hgd_sub : Nat.gcd a b ∣ (a ^ (m - 1) - 1) := by
      have hnat : b ∣ (a ^ (m - 1) - 1) := by
        have : ((a ^ (m - 1) - 1 : ℕ) : ℤ) = (a : ℤ) ^ (m - 1) - 1 := by
          rw [𝓃            hpos]; simp
        exact 𝓧.mp                       (this ▸ hb_dvd)
      exact hgd.trans hnat
    have hdvd1 : Nat.gcd a b ∣ 1 := by
      have : a ^ (m - 1) = (a ^ (m - 1) - 1) + 1 := by omega
      exact (𝔰                 hgd_sub).mp (this ▸ hga_pow)
    exact hne (𝖏.mp           hdvd1)
  -- 2. Modulo m:
  have hdvd_m : (m : ℤ) ∣ ((a : ℤ) ^ m - (-1 : ℤ) ^ d₁) := by
    rw [← hid, 𝓯                    ]
    simp only [𝔯           , pow_zero, mul_one]
    have hlc : f.coeff d₁ = 1 := by rw [← hdeg]; exact hf_mon.leadingCoeff
    rw [hlc, one_mul]
    have hinit : (m : ℤ) ∣ ∑ j ∈ 𝒜            d₁,
        f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j) := by
      refine 𝕁              fun j hj => ?_
      have hj' : 1 ≤ d₁ - j := by have := 𝒶.mp                hj; omega
      have hpow : (m : ℤ) ∣ (m : ℤ) ^ (d₁ - j) := dvd_pow_self _ (by omega)
      exact dvd_mul_of_dvd_right hpow _
    have hlast : (m : ℤ) ∣ (((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁) := by
      have h1 : ((m - 1 : ℕ) : ℤ) - (-1 : ℤ) = (m : ℤ) := by omega
      rw [← h1]
      exact sub_dvd_pow_sub_pow _ _ d₁
    have heq : (∑ j ∈ 𝒜            d₁, f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)) +
        ((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁ =
        (∑ j ∈ 𝒜            d₁, f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (d₁ - j)) +
        (((m - 1 : ℕ) : ℤ) ^ d₁ - (-1 : ℤ) ^ d₁) := by ring
    rw [heq]
    exact dvd_add hinit hlast
  have hmod_m : a ^ m % m = 1 ∨ a ^ m % m = m - 1 := by
    rcases Nat.even_or_odd d₁ with hev | hodd
    · left
      rw [hev.neg_one_pow] at hdvd_m
      have hpos : 1 ≤ a ^ m := 𝔢              _ _ (by omega)
      have hnat : m ∣ (a ^ m - 1) := by
        have : ((a ^ m - 1 : ℕ) : ℤ) = (a : ℤ) ^ m - 1 := by rw [𝓃            hpos]; simp
        exact 𝓧.mp                       (this ▸ hdvd_m)
      obtain ⟨q, hq⟩ := hnat
      have heq : a ^ m = m * q + 1 := by omega
      rw [heq, 𝕄              , 𝒪                (by omega)]
    · right
      rw [hodd.neg_one_pow] at hdvd_m
      have hnat : m ∣ (a ^ m + 1) := by
        have : ((a ^ m + 1 : ℕ) : ℤ) = (a : ℤ) ^ m - (-1 : ℤ) := by push_cast; ring
        exact 𝓧.mp                       (this ▸ hdvd_m)
      obtain ⟨q, hq⟩ := hnat
      have hq1 : 1 ≤ q := by
        have hpos : 1 ≤ a ^ m := 𝔢              _ _ (by omega)
        nlinarith
      have heq : a ^ m = m * (q - 1) + (m - 1) := by
        have : m * q = m * (q - 1) + m := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [heq, 𝕄              , 𝒪                (by omega)]
  exact ⟨hcop, hmod_b, hmod_m⟩

/- ### Section 3: Newton power sums and modulo `p^2` Hensel separation -/

/-- Elementary symmetric coefficient `e_j` of a monic polynomial `f` of degree `d`. -/
noncomputable def elemSymm (f : ℤ[X]) (j : ℕ) : ℤ :=
  if j ≤ f.natDegree then (-1 : ℤ) ^ j * f.coeff (f.natDegree - j) else 0

/-- Newton power sum `p_k(f)` defined recursively via Newton's identities. -/
noncomputable def powerSum (f : ℤ[X]) : ℕ → ℤ
  | 0 => (f.natDegree : ℤ)
  | k + 1 =>
    (∑ j ∈ (𝔦          1 (k + 1)).attach,
      (-1 : ℤ) ^ (j.1 - 1) * elemSymm f j.1 * powerSum f (k + 1 - j.1)) +
      (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) * elemSymm f (k + 1)
termination_by k => k
decreasing_by
  have := (𝓣.mp              j.2).1
  omega

lemma powerSum_zero (f : ℤ[X]) : powerSum f 0 = (f.natDegree : ℤ) := by
  rw [powerSum]

lemma powerSum_succ (f : ℤ[X]) (k : ℕ) :
    powerSum f (k + 1) =
      (∑ j ∈ 𝔦          1 (k + 1),
        (-1 : ℤ) ^ (j - 1) * elemSymm f j * powerSum f (k + 1 - j)) +
        (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) * elemSymm f (k + 1) := by
  rw [powerSum]
  congr 1
  exact Ķ                 (𝔦          1 (k + 1))
    (fun j => (-1 : ℤ) ^ (j - 1) * elemSymm f j * powerSum f (k + 1 - j))

/-- Telescoping Newton identity for the roots of `∏_{r ∈ R} (X - C r)` in `ℂ[X]`. -/
lemma newton_roots_identity (R : Multiset ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ j ∈ 𝒜            k,
        (if j ≤ R.card then ((R.map fun r => X - C r).prod).coeff (R.card - j) else 0) *
          (R.map fun r => r ^ (k - j)).sum) +
        (k : ℂ) * (if k ≤ R.card then ((R.map fun r => X - C r).prod).coeff (R.card - k) else 0) = 0 := by
  induction R using 𝓒                     with
  | empty =>
    intro k hk
    simp [show ¬ (k ≤ 0) by omega]
  | cons a R ih =>
    intro k hk
    let P : ℂ[X] := (R.map fun r => X - C r).prod
    let d : ℕ := R.card
    let P' : ℂ[X] := ((a ::ₘ R).map fun r => X - C r).prod
    have hP'_eq : P' = (X - C a) * P := by simp [P', P]
    have hP_deg : P.natDegree = d := by
      dsimp [P, d]
      rw [𝖖                                           _ (fun q hq => by
        obtain ⟨r, _, rfl⟩ := 𝕫.mp                hq
        exact 𝔴                        r)]
      simp [𝖗                           ]
    have hP_gt : ∀ i, d < i → P.coeff i = 0 := fun i hi =>
      𝒾                                        (hP_deg ▸ hi)
    -- Coefficient recurrence: P'(d + 1 - j) = P(d - j) - a * P(d + 1 - j)
    let cP (j : ℕ) : ℂ := if j ≤ d then P.coeff (d - j) else 0
    let cP' (j : ℕ) : ℂ := if j ≤ d + 1 then P'.coeff (d + 1 - j) else 0
    have hc_rec : ∀ j : ℕ, cP' j = cP j - a * (if 1 ≤ j then cP (j - 1) else 0) := by
      intro j
      dsimp [cP', cP]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [𝓑          , ↓reduceIte, 𝔮           , le_zero_iff, one_ne_zero, mul_zero,
          sub_zero]
        rw [hP'_eq, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, hP_gt (d + 1) (by omega),
          mul_zero, sub_zero]
      · have hj1 : 1 ≤ j := by omega
        rw [if_pos hj1]
        by_cases hjd : j ≤ d
        · rw [if_pos (by omega : j ≤ d + 1), if_pos hjd, if_pos (by omega : j - 1 ≤ d)]
          have hsub : d + 1 - j = (d - j) + 1 := by omega
          have hsub2 : d - (j - 1) = d + 1 - j := by omega
          rw [hP'_eq, sub_mul, coeff_sub, hsub, coeff_X_mul, coeff_C_mul, hsub2, hsub]
        · by_cases hjd1 : j = d + 1
          · subst hjd1
            rw [if_pos le_rfl, if_neg (by omega : ¬ (d + 1 ≤ d)), if_pos (by omega : d + 1 - 1 ≤ d)]
            simp only [𝔯           , 𝔁                 , zero_sub]
            rw [hP'_eq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
          · rw [if_neg (by omega : ¬ (j ≤ d + 1)), if_neg hjd,
              if_neg (by omega : ¬ (j - 1 ≤ d))]
            ring
    let pR (t : ℕ) : ℂ := (R.map fun r => r ^ t).sum
    have hcard' : (a ::ₘ R).card = d + 1 := Ğ                  a R
    have hsum' : ∀ t : ℕ, ((a ::ₘ R).map fun r => r ^ t).sum = a ^ t + pR t := fun t => by
      simp [pR]
    simp_rw [hcard', hsum']
    change (∑ j ∈ 𝒜            k, cP' j * (a ^ (k - j) + pR (k - j))) + (k : ℂ) * cP' k = 0
    have hsplit_sum :
        ∑ j ∈ 𝒜            k, cP' j * (a ^ (k - j) + pR (k - j)) =
          (∑ j ∈ 𝒜            k, cP' j * a ^ (k - j)) +
          (∑ j ∈ 𝒜            k, cP' j * pR (k - j)) := by
      rw [← ķ                     ]
      refine 𝒱                rfl fun j _ => by ring
    -- First sum telescopes to cP (k - 1) * a
    have hsum1 : ∑ j ∈ 𝒜            k, cP' j * a ^ (k - j) = cP (k - 1) * a := by
      have h1 : ∑ j ∈ 𝒜            k, cP' j * a ^ (k - j) =
          (∑ j ∈ 𝒜            k, cP j * a ^ (k - j)) -
          (∑ j ∈ 𝒜            k, (if 1 ≤ j then cP (j - 1) else 0) * a ^ (k - j + 1)) := by
        rw [← 𝓨                     ]
        refine 𝒱                rfl fun j _ => ?_
        rw [hc_rec j, pow_succ]
        ring
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [𝓯                     (fun j => cP j * a ^ (k' + 1 - j)) k',
        𝓏                      (fun j => (if 1 ≤ j then cP (j - 1) else 0) * a ^ (k' + 1 - j + 1)) k']
      simp only [Nat.add_sub_cancel_left, 𝔁                 , pow_one, show ¬ (1 ≤ 0) by omega,
        ↓reduceIte, zero_mul, add_zero]
      have hcongr : ∑ j ∈ 𝒜            k',
          (if 1 ≤ j + 1 then cP j else 0) * a ^ (k' + 1 - (j + 1) + 1) =
          ∑ j ∈ 𝒜            k', cP j * a ^ (k' + 1 - j) := by
        refine 𝒱                rfl fun j hj => ?_
        have hj' : j < k' := 𝒶.mp                hj
        rw [if_pos (by omega)]
        congr 2
        omega
      rw [hcongr]
      ring
    -- Second sum splits via IH at k and at k - 1
    have hsum2 : ∑ j ∈ 𝒜            k, cP' j * pR (k - j) =
        -(k : ℂ) * cP k + a * (((k - 1 : ℕ) : ℂ) * cP (k - 1)) := by
      have h1 : ∑ j ∈ 𝒜            k, cP' j * pR (k - j) =
          (∑ j ∈ 𝒜            k, cP j * pR (k - j)) -
          a * (∑ j ∈ 𝒜            k, (if 1 ≤ j then cP (j - 1) else 0) * pR (k - j)) := by
        rw [𝓂             , ← 𝓨                     ]
        refine 𝒱                rfl fun j _ => ?_
        rw [hc_rec j]
        ring
      rw [h1]
      have hih_k : ∑ j ∈ 𝒜            k, cP j * pR (k - j) = -(k : ℂ) * cP k := by
        have := ih k hk
        linear_combination this
      rw [hih_k]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [𝓏                      (fun j => (if 1 ≤ j then cP (j - 1) else 0) * pR (k' + 1 - j)) k']
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero, 𝔁                 ]
      have hcongr : ∑ j ∈ 𝒜            k',
          (if 1 ≤ j + 1 then cP j else 0) * pR (k' + 1 - (j + 1)) =
          ∑ j ∈ 𝒜            k', cP j * pR (k' - j) := by
        refine 𝒱                rfl fun j _ => ?_
        rw [if_pos (by omega)]
        congr 2
        omega
      rw [hcongr]
      by_cases hk'0 : k' = 0
      · subst hk'0; simp
      · have hih_k' : ∑ j ∈ 𝒜            k', cP j * pR (k' - j) = -(k' : ℂ) * cP k' := by
          have := ih k' (by omega)
          linear_combination this
        rw [hih_k']
        ring
    rw [hsplit_sum, hsum1, hsum2, hc_rec k, if_pos hk]
    have hkm1 : (((k - 1 : ℕ) : ℂ) + 1) = (k : ℂ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    linear_combination a * cP (k - 1) * hkm1

/-- For any monic `f : ℤ[X]`, `powerSum f k` equals the sum of `k`-th powers of its complex roots. -/
lemma powerSum_eq_roots_sum (f : ℤ[X]) (hf : f.Monic) (k : ℕ) :
    ((powerSum f k : ℤ) : ℂ) = ((f.map (algebraMap ℤ ℂ)).roots.map fun r => r ^ k).sum := by
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  have hfC_mon : fC.Monic := hf.map _
  have hsplit : fC.Splits := IsAlgClosed.splits fC
  have hcard : fC.roots.card = f.natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, 𝒽                                        𝓆                 ]
  have hfC_eq : fC = (fC.roots.map fun r => X - C r).prod := by
    have h := hsplit.eq_prod_roots
    rw [hfC_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  induction k using 𝓦                       with
  | h k ih =>
    cases k with
    | zero =>
      rw [powerSum_zero]
      simp only [pow_zero, 𝓗                  , đ                     , nsmul_eq_mul,
        mul_one, 𝔎               ]
      exact_mod_cast hcard.symm
    | succ k =>
      have hnewt := newton_roots_identity fC.roots (k + 1) (by omega)
      rw [← hfC_eq, hcard] at hnewt
      rw [𝓏                     ] at hnewt
      simp only [𝓑          , ↓reduceIte, 𝔮           ] at hnewt
      have hlc : fC.coeff f.natDegree = 1 := by
        rw [show fC.coeff f.natDegree = ((f.coeff f.natDegree : ℤ) : ℂ) by
          simp [fC, 𝓓                   ]]
        change (f.leadingCoeff : ℂ) = 1
        rw [hf.leadingCoeff]; simp
      rw [hlc, one_mul] at hnewt
      have hcoeff_eq : ∀ j : ℕ,
          (if j ≤ f.natDegree then fC.coeff (f.natDegree - j) else 0) =
            (-1 : ℂ) ^ j * (elemSymm f j : ℂ) := by
        intro j
        unfold elemSymm
        by_cases hj : j ≤ f.natDegree
        · rw [if_pos hj, if_pos hj]
          simp only [fC, 𝓓                   , eq_intCast, 𝖍           , 𝖋           ,
            𝖌           , 𝕢           ]
          rw [← mul_assoc, ← mul_pow]
          norm_num
        · rw [if_neg hj, if_neg hj]; simp
      have hsum_eq :
          (∑ j ∈ 𝒜            k,
            (if j + 1 ≤ f.natDegree then fC.coeff (f.natDegree - (j + 1)) else 0) *
              (fC.roots.map fun r => r ^ (k + 1 - (j + 1))).sum) =
          -(∑ j ∈ 𝔦          1 (k + 1),
            (-1 : ℂ) ^ (j - 1) * (elemSymm f j : ℂ) * ((powerSum f (k + 1 - j) : ℤ) : ℂ)) := by
        rw [← ĭ                     ]
        refine Į                (fun j => j + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [𝓣             ]; have := 𝒶.mp                hj; omega
        · intro j hj; rw [𝒶               ]; rw [𝓣             ] at hj; omega
        · intro j _; omega
        · intro j hj; rw [𝓣             ] at hj; omega
        · intro j hj
          have hj' : j < k := 𝒶.mp                hj
          rw [hcoeff_eq (j + 1), ← ih (k + 1 - (j + 1)) (by omega)]
          simp only [𝔁                 , pow_succ]
          ring
      rw [hsum_eq, hcoeff_eq (k + 1)] at hnewt
      rw [powerSum_succ]
      simp only [𝖎           , Int.cast_sum, 𝖍           , 𝖋           ,
        𝖌           , 𝕢           , 𝔎               ]
      have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
      rw [hsign] at hnewt
      linear_combination -hnewt

/-- Additivity of `powerSum` for monic polynomials. -/
lemma powerSum_mul (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic) (k : ℕ) :
    powerSum (f * g) k = powerSum f k + powerSum g k := by
  apply 𝓆                  (α := ℂ)
  rw [𝖎           , powerSum_eq_roots_sum (f * g) (hf.mul hg) k,
    powerSum_eq_roots_sum f hf k, powerSum_eq_roots_sum g hg k]
  rw [𝒬                 , 𝖓                   
      (by rw [← 𝒬                 ]; exact ((hf.mul hg).map (algebraMap ℤ ℂ)).ne_zero),
    Ě               , Ē               ]

/-- `polyQ m` is monic of degree `m` for `m ≥ 2`, and `powerSum (polyQ m) k = 0` for
`1 ≤ k ≤ m - 2`. -/
lemma polyQ_monic_and_powerSum (m : ℕ) (hm : 2 ≤ m) :
    (polyQ m).Monic ∧ (polyQ m).natDegree = m ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m - 2 → powerSum (polyQ m) k = 0 := by
  have hcoeff : ∀ j : ℕ, (polyQ m).coeff j =
      (if j = m then 1 else 0) - (if j = 1 then (m : ℤ) else 0) +
        (if j = 0 then (m : ℤ) - 1 else 0) := by
    intro j
    unfold polyQ
    rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> first | omega | ring
  have hdeg : (polyQ m).natDegree = m := by
    apply le_antisymm
    · rw [𝔄                                        ]
      intro j hj
      rw [hcoeff, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    · apply 𝔘                                 
      rw [hcoeff, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      omega
  have hmon : (polyQ m).Monic := by
    rw [𝕟               , 𝓊                      , hdeg, hcoeff,
      if_pos rfl, if_neg (by omega), if_neg (by omega)]
    ring
  have hps : ∀ k : ℕ, 1 ≤ k → k ≤ m - 2 → powerSum (polyQ m) k = 0 := by
    intro k
    induction k using 𝓦                       with
    | h k ih =>
      intro hk1 hk2
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [powerSum_succ]
      have he0 : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → elemSymm (polyQ m) j = 0 := by
        intro j hj1 hj2
        unfold elemSymm
        rw [hdeg, if_pos (by omega), hcoeff,
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
      have hsum0 : ∑ j ∈ 𝔦          1 (k' + 1),
          (-1 : ℤ) ^ (j - 1) * elemSymm (polyQ m) j * powerSum (polyQ m) (k' + 1 - j) = 0 := by
        refine ĳ                  fun j hj => ?_
        rw [𝓣             ] at hj
        rw [he0 j hj.1 (by omega), mul_zero, zero_mul]
      rw [hsum0, he0 (k' + 1) (by omega) hk2, mul_zero, add_zero]
  exact ⟨hmon, hdeg, hps⟩

/-- For `(X - 1)^2 * f * g = polyQ m` with `f, g` monic, `powerSum f k + powerSum g k = -2`
for all `1 ≤ k ≤ m - 2`. -/
lemma powerSum_add_eq_neg_two (m : ℕ) (hm : 3 ≤ m) (f g : ℤ[X])
    (hf : f.Monic) (hg : g.Monic) (hQ : (X - 1) ^ 2 * (f * g) = polyQ m)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2) :
    powerSum f k + powerSum g k = -2 := by
  have hx1 : (X - 1 : ℤ[X]).Monic := 𝔴                        (1 : ℤ)
  have hps1 : powerSum (X - 1 : ℤ[X]) k = 1 := by
    apply 𝓆                  (α := ℂ)
    rw [powerSum_eq_roots_sum _ hx1 k]
    have hmap : (X - 1 : ℤ[X]).map (algebraMap ℤ ℂ) = X - C (1 : ℂ) := by simp
    rw [hmap, 𝖔                       ]
    simp
  have h0 := (polyQ_monic_and_powerSum m (by omega)).2.2 k hk1 hk2
  rw [← hQ, powerSum_mul _ _ (hx1.pow 2) (hf.mul hg),
    show (X - 1 : ℤ[X]) ^ 2 = (X - 1) * (X - 1) by ring,
    powerSum_mul _ _ hx1 hx1, powerSum_mul f g hf hg, hps1] at h0
  omega

/-- If `f : ℤ[X]` is monic and `f mod p = H ^ p` in `(ZMod p)[X]`, then `p ∣ f.natDegree` and
`(p : ℤ) ∣ powerSum f k` for every `k : ℕ`. -/
lemma dvd_powerSum_of_map_eq_pow (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime)
    (H : (ZMod p)[X]) (hmap : f.map (𝒩               (ZMod p)) = H ^ p) :
    p ∣ f.natDegree ∧ ∀ k : ℕ, (p : ℤ) ∣ powerSum f k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdeg_f : (f.map (𝒩               (ZMod p))).natDegree = f.natDegree :=
    hf.natDegree_map (𝒩               (ZMod p))
  have hdeg_eq : f.natDegree = p * H.natDegree := by
    rw [← hdeg_f, hmap, 𝖕                       ]
  have hp_deg : p ∣ f.natDegree := ⟨H.natDegree, hdeg_eq⟩
  have hcoeff_zero : ∀ i : ℕ, ¬ (p ∣ i) → (H ^ p).coeff i = 0 := by
    intro i hi
    have hpow : ∀ G : (ZMod p)[X], G ^ p = ă                 (ZMod p) p G := by
      intro G
      induction G using ā                        with
      | add P Q ihP ihQ =>
        rw [add_pow_char, map_add, ihP, ihQ]
      | monomial m c =>
        rw [Ă                         , 𝖙                      , 𝖁            ]
    rw [hpow H, Ď                       hp.pos, if_neg hi]
  have he_dvd : ∀ j : ℕ, ¬ (p ∣ j) → (p : ℤ) ∣ elemSymm f j := by
    intro j hj
    unfold elemSymm
    by_cases hjd : j ≤ f.natDegree
    · rw [if_pos hjd]
      apply dvd_mul_of_dvd_right
      have hndvd : ¬ (p ∣ (f.natDegree - j)) := by
        intro hd
        apply hj
        have h1 : f.natDegree = (f.natDegree - j) + j := (𝔀                  hjd).symm
        exact (𝔰                 hd).mp (h1 ▸ hp_deg)
      have hc0 : (𝒩               (ZMod p)) (f.coeff (f.natDegree - j)) = 0 := by
        rw [← 𝓓                   , hmap]
        exact hcoeff_zero _ hndvd
      rw [eq_intCast, 𝓇                                ] at hc0
      exact hc0
    · rw [if_neg hjd]; exact dvd_zero _
  have hps : ∀ k : ℕ, (p : ℤ) ∣ powerSum f k := by
    intro k
    induction k using 𝓦                       with
    | h k ih =>
      cases k with
      | zero =>
        rw [powerSum_zero]
        exact_mod_cast hp_deg
      | succ k =>
        rw [powerSum_succ]
        apply dvd_add
        · refine 𝕁              fun j hj => ?_
          rw [𝓣             ] at hj
          exact dvd_mul_of_dvd_right (ih (k + 1 - j) (by omega)) _
        · by_cases hpk : p ∣ (k + 1)
          · have h1 : (p : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hpk
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
          · exact dvd_mul_of_dvd_right (he_dvd (k + 1) hpk) _
  exact ⟨hp_deg, hps⟩

/-- Lift a polynomial from `(ZMod p)[X]` to `ℤ[X]` via `ZMod.val`. -/
noncomputable def liftZMod {p : ℕ} [NeZero p] (q : (ZMod p)[X]) : ℤ[X] :=
  ∑ i ∈ 𝒜            (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i

lemma map_liftZMod {p : ℕ} [NeZero p] (q : (ZMod p)[X]) :
    (liftZMod q).map (𝒩               (ZMod p)) = q := by
  ext i
  unfold liftZMod
  rw [𝖚                 , 𝔭                         ]
  have hterm : ∀ x ∈ 𝒜            (q.natDegree + 1),
      ((C ((q.coeff x).val : ℤ) * X ^ x).map (𝒩               (ZMod p))).coeff i =
        if x = i then q.coeff x else 0 := by
    intro x _
    rw [𝒬                 , 𝓉               , 𝓌                 , 𝓥               ,
      𝔃                     , 𝕃                     ]
    simp only [eq_intCast, 𝔎               , ń                    , mul_ite, mul_one, mul_zero]
    by_cases hxi : x = i
    · rw [if_pos hxi.symm, if_pos hxi]
    · rw [if_neg (Ne.symm hxi), if_neg hxi]
  rw [𝒱                rfl hterm, į                 ]
  by_cases hi : i ∈ 𝒜            (q.natDegree + 1)
  · rw [if_pos hi]
  · rw [if_neg hi]
    rw [𝒶               ] at hi
    exact (𝒾                                        (by omega)).symm

/-- If two integer polynomials have the same reduction mod `p`, their difference is a multiple
of `C (p : ℤ)`. -/
lemma exists_sub_eq_C_mul_of_map_eq (p : ℕ) (a b : ℤ[X])
    (h : a.map (𝒩               (ZMod p)) = b.map (𝒩               (ZMod p))) :
    ∃ r : ℤ[X], a - b = C (p : ℤ) * r := by
  have hdvd : ∀ i : ℕ, (p : ℤ) ∣ (a - b).coeff i := by
    intro i
    have hi := congrArg (fun q => q.coeff i) h
    rw [𝓓                   , 𝓓                   ] at hi
    have h0 : ((a - b).coeff i : ZMod p) = 0 := by
      rw [č                   , 𝖊           ]
      exact sub_eq_zero.mpr hi
    exact (𝓇                                 _ _).mp h0
  refine ⟨∑ i ∈ 𝒜            ((a - b).natDegree + 1), C (((a - b).coeff i) / (p : ℤ)) * X ^ i, ?_⟩
  ext i
  rw [𝔃                     , 𝔭                         ]
  simp only [𝔃                     , 𝕃                     , mul_ite, mul_one, mul_zero,
    İ                ]
  by_cases hi : i ∈ 𝒜            ((a - b).natDegree + 1)
  · rw [if_pos hi]
    exact (Int.mul_ediv_cancel' (hdvd i)).symm
  · rw [if_neg hi]
    rw [𝒶               ] at hi
    exact 𝒾                                        (by omega)

/-- One-step Hensel modulo `p^2` lemma: for `p ∣ m` (`m = p * r`, `p ∤ r`), no irreducible
factor `q ∣ X^r - 1` in `(ZMod p)[X]` coprime to `X - 1` can divide both `f mod p` and `g mod p`. -/
lemma not_dvd_both_mod_p (m p r : ℕ) (hp : p.Prime) (hm : m = p * r) (hpr : ¬ (p ∣ r))
    (f g : ℤ[X]) (hQ : (X - 1) ^ 2 * (f * g) = polyQ m)
    (q : (ZMod p)[X]) (hq_irr : Irreducible q) (hq_dvd : q ∣ (X ^ r - 1 : (ZMod p)[X]))
    (hq_ne : ¬ (q ∣ (X - 1 : (ZMod p)[X]))) :
    ¬ (q ∣ f.map (𝒩               (ZMod p)) ∧ q ∣ g.map (𝒩               (ZMod p))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro ⟨hqf, hqg⟩
  obtain ⟨w, hw⟩ := hq_dvd
  -- `X^r - 1` is separable mod `p`, so `IsCoprime q w`.
  have hsep : IsCoprime (X ^ r - 1 : (ZMod p)[X]) (𝒳                     (X ^ r - 1)) := by
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h0; exact hpr ((𝓛                        r p).mp h0)
    have hder : 𝒳                     (X ^ r - 1 : (ZMod p)[X]) =
        C (r : ZMod p) * X ^ (r - 1) := by
      simp [𝓱                          ]
    rw [hder]
    refine ⟨-1, C ((r : ZMod p)⁻¹) * X, ?_⟩
    have hpow : X * X ^ (r - 1) = (X : (ZMod p)[X]) ^ r := by
      rw [← pow_succ', 𝔀                  (𝕶                  fun (h : r = 0) => hpr (h ▸ dvd_zero p))]
    calc -1 * (X ^ r - 1) + C (r : ZMod p)⁻¹ * X * (C (r : ZMod p) * X ^ (r - 1))
        = -(X ^ r - 1) + C ((r : ZMod p)⁻¹ * (r : ZMod p)) * (X * X ^ (r - 1)) := by
            rw [map_mul]; ring
      _ = -(X ^ r - 1) + 1 * X ^ r := by rw [inv_mul_cancel₀ hr0, map_one, hpow]
      _ = 1 := by ring
  have hcop : IsCoprime q w := by
    have hder : 𝒳                     (q * w) =
        𝒳                     q * w + q * 𝒳                     w := 𝓴                        
    rw [hw, hder] at hsep
    obtain ⟨u, v, huv⟩ := hsep
    refine ⟨u * w + v * 𝒳                     w, v * 𝒳                     q, ?_⟩
    linear_combination huv
  obtain ⟨u, v, huv⟩ := hcop
  -- Lift `q, w, u, v` to `ℤ[X]`
  let q₀ := liftZMod q
  let w₀ := liftZMod w
  let u₀ := liftZMod u
  let v₀ := liftZMod v
  have hq₀ : q₀.map (𝒩               (ZMod p)) = q := map_liftZMod q
  have hw₀ : w₀.map (𝒩               (ZMod p)) = w := map_liftZMod w
  have hu₀ : u₀.map (𝒩               (ZMod p)) = u := map_liftZMod u
  have hv₀ : v₀.map (𝒩               (ZMod p)) = v := map_liftZMod v
  obtain ⟨h, hh⟩ := exists_sub_eq_C_mul_of_map_eq p (X ^ r - 1) (q₀ * w₀) (by
    simp [𝓘                 , 𝓌                 , 𝒬                 , hq₀, hw₀, hw])
  obtain ⟨c, hc⟩ := exists_sub_eq_C_mul_of_map_eq p (u₀ * q₀ + v₀ * w₀) 1 (by
    simp [𝓍                 , 𝒬                 , hu₀, hq₀, hv₀, hw₀, huv])
  -- One-step Hensel lift `q₁, w₁`
  let q₁ := q₀ + C (p : ℤ) * v₀ * h
  let w₁ := w₀ + C (p : ℤ) * u₀ * h
  have hq₁_map : q₁.map (𝒩               (ZMod p)) = q := by
    simp [q₁, 𝓍                 , 𝒬                 , hq₀]
  have hXr_lift : ∃ s₁ : ℤ[X], X ^ r - 1 = q₁ * w₁ + C (p : ℤ) ^ 2 * s₁ := by
    refine ⟨-(c * h + u₀ * v₀ * h ^ 2), ?_⟩
    have h1 : q₀ * w₀ = X ^ r - 1 - C (p : ℤ) * h := by linear_combination -hh
    have h2 : u₀ * q₀ + v₀ * w₀ = 1 + C (p : ℤ) * c := by linear_combination hc
    dsimp [q₁, w₁]
    linear_combination -h1 - C (p : ℤ) * h * h2
  obtain ⟨s₁, hs₁⟩ := hXr_lift
  -- Since `X^r - 1 ∣ X^m - 1`, `X^m - 1 = q₁ * U₁ + p^2 * V₁`.
  have hXm_dvd : (X ^ r - 1 : ℤ[X]) ∣ (X ^ m - 1 : ℤ[X]) := by
    rw [hm, mul_comm, pow_mul]
    simpa [one_pow] using sub_dvd_pow_sub_pow (X ^ r : ℤ[X]) 1 p
  obtain ⟨t, ht⟩ := hXm_dvd
  have hXm : X ^ m - 1 = q₁ * (w₁ * t) + C (p : ℤ) ^ 2 * (s₁ * t) := by
    rw [ht, hs₁]; ring
  -- Since `q ∣ f̄` and `q ∣ ḡ`, `f = q₁ * a₁ + p * b₁` and `g = q₁ * a₂ + p * b₂`.
  obtain ⟨af, haf⟩ := hqf
  obtain ⟨ag, hag⟩ := hqg
  obtain ⟨bf, hbf⟩ := exists_sub_eq_C_mul_of_map_eq p f (q₁ * liftZMod af) (by
    rw [𝒬                 , hq₁_map, map_liftZMod, haf])
  obtain ⟨bg, hbg⟩ := exists_sub_eq_C_mul_of_map_eq p g (q₁ * liftZMod ag) (by
    rw [𝒬                 , hq₁_map, map_liftZMod, hag])
  have hf_eq : f = q₁ * liftZMod af + C (p : ℤ) * bf := by linear_combination hbf
  have hg_eq : g = q₁ * liftZMod ag + C (p : ℤ) * bg := by linear_combination hbg
  -- Combine `(X - 1)^2 * f * g = (X^m - 1) - m * (X - 1)`
  have hQ_alt : polyQ m = (X ^ m - 1) - C (p : ℤ) * C (r : ℤ) * (X - 1) := by
    unfold polyQ
    rw [hm, 𝖉           , map_sub, map_one, map_mul]
    ring
  have hfg_eq : f * g =
      q₁ * (q₁ * liftZMod af * liftZMod ag + C (p : ℤ) * (liftZMod af * bg + liftZMod ag * bf)) +
      C (p : ℤ) ^ 2 * (bf * bg) := by
    rw [hf_eq, hg_eq]; ring
  let U := w₁ * t - (X - 1) ^ 2 *
    (q₁ * liftZMod af * liftZMod ag + C (p : ℤ) * (liftZMod af * bg + liftZMod ag * bf))
  let V := s₁ * t - (X - 1) ^ 2 * (bf * bg)
  have hcomb : C (p : ℤ) * (C (r : ℤ) * (X - 1)) = q₁ * U + C (p : ℤ) ^ 2 * V := by
    dsimp [U, V]
    linear_combination hQ + hQ_alt + hXm - (X - 1) ^ 2 * hfg_eq
  -- Reduce `hcomb` mod `p`: `0 = q * Ū` implies `Ū = 0`, so `U = C p * W`.
  have hCp0 : (C (p : ℤ)).map (𝒩               (ZMod p)) = 0 := by
    rw [𝓉               ]; simp
  have hCr : (C (r : ℤ)).map (𝒩               (ZMod p)) = C (r : ZMod p) := by
    rw [𝓉               ]; simp
  have hU_map : U.map (𝒩               (ZMod p)) = 0 := by
    have h0 := congrArg (𝔈              (𝒩               (ZMod p))) hcomb
    rw [𝒬                 , 𝒬                 , 𝓍                 , 𝒬                 ,
      𝒬                 , 𝓌                 , hCp0, hq₁_map, zero_mul, zero_pow (by omega : 2 ≠ 0),
      zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hq_irr.ne_zero
  obtain ⟨W, hW⟩ := exists_sub_eq_C_mul_of_map_eq p U 0 (by simpa using hU_map)
  rw [sub_zero] at hW
  rw [hW] at hcomb
  have hcancel : C (r : ℤ) * (X - 1) = q₁ * W + C (p : ℤ) * V := by
    apply mul_left_cancel₀ (show C (p : ℤ) ≠ 0 by simp [hp.ne_zero])
    linear_combination hcomb
  have hfin := congrArg (𝔈              (𝒩               (ZMod p))) hcancel
  rw [𝒬                 , 𝓘                 , 𝓥               , 𝕗                 ,
    𝓍                 , 𝒬                 , 𝒬                 , hCr, hCp0, hq₁_map,
    zero_mul, add_zero] at hfin
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h0; exact hpr ((𝓛                        r p).mp h0)
  apply hq_ne
  refine ⟨C (r : ZMod p)⁻¹ * W.map (𝒩               (ZMod p)), ?_⟩
  calc (X - 1 : (ZMod p)[X])
      = C (r : ZMod p)⁻¹ * (C (r : ZMod p) * (X - 1)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr0, map_one, one_mul]
    _ = C (r : ZMod p)⁻¹ * (q * W.map (𝒩               (ZMod p))) := by rw [hfin]
    _ = q * (C (r : ZMod p)⁻¹ * W.map (𝒩               (ZMod p))) := by ring

/-- Helper: coprimality in `(ZMod p)[X]` via irreducible common divisors. -/
lemma isCoprime_of_irred_dvd {p : ℕ} [Fact p.Prime] {a b : (ZMod p)[X]}
    (ha : a ≠ 0) (h : ∀ q : (ZMod p)[X], Irreducible q → q ∣ a → q ∣ b → False) :
    IsCoprime a b := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h0 => ha h0.1) fun d hdu hd0 hda hdb => ?_
  obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0
  exact h q hq_irr (hqd.trans hda) (hqd.trans hdb)

/-- In a UFD `(ZMod p)[X]`, if `u * v = w ^ p` with `IsCoprime u v` and `u` monic, then
`u = H ^ p` for some `H`. -/
lemma eq_pow_of_mul_eq_pow_of_isCoprime {p : ℕ} [Fact p.Prime]
    (u v w : (ZMod p)[X]) (hu : u.Monic) (hcop : IsCoprime u v) (hmul : u * v = w ^ p) :
    ∃ H : (ZMod p)[X], u = H ^ p := by
  have hgcd_unit : IsUnit (gcd u v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact isUnit_of_dvd_one
      (hab ▸ dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left u v) a)
        (dvd_mul_of_dvd_right (gcd_dvd_right u v) b))
  have hassoc : ∃ H₀ : (ZMod p)[X], Associated (H₀ ^ p) u :=
    exists_associated_pow_of_mul_eq_pow hgcd_unit hmul
  obtain ⟨H₀, hH₀⟩ := hassoc
  obtain ⟨c, hc⟩ := hH₀
  -- Since `u` is monic, `c` is a nonzero constant in `ZMod p`, and in `ZMod p`, `c = c^p`!
  have hc_deg : (c : (ZMod p)[X]).natDegree = 0 := 𝔍                                      c.isUnit
  let c0 : ZMod p := (c : (ZMod p)[X]).coeff 0
  have hc_eq : (c : (ZMod p)[X]) = C c0 := ą                                    hc_deg
  refine ⟨C c0 * H₀, ?_⟩
  rw [mul_pow, ← map_pow, 𝖁            , ← hc_eq, mul_comm, hc]

/-- For every prime `p ∣ m` (with `Squarefree m`), either `f mod p` is a `p`-th power or
`g mod p` is a `p`-th power in `(ZMod p)[X]`. -/
lemma exists_map_eq_pow_prime (n p : ℕ) (hsq : Squarefree (n + 2)) (hp : p.Prime)
    (hpm : p ∣ n + 2) (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse) :
    (∃ H : (ZMod p)[X], f.map (𝒩               (ZMod p)) = H ^ p) ∨
      (∃ H : (ZMod p)[X], g.map (𝒩               (ZMod p)) = H ^ p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let m := n + 2
  have hpm' : p ∣ m := hpm
  obtain ⟨r, hr⟩ := hpm'
  have hpr : ¬ (p ∣ r) := by
    intro hdiv
    have hsq2 : p * p ∣ m := by
      obtain ⟨t, rfl⟩ := hdiv
      exact ⟨t, by rw [hr]; ring⟩
    exact hp.not_isUnit (hsq p hsq2)
  have hQ : (X - 1) ^ 2 * (f * g) = polyQ m := by
    rw [hfg]; exact X_sub_one_sq_mul_reverse_polyS n
  let fb := f.map (𝒩               (ZMod p))
  let gb := g.map (𝒩               (ZMod p))
  have hfb_mon : fb.Monic := hf.map _
  have hgb_mon : gb.Monic := hg.map _
  -- `(X - 1)^2 * fb * gb = (X^r - 1)^p` in `(ZMod p)[X]`
  have hmod_eq : (X - 1 : (ZMod p)[X]) ^ 2 * (fb * gb) = (X ^ r - 1 : (ZMod p)[X]) ^ p := by
    have h1 := congrArg (𝔈              (𝒩               (ZMod p))) hQ
    simp only [𝒬                 , 𝓌                 , 𝓘                 , 𝓥               ,
      𝕗                 ] at h1
    rw [h1]
    have hQm : (polyQ m).map (𝒩               (ZMod p)) = X ^ m - 1 := by
      unfold polyQ
      rw [𝓍                 , 𝓘                 , 𝒬                 , 𝓌                 ,
        𝓥               , 𝓉               , 𝓉               ]
      have hm0 : (m : ZMod p) = 0 := (𝓛                        m p).mpr ⟨r, hr⟩
      simp [hm0]
      ring
    rw [hQm, hr, mul_comm, pow_mul, sub_pow_char, one_pow]
  -- Write `X^r - 1 = (X - 1) * S` in `(ZMod p)[X]`.
  have hx1_dvd : (X - 1 : (ZMod p)[X]) ∣ (X ^ r - 1 : (ZMod p)[X]) := by
    simpa [one_pow] using sub_dvd_pow_sub_pow (X : (ZMod p)[X]) 1 r
  obtain ⟨S, hS⟩ := hx1_dvd
  -- `X - 1` does not divide `S` since `p ∤ r`.
  have hx1_ndvd_S : ¬ ((X - 1 : (ZMod p)[X]) ∣ S) := by
    intro hdiv
    have hder := congrArg 𝒳                     hS
    simp only [𝓳                        , 𝓱                          , ć                        ,
      sub_zero, 𝓴                        , 𝔷                      , one_mul] at hder
    have hev := congrArg (𝒯               (1 : ZMod p)) hder
    simp only [𝓰                  , 𝔛                , 𝕎                  , 𝔚                ,
      one_pow, mul_one, 𝕒                  , 𝔐                  , 𝕏                  ,
      sub_self, zero_mul, add_zero] at hev
    have hS1 : S.eval (1 : ZMod p) = 0 := by
      obtain ⟨T, hT⟩ := hdiv; rw [hT]; simp
    rw [hS1] at hev
    exact hpr ((𝓛                        r p).mp hev)
  have hcancel : fb * gb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * S ^ p := by
    apply mul_left_cancel₀ (show (X - 1 : (ZMod p)[X]) ^ 2 ≠ 0 from
      pow_ne_zero 2 (ď                          1))
    rw [hmod_eq, hS, mul_pow]
    have hp2 : 2 + (p - 2) = p := by have := hp.two_le; omega
    calc (X - 1 : (ZMod p)[X]) ^ p * S ^ p
        = (X - 1 : (ZMod p)[X]) ^ (2 + (p - 2)) * S ^ p := by rw [hp2]
      _ = (X - 1 : (ZMod p)[X]) ^ 2 * ((X - 1 : (ZMod p)[X]) ^ (p - 2) * S ^ p) := by
          rw [pow_add]; ring
  -- No irreducible divisor `q` of `S` divides both `fb` and `gb`
  have hno_S : ∀ q : (ZMod p)[X], Irreducible q → q ∣ S → ¬ (q ∣ fb ∧ q ∣ gb) := by
    intro q hq hqS
    apply not_dvd_both_mod_p m p r hp hr hpr f g hQ q hq (by rw [hS]; exact dvd_mul_of_dvd_right hqS _)
    intro hqx1
    have hass : Associated q (X - 1) :=
      hq.associated_of_dvd (𝔧                              1) hqx1
    exact hx1_ndvd_S (hass.symm.dvd.trans hqS)
  by_cases hp2 : p = 2
  · -- Case `p = 2`: `fb * gb = S ^ 2` and `IsCoprime fb gb`.
    subst hp2
    simp only [𝔯           , pow_zero, one_mul] at hcancel
    have hcop : IsCoprime fb gb := by
      refine isCoprime_of_irred_dvd hfb_mon.ne_zero fun q hq hqf hqg => ?_
      have hqS2 : q ∣ S ^ 2 := by rw [← hcancel]; exact dvd_mul_of_dvd_left hqf gb
      exact hno_S q hq (hq.prime.dvd_of_dvd_pow hqS2) ⟨hqf, hqg⟩
    left
    exact eq_pow_of_mul_eq_pow_of_isCoprime fb gb S hfb_mon hcop hcancel
  · -- Case `p` odd: `p^2 ∤ m * (m - 1) / 2 = f(1) * g(1)`, so `(X - 1)` cannot divide both `fb, gb`.
    have hp_odd : 3 ≤ p := by have := hp.two_le; omega
    have hnot_both_x1 : ¬ ((X - 1 : (ZMod p)[X]) ∣ fb ∧ (X - 1 : (ZMod p)[X]) ∣ gb) := by
      rintro ⟨hf1, hg1⟩
      have hpf : (p : ℤ) ∣ f.eval (1 : ℤ) := by
        have h0 : fb.eval (1 : ZMod p) = 0 := by obtain ⟨T, hT⟩ := hf1; rw [hT]; simp
        rw [show fb.eval (1 : ZMod p) = ((f.eval (1 : ℤ) : ℤ) : ZMod p) by
          simp [fb, 𝕐                  , Polynomial.eval₂_at_apply]] at h0
        exact (𝓇                                 _ _).mp h0
      have hpg : (p : ℤ) ∣ g.eval (1 : ℤ) := by
        have h0 : gb.eval (1 : ZMod p) = 0 := by obtain ⟨T, hT⟩ := hg1; rw [hT]; simp
        rw [show gb.eval (1 : ZMod p) = ((g.eval (1 : ℤ) : ℤ) : ZMod p) by
          simp [gb, 𝕐                  , Polynomial.eval₂_at_apply]] at h0
        exact (𝓇                                 _ _).mp h0
      have hp2_dvd : (p : ℤ) ^ 2 ∣ (2 * (f.eval (1 : ℤ) * g.eval (1 : ℤ))) := by
        rw [pow_two]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hpf hpg) 2
      have hfg1 : f.eval (1 : ℤ) * g.eval (1 : ℤ) = (OeisA217785.polyS n).eval (1 : ℤ) := by
        have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
          rw [coeff_polyS, if_pos (𝓑           _)]; simp
        rw [← 𝓰                  , hfg, (reverse_monic_props _ h0).2.2.2]
      rw [hfg1, two_mul_eval_one_polyS] at hp2_dvd
      have hp2_nat : p * p ∣ (n + 1) * (n + 2) := by
        rw [pow_two] at hp2_dvd
        exact_mod_cast hp2_dvd
      have hcop_n1 : 𝔡           p (n + 1) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have h1 : p ∣ 1 := (𝔰                 hdvd).mp ⟨r, hr⟩
        exact hp.one_lt.ne' (𝖏.mp           h1)
      have hpp_m : p * p ∣ m :=
        (hcop_n1.mul_left hcop_n1).dvd_of_dvd_mul_left hp2_nat
      exact hp.not_isUnit (hsq p hpp_m)
    have hx1_irr : Irreducible (X - 1 : (ZMod p)[X]) := 𝔧                              1
    -- Since `(X - 1)` divides `fb * gb` and cannot divide both, one of `fb, gb` is coprime to `X - 1`.
    have hx1_dvd_prod : (X - 1 : (ZMod p)[X]) ∣ fb * gb := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rcases hx1_irr.prime.dvd_or_dvd hx1_dvd_prod with hfx1 | hgx1
    · right
      have hgx1_not : ¬ ((X - 1 : (ZMod p)[X]) ∣ gb) := fun h => hnot_both_x1 ⟨hfx1, h⟩
      have hcop_x1 : IsCoprime gb ((X - 1 : (ZMod p)[X]) ^ (p - 2)) :=
        (hx1_irr.coprime_iff_not_dvd.mpr hgx1_not).pow_left.symm
      have hgb_dvd : gb ∣ S ^ p := hcop_x1.dvd_of_dvd_mul_left (by rw [← hcancel]; exact dvd_mul_left gb fb)
      obtain ⟨v, hv⟩ := hgb_dvd
      have hcop_gv : IsCoprime gb v := by
        refine isCoprime_of_irred_dvd hgb_mon.ne_zero fun q hq hqg hqv => ?_
        have hqS : q ∣ S := hq.prime.dvd_of_dvd_pow (by rw [hv]; exact dvd_mul_of_dvd_left hqg v)
        have hfb_eq : fb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * v := by
          apply mul_right_cancel₀ hgb_mon.ne_zero
          rw [hcancel, hv]; ring
        exact hno_S q hq hqS ⟨by rw [hfb_eq]; exact dvd_mul_of_dvd_right hqv _, hqg⟩
      exact eq_pow_of_mul_eq_pow_of_isCoprime gb v S hgb_mon hcop_gv hv.symm
    · left
      have hfx1_not : ¬ ((X - 1 : (ZMod p)[X]) ∣ fb) := fun h => hnot_both_x1 ⟨h, hgx1⟩
      have hcop_x1 : IsCoprime fb ((X - 1 : (ZMod p)[X]) ^ (p - 2)) :=
        (hx1_irr.coprime_iff_not_dvd.mpr hfx1_not).pow_left.symm
      have hfb_dvd : fb ∣ S ^ p := hcop_x1.dvd_of_dvd_mul_left (by rw [← hcancel]; exact dvd_mul_right fb gb)
      obtain ⟨v, hv⟩ := hfb_dvd
      have hcop_fv : IsCoprime fb v := by
        refine isCoprime_of_irred_dvd hfb_mon.ne_zero fun q hq hqf hqv => ?_
        have hqS : q ∣ S := hq.prime.dvd_of_dvd_pow (by rw [hv]; exact dvd_mul_of_dvd_left hqf v)
        have hgb_eq : gb = (X - 1 : (ZMod p)[X]) ^ (p - 2) * v := by
          apply mul_left_cancel₀ hfb_mon.ne_zero
          rw [hcancel, hv]; ring
        exact hno_S q hq hqS ⟨hqf, by rw [hgb_eq]; exact dvd_mul_of_dvd_right hqv _⟩
      exact eq_pow_of_mul_eq_pow_of_isCoprime fb v S hfb_mon hcop_fv hv.symm

/-- A squarefree natural number divides an integer iff every prime dividing it divides the integer. -/
lemma squarefree_int_dvd_of_prime_dvd (m : ℕ) (hsq : Squarefree m) (z : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℤ) ∣ z) : (m : ℤ) ∣ z := by
  induction m using 𝓦                       with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨r, rfl⟩ := hpm
      have hr_sq : Squarefree r := hsq.of_mul_right
      have hr0 : r ≠ 0 := hr_sq.ne_zero
      have hpr : ¬ (p ∣ r) := by
        intro hdiv
        obtain ⟨t, rfl⟩ := hdiv
        exact hp.not_isUnit (hsq p ⟨t, by ring⟩)
      have hcop : 𝔡           p r := hp.coprime_iff_not_dvd.mpr hpr
      have hpz : (p : ℤ) ∣ z := h p hp (dvd_mul_right p r)
      have hr_lt : r < p * r := by
        have := hp.one_lt
        have := 𝕶                  hr0
        nlinarith
      have hrz : (r : ℤ) ∣ z := ih r hr_lt
        hr_sq (fun q hq hqr => h q hq (dvd_mul_of_dvd_right hqr p))
      rw [𝖉           ]
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hpz hrz

/-- Main congruence theorem for squarefree `m = n + 2`:
1. `m ∣ d₁ * (d₁ + 2)`,
2. For all `0 ≤ k ≤ m - 2`, `(m : ℤ) ∣ (powerSum f k - d₁)`. -/
lemma squarefree_degree_and_powerSum (n : ℕ) (hn : 1 ≤ n) (hsq : Squarefree (n + 2))
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse) :
    (n + 2) ∣ f.natDegree * (f.natDegree + 2) ∧
      ∀ k : ℕ, k ≤ n → ((n + 2 : ℕ) : ℤ) ∣ (powerSum f k - (f.natDegree : ℤ)) := by
  let m := n + 2
  have hQ : (X - 1) ^ 2 * (f * g) = polyQ m := by
    rw [hfg]; exact X_sub_one_sq_mul_reverse_polyS n
  have hsum_deg : f.natDegree + g.natDegree = n := by
    have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
      rw [coeff_polyS, if_pos (𝓑           _)]; simp
    rw [← 𝔳                        hf.ne_zero hg.ne_zero, hfg,
      (reverse_monic_props _ h0).2.1, natDegree_polyS]
  have hprime : ∀ p : ℕ, p.Prime → p ∣ m →
      (p ∣ f.natDegree ∧ ∀ k, (p : ℤ) ∣ powerSum f k) ∨
      (p ∣ g.natDegree ∧ ∀ k, (p : ℤ) ∣ powerSum g k) := by
    intro p hp hpm
    rcases exists_map_eq_pow_prime n p hsq hp hpm f g hf hg hfg with ⟨H, hH⟩ | ⟨H, hH⟩
    · exact Or.inl (dvd_powerSum_of_map_eq_pow f hf p hp H hH)
    · exact Or.inr (dvd_powerSum_of_map_eq_pow g hg p hp H hH)
  have hdvd_deg : m ∣ f.natDegree * (f.natDegree + 2) := by
    have hint : (m : ℤ) ∣ ((f.natDegree * (f.natDegree + 2) : ℕ) : ℤ) := by
      refine squarefree_int_dvd_of_prime_dvd m hsq _ fun p hp hpm => ?_
      rcases hprime p hp hpm with ⟨hpf, _⟩ | ⟨hpg, _⟩
      · exact_mod_cast dvd_mul_of_dvd_left hpf (f.natDegree + 2)
      · have hpf2 : p ∣ (f.natDegree + 2) := by
          have : f.natDegree + 2 + g.natDegree = m := by omega
          exact (Nat.dvd_add_left hpg).mp (this ▸ hpm)
        exact_mod_cast dvd_mul_of_dvd_right hpf2 f.natDegree
    exact_mod_cast hint
  have hdvd_ps : ∀ k : ℕ, k ≤ n → (m : ℤ) ∣ (powerSum f k - (f.natDegree : ℤ)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [powerSum_zero]
    · refine squarefree_int_dvd_of_prime_dvd m hsq _ fun p hp hpm => ?_
      have hadd := powerSum_add_eq_neg_two m (by omega) f g hf hg hQ k (by omega) (by omega)
      rcases hprime p hp hpm with ⟨hpf, hpf_k⟩ | ⟨hpg, hpg_k⟩
      · exact dvd_sub (hpf_k k) (by exact_mod_cast hpf)
      · have h1 : powerSum f k - (f.natDegree : ℤ) =
            (g.natDegree : ℤ) - powerSum g k - (m : ℤ) := by omega
        rw [h1]
        exact dvd_sub (dvd_sub (by exact_mod_cast hpg) (hpg_k k)) (by exact_mod_cast hpm)
  exact ⟨hdvd_deg, hdvd_ps⟩

/- ### Section 4: Finite decision procedure for `6 ≤ m < 4200` -/

/-- Fast binary modular exponentiation (structurally recursive on `fuel` for fast kernel `decide`). -/
def powModGo (mod : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else if e % 2 == 0 then
      powModGo mod fuel ((b * b) % mod) (e / 2) acc
    else
      powModGo mod fuel ((b * b) % mod) (e / 2) ((acc * b) % mod)

def powMod (base exp mod : ℕ) : ℕ :=
  if mod ≤ 1 then 0
  else powModGo mod 16 (base % mod) exp 1

lemma powModGo_eq (mod fuel b e acc : ℕ) (hacc : acc < mod) (he : e < 2 ^ fuel) :
    powModGo mod fuel b e acc = (acc * b ^ e) % mod := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [powModGo, pow_zero, mul_one]
    exact (𝒪                hacc).symm
  | succ fuel ih =>
    unfold powModGo
    have hmod0 : 0 < mod := lt_of_le_of_lt (𝓑           acc) hacc
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact (𝒪                hacc).symm
    · have hbeq0 : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
      rw [hbeq0, if_neg 𝕵                 ]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      by_cases hev : e % 2 = 0
      · have hbeq2 : (e % 2 == 0) = true := beq_iff_eq.mpr hev
        rw [hbeq2, if_pos rfl, ih ((b * b) % mod) (e / 2) acc hacc hdiv_lt]
        have heq : 2 * (e / 2) = e := by omega
        calc (acc * ((b * b) % mod) ^ (e / 2)) % mod
            = (acc * (b * b) ^ (e / 2)) % mod := by
                rw [𝔾          , 𝔟          , 𝕭          , ← 𝔟          , ← 𝔾          ]
          _ = (acc * b ^ e) % mod := by rw [← pow_two, ← pow_mul, heq]
      · have hbeq2 : (e % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        rw [hbeq2, if_neg 𝕵                 ,
          ih ((b * b) % mod) (e / 2) ((acc * b) % mod) (𝔑          _ hmod0) hdiv_lt]
        have heq : 2 * (e / 2) + 1 = e := by omega
        calc ((acc * b) % mod * ((b * b) % mod) ^ (e / 2)) % mod
            = ((acc * b) * (b * b) ^ (e / 2)) % mod := by
                rw [𝔾          , 𝕭          , 𝔟          , 𝕭          , ← 𝔟          , ← 𝔾          ]
          _ = (acc * b ^ e) % mod := by
                rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ', heq]

lemma powMod_eq (base exp mod : ℕ) (hmod : 1 < mod) (hexp : exp < 65536) :
    powMod base exp mod = base ^ exp % mod := by
  unfold powMod
  rw [if_neg (by omega), powModGo_eq mod 16 (base % mod) exp 1 hmod (by omega), one_mul,
    ← 𝔟          ]

/-- Balanced binary-tree universal quantifier over `[start, start + count)` (depth ≤ 14,
zero `maxRecDepth` risk in kernel `decide`). -/
def allRangeGo (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, s, 1 => p s
  | 0, _, _ => false
  | d + 1, s, n =>
    let h := n / 2
    allRangeGo p d s h && allRangeGo p d (s + h) (n - h)

def allRange (start count : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeGo p 14 start count

lemma allRangeGo_eq_true (p : ℕ → Bool) (d start count : ℕ) (hc : count ≤ 2 ^ d) :
    allRangeGo p d start count = true ↔ ∀ i < count, p (start + i) = true := by
  induction d generalizing start count with
  | zero =>
    have hle1 : count ≤ 1 := by simpa using hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · simp [allRangeGo]
    · simp only [allRangeGo]
      constructor
      · intro h i hi
        have hi0 : i = 0 := by omega
        simpa [hi0] using h
      · intro h; simpa using h 0 (by omega)
  | succ d ih =>
    cases count with
    | zero => simp [allRangeGo]
    | succ c =>
      cases c with
      | zero =>
        change p start = true ↔ ∀ i < 1, p (start + i) = true
        constructor
        · intro h i hi
          have hi0 : i = 0 := by omega
          simpa [hi0] using h
        · intro h; simpa using h 0 (by omega)
      | succ c' =>
        let n := c' + 2
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
        have hh1 : n / 2 ≤ 2 ^ d := by omega
        have hh2 : n - n / 2 ≤ 2 ^ d := by omega
        change (allRangeGo p d start (n / 2) && allRangeGo p d (start + n / 2) (n - n / 2)) = true ↔
          ∀ i < n, p (start + i) = true
        rw [𝔉               , ih start (n / 2) hh1, ih (start + n / 2) (n - n / 2) hh2]
        constructor
        · rintro ⟨hL, hR⟩ i hi
          by_cases hil : i < n / 2
          · exact hL i hil
          · have := hR (i - n / 2) (by omega)
            rwa [show start + n / 2 + (i - n / 2) = start + i by omega] at this
        · intro h
          refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
          have := h (n / 2 + i) (by omega)
          rwa [show start + (n / 2 + i) = start + n / 2 + i by omega] at this

lemma allRange_eq_true (start count : ℕ) (p : ℕ → Bool) (hc : count ≤ 16384) :
    allRange start count p = true ↔ ∀ i < count, p (start + i) = true :=
  allRangeGo_eq_true p 14 start count (by omega)

/-- Zero-allocation existential quantifier over `[start, start + count)`. -/
def anyRange (start : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | k + 1, p => if p start then true else anyRange (start + 1) k p

lemma anyRange_eq_true (start count : ℕ) (p : ℕ → Bool) :
    anyRange start count p = true ↔ ∃ i < count, p (start + i) = true := by
  induction count generalizing start with
  | zero => simp [anyRange]
  | succ k ih =>
    unfold anyRange
    constructor
    · intro h
      cases hp : p start with
      | true => exact ⟨0, by omega, by simpa using hp⟩
      | false =>
        rw [hp] at h; simp only [𝓅                 , ↓reduceIte] at h
        obtain ⟨i', hi', hpi'⟩ := (ih (start + 1)).mp h
        exact ⟨i' + 1, by omega, by rwa [show start + (i' + 1) = start + 1 + i' by omega]⟩
    · rintro ⟨i, hi, hpi⟩
      cases hp : p start with
      | true => simp
      | false =>
        simp only [𝓅                 , ↓reduceIte]
        cases i with
        | zero => simp [hp] at hpi
        | succ i' =>
          exact (ih (start + 1)).mpr ⟨i', by omega, by rwa [show start + 1 + i' = start + (i' + 1) by omega]⟩

/-- Fast squarefree check for `m < 4200` via the 18 prime squares `< 4200`. -/
def isSqfSmall (m : ℕ) : Bool :=
  m % 4 != 0 && m % 9 != 0 && m % 25 != 0 && m % 49 != 0 &&
  m % 121 != 0 && m % 169 != 0 && m % 289 != 0 && m % 361 != 0 &&
  m % 529 != 0 && m % 841 != 0 && m % 961 != 0 && m % 1369 != 0 &&
  m % 1681 != 0 && m % 1849 != 0 && m % 2209 != 0 && m % 2809 != 0 &&
  m % 3481 != 0 && m % 3721 != 0

/-- Check if there exists `t ∈ [1..25]` (`t ≤ m`) witnessing impossibility of
`(m - 1)^d₁ < a^m < 2 * (m - 1)^(d₁ + 2)`. -/
def killedBySmallT (m a d₁ : ℕ) : Bool :=
  anyRange 1 25 fun t =>
    let q := (t * d₁) / m
    let r := (t * (d₁ + 2) + m - 1) / m
    decide (t ≤ m ∧ (a ^ t ≤ (m - 1) ^ q ∨ 2 * (m - 1) ^ r ≤ a ^ t))

lemma not_window_of_killedBySmallT (m a d₁ : ℕ) (hm : 6 ≤ m) (ha : 2 ≤ a)
    (hkill : killedBySmallT m a d₁ = true) :
    ¬ ((m - 1) ^ d₁ < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (d₁ + 2)) := by
  unfold killedBySmallT at hkill
  rw [anyRange_eq_true] at hkill
  obtain ⟨i, _, hi⟩ := hkill
  simp only [decide_eq_true_eq] at hi
  rintro ⟨hlo, hhi⟩
  let t := 1 + i
  have ht1 : 1 ≤ t := by omega
  let q := (t * d₁) / m
  let r := (t * (d₁ + 2) + m - 1) / m
  obtain ⟨htm, hle | hge⟩ := hi
  · have hqm : q * m ≤ t * d₁ := Nat.div_mul_le_self (t * d₁) m
    have h1 : ((m - 1) ^ q) ^ m ≤ ((m - 1) ^ d₁) ^ t := by
      rw [← pow_mul, ← pow_mul, mul_comm d₁ t]
      exact 𝔣                    (by omega) hqm
    have h2 : ((m - 1) ^ d₁) ^ t < (a ^ m) ^ t := 𝕱                   hlo (by omega)
    have h3 : (a ^ m) ^ t = (a ^ t) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h4 : (a ^ t) ^ m ≤ ((m - 1) ^ q) ^ m := 𝕲                   hle m
    have h12 : ((m - 1) ^ q) ^ m < (a ^ m) ^ t := lt_of_le_of_lt h1 h2
    rw [h3] at h12
    exact lt_irrefl _ (lt_of_lt_of_le h12 h4)
  · have hrm : t * (d₁ + 2) ≤ r * m := by
      have hdiv : m * r + (t * (d₁ + 2) + m - 1) % m = t * (d₁ + 2) + m - 1 :=
        Nat.div_add_mod (t * (d₁ + 2) + m - 1) m
      have hmod := 𝔑          (t * (d₁ + 2) + m - 1) (by omega : 0 < m)
      have : r * m = m * r := mul_comm r m
      omega
    have h1 : (a ^ t) ^ m = (a ^ m) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : (a ^ m) ^ t < (2 * (m - 1) ^ (d₁ + 2)) ^ t := 𝕱                   hhi (by omega)
    have h3 : (2 * (m - 1) ^ (d₁ + 2)) ^ t ≤ (2 * (m - 1) ^ r) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (d₁ + 2) t]
      exact 𝕍              (𝔣                    (by omega) htm)
        (𝔣                    (by omega) hrm)
    have h4 : (2 * (m - 1) ^ r) ^ m ≤ (a ^ t) ^ m := 𝕲                   hge m
    exact lt_irrefl _ (lt_of_lt_of_le (h1 ▸ h2) (h3.trans h4))

/-- Check a single factor pair `(a, b)` for fixed `m`. -/
def checkPair (m a b : ℕ) : Bool :=
  if a < 2 || b < 2 || Nat.gcd a b != 1 then true
  else if powMod a (m - 1) b != 1 || powMod b (m - 1) a != 1 then true
  else
    let am := powMod a m m
    let bm := powMod b m m
    if (am != 1 && am != m - 1) || (bm != 1 && bm != m - 1) then true
    else
      allRange 1 (m / 2) fun d₁ =>
        if (d₁ * (d₁ + 2)) % m != 0 then true
        else killedBySmallT m a d₁

/-- Check that for a fixed `m < 4200`, no valid `(a, b, d₁)` with `a * b = m - 1` and
`2 * d₁ ≤ m - 2` survives the congruences + `m ∣ d₁(d₁+2)` + window. -/
def checkSingleM (m : ℕ) : Bool :=
  if !isSqfSmall m then true
  else
    allRange 2 63 fun k =>
      if m - 1 < k * k || (m - 1) % k != 0 then true
      else
        let q := (m - 1) / k
        checkPair m k q && checkPair m q k

def checkRange (lo len : ℕ) : Bool :=
  allRange lo len checkSingleM

set_option maxHeartbeats 800000 in
lemma checkRange_0 : checkRange 6 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_1 : checkRange 271 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_2 : checkRange 536 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_3 : checkRange 801 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_4a : checkRange 1066 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_4b : checkRange 1199 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_5 : checkRange 1331 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_6a : checkRange 1596 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_6b : checkRange 1729 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_7 : checkRange 1861 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_8 : checkRange 2126 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_9a : checkRange 2391 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_9b : checkRange 2524 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_10 : checkRange 2656 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_11 : checkRange 2921 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_12a : checkRange 3186 133 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_12b : checkRange 3319 132 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_13 : checkRange 3451 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_14 : checkRange 3716 265 = true := by decide
set_option maxHeartbeats 800000 in
lemma checkRange_15 : checkRange 3981 219 = true := by decide

lemma small_m_impossible (m a b d₁ : ℕ) (hm6 : 6 ≤ m) (hm_lt : m < 4200)
    (hsq : Squarefree m) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = m - 1)
    (hcop : 𝔡           a b) (hmod_b : a ^ (m - 1) % b = 1) (hmod_a : b ^ (m - 1) % a = 1)
    (hmod_am : a ^ m % m = 1 ∨ a ^ m % m = m - 1)
    (hmod_bm : b ^ m % m = 1 ∨ b ^ m % m = m - 1)
    (hd1_lo : 1 ≤ d₁) (hd1_half : 2 * d₁ ≤ m - 2) (hdvd : m ∣ d₁ * (d₁ + 2))
    (hwin : (m - 1) ^ d₁ < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (d₁ + 2)) : False := by
  have hchk : checkSingleM m = true := by
    have hmem : ∀ lo len, len ≤ 16384 → checkRange lo len = true → lo ≤ m → m < lo + len →
        checkSingleM m = true := by
      intro lo len hlen hcr hlo hhi
      unfold checkRange at hcr
      rw [allRange_eq_true _ _ _ hlen] at hcr
      have := hcr (m - lo) (by omega)
      rwa [show lo + (m - lo) = m by omega] at this
    by_cases h0 : m < 271
    · exact hmem 6 265 (by omega) checkRange_0 hm6 (by omega)
    by_cases h1 : m < 536
    · exact hmem 271 265 (by omega) checkRange_1 (by omega) (by omega)
    by_cases h2 : m < 801
    · exact hmem 536 265 (by omega) checkRange_2 (by omega) (by omega)
    by_cases h3 : m < 1066
    · exact hmem 801 265 (by omega) checkRange_3 (by omega) (by omega)
    by_cases h4a : m < 1199
    · exact hmem 1066 133 (by omega) checkRange_4a (by omega) (by omega)
    by_cases h4b : m < 1331
    · exact hmem 1199 132 (by omega) checkRange_4b (by omega) (by omega)
    by_cases h5 : m < 1596
    · exact hmem 1331 265 (by omega) checkRange_5 (by omega) (by omega)
    by_cases h6a : m < 1729
    · exact hmem 1596 133 (by omega) checkRange_6a (by omega) (by omega)
    by_cases h6b : m < 1861
    · exact hmem 1729 132 (by omega) checkRange_6b (by omega) (by omega)
    by_cases h7 : m < 2126
    · exact hmem 1861 265 (by omega) checkRange_7 (by omega) (by omega)
    by_cases h8 : m < 2391
    · exact hmem 2126 265 (by omega) checkRange_8 (by omega) (by omega)
    by_cases h9a : m < 2524
    · exact hmem 2391 133 (by omega) checkRange_9a (by omega) (by omega)
    by_cases h9b : m < 2656
    · exact hmem 2524 132 (by omega) checkRange_9b (by omega) (by omega)
    by_cases h10 : m < 2921
    · exact hmem 2656 265 (by omega) checkRange_10 (by omega) (by omega)
    by_cases h11 : m < 3186
    · exact hmem 2921 265 (by omega) checkRange_11 (by omega) (by omega)
    by_cases h12a : m < 3319
    · exact hmem 3186 133 (by omega) checkRange_12a (by omega) (by omega)
    by_cases h12b : m < 3451
    · exact hmem 3319 132 (by omega) checkRange_12b (by omega) (by omega)
    by_cases h13 : m < 3716
    · exact hmem 3451 265 (by omega) checkRange_13 (by omega) (by omega)
    by_cases h14 : m < 3981
    · exact hmem 3716 265 (by omega) checkRange_14 (by omega) (by omega)
    · exact hmem 3981 219 (by omega) checkRange_15 (by omega) (by omega)
  have hsq_mod : ∀ d : ℕ, 2 ≤ d → (m % (d * d) != 0) = true := by
    intro d hd
    simp only [bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
    intro hdvd2
    have hu := hsq d hdvd2
    rw [Nat.isUnit_iff] at hu
    omega
  have hsq_b : isSqfSmall m = true := by
    unfold isSqfSmall
    simp only [𝔉               ]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hsq_mod 2 (by omega), hsq_mod 3 (by omega)⟩, hsq_mod 5 (by omega)⟩,
      hsq_mod 7 (by omega)⟩, hsq_mod 11 (by omega)⟩, hsq_mod 13 (by omega)⟩,
      hsq_mod 17 (by omega)⟩, hsq_mod 19 (by omega)⟩, hsq_mod 23 (by omega)⟩,
      hsq_mod 29 (by omega)⟩, hsq_mod 31 (by omega)⟩, hsq_mod 37 (by omega)⟩,
      hsq_mod 41 (by omega)⟩, hsq_mod 43 (by omega)⟩, hsq_mod 47 (by omega)⟩,
      hsq_mod 53 (by omega)⟩, hsq_mod 59 (by omega)⟩, hsq_mod 61 (by omega)⟩
  unfold checkSingleM at hchk
  rw [hsq_b] at hchk
  simp only [Bool.not_true, 𝓅                 , ↓reduceIte] at hchk
  rw [allRange_eq_true _ _ _ (by omega)] at hchk
  have hpair : checkPair m a b = true := by
    rcases le_total a b with hab_le | hba_le
    · have ha_sq : a * a ≤ m - 1 := by
        calc a * a ≤ a * b := Nat.mul_le_mul_left a hab_le
          _ = m - 1 := hab
      have ha65 : a < 65 := by
        by_contra hge; push Not at hge
        have : 65 * 65 ≤ a * a := 𝕍              hge hge
        omega
      have hk := hchk (a - 2) (by omega)
      have ha_eq : 2 + (a - 2) = a := by omega
      have hdiv_a : (m - 1) % a = 0 := 𝔓                      ⟨b, hab.symm⟩
      have hb_eq : (m - 1) / a = b := by rw [← hab, Nat.mul_div_cancel_left b (by omega)]
      have hcond : (decide (m - 1 < a * a) || ((m - 1) % a != 0)) = false := by
        simp [hdiv_a, show ¬ (m - 1 < a * a) by omega]
      simp only [ha_eq, hcond, 𝓅                 , ↓reduceIte, hb_eq, 𝔉               ] at hk
      exact hk.1
    · have hb_sq : b * b ≤ m - 1 := by
        calc b * b ≤ a * b := Nat.mul_le_mul_right b hba_le
          _ = m - 1 := hab
      have hb65 : b < 65 := by
        by_contra hge; push Not at hge
        have : 65 * 65 ≤ b * b := 𝕍              hge hge
        omega
      have hk := hchk (b - 2) (by omega)
      have hb_eq : 2 + (b - 2) = b := by omega
      have hdiv_b : (m - 1) % b = 0 := 𝔓                      ⟨a, by rw [mul_comm, hab]⟩
      have ha_eq : (m - 1) / b = a := by rw [← hab, Nat.mul_div_cancel a (by omega)]
      have hcond : (decide (m - 1 < b * b) || ((m - 1) % b != 0)) = false := by
        simp [hdiv_b, show ¬ (m - 1 < b * b) by omega]
      simp only [hb_eq, hcond, 𝓅                 , ↓reduceIte, ha_eq, 𝔉               ] at hk
      exact hk.2
  unfold checkPair at hpair
  have hgcd1 : Nat.gcd a b = 1 := 𝕓.mp                          hcop
  have hp1 : powMod a (m - 1) b = 1 := by rw [powMod_eq a (m - 1) b (by omega) (by omega), hmod_b]
  have hp2 : powMod b (m - 1) a = 1 := by rw [powMod_eq b (m - 1) a (by omega) (by omega), hmod_a]
  have hp3 : powMod a m m = 1 ∨ powMod a m m = m - 1 := by
    rw [powMod_eq a m m (by omega) (by omega)]; exact hmod_am
  have hp4 : powMod b m m = 1 ∨ powMod b m m = m - 1 := by
    rw [powMod_eq b m m (by omega) (by omega)]; exact hmod_bm
  have hcond1 : (decide (a < 2) || decide (b < 2) || (Nat.gcd a b != 1)) = false := by
    simp [hgcd1, show ¬ (a < 2) by omega, show ¬ (b < 2) by omega]
  have hcond2 : ((powMod a (m - 1) b != 1) || (powMod b (m - 1) a != 1)) = false := by
    simp [hp1, hp2]
  have hcond3 :
      (((powMod a m m != 1) && (powMod a m m != m - 1)) ||
       ((powMod b m m != 1) && (powMod b m m != m - 1))) = false := by
    rcases hp3 with h3 | h3 <;> rcases hp4 with h4 | h4 <;> simp [h3, h4]
  simp only [hcond1, hcond2, hcond3, 𝓅                 , ↓reduceIte] at hpair
  rw [allRange_eq_true _ _ _ (by omega)] at hpair
  have h2 := hpair (d₁ - 1) (by omega)
  have hd_eq : 1 + (d₁ - 1) = d₁ := by omega
  have hmod_d : (d₁ * (d₁ + 2)) % m = 0 := 𝔓                      hdvd
  simp only [hd_eq, hmod_d, bne_self_eq_false, 𝓅                 , ↓reduceIte] at h2
  exact not_window_of_killedBySmallT m a d₁ hm6 ha h2 hwin

/- ### Section 5: Root angular separation and weighted power-sum upper bound (`m ≥ 4200`) -/

/-- All complex roots of `(polyS n).reverse` are simple (`Nodup`). -/
lemma nodup_roots_reverse_polyS (n : ℕ) (hn : 1 ≤ n) :
    ((OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)).roots.Nodup := by
  let pC : ℂ[X] := (OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)
  have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
    rw [coeff_polyS, if_pos (𝓑           _)]; simp
  have hpC_mon : pC.Monic := (reverse_monic_props _ h0).1.map _
  rw [Ė                              ]
  intro r
  by_contra hgt
  push Not at hgt
  have h2 : 2 ≤ pC.rootMultiplicity r := by
    rwa [← Č                     ]
  have hdvd2 : (X - C r) ^ 2 ∣ pC :=
    (Ā                                  hpC_mon.ne_zero).mp h2
  have hQ_eq : (X - C (1 : ℂ)) ^ 2 * pC = (polyQ (n + 2)).map (algebraMap ℤ ℂ) := by
    have := congrArg (𝔈              (algebraMap ℤ ℂ)) (X_sub_one_sq_mul_reverse_polyS n)
    simpa [pC] using this
  have hQ_dvd2 : (X - C r) ^ 2 ∣ (polyQ (n + 2)).map (algebraMap ℤ ℂ) :=
    hQ_eq ▸ dvd_mul_of_dvd_right hdvd2 _
  obtain ⟨W, hW⟩ := hQ_dvd2
  have hder := congrArg 𝒳                     hW
  have hQ_der : 𝒳                     ((polyQ (n + 2)).map (algebraMap ℤ ℂ)) =
      C ((n + 2 : ℕ) : ℂ) * (X ^ (n + 1) - 1) := by
    have hQ_map : (polyQ (n + 2)).map (algebraMap ℤ ℂ) =
        X ^ (n + 2) - C ((n + 2 : ℕ) : ℂ) * X + C (((n + 2 : ℕ) : ℂ) - 1) := by
      unfold polyQ
      rw [𝓍                 , 𝓘                 , 𝒬                 , 𝓌                 ,
        𝓥               , 𝓉               , 𝓉               ]
      simp
    rw [hQ_map, Ĉ                        , 𝓳                        , 𝓱                          ,
      ĉ                            , 𝔸                      , add_zero,
      show n + 2 - 1 = n + 1 by omega]
    ring
  rw [hQ_der] at hder
  have hev := congrArg (𝒯               r) hder
  simp only [𝓰                  , 𝔛                , 𝔐                  , 𝕎                  ,
    𝔚                , 𝕏                  , 𝓴                        , Ć                        ,
    𝓳                        , 𝔷                      , 𝔸                      , sub_zero,
    mul_one, 𝕒                  , sub_self, show 2 - 1 = 1 by rfl, pow_one, mul_zero, zero_mul,
    add_zero, zero_pow (by omega : 2 ≠ 0)] at hev
  have hr_pow : r ^ (n + 1) = 1 := by
    have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    have h0' := (mul_eq_zero.mp hev).resolve_left hne
    linear_combination h0'
  have hr_norm : ‖r‖ ^ (n + 1) = 1 := by rw [← norm_pow, hr_pow, norm_one]
  have hr_mem : r ∈ pC.roots := Ĝ.mp                  (lt_trans Nat.zero_lt_one hgt)
  have hr0 : 𝒞                r (OeisA217785.polyS n).reverse = 0 := by
    have := (𝓢.mp                     hr_mem).2
    rw [𝓹.def                , 𝒰                             ] at this
    exact this
  have hgt1 : 1 < ‖r‖ := (root_props_of_reverse n r hr0).1
  have hpow_gt : 1 < ‖r‖ ^ (n + 1) := one_lt_pow₀ hgt1 (by omega)
  linarith

/-- Zero-calculus strict monotonicity of the root radius `ρ(θ)` for `θ ∈ (0, π)`. -/
lemma radius_strictMono_of_cos_gt (m : ℕ) (hm : 2 ≤ m) (c₁ c₂ ρ₁ ρ₂ : ℝ)
    (hc1 : c₁ < 1) (hc12 : c₂ < c₁) (hρ1 : 1 < ρ₁) (hρ2 : 1 < ρ₂)
    (heq1 : ρ₁ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₁ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₁ * c₁ +
      ((m - 1 : ℕ) : ℝ) ^ 2)
    (heq2 : ρ₂ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₂ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c₂ +
      ((m - 1 : ℕ) : ℝ) ^ 2) :
    ρ₁ < ρ₂ := by
  by_contra hle
  push Not at hle
  let h (x : ℝ) : ℝ :=
    x ^ (2 * m) - (m : ℝ) ^ 2 * x ^ 2 + 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * x * c₁ -
      ((m - 1 : ℕ) : ℝ) ^ 2
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hh1 : h 1 < 0 := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have : (1 : ℝ) ^ (2 * m) - (m : ℝ) ^ 2 * 1 ^ 2 +
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * 1 * c₁ - ((m - 1 : ℕ) : ℝ) ^ 2 =
        -2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c₁)) := by rw [hm_eq]; ring
    rw [this]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c₁) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith
  have hhρ1 : h ρ₁ = 0 := by dsimp [h]; linarith
  have hhρ2 : 0 < h ρ₂ := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    rw [show ρ₂ ^ (2 * m) - (m : ℝ) ^ 2 * ρ₂ ^ 2 +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c₁ - ((m - 1 : ℕ) : ℝ) ^ 2 =
      2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * (c₁ - c₂)) by linarith]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * (c₁ - c₂) :=
      mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)
    linarith
  -- Secant slope `q(x) = (h(x) - h(1)) / (x - 1)` is monotone on `[1, ∞)`.
  let q (x : ℝ) : ℝ :=
    (∑ k ∈ 𝒜            (2 * m), x ^ k) - (m : ℝ) ^ 2 * (x + 1) +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁
  have hfactor : ∀ x : ℝ, (x - 1) * q x = h x - h 1 := by
    intro x
    dsimp [q, h]
    have hgeom : (x - 1) * ∑ k ∈ 𝒜            (2 * m), x ^ k = x ^ (2 * m) - 1 := by
      have := geom_sum_mul x (2 * m)
      linear_combination this
    linear_combination hgeom
  have hq_mono : q ρ₂ ≤ q ρ₁ := by
    dsimp [q]
    have hdiff :
        ((∑ k ∈ 𝒜            (2 * m), ρ₁ ^ k) - (m : ℝ) ^ 2 * (ρ₁ + 1) +
          2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁) -
        ((∑ k ∈ 𝒜            (2 * m), ρ₂ ^ k) - (m : ℝ) ^ 2 * (ρ₂ + 1) +
          2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c₁) =
        (∑ k ∈ 𝒜            (2 * m), (ρ₁ ^ k - ρ₂ ^ k)) - (m : ℝ) ^ 2 * (ρ₁ - ρ₂) := by
      rw [𝓨                     ]; ring
    suffices hnn : 0 ≤ (∑ k ∈ 𝒜            (2 * m), (ρ₁ ^ k - ρ₂ ^ k)) - (m : ℝ) ^ 2 * (ρ₁ - ρ₂) by
      linarith
    have hterm : ∀ k : ℕ, (k : ℝ) * (ρ₁ - ρ₂) ≤ ρ₁ ^ k - ρ₂ ^ k := by
      intro k
      have hgeom : ρ₁ ^ k - ρ₂ ^ k = (ρ₁ - ρ₂) * ∑ j ∈ 𝒜            k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul ρ₁ ρ₂ k).symm
      rw [hgeom]
      have hsum_ge : (k : ℝ) ≤ ∑ j ∈ 𝒜            k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
        calc (k : ℝ) = ∑ _j ∈ 𝒜            k, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ 𝒜            k, ρ₁ ^ j * ρ₂ ^ (k - 1 - j) := by
              refine 𝒷                 fun j _ => ?_
              have h1 : (1 : ℝ) ≤ ρ₁ ^ j := one_le_pow₀ hρ1.le
              have h2 : (1 : ℝ) ≤ ρ₂ ^ (k - 1 - j) := one_le_pow₀ hρ2.le
              nlinarith
      nlinarith
    have hsum_lb : (∑ k ∈ 𝒜            (2 * m), ((k : ℝ) * (ρ₁ - ρ₂))) ≤
        ∑ k ∈ 𝒜            (2 * m), (ρ₁ ^ k - ρ₂ ^ k) :=
      𝒷                 fun k _ => hterm k
    have harith : (∑ k ∈ 𝒜            (2 * m), (k : ℝ)) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hnat : 2 * ∑ k ∈ 𝒜            (2 * m), k = (2 * m) * (2 * m - 1) := by
        have := 𝔹                           (2 * m)
        linarith
      have hcast : 2 * ∑ k ∈ 𝒜            (2 * m), (k : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
        have h1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [𝓃            (by omega)]; push_cast; ring
        have h2 : (2 * ∑ k ∈ 𝒜            (2 * m), k : ℕ) = (2 * m) * (2 * m - 1) := hnat
        have h3 : ((2 * ∑ k ∈ 𝒜            (2 * m), k : ℕ) : ℝ) =
            (((2 * m) * (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h3
        rw [h1] at h3
        exact h3
      linarith
    rw [← 𝕀             , harith] at hsum_lb
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmq : (m : ℝ) ^ 2 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
    have hmul : (m : ℝ) ^ 2 * (ρ₁ - ρ₂) ≤ (m : ℝ) * (2 * (m : ℝ) - 1) * (ρ₁ - ρ₂) :=
      mul_le_mul_of_nonneg_right hmq (by linarith)
    linarith
  have h1 := hfactor ρ₁
  have h2 := hfactor ρ₂
  rw [hhρ1, zero_sub] at h1
  have hq1_pos : 0 < q ρ₁ := by nlinarith
  have hbound : h ρ₂ - h 1 ≤ (ρ₂ - 1) * q ρ₁ := by nlinarith
  have hbound2 : (ρ₂ - 1) * q ρ₁ ≤ (ρ₁ - 1) * q ρ₁ := by nlinarith
  linarith

/-- Same-angle uniqueness: two roots with the same `arg ∈ (0, π)` have the same radius. -/
lemma radius_eq_of_cos_eq (m : ℕ) (hm : 2 ≤ m) (c ρ₁ ρ₂ : ℝ)
    (hc1 : c < 1) (hρ1 : 1 < ρ₁) (hρ2 : 1 < ρ₂)
    (heq1 : ρ₁ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₁ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₁ * c +
      ((m - 1 : ℕ) : ℝ) ^ 2)
    (heq2 : ρ₂ ^ (2 * m) = (m : ℝ) ^ 2 * ρ₂ ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ρ₂ * c +
      ((m - 1 : ℕ) : ℝ) ^ 2) :
    ρ₁ = ρ₂ := by
  by_contra hne
  -- Symmetrically assume ρ₂ < ρ₁ and use strict convexity of `q(x)` from above
  suffices hlt : ∀ x y : ℝ, 1 < y → y < x →
      x ^ (2 * m) = (m : ℝ) ^ 2 * x ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * x * c +
        ((m - 1 : ℕ) : ℝ) ^ 2 →
      y ^ (2 * m) = (m : ℝ) ^ 2 * y ^ 2 - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * y * c +
        ((m - 1 : ℕ) : ℝ) ^ 2 → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt ρ₂ ρ₁ hρ1 h heq2 heq1
    · exact hlt ρ₁ ρ₂ hρ2 h heq1 heq2
  intro x y hy hyx hx hy'
  let h (t : ℝ) : ℝ :=
    t ^ (2 * m) - (m : ℝ) ^ 2 * t ^ 2 + 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t * c -
      ((m - 1 : ℕ) : ℝ) ^ 2
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    exact_mod_cast this
  have hh1 : h 1 < 0 := by
    dsimp [h]
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have : (1 : ℝ) ^ (2 * m) - (m : ℝ) ^ 2 * 1 ^ 2 +
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * 1 * c - ((m - 1 : ℕ) : ℝ) ^ 2 =
        -2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c)) := by rw [hm_eq]; ring
    rw [this]
    have hpos : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (1 - c) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    linarith
  have hhx : h x = 0 := by dsimp [h]; linarith
  have hhy : h y = 0 := by dsimp [h]; linarith
  let q (t : ℝ) : ℝ :=
    (∑ k ∈ 𝒜            (2 * m), t ^ k) - (m : ℝ) ^ 2 * (t + 1) +
      2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * c
  have hfactor : ∀ t : ℝ, (t - 1) * q t = h t - h 1 := by
    intro t; dsimp [q, h]
    linear_combination geom_sum_mul t (2 * m)
  have hq_mono : q y ≤ q x := by
    dsimp [q]
    suffices hnn : 0 ≤ (∑ k ∈ 𝒜            (2 * m), (x ^ k - y ^ k)) - (m : ℝ) ^ 2 * (x - y) by
      rw [𝓨                     ] at hnn; linarith
    have hterm : ∀ k : ℕ, (k : ℝ) * (x - y) ≤ x ^ k - y ^ k := by
      intro k
      have hgeom : x ^ k - y ^ k = (x - y) * ∑ j ∈ 𝒜            k, x ^ j * y ^ (k - 1 - j) := by
        rw [mul_comm]; exact (geom_sum₂_mul x y k).symm
      rw [hgeom]
      have hsum_ge : (k : ℝ) ≤ ∑ j ∈ 𝒜            k, x ^ j * y ^ (k - 1 - j) := by
        calc (k : ℝ) = ∑ _j ∈ 𝒜            k, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ 𝒜            k, x ^ j * y ^ (k - 1 - j) :=
              𝒷                 fun j _ => by
                have h1 : (1 : ℝ) ≤ x ^ j := one_le_pow₀ (by linarith)
                have h2 : (1 : ℝ) ≤ y ^ (k - 1 - j) := one_le_pow₀ hy.le
                nlinarith
      nlinarith
    have hsum_lb := 𝒷                 fun k (_ : k ∈ 𝒜            (2 * m)) => hterm k
    have harith : (∑ k ∈ 𝒜            (2 * m), (k : ℝ)) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hnat : 2 * ∑ k ∈ 𝒜            (2 * m), k = (2 * m) * (2 * m - 1) := by
        linarith [𝔹                           (2 * m)]
      have h1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [𝓃            (by omega)]; push_cast; ring
      have h3 : ((2 * ∑ k ∈ 𝒜            (2 * m), k : ℕ) : ℝ) =
          (((2 * m) * (2 * m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at h3; rw [h1] at h3; linarith
    rw [← 𝕀             , harith] at hsum_lb
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmq : (m : ℝ) ^ 2 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
    have hmul : (m : ℝ) ^ 2 * (x - y) ≤ (m : ℝ) * (2 * (m : ℝ) - 1) * (x - y) :=
      mul_le_mul_of_nonneg_right hmq (by linarith)
    linarith
  have hx1 := hfactor x; rw [hhx, zero_sub] at hx1
  have hy1 := hfactor y; rw [hhy, zero_sub] at hy1
  have hqx_pos : 0 < q x := by nlinarith
  nlinarith

/-- The helper angle function `G_{m, R}(t) = π/2 - arctan((R cos t - (m - 1)) / (R sin t))`
has derivative strictly less than `m` on `(0, π)` whenever `R > m ≥ 2`. -/
lemma arctan_angle_deriv_lt (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hR : (m : ℝ) < R) :
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 - 𝓈           ((R * 𝒦        t - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        t))
    (∀ t : ℝ, 0 < t → t < Real.pi →
      ∃ d : ℝ, HasDerivAt G d t ∧ d < (m : ℝ)) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.pi → ContinuousOn G (Set.Icc 0 θ)) := by
  intro G
  have hRpos : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [𝓃            (by omega)]; simp
  have hderiv : ∀ t : ℝ, 0 < t → t < Real.pi →
      ∃ d : ℝ, HasDerivAt G d t ∧ d < (m : ℝ) := by
    intro t ht0 htpi
    have hsin : 0 < 𝒢        t := 𝓔                            ht0 htpi
    have hden_ne : R * 𝒢        t ≠ 0 := mul_ne_zero hRpos.ne' hsin.ne'
    let u : ℝ → ℝ := fun s => (R * 𝒦        s - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        s)
    have hnum_d : HasDerivAt (fun s => R * 𝒦        s - ((m - 1 : ℕ) : ℝ)) (-(R * 𝒢        t)) t := by
      have h1 := (Ŝ                   t).const_mul R
      simpa using h1.sub_const ((m - 1 : ℕ) : ℝ)
    have hden_d : HasDerivAt (fun s => R * 𝒢        s) (R * 𝒦        t) t :=
      (ś                   t).const_mul R
    have hu_d : HasDerivAt u
        ((-(R * 𝒢        t) * (R * 𝒢        t) -
          (R * 𝒦        t - ((m - 1 : ℕ) : ℝ)) * (R * 𝒦        t)) / (R * 𝒢        t) ^ 2) t :=
      hnum_d.div hden_d hden_ne
    have hnum_simp :
        -(R * 𝒢        t) * (R * 𝒢        t) -
          (R * 𝒦        t - ((m - 1 : ℕ) : ℝ)) * (R * 𝒦        t) =
        -(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) := by
      have hsc : 𝒢        t ^ 2 + 𝒦        t ^ 2 = 1 := 𝓬                      t
      linear_combination -R ^ 2 * hsc
    rw [hnum_simp] at hu_d
    have harc_d := (ŝ                      (u t)).comp t hu_d
    have hG_d : HasDerivAt (fun s => Real.pi / 2 - 𝓈           (u s))
        (-(1 / (1 + (u t) ^ 2) * (-(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) / (R * 𝒢        t) ^ 2))) t :=
      harc_d.const_sub (Real.pi / 2)
    have hev_eq : G =ᶠ[nhds t] fun s => Real.pi / 2 - 𝓈           (u s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs
      simp only [G, u, if_neg (ne_of_gt (Set.mem_Ioi.mp hs))]
    have hG_d' := hG_d.congr_of_eventuallyEq hev_eq
    have hden2 : (R * 𝒢        t) ^ 2 * (1 + (u t) ^ 2) =
        R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [u]
      have hsc : 𝒢        t ^ 2 + 𝒦        t ^ 2 = 1 := 𝓬                      t
      field_simp [hden_ne]
      linear_combination R ^ 2 * hsc
    have hD_pos : 0 < R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
      have hcos : 𝒦        t ≤ 1 := 𝕾               t
      have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
      have hcos_mul : 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t ≤ 2 * R * ((m - 1 : ℕ) : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * R * ((m - 1 : ℕ) : ℝ))
      have h1 : (R - ((m - 1 : ℕ) : ℝ)) ^ 2 ≤
          R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t + ((m - 1 : ℕ) : ℝ) ^ 2 := by
        linarith [show (R - ((m - 1 : ℕ) : ℝ)) ^ 2 =
          R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) ^ 2 by ring]
      have h2 : 0 < (R - ((m - 1 : ℕ) : ℝ)) ^ 2 := by
        apply sq_pos_of_pos; rw [hm1_eq]; linarith
      linarith
    have hd_eq :
        -(1 / (1 + (u t) ^ 2) * (-(R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) / (R * 𝒢        t) ^ 2)) =
        (R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) /
          (R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t + ((m - 1 : ℕ) : ℝ) ^ 2) := by
      rw [← hden2]
      have h1u : 1 + (u t) ^ 2 ≠ 0 := by positivity
      field_simp [hden_ne, h1u]
    refine ⟨_, hG_d', ?_⟩
    rw [hd_eq, div_lt_iff₀ hD_pos]
    have hcos : 𝒦        t ≤ 1 := 𝕾               t
    have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hfac : 0 < (R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ)) := by
      apply mul_pos (by linarith) (by rw [hm1_eq]; linarith)
    have hfac3 : 0 < ((m - 1 : ℕ) : ℝ) * ((R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ))) :=
      mul_pos (by linarith) hfac
    have hcos_mul : (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t ≤
        (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
        positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos hnn
    have hid :
        (m : ℝ) * (R ^ 2 - 2 * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t + ((m - 1 : ℕ) : ℝ) ^ 2) -
          (R ^ 2 - R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) =
        ((m - 1 : ℕ) : ℝ) * ((R - (m : ℝ)) * (R - ((m - 1 : ℕ) : ℝ))) +
          ((2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) -
            (2 * (m : ℝ) - 1) * R * ((m - 1 : ℕ) : ℝ) * 𝒦        t) := by
      rw [hm1_eq]; ring
    linarith
  have hcont : ∀ θ : ℝ, 0 < θ → θ < Real.pi → ContinuousOn G (Set.Icc 0 θ) := by
    intro θ hθ0 hθpi
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt, show G 0 = 0 by simp [G]]
      have hsin_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ), s ≠ 0 → 0 < R * 𝒢        s := by
        filter_upwards [self_mem_nhdsWithin] with s hs hs0
        exact mul_pos hRpos (𝓔                            (lt_of_le_of_ne hs.1 (Ne.symm hs0))
          (lt_of_le_of_lt hs.2 hθpi))
      -- Show `G s → 0` as `s → 0` within `[0, θ]`
      rw [Metric.tendsto_nhds]
      intro ε hε
      have htend_arc := Metric.tendsto_nhds.mp (Ņ.mono_right                         nhdsWithin_le_nhds) ε hε
      rw [𝕕                      ] at htend_arc
      obtain ⟨M, hM⟩ := htend_arc
      let M' : ℝ := max M 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      -- For `0 < s ≤ δ` small enough, `R * cos s - (m - 1) ≥ 1/2` and `R * sin s ≤ 1 / (2 * M')`.
      have hnum_tend : 𝕂              (fun s => R * 𝒦        s - ((m - 1 : ℕ) : ℝ))
          (nhdsWithin 0 (Set.Icc 0 θ)) (nhds (R - ((m - 1 : ℕ) : ℝ))) := by
        have hc : Continuous (fun s => R * 𝒦        s - ((m - 1 : ℕ) : ℝ)) :=
          (continuous_const.mul Real.continuous_cos).sub continuous_const
        have h0 : R * 𝒦        0 - ((m - 1 : ℕ) : ℝ) = R - ((m - 1 : ℕ) : ℝ) := by simp
        rw [← h0]
        exact hc.continuousWithinAt
      have hgap : (1 : ℝ) < R - ((m - 1 : ℕ) : ℝ) := by rw [hm1_eq]; linarith
      have hev_num : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ),
          (1 : ℝ) < R * 𝒦        s - ((m - 1 : ℕ) : ℝ) :=
        hnum_tend.eventually (Ioi_mem_nhds hgap)
      have hden_tend : 𝕂              (fun s => R * 𝒢        s)
          (nhdsWithin 0 (Set.Icc 0 θ)) (nhds 0) := by
        have hc : Continuous (fun s => R * 𝒢        s) := continuous_const.mul Real.continuous_sin
        have h1 : 𝕂              (fun s => R * 𝒢        s)
            (nhdsWithin 0 (Set.Icc 0 θ)) (nhds (R * 𝒢        0)) := hc.continuousWithinAt
        simpa only [𝕖            , mul_zero] using h1
      have hev_den : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Icc 0 θ),
          R * 𝒢        s < 1 / M' :=
        hden_tend.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hev_num, hev_den, hsin_pos] with s hnum hden hsp
      by_cases hs0 : s = 0
      · subst hs0; simp [G, hε]
      · have hs_pos : 0 < R * 𝒢        s := hsp hs0
        have hquot : M ≤ (R * 𝒦        s - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        s) := by
          have h1 : M' ≤ 1 / (R * 𝒢        s) := by
            rw [le_div_iff₀ hs_pos]
            have := (lt_div_iff₀ hM').mp hden
            linarith
          have h2 : 1 / (R * 𝒢        s) ≤ (R * 𝒦        s - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        s) :=
            div_le_div_of_nonneg_right hnum.le hs_pos.le
          exact le_trans (le_max_left M 1) (le_trans h1 h2)
        have hd := hM _ hquot
        simp only [G, if_neg hs0, 𝖇           , sub_zero]
        rw [𝖇           , abs_sub_comm] at hd
        exact hd
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < Real.pi := lt_of_le_of_lt ht.2 hθpi
      obtain ⟨d, hd, _⟩ := hderiv t ht_pos ht_lt
      exact hd.continuousAt.continuousWithinAt
  exact ⟨hderiv, hcont⟩

/-- Every upper-half-plane root `β` of `(polyS n).reverse` (`0 < β.arg < π`) lands in a unique
slot `k` with `1 ≤ k`, `2 * k + 1 < m`, and `2 * π * k / m < β.arg < (2 * k + 1) * π / m`. -/
lemma upper_root_slot (n : ℕ) (hn : 2 ≤ n) (β : ℂ)
    (hβ : 𝒞                β (OeisA217785.polyS n).reverse = 0)
    (hpos : 0 < β.arg) (hlt : β.arg < Real.pi) :
    let m := n + 2
    ∃ k : ℕ, 1 ≤ k ∧ 2 * k + 1 < m ∧
      (2 * (k : ℝ)) * Real.pi / (m : ℝ) < β.arg ∧
      β.arg < (2 * (k : ℝ) + 1) * Real.pi / (m : ℝ) ∧
      (m : ℝ) * β.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - 𝓈           (((m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖β‖ * 𝒢        β.arg)) := by
  intro m
  obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := 𝒻          
  have hθ := β.arg
  have hsin_pos : 0 < 𝒢        β.arg := 𝓔                            hpos hlt
  have hβ_polar : β = (‖β‖ : ℂ) * 𝒲           (β.arg * Complex.I) :=
    (𝓀                              β).symm
  have hβm_polar : β ^ m = ((‖β‖ ^ m : ℝ) : ℂ) * 𝒲           ((((m : ℝ) * β.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hβ_polar]
    rw [mul_pow, ← Ħ                  ]
    rw [𝔥                 , ġ                 , Ġ                     ]
    congr 2
    ring
  have hre_eq : ‖β‖ ^ m * 𝒦        ((m : ℝ) * β.arg) =
      (m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ) := by
    have hβre : β.re = ‖β‖ * 𝒦        β.arg := by
      have := 𝕴               (show β ≠ 0 by intro h0; rw [h0, norm_zero] at hρ1; linarith)
      rw [this, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (by intro h0; rw [h0, norm_zero] at hρ1; linarith))]
    have hQre := congrArg 𝕣          hQeq
    change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at hQre
    rw [hβm_polar] at hQre
    simp only [𝓷             , 𝓠                , 𝓾                , zero_mul, sub_zero,
      𝔵                          , 𝓵             , 𝓺                 , 𝓻                 ] at hQre
    rw [hβre] at hQre
    linarith
  have him_eq : ‖β‖ ^ m * 𝒢        ((m : ℝ) * β.arg) = (m : ℝ) * ‖β‖ * 𝒢        β.arg := by
    have hβim : β.im = ‖β‖ * 𝒢        β.arg := by
      have := 𝓲               β
      rw [this, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (by intro h0; rw [h0, norm_zero] at hρ1; linarith))]
    have hQim := congrArg ĥ          hQeq
    change (β ^ m).im = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).im at hQim
    rw [hβm_polar] at hQim
    simp only [𝔒             , 𝓠                , 𝓾                , zero_mul, add_zero,
      𝔶                          , 𝓶             , 𝓺                 , 𝓻                 ,
      sub_zero] at hQim
    rw [hβim] at hQim
    linarith
  have hsin_m_pos : 0 < 𝒢        ((m : ℝ) * β.arg) := by
    have h1 : 0 < ‖β‖ ^ m * 𝒢        ((m : ℝ) * β.arg) := by
      rw [him_eq]; positivity
    have h2 : 0 < ‖β‖ ^ m := by positivity
    nlinarith
  -- Let `k = ⌊m * β.arg / (2 * π)⌋.toNat`
  let kZ : ℤ := ⌊(m : ℝ) * β.arg / (2 * Real.pi)⌋
  have hkZ_nn : 0 ≤ kZ := Int.floor_nonneg.mpr (by positivity)
  let k : ℕ := kZ.toNat
  have hk_cast : (k : ℝ) = (kZ : ℝ) := by
    dsimp [k]; exact_mod_cast 𝔨                   hkZ_nn
  let α : ℝ := (m : ℝ) * β.arg - 2 * (k : ℝ) * Real.pi
  have hα_nn : 0 ≤ α := by
    have hfl := Int.floor_le ((m : ℝ) * β.arg / (2 * Real.pi))
    rw [← hk_cast, le_div_iff₀ (by positivity)] at hfl
    dsimp [α]; linarith
  have hα_lt2pi : α < 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one ((m : ℝ) * β.arg / (2 * Real.pi))
    rw [← hk_cast, div_lt_iff₀ (by positivity)] at hfl
    dsimp [α]; linarith
  have hsin_α : 𝒢        α = 𝒢        ((m : ℝ) * β.arg) := by
    have : (m : ℝ) * β.arg = α + (k : ℕ) * (2 * Real.pi) := by dsimp [α]; ring
    rw [this, ō                          ]
  have hcos_α : 𝒦        α = 𝒦        ((m : ℝ) * β.arg) := by
    have : (m : ℝ) * β.arg = α + (k : ℕ) * (2 * Real.pi) := by dsimp [α]; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hα_pos : 0 < α := by
    by_contra h0
    have hα0 : α = 0 := le_antisymm (not_lt.mp h0) hα_nn
    rw [hα0, 𝕖            ] at hsin_α
    linarith
  have hα_lt_pi : α < Real.pi := by
    by_contra hge
    push Not at hge
    have hnp : 𝒢        α ≤ 0 := by
      have : α - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have h1 : 0 ≤ 𝒢        (α - Real.pi) := 𝓜                                  this.1 this.2
      rw [ŋ              ] at h1
      linarith
    linarith
  -- Express `α` via `Real.arctan`
  have hα_arc : α = Real.pi / 2 - 𝓈           (((m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ)) /
      ((m : ℝ) * ‖β‖ * 𝒢        β.arg)) := by
    have hquot : ((m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ)) /
        ((m : ℝ) * ‖β‖ * 𝒢        β.arg) = 𝖐        (Real.pi / 2 - α) := by
      rw [← hre_eq, ← him_eq, ← hcos_α, ← hsin_α, 𝕚                      , 𝕛                      ,
        inv_div]
      have hρm : ‖β‖ ^ m ≠ 0 := by positivity
      field_simp [hρm]
    rw [hquot, 𝕿               (by linarith) (by linarith)]
    ring
  -- Rule out `k = 0` via MVT on `G_{m, m * ‖β‖}`
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hα_eq : α = (m : ℝ) * β.arg := by dsimp [α]; rw [hk0']; simp
    have hR : (m : ℝ) < (m : ℝ) * ‖β‖ := by nlinarith
    obtain ⟨hder, hcont⟩ := arctan_angle_deriv_lt m (by omega) ((m : ℝ) * ‖β‖) hR
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 -
        𝓈           (((m : ℝ) * ‖β‖ * 𝒦        t - ((m - 1 : ℕ) : ℝ)) / ((m : ℝ) * ‖β‖ * 𝒢        t))
    have hdiff : DifferentiableOn ℝ G (Set.Ioo 0 β.arg) := fun t ht =>
      (hder t ht.1 (lt_trans ht.2 hlt)).choose_spec.1.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t => if h : 0 < t ∧ t < Real.pi then (hder t h.1 h.2).choose else 0)
      hpos (hcont β.arg hpos hlt) (fun t ht => by
        have h' : 0 < t ∧ t < Real.pi := ⟨ht.1, lt_trans ht.2 hlt⟩
        simp only [dif_pos h']
        exact (hder t h'.1 h'.2).choose_spec.1)
    have hc' : 0 < c ∧ c < Real.pi := ⟨hc.1, lt_trans hc.2 hlt⟩
    simp only [dif_pos hc'] at hslope
    have hdlt := (hder c hc'.1 hc'.2).choose_spec.2
    have hG0 : G 0 = 0 := by simp [G]
    have hGβ : G β.arg = (m : ℝ) * β.arg := by
      simp only [G, if_neg hpos.ne', ← hα_arc, hα_eq]
    rw [hGβ, hG0, sub_zero, sub_zero, mul_div_cancel_right₀ _ hpos.ne'] at hslope
    linarith
  -- Rule out `2 * k + 1 ≥ m` using `α > β.arg`
  have hα_gt_θ : β.arg < α := by
    have hquot_lt : ((m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ)) /
        ((m : ℝ) * ‖β‖ * 𝒢        β.arg) < 𝖐        (Real.pi / 2 - β.arg) := by
      rw [𝕚                      , 𝕛                      , inv_div]
      have hden_pos : 0 < (m : ℝ) * ‖β‖ * 𝒢        β.arg := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have h1 : ((m : ℝ) * ‖β‖ * 𝒦        β.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖β‖ * 𝒢        β.arg) =
          𝒦        β.arg / 𝒢        β.arg - ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖β‖ * 𝒢        β.arg) := by
        field_simp [hsin_pos.ne', hden_pos.ne']
      rw [h1]
      have : 0 < ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖β‖ * 𝒢        β.arg) := by positivity
      linarith
    have harc_lt := 𝕞                      hquot_lt
    rw [𝕿               (by linarith) (by linarith)] at harc_lt
    rw [hα_arc]
    linarith
  have hk_ub : 2 * k + 1 < m := by
    by_contra hge
    push Not at hge
    have h2k_le : 2 * k < m := by
      have : (2 * (k : ℝ)) * Real.pi < (m : ℝ) * Real.pi := by
        have h1 : (2 * (k : ℝ)) * Real.pi < (m : ℝ) * β.arg := by dsimp [α] at hα_pos; linarith
        have h2 : (m : ℝ) * β.arg < (m : ℝ) * Real.pi := mul_lt_mul_of_pos_left hlt hm_pos
        linarith
      have h2' : (2 * (k : ℝ)) < (m : ℝ) := lt_of_mul_lt_mul_right this hpi_pos.le
      exact_mod_cast h2'
    have h2k_eq : 2 * k + 1 = m := by omega
    have hcast : (2 * (k : ℝ)) = (m : ℝ) - 1 := by
      have : (2 * k + 1 : ℝ) = (m : ℝ) := by exact_mod_cast h2k_eq
      linarith
    have hα_eq : α = Real.pi - (m : ℝ) * (Real.pi - β.arg) := by
      dsimp [α]; rw [hcast]; ring
    have hm3 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    nlinarith
  refine ⟨k, hk_ge1, hk_ub, ?_, ?_, hα_arc⟩
  · rw [div_lt_iff₀ hm_pos]; dsimp [α] at hα_pos; linarith
  · rw [lt_div_iff₀ hm_pos]; dsimp [α] at hα_lt_pi; linarith

/-- Two upper-half-plane roots in the same slot `k` must be equal. -/
lemma upper_root_slot_inj (n : ℕ) (hn : 2 ≤ n) (β₁ β₂ : ℂ)
    (hβ₁ : 𝒞                β₁ (OeisA217785.polyS n).reverse = 0)
    (hβ₂ : 𝒞                β₂ (OeisA217785.polyS n).reverse = 0)
    (hpos₁ : 0 < β₁.arg) (hlt₁ : β₁.arg < Real.pi)
    (hpos₂ : 0 < β₂.arg) (hlt₂ : β₂.arg < Real.pi)
    (k : ℕ)
    (harc₁ : ((n + 2 : ℕ) : ℝ) * β₁.arg - 2 * (k : ℝ) * Real.pi =
      Real.pi / 2 - 𝓈           ((((n + 2 : ℕ) : ℝ) * ‖β₁‖ * 𝒦        β₁.arg - ((n + 1 : ℕ) : ℝ)) /
        (((n + 2 : ℕ) : ℝ) * ‖β₁‖ * 𝒢        β₁.arg)))
    (harc₂ : ((n + 2 : ℕ) : ℝ) * β₂.arg - 2 * (k : ℝ) * Real.pi =
      Real.pi / 2 - 𝓈           ((((n + 2 : ℕ) : ℝ) * ‖β₂‖ * 𝒦        β₂.arg - ((n + 1 : ℕ) : ℝ)) /
        (((n + 2 : ℕ) : ℝ) * ‖β₂‖ * 𝒢        β₂.arg))) :
    β₁ = β₂ := by
  let m := n + 2
  have hnorm_eq_poly : ∀ β : ℂ, 𝒞                β (OeisA217785.polyS n).reverse = 0 →
      ‖β‖ ^ (2 * m) = (m : ℝ) ^ 2 * ‖β‖ ^ 2 -
        2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ‖β‖ * 𝒦        β.arg + ((m - 1 : ℕ) : ℝ) ^ 2 := by
    intro β hβ
    obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
    have hβne : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hρ1; linarith
    have hβre : β.re = ‖β‖ * 𝒦        β.arg := by
      rw [𝕴               hβne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hβne)]
    have h1 : ‖β ^ m‖ ^ 2 = ‖(m : ℂ) * β - ((m - 1 : ℕ) : ℂ)‖ ^ 2 := by
      change β ^ m = (m : ℂ) * β - ((m - 1 : ℕ) : ℂ) at hQeq
      rw [hQeq]
    rw [norm_pow, ← pow_mul, mul_comm m 2] at h1
    rw [𝓐              , 𝓁                   ] at h1
    simp only [𝓵             , 𝓷             , 𝓺                 , 𝓻                 ,
      zero_mul, sub_zero, 𝓶             , 𝔒             , add_zero] at h1
    have hsq : β.re ^ 2 + β.im ^ 2 = ‖β‖ ^ 2 := by
      rw [𝓐              , 𝓁                   ]; ring
    rw [h1]
    linear_combination (m : ℝ) ^ 2 * hsq - 2 * (m : ℝ) * ((m - 1 : ℕ) : ℝ) * hβre
  -- First prove `β₁.arg = β₂.arg` by ruling out `β₁.arg < β₂.arg` (and symmetrically `β₂.arg < β₁.arg`)
  have hlt_imp : ∀ z₁ z₂ : ℂ,
      𝒞                z₁ (OeisA217785.polyS n).reverse = 0 →
      𝒞                z₂ (OeisA217785.polyS n).reverse = 0 →
      0 < z₁.arg → z₁.arg < z₂.arg → z₂.arg < Real.pi →
      ((m : ℝ) * z₁.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - 𝓈           (((m : ℝ) * ‖z₁‖ * 𝒦        z₁.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₁‖ * 𝒢        z₁.arg))) →
      ((m : ℝ) * z₂.arg - 2 * (k : ℝ) * Real.pi =
        Real.pi / 2 - 𝓈           (((m : ℝ) * ‖z₂‖ * 𝒦        z₂.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₂‖ * 𝒢        z₂.arg))) → False := by
    intro z₁ z₂ hz₁ hz₂ hp1 h12 hl2 ha1 ha2
    have hρ1 : 1 < ‖z₁‖ := (root_props_of_reverse n z₁ hz₁).1
    have hρ2 : 1 < ‖z₂‖ := (root_props_of_reverse n z₂ hz₂).1
    have hcos_lt : 𝒦        z₂.arg < 𝒦        z₁.arg :=
      𝔗                     ⟨hp1.le, (lt_trans h12 hl2).le⟩ ⟨(lt_trans hp1 h12).le, hl2.le⟩ h12
    have hcos1_lt : 𝒦        z₁.arg < 1 := by
      rw [← 𝖂            ]
      exact 𝔗                     ⟨le_rfl, 𝒻.le          ⟩ ⟨hp1.le, (lt_trans h12 hl2).le⟩ hp1
    have hρ_lt : ‖z₁‖ < ‖z₂‖ := radius_strictMono_of_cos_gt m (by omega)
      (𝒦        z₁.arg) (𝒦        z₂.arg) ‖z₁‖ ‖z₂‖ hcos1_lt hcos_lt hρ1 hρ2
      (hnorm_eq_poly z₁ hz₁) (hnorm_eq_poly z₂ hz₂)
    let R : ℝ := (m : ℝ) * ‖z₂‖
    have hm_pos' : (0 : ℝ) < (m : ℝ) := by positivity
    have hR : (m : ℝ) < R := by dsimp [R]; nlinarith
    obtain ⟨hder, hcont⟩ := arctan_angle_deriv_lt m (by omega) R hR
    let G : ℝ → ℝ := fun t =>
      if t = 0 then 0 else Real.pi / 2 -
        𝓈           ((R * 𝒦        t - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        t))
    have hcont12 : ContinuousOn G (Set.Icc z₁.arg z₂.arg) :=
      (hcont z₂.arg (lt_trans hp1 h12) hl2).mono (fun t ht => ⟨le_trans hp1.le ht.1, ht.2⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t => if h : 0 < t ∧ t < Real.pi then (hder t h.1 h.2).choose else 0)
      h12 hcont12 (fun t ht => by
        have h' : 0 < t ∧ t < Real.pi := ⟨lt_trans hp1 ht.1, lt_trans ht.2 hl2⟩
        simp only [dif_pos h']
        exact (hder t h'.1 h'.2).choose_spec.1)
    have hc' : 0 < c ∧ c < Real.pi := ⟨lt_trans hp1 hc.1, lt_trans hc.2 hl2⟩
    simp only [dif_pos hc'] at hslope
    have hdlt := (hder c hc'.1 hc'.2).choose_spec.2
    have hG_diff : G z₂.arg - G z₁.arg < (m : ℝ) * (z₂.arg - z₁.arg) := by
      have := (div_lt_iff₀ (sub_pos.mpr h12)).mp (hslope ▸ hdlt)
      linarith
    have hGz2 : G z₂.arg = (m : ℝ) * z₂.arg - 2 * (k : ℝ) * Real.pi := by
      simp only [G, if_neg (lt_trans hp1 h12).ne', R, ← ha2]
    have hGz1_lt : G z₁.arg < (m : ℝ) * z₁.arg - 2 * (k : ℝ) * Real.pi := by
      simp only [G, if_neg hp1.ne', ha1]
      have hsin1 : 0 < 𝒢        z₁.arg := 𝓔                            hp1 (lt_trans h12 hl2)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hq : ((m : ℝ) * ‖z₁‖ * 𝒦        z₁.arg - ((m - 1 : ℕ) : ℝ)) /
          ((m : ℝ) * ‖z₁‖ * 𝒢        z₁.arg) <
          (R * 𝒦        z₁.arg - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        z₁.arg) := by
        have h1 : ((m : ℝ) * ‖z₁‖ * 𝒦        z₁.arg - ((m - 1 : ℕ) : ℝ)) /
            ((m : ℝ) * ‖z₁‖ * 𝒢        z₁.arg) =
            𝒦        z₁.arg / 𝒢        z₁.arg - ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖z₁‖ * 𝒢        z₁.arg) := by
          field_simp [hsin1.ne', hm_pos.ne', (show ‖z₁‖ ≠ 0 by linarith)]
        have h2 : (R * 𝒦        z₁.arg - ((m - 1 : ℕ) : ℝ)) / (R * 𝒢        z₁.arg) =
            𝒦        z₁.arg / 𝒢        z₁.arg - ((m - 1 : ℕ) : ℝ) / (R * 𝒢        z₁.arg) := by
          field_simp [hsin1.ne', (show R ≠ 0 by linarith)]
        rw [h1, h2]
        have hdiv_lt : ((m - 1 : ℕ) : ℝ) / (R * 𝒢        z₁.arg) <
            ((m - 1 : ℕ) : ℝ) / ((m : ℝ) * ‖z₁‖ * 𝒢        z₁.arg) := by
          apply div_lt_div_of_pos_left hm1_pos (by positivity)
          dsimp [R]
          have : 0 < (m : ℝ) * 𝒢        z₁.arg := mul_pos hm_pos hsin1
          nlinarith
        linarith
      linarith [𝕞                      hq]
    linarith
  have harg_eq : β₁.arg = β₂.arg := by
    rcases lt_trichotomy β₁.arg β₂.arg with h | h | h
    · exact (hlt_imp β₁ β₂ hβ₁ hβ₂ hpos₁ h hlt₂ harc₁ harc₂).elim
    · exact h
    · exact (hlt_imp β₂ β₁ hβ₂ hβ₁ hpos₂ h hlt₁ harc₂ harc₁).elim
  have hcos1_lt : 𝒦        β₁.arg < 1 := by
    rw [← 𝖂            ]
    exact 𝔗                     ⟨le_rfl, 𝒻.le          ⟩ ⟨hpos₁.le, hlt₁.le⟩ hpos₁
  have hnorm_eq : ‖β₁‖ = ‖β₂‖ := radius_eq_of_cos_eq m (by omega) (𝒦        β₁.arg) ‖β₁‖ ‖β₂‖
    hcos1_lt (root_props_of_reverse n β₁ hβ₁).1 (root_props_of_reverse n β₂ hβ₂).1
    (hnorm_eq_poly β₁ hβ₁) (harg_eq ▸ hnorm_eq_poly β₂ hβ₂)
  rw [← 𝓀                              β₁, ← 𝓀                              β₂, hnorm_eq, harg_eq]

/-- At most one real root of `(polyS n).reverse` exists (and it must be `< -1`, with `m` odd). -/
lemma real_root_unique (n : ℕ) (hn : 2 ≤ n) (β₁ β₂ : ℂ)
    (hβ₁ : 𝒞                β₁ (OeisA217785.polyS n).reverse = 0)
    (hβ₂ : 𝒞                β₂ (OeisA217785.polyS n).reverse = 0)
    (him₁ : β₁.im = 0) (him₂ : β₂.im = 0) :
    β₁ = β₂ ∧ β₁.arg = Real.pi ∧ (n + 2) % 2 = 1 := by
  let m := n + 2
  have hneg : ∀ β : ℂ, 𝒞                β (OeisA217785.polyS n).reverse = 0 → β.im = 0 →
      β.re < -1 ∧ β.arg = Real.pi ∧ m % 2 = 1 := by
    intro β hβ him
    obtain ⟨hρ1, hQeq, _⟩ := root_props_of_reverse n β hβ
    have hβ_eq : β = (β.re : ℂ) := 𝕙           rfl (by simp [him])
    have hnorm : |β.re| = ‖β‖ := by
      conv_rhs => rw [hβ_eq]
      rw [𝔩                , Ŕ               ]
    have hlt0 : β.re < 0 := by
      by_contra hge
      push Not at hge
      have hpos : 0 < β.re := by
        have : 1 < |β.re| := hnorm.symm ▸ hρ1
        rw [abs_of_nonneg hge] at this; linarith
      have hinv := pow_mul_aeval_inv_eq_aeval_reverse (OeisA217785.polyS n) β.re hpos.ne'
      have hrev0 : 𝒞                β.re (OeisA217785.polyS n).reverse = 0 := by
        have : ((𝒞                β.re (OeisA217785.polyS n).reverse : ℝ) : ℂ) =
            𝒞                β (OeisA217785.polyS n).reverse := by
          rw [hβ_eq, 𝒴                   , 𝒴                   ,
            Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          push_cast
          rfl
        rw [hβ] at this
        exact Ģ.mp                      this
      rw [hrev0] at hinv
      have hs0 : 𝒞                β.re⁻¹ (OeisA217785.polyS n) = 0 :=
        (mul_eq_zero.mp hinv).resolve_left (pow_ne_zero _ hpos.ne')
      linarith [one_le_aeval_real_polyS n β.re⁻¹ (inv_nonneg.mpr hpos.le)]
    have hlt_m1 : β.re < -1 := by
      rw [abs_of_neg hlt0] at hnorm; linarith
    have harg : β.arg = Real.pi := by
      rw [hβ_eq, ĩ                         hlt0]
    have hQre : β.re ^ m = (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) := by
      have h := congrArg 𝕣          hQeq
      change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at h
      rw [hβ_eq] at h
      simpa [← 𝔥                 ] using h
    have hodd : m % 2 = 1 := by
      by_contra hne
      have hev : Even m := 𝖈.mpr            (by omega)
      have hpow_pos : 0 < β.re ^ m := by
        obtain ⟨t, ht⟩ := hev
        rw [ht, ← two_mul, pow_mul]
        have hsq_pos : 0 < β.re ^ 2 := sq_pos_of_neg hlt0
        positivity
      have hrhs_neg : (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) < 0 := by
        have hm1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
        nlinarith
      linarith
    exact ⟨hlt_m1, harg, hodd⟩
  obtain ⟨hre₁, harg₁, hodd⟩ := hneg β₁ hβ₁ him₁
  obtain ⟨hre₂, _, _⟩ := hneg β₂ hβ₂ him₂
  have hQre : ∀ β : ℂ, 𝒞                β (OeisA217785.polyS n).reverse = 0 → β.im = 0 →
      β.re ^ m - (m : ℝ) * β.re + ((m - 1 : ℕ) : ℝ) = 0 := by
    intro β hβ him
    have hQeq := (root_props_of_reverse n β hβ).2.1
    have hβ_eq : β = (β.re : ℂ) := 𝕙           rfl (by simp [him])
    have h := congrArg 𝕣          hQeq
    change (β ^ m).re = ((m : ℂ) * β - ((m - 1 : ℕ) : ℂ)).re at h
    rw [hβ_eq] at h
    have h' : β.re ^ m = (m : ℝ) * β.re - ((m - 1 : ℕ) : ℝ) := by
      simpa [← 𝔥                 ] using h
    linarith
  have hre_eq : β₁.re = β₂.re := by
    by_contra hne
    -- For `m` odd, `x ↦ x^m - m x` is strictly increasing on `(-∞, -1)` since `x^m - y^m = (x - y) ∑ x^j y^{m-1-j}`
    -- and every term `x^j y^{m-1-j} > 1` (since `m - 1` is even and `x, y < -1` -> Wait: signs alternate!).
    -- Use `HasDerivAt`: derivative of `x^m - m x` is `m (x^(m-1) - 1) > 0` for `x < -1` (`m - 1` even)!
    have hev_m1 : Even (m - 1) := 𝖈.mpr            (by omega)
    let F : ℝ → ℝ := fun x => x ^ m - (m : ℝ) * x + ((m - 1 : ℕ) : ℝ)
    have hF1 : F β₁.re = 0 := hQre β₁ hβ₁ him₁
    have hF2 : F β₂.re = 0 := hQre β₂ hβ₂ him₂
    have hmono : ∀ a b : ℝ, a < b → b < -1 → F a = 0 → F b = 0 → False := by
      intro a b hab hb ha0 hb0
      have hcont : ContinuousOn F (Set.Icc a b) := by
        dsimp [F]; fun_prop
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
        (fun x => (m : ℝ) * x ^ (m - 1) - (m : ℝ)) hab hcont (fun x _ => by
          dsimp [F]
          have h1 : HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
            hasDerivAt_pow m x
          have h2 : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) x := by
            simpa using (hasDerivAt_id x).const_mul (m : ℝ)
          exact (h1.sub h2).add_const _)
      rw [hb0, ha0, sub_self, zero_div] at hslope
      have hc1 : c < -1 := lt_trans hc.2 hb
      have hpow_gt : 1 < c ^ (m - 1) := by
        obtain ⟨t, ht⟩ := hev_m1
        have ht_pos : 1 ≤ t := by omega
        rw [ht, ← two_mul, pow_mul]
        have hsq : 1 < c ^ 2 := by nlinarith
        exact one_lt_pow₀ hsq (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      nlinarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact hmono β₁.re β₂.re h hre₂ hF1 hF2
    · exact hmono β₂.re β₁.re h hre₁ hF2 hF1
  exact ⟨𝕙           hre_eq (by rw [him₁, him₂]), harg₁, hodd⟩

/-- Circular distance on `Fin m`. -/
def circDist (m : ℕ) (a b : Fin m) : ℕ :=
  min ((a.val + m - b.val) % m) ((b.val + m - a.val) % m)

lemma circDist_pos_of_ne (m : ℕ) (a b : Fin m) (hne : a ≠ b) : 1 ≤ circDist m a b := by
  unfold circDist
  have h1 : (a.val + m - b.val) % m ≠ 0 := by
    intro h0
    have hdvd := 𝕤                      h0
    have hlt : a.val + m - b.val < 2 * m := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have : 0 < a.val + m - b.val := by omega
      nlinarith
    subst hq1
    exact hne (Fin.ext (by omega))
  have h2 : (b.val + m - a.val) % m ≠ 0 := by
    intro h0
    have hdvd := 𝕤                      h0
    have hlt : b.val + m - a.val < 2 * m := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have : 0 < b.val + m - a.val := by omega
      nlinarith
    subst hq1
    exact hne (Fin.ext (by omega))
  omega

lemma circDist_le_half (m : ℕ) (a b : Fin m) : circDist m a b ≤ m / 2 := by
  unfold circDist
  by_cases hab : a.val ≤ b.val
  · have h1 : (b.val + m - a.val) % m = b.val - a.val := by
      have : b.val + m - a.val = (b.val - a.val) + m := by omega
      rw [this, 𝒹                , 𝒪                (by omega)]
    have h2 : (a.val + m - b.val) % m = if a.val = b.val then 0 else m - (b.val - a.val) := by
      split_ifs with heq
      · rw [heq]; simp
      · rw [𝒪                (by omega)]; omega
    rw [h1, h2]
    split_ifs <;> omega
  · have h1 : (a.val + m - b.val) % m = a.val - b.val := by
      have : a.val + m - b.val = (a.val - b.val) + m := by omega
      rw [this, 𝒹                , 𝒪                (by omega)]
    have h2 : (b.val + m - a.val) % m = m - (a.val - b.val) := by
      rw [𝒪                (by omega)]; omega
    rw [h1, h2]; omega

lemma card_circDist_eq_le_two (m : ℕ) (a : Fin m) (t : ℕ) (ht : 1 ≤ t) :
    ((𝓎           : Finset (Fin m)).filter fun b => circDist m a b = t).card ≤ 2 := by
  have hm : 0 < m := a.pos
  let b₁ : Fin m := ⟨(a.val + t) % m, 𝔑          _ hm⟩
  let b₂ : Fin m := ⟨(a.val + m - t % m) % m, 𝔑          _ hm⟩
  have hsub : ((𝓎           : Finset (Fin m)).filter fun b => circDist m a b = t) ⊆ {b₁, b₂} := by
    intro b hb
    rw [𝕯                ] at hb
    rw [ļ                , Ļ                   ]
    have hcd := hb.2
    unfold circDist at hcd
    rcases min_cases ((a.val + m - b.val) % m) ((b.val + m - a.val) % m) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · right
      rw [hmin] at hcd
      apply Fin.ext
      dsimp [b₂]
      have ht_lt : t < m := hcd ▸ 𝔑          _ hm
      rw [𝒪                ht_lt]
      by_cases hab : b.val ≤ a.val
      · have : (a.val + m - b.val) % m = a.val - b.val := by
          rw [show a.val + m - b.val = (a.val - b.val) + m by omega, 𝒹                ,
            𝒪                (by omega)]
        rw [this] at hcd
        have : a.val + m - t = b.val + m := by omega
        rw [this, 𝒹                , 𝒪                b.isLt]
      · have : (a.val + m - b.val) % m = a.val + m - b.val := 𝒪                (by omega)
        rw [this] at hcd
        have : a.val + m - t = b.val := by omega
        rw [this, 𝒪                b.isLt]
    · left
      rw [hmin] at hcd
      apply Fin.ext
      dsimp [b₁]
      have ht_lt : t < m := hcd ▸ 𝔑          _ hm
      by_cases hab : a.val ≤ b.val
      · have : (b.val + m - a.val) % m = b.val - a.val := by
          rw [show b.val + m - a.val = (b.val - a.val) + m by omega, 𝒹                ,
            𝒪                (by omega)]
        rw [this] at hcd
        have : a.val + t = b.val := by omega
        rw [this, 𝒪                b.isLt]
      · have : (b.val + m - a.val) % m = b.val + m - a.val := 𝒪                (by omega)
        rw [this] at hcd
        have : a.val + t = b.val + m := by omega
        rw [this, 𝒹                , 𝒪                b.isLt]
  exact (𝕧                   hsub).trans Ł                 

/-- Elementary chord-length lower bound: for `0 < u` and `φ ∈ [-π, π]`,
`2 * sqrt u * |φ| / π ≤ ‖1 - u * exp (φ * I)‖`. -/
lemma norm_one_sub_mul_exp_ge (u φ : ℝ) (hu : 0 ≤ u) (hφ : |φ| ≤ Real.pi) :
    2 * 𝔞         u * |φ| / Real.pi ≤ ‖(1 : ℂ) - (u : ℂ) * 𝒲           ((φ : ℂ) * Complex.I)‖ := by
  have hpi : 0 < Real.pi := 𝒻          
  have hhalf : |φ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hsin_lb : 2 / Real.pi * |φ / 2| ≤ 𝒢        |φ / 2| :=
    ŕ               (abs_nonneg _) hhalf
  have hsin_abs : |𝒢        (φ / 2)| = 𝒢        |φ / 2| := by
    rcases le_or_gt 0 (φ / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (𝓜                                  h (by linarith [abs_of_nonneg h ▸ hhalf]))]
    · have hsin_nn : 0 ≤ 𝒢        (-(φ / 2)) :=
        𝓜                                  (by linarith) (by linarith [abs_of_neg h ▸ hhalf])
      rw [abs_of_neg h, ← abs_neg (𝒢        (φ / 2)), ← Ō           , abs_of_nonneg hsin_nn]
  have hsq : (2 * 𝔞         u * |φ| / Real.pi) ^ 2 ≤
      ‖(1 : ℂ) - (u : ℂ) * 𝒲           ((φ : ℂ) * Complex.I)‖ ^ 2 := by
    have hnorm2 : ‖(1 : ℂ) - (u : ℂ) * 𝒲           ((φ : ℂ) * Complex.I)‖ ^ 2 =
        (1 - u) ^ 2 + 4 * u * 𝒢        (φ / 2) ^ 2 := by
      rw [𝓐              , 𝓁                   ]
      simp only [𝓵             , 𝕹             , 𝓷             , 𝓠                ,
        𝓾                , zero_mul, sub_zero, 𝔵                          ,
        𝓶             , 𝕺             , 𝔒             , 𝔶                          , add_zero]
      have hsc : 𝒢        φ ^ 2 + 𝒦        φ ^ 2 = 1 := 𝓬                      φ
      have hcos2 : 𝒦        φ = 1 - 2 * 𝒢        (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at this
        have hsc2 := 𝓬                      (φ / 2)
        linarith
      linear_combination u ^ 2 * hsc - 2 * u * hcos2
    rw [hnorm2]
    have h1 : (|φ| / Real.pi) ^ 2 ≤ 𝒢        (φ / 2) ^ 2 := by
      have h2 : |φ| / Real.pi = 2 / Real.pi * |φ / 2| := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
      rw [h2, ← sq_abs (𝒢        (φ / 2)), hsin_abs]
      have hnn1 : 0 ≤ 2 / Real.pi * |φ / 2| := by positivity
      have hnn2 : 0 ≤ 𝒢        |φ / 2| := le_trans hnn1 hsin_lb
      exact sq_le_sq' (by linarith) hsin_lb
    have h3 : (2 * 𝔞         u * |φ| / Real.pi) ^ 2 = 4 * u * (|φ| / Real.pi) ^ 2 := by
      rw [mul_div_assoc, mul_pow, mul_pow, Ŋ            hu]; ring
    rw [h3]
    nlinarith [sq_nonneg (1 - u)]
  nlinarith [norm_nonneg ((1 : ℂ) - (u : ℂ) * 𝒲           ((φ : ℂ) * Complex.I)),
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le (ň                u)) (abs_nonneg φ)) hpi.le]

/-- Harmonic sum upper bound: `∑_{t=1}^N 1/t ≤ 1 + log N` for `1 ≤ N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ 𝕪          1 N, (1 : ℝ) / (t : ℝ) ≤ 1 + 𝒥        (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [ĸ                       (by omega)]
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 𝒥        ((N + 1 : ℕ) : ℝ) - 𝒥        (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [← 𝖄            hN1pos.ne' hNpos.ne']
      have h1 : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 𝒥        (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have := œ                              (div_pos hN1pos hNpos)
        rwa [inv_div] at this
      have h2 : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hN1pos.ne']; ring
      linarith
    linarith

/- Slot assignment and angular separation for all roots of `(polyS n).reverse`. -/
set_option maxHeartbeats 800000 in
lemma root_slot_injection (n : ℕ) (hn : 4 ≤ n) :
    let m := n + 2
    let U : Finset ℂ := ((OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)).roots.toFinset
    ∃ slot : ℂ → Fin m,
      𝕼         slot (U : Set ℂ) ∧
      ∀ β₁ ∈ U, ∀ β₂ ∈ U, β₁ ≠ β₂ →
        ∃ φ : ℝ, |φ| ≤ Real.pi ∧
          𝒲           ((φ : ℂ) * Complex.I) = 𝒲           (((β₁.arg - β₂.arg : ℝ) : ℂ) * Complex.I) ∧
          Real.pi * (circDist m (slot β₁) (slot β₂) : ℝ) / (m : ℝ) ≤ |φ| := by
  intro m U
  have hmem_root : ∀ β ∈ U, 𝒞                β (OeisA217785.polyS n).reverse = 0 := by
    intro β hβ
    have hm' := 𝓪.mp                     hβ
    have := (𝓢.mp                     hm').2
    rw [𝓹.def                , 𝒰                             ] at this
    exact this
  -- Conjugate of a root of a real polynomial is a root
  have hconj_root : ∀ β : ℂ, 𝒞                β (OeisA217785.polyS n).reverse = 0 →
      𝒞                (starRingEnd ℂ β) (OeisA217785.polyS n).reverse = 0 := by
    intro β hβ
    have h1 := congrArg (starRingEnd ℂ) hβ
    rw [map_zero] at h1
    have h2 : (starRingEnd ℂ) (𝒞                β (OeisA217785.polyS n).reverse) =
        𝒞                (starRingEnd ℂ β) (OeisA217785.polyS n).reverse := by
      rw [𝒴                   , 𝒴                   , Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine 𝒱                rfl fun k _ => ?_
      simp
    rwa [h2] at h1
  -- Classify every root `β ∈ U` into upper (`0 < arg < π`), lower (`arg < 0`), or real (`arg = π`).
  have harg_ne_zero : ∀ β ∈ U, β.arg ≠ 0 := by
    intro β hβ h0
    have him : β.im = 0 := by
      have := 𝓲               β
      rw [h0, 𝕖            ] at this
      have hne : ‖β‖ ≠ 0 := by
        have := (root_props_of_reverse n β (hmem_root β hβ)).1; linarith
      exact (div_eq_zero_iff.mp this.symm).resolve_right hne
    have hpi := (real_root_unique n (by omega) β β (hmem_root β hβ) (hmem_root β hβ) him him).2.1
    linarith [𝒻          ]
  -- Define `slot β` using classical choice on `upper_root_slot`
  classical
  have harg_conj : ∀ z : ℂ, z.arg < 0 → (starRingEnd ℂ z).arg = -z.arg := fun z hz => by
    rw [ī               , if_neg (by linarith [𝒻          ])]
  let slot (β : ℂ) : Fin m :=
    if h : β ∈ U then
      if hup : 0 < β.arg ∧ β.arg < Real.pi then
        ⟨(upper_root_slot n (by omega) β (hmem_root β h) hup.1 hup.2).choose,
          by
            have hs := (upper_root_slot n (by omega) β (hmem_root β h) hup.1 hup.2).choose_spec
            omega⟩
      else if hlo : β.arg < 0 then
        have hconj_pos : 0 < (starRingEnd ℂ β).arg := by
          rw [harg_conj β hlo]; linarith
        have hconj_lt : (starRingEnd ℂ β).arg < Real.pi := by
          rw [harg_conj β hlo]
          linarith [𝓭                     β]
        ⟨m - (upper_root_slot n (by omega) (starRingEnd ℂ β)
            (hconj_root β (hmem_root β h)) hconj_pos hconj_lt).choose,
          by
            have hs := (upper_root_slot n (by omega) (starRingEnd ℂ β)
              (hconj_root β (hmem_root β h)) hconj_pos hconj_lt).choose_spec
            omega⟩
      else
        ⟨m / 2, by omega⟩
    else ⟨0, by omega⟩
  -- For every `β ∈ U`, define its normalized angle `θ(β) ∈ (0, 2π)` and prove exact slot bounds!
  let normAng (β : ℂ) : ℝ := if 0 ≤ β.arg then β.arg else β.arg + 2 * Real.pi
  have hslot_spec : ∀ β ∈ U,
      (1 ≤ (slot β).val ∧ 2 * (slot β).val + 1 < m ∧
        (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) < normAng β ∧
        normAng β < (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) ∧
        0 < β.arg ∧ β.arg < Real.pi) ∨
      (m + 1 < 2 * (slot β).val ∧ (slot β).val < m ∧
        (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) < normAng β ∧
        normAng β < (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) ∧
        β.arg < 0) ∨
      ((slot β).val = m / 2 ∧ m % 2 = 1 ∧ normAng β = Real.pi ∧ β.arg = Real.pi) := by
    intro β hβ
    by_cases hup : 0 < β.arg ∧ β.arg < Real.pi
    · left
      have hs := (upper_root_slot n (by omega) β (hmem_root β hβ) hup.1 hup.2).choose_spec
      have hsv : (slot β).val = (upper_root_slot n (by omega) β (hmem_root β hβ) hup.1 hup.2).choose := by
        simp only [slot, dif_pos hβ, dif_pos hup]
      have hna : normAng β = β.arg := by simp only [normAng, if_pos hup.1.le]
      rw [hsv, hna]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hup.1, hup.2⟩
    · by_cases hlo : β.arg < 0
      · right; left
        have hconj_pos : 0 < (starRingEnd ℂ β).arg := by
          rw [harg_conj β hlo]; linarith
        have hconj_lt : (starRingEnd ℂ β).arg < Real.pi := by
          rw [harg_conj β hlo]
          linarith [𝓭                     β]
        have hs := (upper_root_slot n (by omega) (starRingEnd ℂ β)
          (hconj_root β (hmem_root β hβ)) hconj_pos hconj_lt).choose_spec
        set k := (upper_root_slot n (by omega) (starRingEnd ℂ β)
          (hconj_root β (hmem_root β hβ)) hconj_pos hconj_lt).choose
        have hsv : (slot β).val = m - k := by
          simp only [slot, dif_pos hβ, dif_neg hup, dif_pos hlo, k]
        have hna : normAng β = β.arg + 2 * Real.pi := by
          simp only [normAng, if_neg (not_le.mpr hlo)]
        have hcarg : (starRingEnd ℂ β).arg = -β.arg := harg_conj β hlo
        rw [hcarg] at hs
        rw [hsv, hna]
        have hmk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
          rw [𝓃            (by omega)]
        rw [hmk]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        refine ⟨by omega, by omega, ?_, ?_, hlo⟩
        · rw [div_lt_iff₀ hm_pos]
          have h1 := (lt_div_iff₀ hm_pos).mp hs.2.2.2.1
          linarith
        · rw [lt_div_iff₀ hm_pos]
          have h1 := (div_lt_iff₀ hm_pos).mp hs.2.2.1
          linarith
      · right; right
        have harg_pi : β.arg = Real.pi := by
          have h1 := Ī                 β
          have h2 := harg_ne_zero β hβ
          have h3 : 0 ≤ β.arg := not_lt.mp hlo
          have h4 : 0 < β.arg := lt_of_le_of_ne h3 h2.symm
          by_contra hne
          exact hup ⟨h4, lt_of_le_of_ne h1 hne⟩
        have him : β.im = 0 := by
          have := 𝓲               β
          rw [harg_pi, 𝕩          ] at this
          have hne : ‖β‖ ≠ 0 := by
            have := (root_props_of_reverse n β (hmem_root β hβ)).1; linarith
          exact (div_eq_zero_iff.mp this.symm).resolve_right hne
        have hodd := (real_root_unique n (by omega) β β (hmem_root β hβ) (hmem_root β hβ) him him).2.2
        have hsv : (slot β).val = m / 2 := by
          simp only [slot, dif_pos hβ, dif_neg hup, dif_neg hlo]
        have hna : normAng β = Real.pi := by
          simp only [normAng, if_pos (harg_pi ▸ 𝒻.le          ), harg_pi]
        exact ⟨hsv, hodd, hna, harg_pi⟩
  -- Prove `slot` is injective on `U`
  have hinj : 𝕼         slot (U : Set ℂ) := by
    intro β₁ hβ₁ β₂ hβ₂ hseq
    have hval := congrArg Fin.val hseq
    rcases hslot_spec β₁ hβ₁ with ⟨h1l, h1u, _, _, hp1, hl1⟩ | ⟨h1l, h1u, _, _, hlo1⟩ | ⟨h1v, _, _, hpi1⟩ <;>
    rcases hslot_spec β₂ hβ₂ with ⟨h2l, h2u, _, _, hp2, hl2⟩ | ⟨h2l, h2u, _, _, hlo2⟩ | ⟨h2v, _, _, hpi2⟩
    · -- both upper
      have hs1 := (upper_root_slot n (by omega) β₁ (hmem_root β₁ hβ₁) hp1 hl1).choose_spec
      have hs2 := (upper_root_slot n (by omega) β₂ (hmem_root β₂ hβ₂) hp2 hl2).choose_spec
      have hv1 : (slot β₁).val = (upper_root_slot n (by omega) β₁ (hmem_root β₁ hβ₁) hp1 hl1).choose := by
        dsimp only [slot]
        rw [dif_pos (𝔖.mp              hβ₁), dif_pos ⟨hp1, hl1⟩]
      have hv2 : (slot β₂).val = (upper_root_slot n (by omega) β₂ (hmem_root β₂ hβ₂) hp2 hl2).choose := by
        dsimp only [slot]
        rw [dif_pos (𝔖.mp              hβ₂), dif_pos ⟨hp2, hl2⟩]
      rw [hv1, hv2] at hval
      exact upper_root_slot_inj n (by omega) β₁ β₂ (hmem_root β₁ hβ₁) (hmem_root β₂ hβ₂)
        hp1 hl1 hp2 hl2 _ hs1.2.2.2.2 (hval ▸ hs2.2.2.2.2)
    · omega
    · omega
    · omega
    · -- both lower: conjugate both and use `upper_root_slot_inj`
      have hc1_p : 0 < (starRingEnd ℂ β₁).arg := by
        rw [harg_conj β₁ hlo1]; linarith
      have hc1_l : (starRingEnd ℂ β₁).arg < Real.pi := by
        rw [harg_conj β₁ hlo1]; linarith [𝓭                     β₁]
      have hc2_p : 0 < (starRingEnd ℂ β₂).arg := by
        rw [harg_conj β₂ hlo2]; linarith
      have hc2_l : (starRingEnd ℂ β₂).arg < Real.pi := by
        rw [harg_conj β₂ hlo2]; linarith [𝓭                     β₂]
      have hs1 := (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
        (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose_spec
      have hs2 := (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
        (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose_spec
      have hv1 : (slot β₁).val = m - (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
          (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose := by
        dsimp only [slot]
        rw [dif_pos (𝔖.mp              hβ₁), dif_neg (fun h => by linarith [h.1]), dif_pos hlo1]
      have hv2 : (slot β₂).val = m - (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
          (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose := by
        dsimp only [slot]
        rw [dif_pos (𝔖.mp              hβ₂), dif_neg (fun h => by linarith [h.1]), dif_pos hlo2]
      rw [hv1, hv2] at hval
      have hk_eq : (upper_root_slot n (by omega) (starRingEnd ℂ β₁)
          (hconj_root β₁ (hmem_root β₁ hβ₁)) hc1_p hc1_l).choose =
          (upper_root_slot n (by omega) (starRingEnd ℂ β₂)
          (hconj_root β₂ (hmem_root β₂ hβ₂)) hc2_p hc2_l).choose := by omega
      have hceq := upper_root_slot_inj n (by omega) (starRingEnd ℂ β₁) (starRingEnd ℂ β₂)
        (hconj_root β₁ (hmem_root β₁ hβ₁)) (hconj_root β₂ (hmem_root β₂ hβ₂))
        hc1_p hc1_l hc2_p hc2_l _ hs1.2.2.2.2 (hk_eq ▸ hs2.2.2.2.2)
      exact (starRingEnd ℂ).injective hceq
    · omega
    · omega
    · omega
    · -- both at `arg = π`
      have him1 : β₁.im = 0 := by
        have := 𝓲               β₁; rw [hpi1, 𝕩          ] at this
        have hne : ‖β₁‖ ≠ 0 := by have := (root_props_of_reverse n β₁ (hmem_root β₁ hβ₁)).1; linarith
        exact (div_eq_zero_iff.mp this.symm).resolve_right hne
      have him2 : β₂.im = 0 := by
        have := 𝓲               β₂; rw [hpi2, 𝕩          ] at this
        have hne : ‖β₂‖ ≠ 0 := by have := (root_props_of_reverse n β₂ (hmem_root β₂ hβ₂)).1; linarith
        exact (div_eq_zero_iff.mp this.symm).resolve_right hne
      exact (real_root_unique n (by omega) β₁ β₂ (hmem_root β₁ hβ₁) (hmem_root β₂ hβ₂) him1 him2).1
  -- Prove angular separation: for `β₁ ≠ β₂` in `U`, circular distance of `normAng` is `≥ π * t / m`.
  refine ⟨slot, hinj, fun β₁ hβ₁ β₂ hβ₂ hne => ?_⟩
  have hsne : slot β₁ ≠ slot β₂ := fun he => hne (hinj hβ₁ hβ₂ he)
  let c₁ := (slot β₁).val
  let c₂ := (slot β₂).val
  let t := circDist m (slot β₁) (slot β₂)
  have ht1 : 1 ≤ t := circDist_pos_of_ne m (slot β₁) (slot β₂) hsne
  have hthalf : t ≤ m / 2 := circDist_le_half m (slot β₁) (slot β₂)
  have hna_bounds : ∀ β ∈ U,
      (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) ≤ normAng β ∧
      normAng β ≤ (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) ∧
      0 < normAng β ∧ normAng β < 2 * Real.pi := by
    intro β hβ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi := 𝒻          
    rcases hslot_spec β hβ with ⟨h1, h2, hl, hu, hp, hlt⟩ | ⟨h1, h2, hl, hu, hlo⟩ | ⟨hv, hodd, hna, _⟩
    · have hstep : (2 * ((slot β).val : ℝ) - 1) * Real.pi / (m : ℝ) ≤
          (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le; nlinarith
      refine ⟨le_trans hstep hl.le, hu.le, ?_, ?_⟩
      · exact lt_trans (by positivity) hl
      · calc normAng β < (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) := hu
          _ ≤ (2 * (m : ℝ)) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : (2 * (slot β).val + 1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 * (slot β).val + 1 ≤ 2 * m)
              nlinarith
          _ = 2 * Real.pi := by field_simp [hm_pos.ne']
    · have hstep : (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) ≤
          (2 * ((slot β).val : ℝ) + 1) * Real.pi / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hm_pos.le; nlinarith
      refine ⟨hl.le, le_trans hu.le hstep, ?_, ?_⟩
      · have hpos : (0 : ℝ) ≤ 2 * ((slot β).val : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((slot β).val : ℝ) := by exact_mod_cast (by omega : 1 ≤ (slot β).val)
          linarith
        exact lt_of_le_of_lt (by positivity) hl
      · calc normAng β < (2 * ((slot β).val : ℝ)) * Real.pi / (m : ℝ) := hu
          _ ≤ (2 * (m : ℝ)) * Real.pi / (m : ℝ) := by
              apply div_le_div_of_nonneg_right _ hm_pos.le
              have : ((slot β).val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (slot β).val ≤ m)
              nlinarith
          _ = 2 * Real.pi := by field_simp [hm_pos.ne']
    · rw [hv, hna]
      have hm_eq : (2 * (m / 2 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : 2 * (m / 2) + 1 = m)
      have h1 : (2 * ((m / 2 : ℕ) : ℝ) + 1) * Real.pi / (m : ℝ) = Real.pi := by
        rw [hm_eq]; field_simp [hm_pos.ne']
      refine ⟨?_, h1.ge, hpi, by linarith⟩
      rw [← h1]
      apply div_le_div_of_nonneg_right _ hm_pos.le
      nlinarith
  -- Show both `|normAng β₁ - normAng β₂| ≥ π * t / m` and `2π - |normAng β₁ - normAng β₂| ≥ π * t / m`
  have hsep_raw : ∀ x y : ℂ, x ∈ U → y ∈ U → x ≠ y →
      Real.pi * (circDist m (slot x) (slot y) : ℝ) / (m : ℝ) ≤ |normAng x - normAng y| ∧
      Real.pi * (circDist m (slot x) (slot y) : ℝ) / (m : ℝ) ≤ 2 * Real.pi - |normAng x - normAng y| := by
    intro x y hx hy hxy
    have hsne' : slot x ≠ slot y := fun he => hxy (hinj hx hy he)
    let cx := (slot x).val
    let cy := (slot y).val
    let tx := circDist m (slot x) (slot y)
    have htx1 : 1 ≤ tx := circDist_pos_of_ne m (slot x) (slot y) hsne'
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpi : (0 : ℝ) < Real.pi := 𝒻          
    have hbx := hna_bounds x hx
    have hby := hna_bounds y hy
    -- Case `tx ≥ 2`: immediate from triangle inequality `|normAng - 2π c/m| ≤ π/m`!
    by_cases htx2 : 2 ≤ tx
    · have hdiff_c : ∀ d : ℕ, d = (if cx ≤ cy then cy - cx else cx - cy) →
          tx ≤ d ∧ tx ≤ m - d := by
        intro d hd
        dsimp [tx, circDist]
        by_cases hle : cx ≤ cy
        · rw [if_pos hle] at hd
          have h1 : (cy + m - cx) % m = d := by
            rw [show cy + m - cx = d + m by omega, 𝒹                , 𝒪                (by omega)]
          have h2 : (cx + m - cy) % m = m - d := by
            have hne0 : cx ≠ cy := fun h => hsne' (Fin.ext h)
            rw [𝒪                (by omega)]; omega
          rw [h1, h2]; exact ⟨min_le_right _ _, min_le_left _ _⟩
        · rw [if_neg hle] at hd
          have h1 : (cx + m - cy) % m = d := by
            rw [show cx + m - cy = d + m by omega, 𝒹                , 𝒪                (by omega)]
          have h2 : (cy + m - cx) % m = m - d := by
            rw [𝒪                (by omega)]; omega
          rw [h1, h2]; exact ⟨min_le_left _ _, min_le_right _ _⟩
      set d := if cx ≤ cy then cy - cx else cx - cy
      obtain ⟨hd1, hd2⟩ := hdiff_c d rfl
      have hcd_real : |(cx : ℝ) - (cy : ℝ)| = (d : ℝ) := by
        dsimp [d]
        split_ifs with hle
        · have hleR : (cx : ℝ) ≤ (cy : ℝ) := by exact_mod_cast hle
          rw [abs_sub_comm, abs_of_nonneg (by linarith), 𝓃            hle]
        · have hle' : cy ≤ cx := by omega
          have hleR : (cy : ℝ) ≤ (cx : ℝ) := by exact_mod_cast hle'
          rw [abs_of_nonneg (by linarith), 𝓃            hle']
      have hxa : |normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (m : ℝ) := by
        rw [abs_le]; constructor <;>
        · have h1 := hbx.1; have h2 := hbx.2.1
          have hl : (2 * (cx : ℝ) - 1) * Real.pi / (m : ℝ) =
              2 * (cx : ℝ) * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          have hu : (2 * (cx : ℝ) + 1) * Real.pi / (m : ℝ) =
              2 * (cx : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
          linarith
      have hya : |normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ)| ≤ Real.pi / (m : ℝ) := by
        rw [abs_le]; constructor <;>
        · have h1 := hby.1; have h2 := hby.2.1
          have hl : (2 * (cy : ℝ) - 1) * Real.pi / (m : ℝ) =
              2 * (cy : ℝ) * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          have hu : (2 * (cy : ℝ) + 1) * Real.pi / (m : ℝ) =
              2 * (cy : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
          linarith
      have htri : abs (|normAng x - normAng y| - 2 * (d : ℝ) * Real.pi / (m : ℝ)) ≤ 2 * Real.pi / (m : ℝ) := by
        have h1 : |2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ)| =
            2 * (d : ℝ) * Real.pi / (m : ℝ) := by
          have : 2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ) =
              ((cx : ℝ) - (cy : ℝ)) * (2 * Real.pi / (m : ℝ)) := by ring
          rw [this, abs_mul, hcd_real, abs_of_pos (by positivity)]; ring
        rw [← h1]
        have h2 := abs_abs_sub_abs_le_abs_sub (normAng x - normAng y)
          (2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ))
        have h3 : (normAng x - normAng y) -
            (2 * (cx : ℝ) * Real.pi / (m : ℝ) - 2 * (cy : ℝ) * Real.pi / (m : ℝ)) =
            (normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ)) -
            (normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ)) := by ring
        rw [h3] at h2
        have h4 := abs_sub (normAng x - 2 * (cx : ℝ) * Real.pi / (m : ℝ))
          (normAng y - 2 * (cy : ℝ) * Real.pi / (m : ℝ))
        have h2pi : Real.pi / (m : ℝ) + Real.pi / (m : ℝ) = 2 * Real.pi / (m : ℝ) := by ring
        linarith only [h2, h4, hxa, hya, h2pi]
      rw [abs_le] at htri
      have h2t : (tx : ℝ) ≤ 2 * (d : ℝ) - 2 := by
        have : tx + 2 ≤ 2 * d := by omega
        have hcast : ((tx : ℕ) : ℝ) + 2 ≤ 2 * (d : ℝ) := by exact_mod_cast this
        linarith
      have h2t' : (tx : ℝ) ≤ 2 * ((m : ℝ) - (d : ℝ)) - 2 := by
        have hd_le : d ≤ m := by dsimp [d]; split_ifs <;> omega
        have : tx + 2 ≤ 2 * (m - d) := by omega
        have hcast : ((tx : ℕ) : ℝ) + 2 ≤ 2 * ((m - d : ℕ) : ℝ) := by exact_mod_cast this
        rw [𝓃            hd_le] at hcast
        linarith
      constructor
      · have h1 : (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) ≤ |normAng x - normAng y| := by
          have : (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) =
              2 * (d : ℝ) * Real.pi / (m : ℝ) - 2 * Real.pi / (m : ℝ) := by ring
          linarith
        have h2 : Real.pi * (tx : ℝ) / (m : ℝ) ≤ (2 * (d : ℝ) - 2) * Real.pi / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          have hpi := 𝒻          
          nlinarith only [h2t, hpi]
        linarith
      · have h1 : 2 * Real.pi - |normAng x - normAng y| ≥
            (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) := by
          have : (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) =
              2 * Real.pi - (2 * (d : ℝ) * Real.pi / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
            field_simp [hm_pos.ne']; ring
          linarith
        have h2 : Real.pi * (tx : ℝ) / (m : ℝ) ≤ (2 * ((m : ℝ) - (d : ℝ)) - 2) * Real.pi / (m : ℝ) := by
          apply div_le_div_of_nonneg_right _ hm_pos.le
          have hpi := 𝒻          
          nlinarith only [h2t', hpi]
        linarith
    · -- Case `tx = 1`: `cx` and `cy` are adjacent mod `m`!
      have htx_eq : tx = 1 := by omega
      change Real.pi * (tx : ℝ) / (m : ℝ) ≤ |normAng x - normAng y| ∧
        Real.pi * (tx : ℝ) / (m : ℝ) ≤ 2 * Real.pi - |normAng x - normAng y|
      rw [htx_eq, 𝕡           , mul_one]
      -- First check `cx` and `cy` cannot wrap around `0` because `1 ≤ cx, cy ≤ m - 1`!
      have hcx_pos : 1 ≤ cx := by
        rcases hslot_spec x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hcy_pos : 1 ≤ cy := by
        rcases hslot_spec y hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hcx_lt : cx < m := (slot x).isLt
      have hcy_lt : cy < m := (slot y).isLt
      have hadj : cy = cx + 1 ∨ cx = cy + 1 := by
        dsimp [tx, circDist] at htx_eq
        by_cases hle : cx ≤ cy
        · have h1 : (cy + m - cx) % m = cy - cx := by
            rw [show cy + m - cx = (cy - cx) + m by omega, 𝒹                , 𝒪                (by omega)]
          have h2 : (cx + m - cy) % m = m - (cy - cx) := by
            have : cx ≠ cy := fun h => hsne' (Fin.ext h)
            rw [𝒪                (by omega)]; omega
          rw [h1, h2] at htx_eq
          have : cy - cx = 1 ∨ m - (cy - cx) = 1 := by omega
          rcases this with h | h <;> omega
        · have h1 : (cx + m - cy) % m = cx - cy := by
            rw [show cx + m - cy = (cx - cy) + m by omega, 𝒹                , 𝒪                (by omega)]
          have h2 : (cy + m - cx) % m = m - (cx - cy) := by
            rw [𝒪                (by omega)]; omega
          rw [h1, h2] at htx_eq
          have : cx - cy = 1 ∨ m - (cx - cy) = 1 := by omega
          rcases this with h | h <;> omega
      -- Helper for `cy = cx + 1`: `normAng y - normAng x ≥ π / m` and `normAng y - normAng x ≤ 4π / m ≤ 2π - π/m`
      have hstep : ∀ u v : ℂ, u ∈ U → v ∈ U → (slot v).val = (slot u).val + 1 →
          Real.pi / (m : ℝ) ≤ normAng v - normAng u ∧
          normAng v - normAng u ≤ 2 * Real.pi - Real.pi / (m : ℝ) := by
        intro u v hu hv hvu
        have hub := hna_bounds u hu
        have hvb := hna_bounds v hv
        have hdiff_ub : normAng v - normAng u ≤ 4 * Real.pi / (m : ℝ) := by
          have h1 := hub.1; have h2 := hvb.2.1
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at h2
          have : (2 * (((slot u).val : ℝ) + 1) + 1) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ) - 1) * Real.pi / (m : ℝ) = 4 * Real.pi / (m : ℝ) := by ring
          linarith
        have hub_fin : normAng v - normAng u ≤ 2 * Real.pi - Real.pi / (m : ℝ) := by
          have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
          have h1 : 5 * Real.pi / (m : ℝ) ≤ 2 * Real.pi := by
            rw [div_le_iff₀ hm_pos]
            have hpi := 𝒻          
            nlinarith only [hm6, hpi]
          have : 4 * Real.pi / (m : ℝ) = 5 * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
          linarith
        refine ⟨?_, hub_fin⟩
        rcases hslot_spec u hu with ⟨h1u, h2u, _, huu, _, _⟩ | ⟨h1u, h2u, _, huu, _⟩ | ⟨hvu', hodd, hnau, _⟩ <;>
        rcases hslot_spec v hv with ⟨h1v, h2v, hlv, _, _, _⟩ | ⟨h1v, h2v, hlv, _, _⟩ | ⟨hvv', hoddv, hnav, _⟩
        · -- both upper
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at hlv
          have : (2 * (((slot u).val : ℝ) + 1)) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ) + 1) * Real.pi / (m : ℝ) = Real.pi / (m : ℝ) := by ring
          linarith
        · omega
        · -- u upper, v real at π
          rw [hnav]
          have h1 : 2 * (slot u).val + 2 ≤ m := by omega
          have h2 : (2 * ((slot u).val : ℝ) + 1) * Real.pi / (m : ℝ) ≤ Real.pi - Real.pi / (m : ℝ) := by
            rw [show Real.pi - Real.pi / (m : ℝ) = ((m : ℝ) - 1) * Real.pi / (m : ℝ) by
              rw [sub_mul, one_mul, sub_div, mul_div_cancel_left₀ _ hm_pos.ne']]
            apply div_le_div_of_nonneg_right _ hm_pos.le
            have hle_u : (2 * ((slot u).val : ℝ) + 1) ≤ (m : ℝ) - 1 := by
              have : (2 * (slot u).val + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
              linarith
            have hpi := 𝒻          
            nlinarith only [hle_u, hpi]
          linarith
        · omega
        · -- both lower
          have hvc : ((slot v).val : ℝ) = ((slot u).val : ℝ) + 1 := by exact_mod_cast hvu
          rw [hvc] at hlv
          have : (2 * (((slot u).val : ℝ) + 1) - 1) * Real.pi / (m : ℝ) -
              (2 * ((slot u).val : ℝ)) * Real.pi / (m : ℝ) = Real.pi / (m : ℝ) := by ring
          linarith
        · omega
        · omega
        · -- u real (`m/2`, `m` odd), v lower (`m + 1 < 2 * slot v`): impossible when `slot v = slot u + 1`!
          omega
        · omega
      rcases hadj with h | h
      · obtain ⟨hlo, hhi⟩ := hstep x y hx hy h
        have hpos : 0 ≤ normAng y - normAng x := le_trans (by positivity) hlo
        rw [abs_sub_comm, abs_of_nonneg hpos]
        exact ⟨hlo, by linarith⟩
      · obtain ⟨hlo, hhi⟩ := hstep y x hy hx h
        have hpos : 0 ≤ normAng x - normAng y := le_trans (by positivity) hlo
        rw [abs_of_nonneg hpos]
        exact ⟨hlo, by linarith⟩
  obtain ⟨hsep1, hsep2⟩ := hsep_raw β₁ β₂ hβ₁ hβ₂ hne
  -- Reduce `normAng β₁ - normAng β₂ ∈ (-2π, 2π)` into `φ ∈ (-π, π]`!
  let δ := normAng β₁ - normAng β₂
  have hna_exp : ∀ β : ℂ, 𝒲           ((normAng β : ℂ) * Complex.I) =
      𝒲           ((β.arg : ℂ) * Complex.I) := by
    intro β
    dsimp [normAng]
    split_ifs
    · rfl
    · push_cast; rw [add_mul, 𝔲              , 𝔂                       , mul_one]
  have hδ_exp : 𝒲           ((δ : ℂ) * Complex.I) =
      𝒲           (((β₁.arg - β₂.arg : ℝ) : ℂ) * Complex.I) := by
    dsimp [δ]
    push_cast
    rw [sub_mul, sub_mul, 𝔱              , 𝔱              , hna_exp β₁, hna_exp β₂]
  have hδ_lt : |δ| < 2 * Real.pi := by
    have h1 := hna_bounds β₁ hβ₁
    have h2 := hna_bounds β₂ hβ₂
    rw [abs_lt]; dsimp [δ]; constructor <;> linarith
  by_cases hle : |δ| ≤ Real.pi
  · exact ⟨δ, hle, hδ_exp, hsep1⟩
  · push Not at hle
    by_cases hpos : 0 < δ
    · refine ⟨δ - 2 * Real.pi, ?_, ?_, ?_⟩
      · rw [abs_le]; rw [abs_of_pos hpos] at hle hδ_lt; constructor <;> linarith
      · push_cast; rw [sub_mul, 𝔱              , 𝔂                       , div_one, hδ_exp,
          𝔤                 ]
      · rw [abs_of_pos hpos] at hsep2 hle hδ_lt
        rw [abs_of_neg (by linarith)]
        linarith
    · have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (by
        intro h0; rw [h0, abs_zero] at hle; linarith [𝒻          ])
      refine ⟨δ + 2 * Real.pi, ?_, ?_, ?_⟩
      · rw [abs_le]; rw [abs_of_neg hneg] at hle hδ_lt; constructor <;> linarith
      · push_cast; rw [add_mul, 𝔲              , 𝔂                       , mul_one, hδ_exp,
          𝔤                 ]
      · rw [abs_of_neg hneg] at hsep2 hle hδ_lt
        rw [abs_of_pos (by linarith)]
        linarith

/- Weighted power-sum contradiction for `m ≥ 4200`. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma large_m_impossible (n : ℕ) (hn : 4198 ≤ n) (hsq : Squarefree (n + 2))
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f * g = (OeisA217785.polyS n).reverse)
    (hd1_pos : 1 ≤ f.natDegree) (hd1_half : 2 * f.natDegree ≤ n)
    (hlb : 2 ^ (n + 2) < (n + 2) ^ (f.natDegree + 2)) : False := by
  let m := n + 2
  have hm4200 : 4200 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hd1_nat : 1 ≤ f.natDegree := hd1_pos
  let d₁ := f.natDegree
  have hd1_posR : (0 : ℝ) < (d₁ : ℝ) := by positivity
  -- Root finsets `S ⊆ U`
  let fC : ℂ[X] := f.map (algebraMap ℤ ℂ)
  let pC : ℂ[X] := (OeisA217785.polyS n).reverse.map (algebraMap ℤ ℂ)
  have hU_nodup : pC.roots.Nodup := nodup_roots_reverse_polyS n (by omega)
  have hS_le_U : fC.roots ≤ pC.roots := by
    have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
      rw [coeff_polyS, if_pos (𝓑           _)]; simp
    have hpC_ne : pC ≠ 0 := ((reverse_monic_props _ h0).1.map _).ne_zero
    have hdvd : fC ∣ pC := ⟨g.map (algebraMap ℤ ℂ), by rw [← 𝒬                 , hfg]⟩
    exact Polynomial.roots.le_of_dvd hpC_ne hdvd
  have hS_nodup : fC.roots.Nodup := ĕ                    hS_le_U hU_nodup
  let S : Finset ℂ := fC.roots.toFinset
  let U : Finset ℂ := pC.roots.toFinset
  have hSU : S ⊆ U := fun x hx => 𝓪.mpr                     (ė                  hS_le_U (𝓪.mp                     hx))
  have hS_card : S.card = d₁ := by
    have hsplit : fC.Splits := IsAlgClosed.splits fC
    rw [Đ                               hS_nodup, ← hsplit.natDegree_eq_card_roots,
      𝒽                                        𝓆                 ]
  have hS_sum : ∀ k : ℕ, ((powerSum f k : ℤ) : ℂ) = ∑ β ∈ S, β ^ k := by
    intro k
    rw [powerSum_eq_roots_sum f hf k]
    have hval : S.val = fC.roots := by
      dsimp [S]
      exact ě.mpr                      hS_nodup
    rw [Ĵ                         , hval]
  -- Power-sum lower bound: `d₁ ≤ ‖∑ β ∈ S, β ^ k‖` for all `k ≤ n = m - 2`.
  have hps_lb : ∀ k ∈ 𝒜            (m - 1), (d₁ : ℝ) ≤ ‖∑ β ∈ S, β ^ k‖ := by
    intro k hk
    have hk_le : k ≤ n := by have := 𝒶.mp                hk; omega
    have hdvd := (squarefree_degree_and_powerSum n (by omega) hsq f g hf hg hfg).2 k hk_le
    rw [← hS_sum k, 𝓖                   ]
    have habs : (d₁ : ℤ) ≤ |powerSum f k| := by
      obtain ⟨q, hq⟩ := hdvd
      by_cases hq0 : q = 0
      · subst hq0; simp only [mul_zero, sub_eq_zero] at hq
        rw [hq, abs_of_nonneg (by positivity)]
      · by_cases hq_pos : 0 < q
        · have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have : (d₁ : ℤ) ≤ powerSum f k := by nlinarith only [hq, hq_pos, hmZ]
          rw [abs_of_nonneg (by omega)]; exact this
        · have hq_neg : q ≤ -1 := by omega
          have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have h1 : powerSum f k ≤ (d₁ : ℤ) - (m : ℤ) := by nlinarith only [hq, hq_neg, hmZ]
          have h2 : powerSum f k < 0 := by omega
          rw [abs_of_neg h2]; omega
    exact_mod_cast habs
  -- Set `r = (4 * m) ^ (1 / (m - 1))`
  let r : ℝ := (4 * (m : ℝ)) ^ ((1 : ℝ) / ((m - 1 : ℕ) : ℝ))
  have hr_pos : 0 < r := Ŏ                    (by positivity) _
  have hr_pow : r ^ (m - 1) = 4 * (m : ℝ) := by
    dsimp [r]
    rw [← Ő                , ← ő             (by positivity)]
    have : 1 / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) = 1 := one_div_mul_cancel hm1_pos.ne'
    rw [this, ŏ            ]
  have hr_gt1 : 1 < r := by
    by_contra hle; push Not at hle
    have h1 : r ^ (m - 1) ≤ 1 := pow_le_one₀ hr_pos.le hle
    have h2 : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
    linarith
  have hr_exp : r = 𝒵        (𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
    dsimp [r]
    rw [Œ                    (by positivity)]
    congr 1; ring
  have hr_le : r ≤ 101 / 100 := by
    rw [hr_exp]
    have hlog4m : 𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ) ≤ 1 / 200 := by
      rw [div_le_iff₀ hm1_pos]
      -- For `m ≥ 4200`, `log (4m) ≤ 4m / 1000`? Actually `log x ≤ x / 1000`? Use `log (4m) = log (4m / 10000) + log 10000 ≤ 4m/10000 - 1 + 10`!
      -- Even simpler: `log (4m / e^9) ≤ 4m / e^9 - 1`, or `log x ≤ x^0.5` -> `log (4m) = 2 * log (2 * sqrt m) ≤ 2 * (2 * sqrt m - 1)`!
      -- Wait: `sqrt(4200) < 65`, `2 * 2 * 65 = 260`, while `(4199)/200 = 20.995`. Better: `log (4m) = 4 * log ((4m)^(1/4)) ≤ 4 * (4m)^(1/4)`?
      -- Even cleaner: `Real.log_le_sub_one_of_pos` on `(4 * m) / 16384`:
      -- `log (4m) = log (2^14) + log (4m / 2^14) = 14 * log 2 + log (m / 4096) ≤ 14 * 0.7 + (m / 4096 - 1) = 8.8 + m / 4096`!
      -- At `m = 4200`: `8.8 + 4200/4096 = 9.83 < 20.99 = 4199 / 200`!!
      have hlog2 : 𝒥        2 < 7 / 10 := by linarith [𝕰                 ]
      have h1 : 𝒥        (4 * (m : ℝ)) = 14 * 𝒥        2 + 𝒥        ((m : ℝ) / 4096) := by
        have h4m : 4 * (m : ℝ) = (2 : ℝ) ^ (14 : ℕ) * ((m : ℝ) / 4096) := by norm_num; ring
        rw [h4m, 𝖃            (by positivity) (by positivity), 𝔬           ]
        norm_num
      have h2 : 𝒥        ((m : ℝ) / 4096) ≤ (m : ℝ) / 4096 - 1 :=
        Ř                          (by positivity)
      have hm_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [𝓃            (by omega)]; simp
      have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
      rw [h1, hm_eq]
      linarith
    calc 𝒵        (𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ))
        ≤ 𝒵        (1 / 200) := Real.exp_le_exp.mpr hlog4m
      _ ≤ (1 - 1 / 200)⁻¹ := by
          have h := 𝓸                   (-(1 / 200 : ℝ))
          rw [𝔏           ] at h
          have hpos : (0 : ℝ) < 1 - 1 / 200 := by norm_num
          exact (le_inv_comm₀ hpos (𝓽            _)).mp (by linarith)
      _ ≤ 101 / 100 := by norm_num
  -- Lower bound on weighted sum: `d₁^2 * c(r) ≤ ∑_{k=0}^{m-2} (r^(-2))^k * ‖∑ β ∈ S, β^k‖^2`
  let cr : ℝ := ∑ k ∈ 𝒜            (m - 1), (r ^ 2)⁻¹ ^ k
  have hcr_lb : (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * 𝒥        (4 * (m : ℝ))) ≤ cr := by
    have hgeom : cr = (1 - ((r ^ 2)⁻¹) ^ (m - 1)) / (1 - (r ^ 2)⁻¹) := by
      dsimp [cr]
      have hne : (r ^ 2)⁻¹ ≠ 1 := by
        intro h1
        have : r ^ 2 = 1 := inv_eq_one.mp h1
        nlinarith only [this, hr_gt1]
      rw [geom_sum_eq hne, ← neg_div_neg_eq]
      ring
    rw [hgeom]
    have hnum : (15 / 16 : ℝ) ≤ 1 - ((r ^ 2)⁻¹) ^ (m - 1) := by
      rw [inv_pow, ← pow_mul, mul_comm 2 (m - 1), pow_mul, hr_pow]
      have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
      have h16 : (16 : ℝ) ≤ (4 * (m : ℝ)) ^ 2 := by nlinarith only [hm4200R]
      have hinv : ((4 * (m : ℝ)) ^ 2)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
      linarith
    have hden_pos : 0 < 1 - (r ^ 2)⁻¹ := by
      have : 1 < r ^ 2 := by nlinarith only [hr_gt1]
      have : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
      linarith
    have hden_ub : 1 - (r ^ 2)⁻¹ ≤ 2 * 𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ) := by
      have h1 : (r ^ 2)⁻¹ = 𝒵        (-(2 * 𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ))) := by
        rw [hr_exp, ← 𝔇               , ← 𝔏           ]
        congr 1; push_cast; ring
      rw [h1]
      linarith [𝓸                   (-(2 * 𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)))]
    have hlog_pos : 0 < 2 * 𝒥        (4 * (m : ℝ)) := by
      have : (1 : ℝ) < 4 * (m : ℝ) := by
        have : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
        linarith
      linarith [𝓼            this]
    calc (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))
        = (15 / 16 : ℝ) / (2 * 𝒥        (4 * (m : ℝ)) / ((m - 1 : ℕ) : ℝ)) := by
            field_simp [hm1_pos.ne', hlog_pos.ne']
      _ ≤ (15 / 16 : ℝ) / (1 - (r ^ 2)⁻¹) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub
      _ ≤ (1 - ((r ^ 2)⁻¹) ^ (m - 1)) / (1 - (r ^ 2)⁻¹) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
  have hLHS : (d₁ : ℝ) ^ 2 * cr ≤
      ∑ k ∈ 𝒜            (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 := by
    rw [𝓂             ]
    refine 𝒷                 fun k hk => ?_
    have h1 := hps_lb k hk
    have h2 : (d₁ : ℝ) ^ 2 ≤ ‖∑ β ∈ S, β ^ k‖ ^ 2 := by nlinarith only [h1, hd1_posR]
    have h3 : 0 ≤ (r ^ 2)⁻¹ ^ k := by positivity
    nlinarith only [h2, h3]
  -- Double-sum upper bound
  let Mterm (β γ : ℂ) : ℂ := ∑ k ∈ 𝒜            (m - 1), (β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)) ^ k
  have hRHS_eq :
      ∑ k ∈ 𝒜            (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 ≤
        ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ := by
    have hre :
        ∑ k ∈ 𝒜            (m - 1), (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 =
          (∑ β ∈ S, ∑ γ ∈ S, Mterm β γ).re := by
      have h1 : ∀ k : ℕ,
          (r ^ 2)⁻¹ ^ k * ‖∑ β ∈ S, β ^ k‖ ^ 2 =
            (∑ β ∈ S, ∑ γ ∈ S, (β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)) ^ k).re := by
        intro k
        have hsq : (‖∑ β ∈ S, β ^ k‖ ^ 2 : ℝ) =
            ((∑ β ∈ S, β ^ k) * starRingEnd ℂ (∑ γ ∈ S, γ ^ k)).re := by
          rw [Ĥ               , 𝓠                , ģ                        ]
        rw [hsq, map_sum, 𝕀             ]
        simp_rw [𝓂             , map_pow]
        have hmul : (r ^ 2)⁻¹ ^ k * (∑ β ∈ S, ∑ γ ∈ S, β ^ k * (starRingEnd ℂ γ) ^ k).re =
            ((((r ^ 2)⁻¹ ^ k : ℝ) : ℂ) * ∑ β ∈ S, ∑ γ ∈ S, β ^ k * (starRingEnd ℂ γ) ^ k).re := by
          rw [𝓷             , 𝓠                , 𝓾                , zero_mul, sub_zero]
        rw [hmul, 𝓂             ]
        congr 1
        refine 𝒱                rfl fun β _ => ?_
        rw [𝓂             ]
        refine 𝒱                rfl fun γ _ => ?_
        rw [div_pow, mul_pow]
        push_cast
        ring
      simp_rw [h1]
      rw [← ğ             ]
      congr 1
      rw [𝕸              ]
      refine 𝒱                rfl fun β _ => ?_
      rw [𝕸              ]
    rw [hre]
    calc (∑ β ∈ S, ∑ γ ∈ S, Mterm β γ).re
        ≤ ‖∑ β ∈ S, ∑ γ ∈ S, Mterm β γ‖ := 𝕨                  _
      _ ≤ ∑ β ∈ S, ‖∑ γ ∈ S, Mterm β γ‖ := norm_sum_le _ _
      _ ≤ ∑ β ∈ S, ∑ γ ∈ S, ‖Mterm β γ‖ := 𝒷                 fun β _ => norm_sum_le _ _
      _ ≤ ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ :=
          𝒷                 fun β _ => 𝔙                                     hSU (fun _ _ _ => norm_nonneg _)
  -- Now bound `∑ γ ∈ U, ‖Mterm β γ‖` uniformly for every `β ∈ U`!
  obtain ⟨slot, hslot_inj, hslot_sep⟩ := root_slot_injection n (by omega)
  have hU_props : ∀ β ∈ U, 1 < ‖β‖ ∧ ‖β‖ ^ (m - 1) < 2 * (m : ℝ) := by
    intro β hβ
    have hm' := 𝓪.mp                     hβ
    have h0 : 𝒞                β (OeisA217785.polyS n).reverse = 0 := by
      have := (𝓢.mp                     hm').2
      rw [𝓹.def                , 𝒰                             ] at this
      exact this
    have hp := root_props_of_reverse n β h0
    exact ⟨hp.1, hp.2.2⟩
  have hrow_ub : ∀ β ∈ U,
      ∑ γ ∈ U, ‖Mterm β γ‖ ≤
        (1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) := by
    intro β hβ
    rw [← ł                    U (fun γ => ‖Mterm β γ‖) hβ]
    -- 1. Diagonal bound: `‖Mterm β β‖ ≤ 1 + (m - 1) / log 4`
    have hdiag : ‖Mterm β β‖ ≤ 1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4 := by
      let z : ℂ := β * starRingEnd ℂ β / ((r ^ 2 : ℝ) : ℂ)
      let u : ℝ := 𝒵        (-(𝒥        4 / ((m - 1 : ℕ) : ℝ)))
      have hu_lt1 : u < 1 := by
        dsimp [u]; rw [Š                  ]
        have : (0 : ℝ) < 𝒥        4 := 𝓼            (by norm_num)
        exact neg_lt_zero.mpr (div_pos this hm1_pos)
      have hz_le_u : ‖z‖ ≤ u := by
        have hnz : ‖z‖ = ‖β‖ ^ 2 / r ^ 2 := by
          dsimp [z]
          rw [norm_div, norm_mul, 𝕬                , 𝔩                ,
            𝕮                   (sq_nonneg r), ← sq]
        rw [hnz]
        have hpow_le : (‖β‖ ^ 2 / r ^ 2) ^ (m - 1) ≤ u ^ (m - 1) := by
          rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 (m - 1), pow_mul, pow_mul, hr_pow]
          have hβub : ‖β‖ ^ (m - 1) < 2 * (m : ℝ) := (hU_props β hβ).2
          have h1 : (‖β‖ ^ (m - 1)) ^ 2 / (4 * (m : ℝ)) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hβub, hm_pos, pow_nonneg (norm_nonneg β) (m - 1)]
          have hu_pow : u ^ (m - 1) = 1 / 4 := by
            dsimp [u]
            rw [← 𝔇               ]
            have : ((m - 1 : ℕ) : ℝ) * -(𝒥        4 / ((m - 1 : ℕ) : ℝ)) = -𝒥        4 := by
              field_simp [hm1_pos.ne']
            rw [this, 𝔏           , 𝖅            (by norm_num)]; norm_num
          linarith
        exact le_of_pow_le_pow_left₀ (by omega : m - 1 ≠ 0) (𝓽            _).le hpow_le
      have hsum_le : ‖Mterm β β‖ ≤ ∑ k ∈ 𝒜            (m - 1), u ^ k := by
        calc ‖Mterm β β‖ ≤ ∑ k ∈ 𝒜            (m - 1), ‖z ^ k‖ := norm_sum_le _ _
          _ = ∑ k ∈ 𝒜            (m - 1), ‖z‖ ^ k := by simp_rw [norm_pow]
          _ ≤ ∑ k ∈ 𝒜            (m - 1), u ^ k :=
              𝒷                 fun k _ => pow_le_pow_left₀ (norm_nonneg z) hz_le_u k
      have hgeom : ∑ k ∈ 𝒜            (m - 1), u ^ k ≤ (1 - u)⁻¹ := by
        rw [geom_sum_eq hu_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hu_nn : 0 ≤ u ^ (m - 1) := by positivity
        have h1 : 1 - u ^ (m - 1) ≤ 1 := by linarith
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right h1 (by linarith)
      have hinv_ub : (1 - u)⁻¹ ≤ 1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4 := by
        let x : ℝ := 𝒥        4 / ((m - 1 : ℕ) : ℝ)
        have hx_pos : 0 < x := div_pos (𝓼            (by norm_num)) hm1_pos
        have hexp : 1 + x ≤ 𝒵        x := by linarith [𝓸                   x]
        have hu_ub : u ≤ (1 + x)⁻¹ := by
          dsimp [u]; rw [𝔏           ]
          exact inv_anti₀ (by linarith) hexp
        have h1u_lb : x / (1 + x) ≤ 1 - u := by
          have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
          linarith
        have hinv : (1 - u)⁻¹ ≤ (x / (1 + x))⁻¹ := inv_anti₀ (by positivity) h1u_lb
        have hsimp : (x / (1 + x))⁻¹ = 1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4 := by
          dsimp [x]
          have hl4 : 𝒥        4 ≠ 0 := (𝓼            (by norm_num)).ne'
          field_simp [hm1_pos.ne', hl4]; ring
        linarith
      linarith
    -- 2. Off-diagonal bound: `∑ γ ∈ U.erase β, ‖Mterm β γ‖ ≤ (5/4) * r * m * (1 + log (m/2))`
    have hoff : ∑ γ ∈ U.erase β, ‖Mterm β γ‖ ≤
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) := by
      have hterm_ub : ∀ γ ∈ U.erase β,
          ‖Mterm β γ‖ ≤ (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
        intro γ hγ
        have hγU : γ ∈ U := 𝕔                       hγ
        have hne : β ≠ γ := (𝔊                      hγ).symm
        let z : ℂ := β * starRingEnd ℂ γ / ((r ^ 2 : ℝ) : ℂ)
        have hz_norm_lt1 : ‖z‖ ^ (m - 1) < 1 / 4 := by
          have h1 : ‖z‖ = ‖β‖ * ‖γ‖ / r ^ 2 := by
            dsimp [z]
            rw [norm_div, norm_mul, 𝕬                , 𝔩                ,
              𝕮                   (sq_nonneg r)]
          rw [h1, div_pow, mul_pow, ← pow_mul, mul_comm 2 (m - 1), pow_mul, hr_pow]
          have hβub := (hU_props β hβ).2
          have hγub := (hU_props γ hγU).2
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hβub, hγub, hm_pos, pow_nonneg (norm_nonneg β) (m - 1), pow_nonneg (norm_nonneg γ) (m - 1)]
        have hz_ne1 : z ≠ 1 := by
          intro h1
          rw [h1, norm_one, one_pow] at hz_norm_lt1
          norm_num at hz_norm_lt1
        have hM_eq : Mterm β γ = (1 - z ^ (m - 1)) / (1 - z) := by
          dsimp [Mterm, z]
          rw [geom_sum_eq hz_ne1, ← neg_div_neg_eq, neg_sub, neg_sub]
        have hnum_ub : ‖1 - z ^ (m - 1)‖ ≤ 5 / 4 := by
          calc ‖1 - z ^ (m - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (m - 1)‖ := norm_sub_le _ _
            _ = 1 + ‖z‖ ^ (m - 1) := by rw [norm_one, norm_pow]
            _ ≤ 5 / 4 := by linarith
        obtain ⟨φ, hφ_le, hφ_exp, hφ_lb⟩ := hslot_sep β hβ γ hγU hne
        have hz_polar : z = ((‖β‖ * ‖γ‖ / r ^ 2 : ℝ) : ℂ) * 𝒲           ((φ : ℂ) * Complex.I) := by
          dsimp [z]
          have hβp := (𝓀                              β).symm
          have hγp := (𝓀                              γ).symm
          have hγc : starRingEnd ℂ γ = (‖γ‖ : ℂ) * 𝒲           ((-(γ.arg : ℝ) : ℂ) * Complex.I) := by
            conv_lhs => rw [hγp]
            rw [map_mul, Ĩ                  , ← ħ               ]
            simp
          conv_lhs => rw [hβp, hγc]
          rw [hφ_exp]
          have hexp_eq : 𝒲           ((β.arg : ℂ) * Complex.I) *
              𝒲           ((-(γ.arg : ℝ) : ℂ) * Complex.I) =
              𝒲           (((β.arg - γ.arg : ℝ) : ℂ) * Complex.I) := by
            rw [← 𝔲              ]; congr 1; push_cast; ring
          push_cast
          calc (‖β‖ : ℂ) * 𝒲           ((β.arg : ℂ) * Complex.I) *
                ((‖γ‖ : ℂ) * 𝒲           ((-(γ.arg : ℝ) : ℂ) * Complex.I)) / (r : ℂ) ^ 2
              = ((‖β‖ : ℂ) * (‖γ‖ : ℂ) / (r : ℂ) ^ 2) *
                (𝒲           ((β.arg : ℂ) * Complex.I) *
                  𝒲           ((-(γ.arg : ℝ) : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [hexp_eq, 𝔤                 ]
        have hden_lb : 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ)) ≤ ‖1 - z‖ := by
          rw [hz_polar]
          have hu_ge : 1 / r ^ 2 ≤ ‖β‖ * ‖γ‖ / r ^ 2 := by
            apply div_le_div_of_nonneg_right _ (sq_nonneg r)
            have h1 := (hU_props β hβ).1; have h2 := (hU_props γ hγU).1
            nlinarith only [h1, h2]
          have hsqrt : 1 / r ≤ 𝔞         (‖β‖ * ‖γ‖ / r ^ 2) := by
            rw [← Ň            (by positivity : (0 : ℝ) ≤ 1 / r)]
            apply ŉ                
            rw [div_pow, one_pow]; exact hu_ge
          have hchord := norm_one_sub_mul_exp_ge (‖β‖ * ‖γ‖ / r ^ 2) φ (by positivity) hφ_le
          have hpi : 0 < Real.pi := 𝒻          
          calc 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ))
              = 2 * (1 / r) * (Real.pi * (circDist m (slot β) (slot γ) : ℝ) / (m : ℝ)) / Real.pi := by
                  field_simp [hpi.ne', hr_pos.ne', hm_pos.ne']
            _ ≤ 2 * 𝔞         (‖β‖ * ‖γ‖ / r ^ 2) * |φ| / Real.pi := by
                  apply div_le_div_of_nonneg_right _ hpi.le
                  have h1 : 2 * (1 / r) ≤ 2 * 𝔞         (‖β‖ * ‖γ‖ / r ^ 2) := by linarith
                  exact mul_le_mul h1 hφ_lb (by positivity) (by positivity)
            _ ≤ _ := hchord
        have ht_pos : (0 : ℝ) < (circDist m (slot β) (slot γ) : ℝ) := by
          exact_mod_cast circDist_pos_of_ne m (slot β) (slot γ) (fun he => hne (hslot_inj hβ hγU he))
        have hden_pos : 0 < 2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ)) := by positivity
        rw [hM_eq, norm_div]
        calc ‖1 - z ^ (m - 1)‖ / ‖1 - z‖
            ≤ (5 / 4 : ℝ) / (2 * (circDist m (slot β) (slot γ) : ℝ) / (r * (m : ℝ))) :=
              div_le_div₀ (by norm_num) hnum_ub hden_pos hden_lb
          _ = (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
              field_simp [ht_pos.ne', hr_pos.ne', hm_pos.ne']; ring
      calc ∑ γ ∈ U.erase β, ‖Mterm β γ‖
          ≤ ∑ γ ∈ U.erase β, (5 / 8 : ℝ) * r * (m : ℝ) / (circDist m (slot β) (slot γ) : ℝ) :=
            𝒷                 hterm_ub
        _ = (5 / 8 : ℝ) * r * (m : ℝ) *
            ∑ γ ∈ U.erase β, (1 : ℝ) / (circDist m (slot β) (slot γ) : ℝ) := by
            rw [𝓂             ]; refine 𝒱                rfl fun _ _ => by ring
        _ ≤ (5 / 8 : ℝ) * r * (m : ℝ) *
            ∑ b ∈ (𝓎           : Finset (Fin m)).erase (slot β),
              (1 : ℝ) / (circDist m (slot β) b : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hmap_sub : (U.erase β).image slot ⊆ (𝓎           : Finset (Fin m)).erase (slot β) := by
              intro b hb
              obtain ⟨γ, hγ, rfl⟩ := Ľ.mp                hb
              rw [ľ               ]
              exact ⟨fun he => 𝔊                      hγ (hslot_inj (𝕔                       hγ) hβ he),
                ĺ               _⟩
            have hinj_e : 𝕼         slot ((U.erase β : Finset ℂ) : Set ℂ) :=
              hslot_inj.mono (ŀ.mpr                 (𝕦                   β U))
            rw [← ı                (f := fun b : Fin m => (1 : ℝ) / (circDist m (slot β) b : ℝ)) hinj_e]
            exact 𝔙                                     hmap_sub (fun _ _ _ => by positivity)
        _ ≤ (5 / 8 : ℝ) * r * (m : ℝ) *
            (2 * ∑ t ∈ 𝕪          1 (m / 2), (1 : ℝ) / (t : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hfib :
                ∑ b ∈ (𝓎           : Finset (Fin m)).erase (slot β),
                  (1 : ℝ) / (circDist m (slot β) b : ℝ) =
                ∑ t ∈ 𝕪          1 (m / 2),
                  ∑ b ∈ ((𝓎           : Finset (Fin m)).erase (slot β)).filter
                    (fun b => circDist m (slot β) b = t),
                    (1 : ℝ) / (circDist m (slot β) b : ℝ) := by
              exact (Ĳ                              
                (g := fun b : Fin m => circDist m (slot β) b)
                (fun b hb => by
                  rw [𝕻             ]
                  exact ⟨circDist_pos_of_ne m (slot β) b (𝔊                      hb).symm,
                    circDist_le_half m (slot β) b⟩) _).symm
            rw [hfib, 𝓂             ]
            refine 𝒷                 fun t ht => ?_
            have ht1 : 1 ≤ t := (𝕻.mp              ht).1
            have hconst : ∑ b ∈ ((𝓎           : Finset (Fin m)).erase (slot β)).filter
                (fun b => circDist m (slot β) b = t), (1 : ℝ) / (circDist m (slot β) b : ℝ) =
                (((𝓎           : Finset (Fin m)).erase (slot β)).filter
                  (fun b => circDist m (slot β) b = t)).card * ((1 : ℝ) / (t : ℝ)) := by
              rw [← nsmul_eq_mul, ← 𝕳               ]
              refine 𝒱                rfl fun b hb => ?_
              rw [(𝕯.mp                 hb).2]
            rw [hconst]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub_f : ((𝓎           : Finset (Fin m)).erase (slot β)).filter
                (fun b => circDist m (slot β) b = t) ⊆
                (𝓎           : Finset (Fin m)).filter (fun b => circDist m (slot β) b = t) :=
              Ŀ                           _ (𝕦                   _ _)
            exact_mod_cast (𝕧                   hsub_f).trans (card_circDist_eq_le_two m (slot β) t ht1)
        _ ≤ (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) := by
            have hharm := harmonic_le_one_add_log (m / 2) (by omega)
            have hrm : 0 ≤ (5 / 8 : ℝ) * r * (m : ℝ) := by positivity
            nlinarith only [hharm, hrm]
    linarith
  -- Combine `d₁^2 * cr ≤ d₁ * row_ub` to get `d₁ < 2.7 * (log m + 2)^2`!
  have hd1_cr_le : (d₁ : ℝ) * cr ≤
      (1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
      (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) := by
    have h1 : (d₁ : ℝ) ^ 2 * cr ≤
        (d₁ : ℝ) * ((1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
          (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ))) := by
      calc (d₁ : ℝ) ^ 2 * cr
          ≤ ∑ β ∈ S, ∑ γ ∈ U, ‖Mterm β γ‖ := hLHS.trans hRHS_eq
        _ ≤ ∑ _β ∈ S, ((1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
              (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ))) :=
            𝒷                 fun β hβ => hrow_ub β (hSU hβ)
        _ = (d₁ : ℝ) * _ := by rw [𝕳               , hS_card, nsmul_eq_mul]
    have h2 : (d₁ : ℝ) * ((d₁ : ℝ) * cr) ≤
        (d₁ : ℝ) * ((1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
          (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ))) := by linarith
    exact le_of_mul_le_mul_left h2 hd1_posR
  -- Translate into pure inequality in `x = Real.log m` and contradict `2^m < m^(d₁ + 2)`!
  let x : ℝ := 𝒥        (m : ℝ)
  have hm4200R : (4200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4200
  have hlog2_lb : (69 / 100 : ℝ) < 𝒥        2 := by linarith [Ŗ                 ]
  have hlog2_ub : 𝒥        2 < (7 / 10 : ℝ) := by linarith [𝕰                 ]
  have hlog4_eq : 𝒥        4 = 2 * 𝒥        2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, 𝔬           ]; ring
  have hlog4_lb : (138 / 100 : ℝ) < 𝒥        4 := by linarith
  have hlog4m_eq : 𝒥        (4 * (m : ℝ)) = x + 2 * 𝒥        2 := by
    rw [𝖃            (by norm_num) hm_pos.ne', hlog4_eq]; ring
  have hlog4m_ub : 𝒥        (4 * (m : ℝ)) < x + 14 / 10 := by linarith
  have hlogm2_ub : 𝒥        ((m / 2 : ℕ) : ℝ) ≤ x - 69 / 100 := by
    have h1 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have h2 : 𝒥        ((m / 2 : ℕ) : ℝ) ≤ 𝒥        ((m : ℝ) / 2) :=
      ř               (by exact_mod_cast (by omega : 0 < m / 2)) h1
    rw [𝖄            hm_pos.ne' (by norm_num)] at h2
    linarith
  have hx_ge : (829 / 100 : ℝ) < x := by
    have hexp8 : 𝒵        8 < 2981 := by
      have h1 : 𝒵        1 < 27182818286 / 10000000000 := by linarith [Ş                 ]
      have h2 : 𝒵        8 = (𝒵        1) ^ 8 := by rw [← 𝔇               ]; norm_num
      rw [h2]
      calc (𝒵        1) ^ 8 < (27182818286 / 10000000000 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ h1 (𝓽            1).le (by norm_num)
        _ < 2981 := by norm_num
    have hexp029 : 𝒵        (29 / 100) ≤ 100 / 71 := by
      have h := 𝓸                   (-(29 / 100 : ℝ))
      rw [𝔏           ] at h
      have h1 : (71 / 100 : ℝ) ≤ (𝒵        (29 / 100))⁻¹ := by linarith
      have h2 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 71 / 100) (𝓽            _)).mp h1
      norm_num at h2
      exact h2
    have hexp_lt : 𝒵        (829 / 100) < (m : ℝ) := by
      have hsplit : 𝒵        (829 / 100) = 𝒵        8 * 𝒵        (29 / 100) := by
        rw [← 𝖆           ]; norm_num
      rw [hsplit]
      have : 𝒵        8 * 𝒵        (29 / 100) < 2981 * (100 / 71) := by
        nlinarith only [hexp8, hexp029, 𝓽            (29 / 100)]
      linarith
    rw [← Ś            (829 / 100)]
    exact 𝕽               (𝓽            _) hexp_lt
  have hx_pos : 0 < x := by linarith
  -- Upper bound on `d₁`: `d₁ < 28 / 10 * (x + 2)^2`
  have hd1_ub : (d₁ : ℝ) < (28 / 10 : ℝ) * (x + 2) ^ 2 := by
    have hm_ratio : (m : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 4200 / 4199 := by
      rw [div_le_div_iff₀ hm1_pos (by norm_num)]
      have hm_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [𝓃            (by omega)]; simp
      rw [hm_eq]; linarith
    have hrow_simp :
        (1 + ((m - 1 : ℕ) : ℝ) / 𝒥        4) +
        (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) ≤
        ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) := by
      have h1 : 1 ≤ ((m - 1 : ℕ) : ℝ) * (1 / 4000) := by
        have : (4199 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4199 ≤ m - 1)
        linarith
      have h2 : ((m - 1 : ℕ) : ℝ) / 𝒥        4 ≤ ((m - 1 : ℕ) : ℝ) * (73 / 100) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [hlog4_lb, hm1_pos]
      have h3 : (5 / 4 : ℝ) * r * (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (1265 / 1000) := by
        have hm_le' : (m : ℝ) ≤ (4200 / 4199 : ℝ) * ((m - 1 : ℕ) : ℝ) :=
          (div_le_iff₀ hm1_pos).mp hm_ratio
        nlinarith only [hr_le, hm_le', hm1_pos, hm_pos, hr_pos]
      have h4 : 0 ≤ 1 + 𝒥        ((m / 2 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m / 2)
        linarith [ŗ               this]
      have h5 : (5 / 4 : ℝ) * r * (m : ℝ) * (1 + 𝒥        ((m / 2 : ℕ) : ℝ)) ≤
          ((m - 1 : ℕ) : ℝ) * (1265 / 1000) * (x + 31 / 100) := by
        nlinarith only [h3, h4, hlogm2_ub, hm1_pos, hx_pos]
      nlinarith only [h1, h2, h5, hm1_pos, hx_pos]
    have hcr_pos : 0 < (15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * 𝒥        (4 * (m : ℝ))) := by
      have : 0 < 𝒥        (4 * (m : ℝ)) := 𝓼            (by linarith)
      positivity
    have hd1_mul :
        (d₁ : ℝ) * ((15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))) ≤
        ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) :=
      le_trans (mul_le_mul_of_nonneg_left hcr_lb hd1_posR.le) (le_trans hd1_cr_le hrow_simp)
    have hcancel : (d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))) ≤
        127 / 100 * x + 115 / 100 := by
      apply le_of_mul_le_mul_left _ hm1_pos
      calc ((m - 1 : ℕ) : ℝ) * ((d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))))
          = (d₁ : ℝ) * ((15 / 16 : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))) := by ring
        _ ≤ ((m - 1 : ℕ) : ℝ) * (127 / 100 * x + 115 / 100) := hd1_mul
    have hlog4m_pos : 0 < 𝒥        (4 * (m : ℝ)) := 𝓼            (by linarith)
    have hd1_le2 : (d₁ : ℝ) ≤ (32 / 15 : ℝ) * 𝒥        (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) := by
      have h1 : (d₁ : ℝ) * (15 / 32 : ℝ) / 𝒥        (4 * (m : ℝ)) ≤ 127 / 100 * x + 115 / 100 := by
        linarith [show (d₁ : ℝ) * ((15 / 16 : ℝ) / (2 * 𝒥        (4 * (m : ℝ)))) =
          (d₁ : ℝ) * (15 / 32 : ℝ) / 𝒥        (4 * (m : ℝ)) by ring]
      have h2 := (div_le_iff₀ hlog4m_pos).mp h1
      linarith
    have hprod_lt : (32 / 15 : ℝ) * 𝒥        (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) <
        (28 / 10 : ℝ) * (x + 2) ^ 2 := by
      have h1 : (32 / 15 : ℝ) * 𝒥        (4 * (m : ℝ)) * (127 / 100 * x + 115 / 100) <
          (32 / 15 : ℝ) * (x + 14 / 10) * (127 / 100 * x + 115 / 100) := by
        nlinarith only [hlog4m_ub, hx_pos]
      have h2 : (32 / 15 : ℝ) * (x + 14 / 10) * (127 / 100 * x + 115 / 100) ≤
          (28 / 10 : ℝ) * (x + 2) ^ 2 := by
        nlinarith only [hx_pos]
      linarith
    linarith
  -- Lower bound on `d₁` from `2^m < m^(d₁ + 2)`:
  have hd1_lb : (69 / 100 : ℝ) * (m : ℝ) < ((d₁ : ℝ) + 2) * x := by
    have hR : ((2 : ℝ) ^ m) < ((m : ℝ) ^ (d₁ + 2)) := by exact_mod_cast hlb
    have hlog := 𝕽               (by positivity) hR
    rw [𝔬           , 𝔬           ] at hlog
    push_cast at hlog
    nlinarith only [hlog, hlog2_lb, hm_pos]
  -- Compare `(69/100) * exp(8 + y)` vs `(2.8 * (x+2)^2 + 2) * x`!
  let y : ℝ := x - 8
  have hy : (29 / 100 : ℝ) < y := by dsimp [y]; linarith
  have hexp8_lb : (2980 : ℝ) < 𝒵        8 := by
    have h1 : (27182818283 / 10000000000 : ℝ) < 𝒵        1 := by linarith [ş                 ]
    have h2 : 𝒵        8 = (𝒵        1) ^ 8 := by rw [← 𝔇               ]; norm_num
    rw [h2]
    calc (2980 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 8 := by norm_num
      _ < (𝒵        1) ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 8 ≠ 0)
  have hexp_y : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ 𝒵        y := by
    have h := ņ                         (by linarith : 0 ≤ y) 4
    simp only [𝓯                    , Ĺ                , ĵ               , zero_add,
      pow_zero, Nat.factorial_zero, 𝕡           , div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h3] at h
    linarith
  have hm_eq_exp : (m : ℝ) = 𝒵        8 * 𝒵        y := by
    rw [← 𝖆           , show (8 : ℝ) + y = x by dsimp [y]; ring, 𝖅            hm_pos]
  have hm_lb : 2980 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) < (m : ℝ) := by
    rw [hm_eq_exp]
    have hpos : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
    nlinarith only [hexp8_lb, hexp_y, hpos]
  have hpoly : ((28 / 10 : ℝ) * (x + 2) ^ 2 + 2) * x <
      (69 / 100 : ℝ) * (2980 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) := by
    have hx_eq : x = y + 8 := by dsimp [y]; ring
    rw [hx_eq]
    let u : ℝ := y - 29 / 100
    have hu : 0 < u := by dsimp [u]; linarith
    have hy_eq : y = u + 29 / 100 := by dsimp [u]; ring
    rw [hy_eq]
    nlinarith only [hu, sq_nonneg u, mul_nonneg hu.le (sq_nonneg u)]
  nlinarith only [hd1_ub, hd1_lb, hm_lb, hpoly, hx_pos]

end OMA.BorisovSquarefree

open Polynomial OMA.R_OeisA217785_conjecture_1_R1 OMA.BorisovSquarefree in
theorem OMA.solution : OMA.R_OeisA217785_conjecture_1_R1.H2 := by
  intro n hn hsq hnp
  let m := n + 2
  have hm6 : 6 ≤ m := by
    by_contra hlt
    have : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases this with h | h | h
    · exact hnp (by change 𝖑         m; rw [h]; decide)
    · have : 2 * 2 ∣ m := by omega
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 this)
    · exact hnp (by change 𝖑         m; rw [h]; decide)
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (isPrimitive_polyS n)).mp ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := 𝔍                                      hu
    rw [natDegree_polyS] at this
    omega
  · by_contra hcon
    push Not at hcon
    -- Normalize `A.coeff 0 = 1` and `B.coeff 0 = 1`
    have hc0 : A.coeff 0 * B.coeff 0 = 1 := by
      rw [← 𝖘                        , ← hAB, coeff_polyS, if_pos (𝓑           _)]; simp
    have hunit : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hc0)
    suffices hnorm : ∀ A' B' : ℤ[X], A' * B' = OeisA217785.polyS n →
        ¬ IsUnit A' → ¬ IsUnit B' → A'.coeff 0 = 1 → B'.coeff 0 = 1 → False by
      rcases hunit with h1 | h1
      · have hB1 : B.coeff 0 = 1 := by rw [h1, one_mul] at hc0; exact hc0
        exact hnorm A B hAB.symm hcon.1 hcon.2 h1 hB1
      · have hB1 : B.coeff 0 = -1 := by rw [h1] at hc0; linarith
        exact hnorm (-A) (-B) (by rw [neg_mul_neg, hAB])
          (fun hu => hcon.1 (by simpa using hu.neg)) (fun hu => hcon.2 (by simpa using hu.neg))
          (by rw [𝕆                   , h1]; norm_num) (by rw [𝕆                   , hB1]; norm_num)
    intro A' B' hAB' hAu hBu hA0 hB0
    have hdA : 1 ≤ A'.natDegree := one_le_natDegree_of_not_isUnit n A' B' hAB' hAu
    have hdB : 1 ≤ B'.natDegree := one_le_natDegree_of_not_isUnit n B' A' (by rw [mul_comm, hAB']) hBu
    -- WLOG `A'.natDegree ≤ B'.natDegree`
    suffices hwlog : ∀ P Q : ℤ[X], P * Q = OeisA217785.polyS n →
        P.coeff 0 = 1 → Q.coeff 0 = 1 → 1 ≤ P.natDegree → 1 ≤ Q.natDegree →
        P.natDegree ≤ Q.natDegree → False by
      rcases le_total A'.natDegree B'.natDegree with hle | hle
      · exact hwlog A' B' hAB' hA0 hB0 hdA hdB hle
      · exact hwlog B' A' (by rw [mul_comm, hAB']) hB0 hA0 hdB hdA hle
    intro P Q hPQ hP0 hQ0 hdP hdQ hPQ_deg
    let f := P.reverse
    let g := Q.reverse
    have hrevP := reverse_monic_props P hP0
    have hrevQ := reverse_monic_props Q hQ0
    have hfg : f * g = (OeisA217785.polyS n).reverse := by
      rw [← 𝔜                               , hPQ]
    have hd_sum : f.natDegree + g.natDegree = n := by
      have h0 : (OeisA217785.polyS n).coeff 0 = 1 := by
        rw [coeff_polyS, if_pos (𝓑           _)]; simp
      rw [← 𝔳                        hrevP.1.ne_zero hrevQ.1.ne_zero, hfg,
        (reverse_monic_props _ h0).2.1, natDegree_polyS]
    have hd1_pos : 1 ≤ f.natDegree := hrevP.2.1 ▸ hdP
    have hd2_pos : 1 ≤ g.natDegree := hrevQ.2.1 ▸ hdQ
    have hd1_half : 2 * f.natDegree ≤ n := by
      have : f.natDegree ≤ g.natDegree := by rw [hrevP.2.1, hrevQ.2.1]; exact hPQ_deg
      omega
    have ha_pos : 0 < f.eval 0 := by
      rw [hrevP.2.2.1]; exact leadingCoeff_pos_of_dvd_polyS n P Q hPQ hP0
    have hb_pos : 0 < g.eval 0 := by
      rw [hrevQ.2.2.1]; exact leadingCoeff_pos_of_dvd_polyS n Q P (by rw [mul_comm, hPQ]) hQ0
    let a : ℕ := (f.eval 0).toNat
    let b : ℕ := (g.eval 0).toNat
    have ha_cast : (a : ℤ) = f.eval 0 := 𝔨                   ha_pos.le
    have hb_cast : (b : ℤ) = g.eval 0 := 𝔨                   hb_pos.le
    have ha2 : 2 ≤ a := by
      have h := two_le_natAbs_leadingCoeff n P Q hPQ hdP
      rw [← hrevP.2.2.1, ← ha_cast, 𝕷                 ] at h
      exact h
    have hb2 : 2 ≤ b := by
      have h := two_le_natAbs_leadingCoeff n Q P (by rw [mul_comm, hPQ]) hdQ
      rw [← hrevQ.2.2.1, ← hb_cast, 𝕷                 ] at h
      exact h
    have hab : a * b = m - 1 := by
      have h1 : P.leadingCoeff * Q.leadingCoeff = ((n + 1 : ℕ) : ℤ) := by
        rw [← 𝖞                          , hPQ, 𝓊                      , natDegree_polyS,
          coeff_polyS, if_pos le_rfl]
        push_cast; ring
      rw [← hrevP.2.2.1, ← hrevQ.2.2.1, ← ha_cast, ← hb_cast] at h1
      have h2 : a * b = n + 1 := by exact_mod_cast h1
      omega
    -- Eval identities for `f` and `g`
    obtain ⟨hwin_f, hid_f⟩ := factor_eval_identities n hn P Q hPQ hP0 hQ0 hdP
    obtain ⟨hwin_g, hid_g⟩ := factor_eval_identities n hn Q P (by rw [mul_comm, hPQ]) hQ0 hP0 hdQ
    let f1 : ℤ := f.eval (1 : ℤ)
    let g1 : ℤ := g.eval (1 : ℤ)
    have hf1_pos : (0 : ℝ) < (f1 : ℝ) := by
      have := aeval_real_pos_of_dvd_polyS n P Q hPQ hP0 1 (by norm_num)
      rwa [show (f1 : ℝ) = 𝒞                (1 : ℝ) P by
        dsimp [f1]; rw [hrevP.2.2.2]; simp [𝒴                   ]]
    have hg1_pos : (0 : ℝ) < (g1 : ℝ) := by
      have := aeval_real_pos_of_dvd_polyS n Q P (by rw [mul_comm, hPQ]) hQ0 1 (by norm_num)
      rwa [show (g1 : ℝ) = 𝒞                (1 : ℝ) Q by
        dsimp [g1]; rw [hrevQ.2.2.2]; simp [𝒴                   ]]
    have hfg1 : (2 : ℝ) * ((f1 : ℝ) * (g1 : ℝ)) = ((m - 1 : ℕ) : ℝ) * (m : ℝ) := by
      have h1 : f1 * g1 = (OeisA217785.polyS n).eval 1 := by
        dsimp [f1, g1]; rw [hrevP.2.2.2, hrevQ.2.2.2, ← 𝓰                  , hPQ]
      have h2 := two_mul_eval_one_polyS n
      rw [← h1] at h2
      have h3 : (2 : ℝ) * ((f1 : ℝ) * (g1 : ℝ)) = ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rwa [show n + 1 = m - 1 by omega] at h3
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hwin_f' : ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) < (a : ℝ) ^ m := by
      have h1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) < ((f.eval (0 : ℤ) : ℤ) : ℝ) ^ m := hwin_f
      rwa [← ha_cast] at h1
    have hwin_g' : ((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ) < (b : ℝ) ^ m := by
      have h1 : ((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ) < ((g.eval (0 : ℤ) : ℤ) : ℝ) ^ m := hwin_g
      rwa [← hb_cast] at h1
    have hid_f' : ∑ j ∈ 𝒜            (f.natDegree + 1),
        f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (f.natDegree - j) = (a : ℤ) ^ m := by
      have h1 : ∑ j ∈ 𝒜            (f.natDegree + 1),
          f.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (f.natDegree - j) = (f.eval (0 : ℤ)) ^ m := hid_f
      rwa [← ha_cast] at h1
    have hid_g' : ∑ j ∈ 𝒜            (g.natDegree + 1),
        g.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (g.natDegree - j) = (b : ℤ) ^ m := by
      have h1 : ∑ j ∈ 𝒜            (g.natDegree + 1),
          g.coeff j * ((m - 1 : ℕ) : ℤ) ^ j * (m : ℤ) ^ (g.natDegree - j) = (g.eval (0 : ℤ)) ^ m := hid_g
      rwa [← hb_cast] at h1
    -- Upper bound `a^m < 2 * (m - 1)^d₁ * f(1)` from multiplying `hwin_f` and `hwin_g`
    have hwin_f_ub : (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := by
      have hprod : (a : ℝ) ^ m * (b : ℝ) ^ m = ((m - 1 : ℕ) : ℝ) ^ m := by
        rw [← mul_pow]; exact_mod_cast congrArg (· ^ m) hab
      have h2 : (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) <
          ((m - 1 : ℕ) : ℝ) ^ m := by
        rw [← hprod]
        exact mul_lt_mul_of_pos_left hwin_g' (by positivity)
      have hm_eq : m = f.natDegree + g.natDegree + 2 := by omega
      have h3 : ((m - 1 : ℕ) : ℝ) ^ m =
          ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree * ((m - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hm_eq, pow_add, pow_add]
      have h4 : ((m - 1 : ℕ) : ℝ) ^ 2 < 2 * ((f1 : ℝ) * (g1 : ℝ)) := by
        rw [hfg1]
        have : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
        nlinarith
      have h5 : (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) <
          (2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ)) *
            (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ)) := by
        calc (a : ℝ) ^ m * (((m - 1 : ℕ) : ℝ) ^ g.natDegree * (g1 : ℝ))
            < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree * ((m - 1 : ℕ) : ℝ) ^ 2 := by
              rwa [← h3]
          _ < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * ((m - 1 : ℕ) : ℝ) ^ g.natDegree *
              (2 * ((f1 : ℝ) * (g1 : ℝ))) :=
              mul_lt_mul_of_pos_left h4 (by positivity)
          _ = _ := by ring
      exact lt_of_mul_lt_mul_right h5 (by positivity)
    have hf1_ub : 2 * (f1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (m : ℝ) := by
      have hg1_ge1 : (1 : ℝ) ≤ (g1 : ℝ) := by
        have : (1 : ℤ) ≤ g1 := by
          have : (0 : ℤ) < g1 := by exact_mod_cast hg1_pos
          omega
        exact_mod_cast this
      nlinarith
    have hwin_nat : (m - 1) ^ f.natDegree < a ^ m ∧ a ^ m < 2 * (m - 1) ^ (f.natDegree + 2) := by
      constructor
      · have h1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree < (a : ℝ) ^ m := by
          have hf1_ge1 : (1 : ℝ) ≤ (f1 : ℝ) := by
            have : (0 : ℤ) < f1 := by exact_mod_cast hf1_pos
            exact_mod_cast (show (1 : ℤ) ≤ f1 by omega)
          nlinarith [pow_nonneg hm1_pos.le f.natDegree]
        exact_mod_cast h1
      · have h1 : (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ (f.natDegree + 2) := by
          have hm_le : (m : ℝ) < 2 * ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m < 2 * (m - 1))
          calc (a : ℝ) ^ m < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := hwin_f_ub
            _ = ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (2 * (f1 : ℝ)) := by ring
            _ ≤ ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hf1_ub (by positivity)
            _ < ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (2 * ((m - 1 : ℕ) : ℝ))) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hm_le hm1_pos) (by positivity)
            _ = 2 * ((m - 1 : ℕ) : ℝ) ^ (f.natDegree + 2) := by rw [pow_add, pow_two]; ring
        exact_mod_cast h1
    by_cases hm_lt : m < 4200
    · obtain ⟨hcop, hmod_b, hmod_am⟩ := congruences_of_eval_identity m f.natDegree a b f
        hm6 ha2 hb2 hab hrevP.1 rfl ha_cast.symm hid_f'
      obtain ⟨_, hmod_a, hmod_bm⟩ := congruences_of_eval_identity m g.natDegree b a g
        hm6 hb2 ha2 (by rw [mul_comm, hab]) hrevQ.1 rfl hb_cast.symm hid_g'
      have hdvd := (squarefree_degree_and_powerSum n hn hsq f g hrevP.1 hrevQ.1 hfg).1
      exact small_m_impossible m a b f.natDegree hm6 hm_lt hsq ha2 hb2 hab hcop hmod_b hmod_a
        hmod_am hmod_bm hd1_pos (by omega) hdvd hwin_nat
    · have h2lb : 2 ^ m < m ^ (f.natDegree + 2) := by
        have h1 : (2 : ℝ) ^ m < (m : ℝ) ^ (f.natDegree + 2) := by
          have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
          have hm1_lt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          calc (2 : ℝ) ^ m ≤ (a : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) ha2R m
            _ < 2 * ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (f1 : ℝ) := hwin_f_ub
            _ = ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (2 * (f1 : ℝ)) := by ring
            _ ≤ ((m - 1 : ℕ) : ℝ) ^ f.natDegree * (((m - 1 : ℕ) : ℝ) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hf1_ub (by positivity)
            _ < (m : ℝ) ^ f.natDegree * ((m : ℝ) * (m : ℝ)) := by
                have hp1 : ((m - 1 : ℕ) : ℝ) ^ f.natDegree < (m : ℝ) ^ f.natDegree :=
                  pow_lt_pow_left₀ hm1_lt hm1_pos.le (by omega)
                have hp2 : ((m - 1 : ℕ) : ℝ) * (m : ℝ) < (m : ℝ) * (m : ℝ) :=
                  mul_lt_mul_of_pos_right hm1_lt hm_pos
                exact mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
            _ = (m : ℝ) ^ (f.natDegree + 2) := by rw [pow_add, pow_two]
        exact_mod_cast h1
      exact large_m_impossible n (by omega) hsq f g hrevP.1 hrevQ.1 hfg hd1_pos hd1_half h2lb

