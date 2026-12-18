import OMAReductions.R_Erdos981_erdos_981_variants_first_time_R1
open ArithmeticFunction renaming moebius → 𝒳,zeta → 𝓾,zeta_apply_ne → 𝕪,one_apply → 𝕫,mul_apply → 𝕬,moebius_sq_eq_one_of_squarefree → 𝕭,moebius_mul_coe_zeta → 𝕮,moebius_apply_one → 𝕯,isMultiplicative_moebius → 𝕰,abs_moebius_eq_one_of_squarefree → 𝕱
open Complex renaming exp → 𝓫,continuous_ofReal → 𝓰,norm_real → 𝓴,continuous_exp → 𝓵,normSq_eq_norm_sq → 𝔃,norm_intCast → 𝔚,normSq_apply → 𝔛,mul_conj → 𝔩,sq_norm → 𝔭,ofReal_injective → 𝔴,continuous_re → 𝕀,continuous_im → 𝕁,norm_ofNat → 𝕌,ofRealCLM → 𝕒,exp_mul_I → 𝕓,norm_I → 𝕨,sin_neg → 𝖑,reCLM → 𝖒,re → 𝖓,ofReal_neg → 𝖔,norm_natCast → 𝖕,norm_exp_ofReal_mul_I → 𝖖,imCLM → 𝖗,exp_int_mul_two_pi_mul_I → 𝖘,exp_eq_one_iff → 𝖙,exp_conj → 𝖚,exp_add → 𝖛,cos_neg → 𝖜,conj_ofReal → 𝖝,conj_I → 𝖞
open Finset renaming mem_filter → 𝒜,Icc → 𝒞,sum_congr → 𝒢,mem_Icc → 𝒦,range → 𝒩,mem_range → 𝒪,mul_sum → 𝒯,Ico → 𝒱,sum_le_sum → 𝒴,mem_Ico → 𝒶,sum_const → 𝒹,mem_product → 𝒾,sum_mul → 𝓀,sum_comm → 𝓇,sum_le_sum_of_subset_of_nonneg → 𝓈,sum_bij → 𝓏,sum_nonneg → 𝓐,sum_filter → 𝓑,sum_filter_add_sum_filter_not → 𝓙,sum_add_distrib → 𝓚,card_le_card → 𝓦,mem_coe → 𝓧,card_range → 𝓪,prod_le_prod' → 𝓬,disjoint_left → 𝓭,add_sum_erase → 𝓮,mem_image → 𝓯,card_eq_sum_card_fiberwise → 𝓳,mem_erase → 𝓺,sum_ite_eq' → 𝔁,sum_insert → 𝔇,prod_congr → 𝔈,mem_insert → 𝔉,sum_union → 𝔏,mem_union → 𝔐,filter_subset → 𝔞,sum_coe_sort → 𝔡,sum_eq_zero → 𝔦,card_image_of_injective → 𝔪,card_le_card_of_injOn → 𝔯,Iic → 𝔰,mem_Iic → 𝔱,abs_sum_le_sum_abs → 𝔳,card_erase_of_mem → 𝔶,sum_singleton → 𝕄,sum_product → 𝕎,prod_insert → 𝕏,card_filter → 𝕐,prod_const → 𝕛,sum_image → 𝕡,sum_empty → 𝕢,univ_eq_empty → 𝖟,univ → Ā,sum_sigma → ā,sum_product' → Ă,sum_pow' → ă,sum_map → Ą,sum_fiberwise_of_maps_to → ą,sum_apply' → Ć,single_le_sum → ć,range_orderEmbOfFin → Ĉ,prod_union → ĉ,prod_singleton → Ċ,prod_pow → ċ,prod_nonneg → Č,prod_mul_distrib → č,prod_filter_mul_prod_filter_not → Ď,prod_dvd_prod_of_dvd → ď,prod_const_one → Đ,orderEmbOfFin_mem → đ,notMem_empty → Ē,mem_univ → ē,mem_singleton → Ĕ,mem_sigma → ĕ,mem_map → Ė,induction_on → ė,card_univ → Ę,card_product → ę,card_map → Ě,card_le_one → ě,card_fin → Ĝ,card_filter_le → ĝ,card_empty → Ğ,card_bij → ğ,Icc_self → Ġ,Icc_eq_empty → ġ
open Fintype renaming piFinset → 𝓹,mem_piFinset → 𝓻,equivFinOfCardEq → 𝖍,card_piFinset → 𝖎,card_fin → 𝖏,card_coe → 𝖐
open Int renaming cast_mul → 𝔂,cast_zero → 𝔒,natCast_modEq_iff → 𝕍,cast_sum → 𝖄
open MeasureTheory renaming volume → 𝒻
open Nat renaming primesBelow → 𝒬,mul_div_cancel' → 𝒰,totient → 𝒲,Coprime → 𝒵,mem_primesBelow → 𝒷,mem_divisors → 𝒸,not_odd_iff_even → 𝓁,prime_of_mem_primeFactors → 𝓂,le_of_dvd → 𝓃,not_dvd_of_pos_of_lt → 𝓅,cast_nonneg → 𝓋,pos_of_ne_zero → 𝓌,cast_mul → 𝓔,coprime_iff_gcd_eq_one → 𝓖,odd_iff → 𝓗,add_sub_cancel → 𝓘,div_pos → 𝓜,pos_of_dvd_of_pos → 𝓢,support_factorization → 𝓥,div_mul_le_self → 𝓨,cast_pow → 𝓩,mod_eq_of_lt → 𝓲,mul_div_cancel_left → 𝓶,sqrt → 𝓷,card_Icc → 𝓸,div_le_div_right → 𝓿,totient_pos → 𝔀,floor → 𝔄,div_dvd_of_dvd → 𝔅,eq_of_mul_eq_mul_left → 𝔊,cast_le → 𝔍,gcd_dvd_right → 𝔎,cast_zero → 𝔑,gcd_dvd_left → 𝔔,cast_ne_zero → 𝔖,gcd_comm → 𝔘,factorization_mul → 𝔟,prod_primeFactors_pow_factorization → 𝔢,gcd_rec → 𝔣,lt_floor_add_one → 𝔤,mul_le_mul_left → 𝔧,mod_lt → 𝔨,sub_self → 𝔫,floor_le → 𝔬,totient_mul → 𝔲,eq_of_mul_eq_mul_right → 𝔷,gcd_pos_of_pos_left → 𝕃,cast_sub → 𝕆,card_Ico → 𝕊,le_ceil → 𝕕,lcm_pos → 𝕖,lcm_dvd → 𝕗,mul_le_mul_right → 𝕘,mem_primeFactors → 𝕙,chineseRemainder → 𝕚,ceil_lt_add_one → 𝕟,add_eq_zero_iff → 𝕠,squarefree_mul → 𝕥,mod_mod_of_dvd → 𝕦,lt_div_mul_add → 𝕧,sqrt_le_sqrt → 𝕴,lt_of_not_ge → 𝕵,gcd_one_left → 𝕶,sum_totient → 𝕷,ordProj_dvd → 𝕸,gcd_eq_left → 𝕹,cast_ofNat → 𝕼,prime_two → 𝖁,mod_modEq → 𝖂,cast_sum → 𝖃,sqrt_eq → 𝖅,le_sqrt → 𝖆
open Nat.ModEq renaming eq_of_lt_of_lt → 𝓱,cancel_left_of_coprime → 𝔥,cancel_right_of_coprime → 𝖉,add_left → 𝖊
open Real renaming log → 𝒥,sqrt → 𝒽,rpow_add → 𝒿,rpow_le_rpow_of_exponent_le → 𝓆,pi_pos → 𝓊,rpow_nonneg → 𝓍,rpow_pos_of_pos → 𝓎,rpow_natCast → 𝓒,rpow_le_rpow → 𝓓,rpow_mul → 𝓛,log_le_sub_one_of_pos → 𝓠,log_le_log → 𝓣,sqrt_nonneg → 𝓼,norm_eq_abs → 𝓽,log_pos → 𝔗,sin → 𝔵,rpow_two → 𝔸,log_rpow → 𝔹,summable_nat_rpow → 𝕂,rpow_rpow_inv → 𝕝,mul_self_sqrt → 𝕞,sqrt_le_sqrt → 𝕣,rpow_neg_one → 𝕤,one_le_rpow → 𝕩,mul_le_sin → 𝕲,log_nonneg → 𝕳,rpow_sub → 𝕺,mul_rpow → 𝕻,sqrt_sq → 𝕽,sq_sqrt → 𝕾,log_div → 𝕿,dist_eq → 𝖀,exp → 𝖈,sqrt_pos → ĥ,sqrt_mul → Ħ,sqrt_eq_rpow → ħ,sin_pos_of_pos_of_lt_pi → Ĩ,sin_pi_sub → ĩ,rpow_one → Ī,rpow_neg → ī,rpow_lt_rpow_of_exponent_lt → Ĭ,log_pow → ĭ,log_inv → Į,log_exp → į,exp_pos → İ,exp_one_lt_d9 → ı
open ZMod renaming val_natCast → 𝔓,natCast_zmod_val → 𝔜,natCast_mod → 𝔮,natCast_eq_zero_iff → 𝔾,unitOfCoprime → 𝕜,val → 𝖇,ringChar_zmod_n → Ģ,natCast_eq_natCast_iff → ģ,coe_unitOfCoprime → Ĥ


/-!
Proof of `OMA.R_Erdos981_erdos_981_variants_first_time_R1.H2`, completing
`Erdos981.erdos_981.variants.first_time` (Tang and Zhang 2025, arXiv:2512.24631).

We prove the uniform tail estimate for the first-passage time `f' ε p`:
for every `ε > 0` and `δ > 0`, there exists `B > 0` such that eventually as `x → ∞`,
  `(log x / x) * ∑_{p < x} (f' ε p - min B (f' ε p)) < δ`.

Proof architecture (self-contained, elementary):
1. Quadratic Gauss sum Parseval identity `‖G(p, 1)‖^2 = p` and the Pólya-Vinogradov bound
   `|S_M(p)| ≤ √p (1 + log p)` for odd primes `p`, yielding the cutoff `f' ε p ≤ (2/ε) √p log p`.
2. Gallagher's additive large sieve (via 1D Sobolev + Parseval on `[0, 1]`) combined with
   quadratic Gauss sums gives the prime-modulus multiplicative large sieve
   `∑_{p < x odd} |∑_{n=1}^N a_n (n/p)|^2 ≤ (x^2 + π N) ∑ |a_n|^2`.
3. Elementary divisor bound `d(n) ≤ C_K n^{1/K}` and representation-count bounds `c_k(u) ≤ d(u)^{k-1}`,
   plus the square-pair bound `C_2(m) ≤ C m^{5/2} (1 + 2 log m)`.
4. Periodicity and vanishing full-period sum of `k ↦ (D/k)` over odd `k mod 8D` for non-square `D`,
   giving `|∑_{k ≤ Y, odd} (D/k)| ≤ 8D`.
5. Classical Selberg sieve weights `λ_d` on odd squarefree `d ≤ z` (`|λ_d| ≤ 1`,
   `∑ λ_{d1} λ_{d2} / [d1, d2] = 1 / G(z) ≤ 4 / log z`), giving the Range 1 (`B ≤ m ≤ x^{1/20}`)
   4th-moment bound with the `1 / log x` factor.
6. Applying the prime multiplicative large sieve to the 80th moment (`k = 40`) handles all large `m`
   (`x^{1/20} < m ≤ (3/ε) √x log x`) in one shot without Heath-Brown's quadratic large sieve.
-/

open Filter Real Complex Finset
open scoped Topology BigOperators

namespace Erdos981H2

/- ### Section 1: Additive characters, quadratic Gauss sums, and Pólya-Vinogradov -/

noncomputable def eC (t : ℝ) : ℂ := 𝓫           (2 * Real.pi * Complex.I * (t : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← 𝖛              ]; congr 1; push_cast; ring

lemma eC_sub (s t : ℝ) : eC (s - t) = eC s * eC (-t) := by
  rw [sub_eq_add_neg, eC_add]

lemma eC_neg (t : ℝ) : eC (-t) = starRingEnd ℂ (eC t) := by
  unfold eC
  rw [← 𝖚               ]
  congr 1
  simp only [map_mul, map_ofNat, 𝖝                  , 𝖞             , 𝖔                 ]
  ring

lemma eC_mul_neg_eq_one (t : ℝ) : eC t * eC (-t) = 1 := by
  rw [← eC_add, add_neg_cancel, eC_zero]

lemma eC_norm (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact 𝖖                             _

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact 𝖘                                k

lemma eC_nat (k : ℕ) : eC (k : ℝ) = 1 := by
  simpa using eC_int (k : ℤ)

lemma eC_eq_of_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) :
    eC ((a : ℝ) / (q : ℝ)) = eC ((b : ℝ) / (q : ℝ)) := by
  by_cases hq : q = 0
  · subst hq; simp
  have hq' : (q : ℝ) ≠ 0 := 𝔖.mpr                hq
  have hdvd : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := (𝕍.mpr                     h).symm.dvd
  obtain ⟨k, hk⟩ := hdvd
  have hdiff : (a : ℝ) / (q : ℝ) = (b : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hk' : (a : ℝ) - (b : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hq']; linarith
  rw [hdiff, eC_add, eC_int, mul_one]

lemma eC_pow_nat (t : ℝ) (n : ℕ) : (eC t) ^ n = eC ((n : ℝ) * t) := by
  induction n with
  | zero => simp [eC_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← eC_add]
    congr 1; push_cast; ring

lemma sum_eC_range_eq {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ k ∈ 𝒩            q, eC (((k : ℤ) * a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hqR : (q : ℝ) ≠ 0 := 𝔖.mpr                hq.ne'
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have h1 : ∀ k ∈ 𝒩            q, eC (((k : ℤ) * a : ℝ) / (q : ℝ)) = 1 := fun k _ => by
      have harg : ((k : ℤ) * a : ℝ) / (q : ℝ) = (((k : ℤ) * m : ℤ) : ℝ) := by
        have hm' : (a : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        push_cast; rw [hm']; field_simp [hqR]
      rw [harg, eC_int]
    rw [𝒢                rfl h1, 𝒹               , 𝓪                , nsmul_eq_mul, mul_one]
  · let ζ : ℂ := eC ((a : ℝ) / (q : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have harg : 𝓫           (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ)) = 1 := h1
      rw [𝖙                     ] at harg
      obtain ⟨m, hm⟩ := harg
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : ((((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hm]; push_cast; ring
      have heqR : (a : ℝ) / (q : ℝ) = (m : ℝ) := 𝔴                        heq
      have heqZ : a = (q : ℤ) * m := by
        have h2 : (a : ℝ) = (q : ℝ) * (m : ℝ) := by field_simp [hqR] at heqR; linarith
        exact_mod_cast h2
      exact hdvd ⟨m, heqZ⟩
    have hsum : ∑ k ∈ 𝒩            q, eC (((k : ℤ) * a : ℝ) / (q : ℝ)) =
        ∑ k ∈ 𝒩            q, ζ ^ k := by
      refine 𝒢                rfl fun k _ => ?_
      rw [show ζ ^ k = eC ((k : ℝ) * ((a : ℝ) / (q : ℝ))) from eC_pow_nat _ k]
      congr 1; push_cast; ring
    rw [hsum, geom_sum_eq hζ_ne]
    have hpow : ζ ^ q = 1 := by
      rw [show ζ ^ q = eC ((q : ℝ) * ((a : ℝ) / (q : ℝ))) from eC_pow_nat _ q,
        mul_div_cancel₀ _ hqR, eC_int]
    rw [hpow, sub_self, zero_div]

lemma exists_jacobi_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, a < p ∧ jacobiSym (a : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [Ģ                   ]; exact hp2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨x.val, x.val_lt, ?_⟩
  have hleg : legendreSym p (x.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    intro hsq
    apply hx
    rcases hsq with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hxval : ((x.val : ℤ) : ZMod p) = x := by simp
    rw [← hxval]; exact hy
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact hleg

lemma sum_jacobi_range_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ a ∈ 𝒩            p, (jacobiSym (a : ℤ) p : ℂ) = 0 := by
  obtain ⟨g, hg_lt, hg_val⟩ := exists_jacobi_neg_one hp hp2
  have hg_pos : 0 < g := by
    by_contra h0; push Not at h0
    have : g = 0 := by omega
    subst this
    rw [𝔑            , jacobiSym.zero_left hp.one_lt] at hg_val
    norm_num at hg_val
  have hg_cop : 𝒵           g p := (hp.coprime_iff_not_dvd.mpr
    (𝓅                        hg_pos hg_lt)).symm
  let S : ℂ := ∑ a ∈ 𝒩            p, (jacobiSym (a : ℤ) p : ℂ)
  have hS : (jacobiSym (g : ℤ) p : ℂ) * S = S := by
    rw [𝒯             ]
    have hbij : ∑ a ∈ 𝒩            p, (jacobiSym (g : ℤ) p : ℂ) * (jacobiSym (a : ℤ) p : ℂ) =
        ∑ a ∈ 𝒩            p, (jacobiSym (((g * a) % p : ℕ) : ℤ) p : ℂ) := by
      refine 𝒢                rfl fun a _ => ?_
      rw [← 𝔂           , ← jacobiSym.mul_left, jacobiSym.mod_left]
      have heq : ((g : ℤ) * (a : ℤ)) % (p : ℤ) = (((g * a) % p : ℕ) : ℤ) := by push_cast; rfl
      rw [heq]
    rw [hbij]
    refine 𝓏              (fun a _ => (g * a) % p) (fun a _ => 𝒪.mpr                (𝔨          _ hp.pos)) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have ha' := 𝒪.mp                ha
      have hb' := 𝒪.mp                hb
      have hmod : g * a ≡ g * b [MOD p] := hab
      have hcancel : a ≡ b [MOD p] := 𝔥                                hg_cop.symm hmod
      exact 𝓱                        hcancel ha' hb'
    · intro b hb
      have hb' := 𝒪.mp                hb
      have : Fact p.Prime := ⟨hp⟩
      let x : ZMod p := (g : ZMod p)⁻¹ * (b : ZMod p)
      refine ⟨x.val, 𝒪.mpr                x.val_lt, ?_⟩
      have hg_ne : (g : ZMod p) ≠ 0 := by
        intro h0
        have := (𝔾                        g p).mp h0
        exact 𝓅                        hg_pos hg_lt this
      have hprod : ((g * x.val : ℕ) : ZMod p) = (b : ZMod p) := by
        simp only [𝓔           , 𝔜                    , x]
        exact mul_inv_cancel_left₀ hg_ne _
      have hval : ((g * x.val : ℕ) : ZMod p).val = (b : ZMod p).val := congrArg 𝖇        hprod
      rw [𝔓               , 𝔓               , 𝓲                hb'] at hval
      exact hval
  rw [hg_val] at hS
  norm_num at hS
  change S = 0
  linear_combination -hS / 2

noncomputable def gaussSum (p b : ℕ) : ℂ :=
  ∑ a ∈ 𝒩            p, (jacobiSym (a : ℤ) p : ℂ) * eC (((a * b : ℕ) : ℝ) / (p : ℝ))

lemma gaussSum_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (b : ℕ) :
    gaussSum p b = (jacobiSym (b : ℤ) p : ℂ) * gaussSum p 1 := by
  by_cases hdiv : p ∣ b
  · have hjac0 : jacobiSym (b : ℤ) p = 0 := by
      rw [jacobiSym.mod_left]
      have hmod : (b : ℤ) % (p : ℤ) = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hdiv)
      rw [hmod, jacobiSym.zero_left hp.one_lt]
    rw [hjac0]; simp only [𝔒            , zero_mul]
    unfold gaussSum
    have h1 : ∀ a ∈ 𝒩            p, eC (((a * b : ℕ) : ℝ) / (p : ℝ)) = 1 := fun a _ => by
      obtain ⟨k, rfl⟩ := hdiv
      have hpR : (p : ℝ) ≠ 0 := 𝔖.mpr                hp.ne_zero
      rw [show ((a * (p * k) : ℕ) : ℝ) / (p : ℝ) = ((a * k : ℕ) : ℝ) by push_cast; field_simp [hpR]]
      exact eC_nat _
    calc ∑ a ∈ 𝒩            p, (jacobiSym (a : ℤ) p : ℂ) * eC (((a * b : ℕ) : ℝ) / (p : ℝ))
        = ∑ a ∈ 𝒩            p, (jacobiSym (a : ℤ) p : ℂ) :=
          𝒢                rfl fun a ha => by rw [h1 a ha, mul_one]
      _ = 0 := sum_jacobi_range_prime hp hp2
  · have hcop : 𝒵           b p := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    have hjac_sq : (jacobiSym (b : ℤ) p : ℂ) * (jacobiSym (b : ℤ) p : ℂ) = 1 := by
      have h1 : jacobiSym (b : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd] using hcop)
      exact_mod_cast (by rw [← sq]; exact h1 : (jacobiSym (b : ℤ) p : ℤ) * jacobiSym (b : ℤ) p = 1)
    have hstep : (jacobiSym (b : ℤ) p : ℂ) * gaussSum p b = gaussSum p 1 := by
      unfold gaussSum
      rw [𝒯             ]
      have hrew : ∑ a ∈ 𝒩            p, (jacobiSym (b : ℤ) p : ℂ) *
            ((jacobiSym (a : ℤ) p : ℂ) * eC (((a * b : ℕ) : ℝ) / (p : ℝ))) =
          ∑ a ∈ 𝒩            p, (jacobiSym (((a * b) % p : ℕ) : ℤ) p : ℂ) *
            eC (((((a * b) % p) * 1 : ℕ) : ℝ) / (p : ℝ)) := by
        refine 𝒢                rfl fun a _ => ?_
        rw [← mul_assoc, ← 𝔂           , ← jacobiSym.mul_left, mul_comm (b : ℤ), jacobiSym.mod_left]
        have heq : ((a : ℤ) * (b : ℤ)) % (p : ℤ) = (((a * b) % p : ℕ) : ℤ) := by push_cast; rfl
        rw [heq, mul_one, eC_eq_of_modEq (𝖂             (a * b) p).symm]
      rw [hrew]
      refine 𝓏              (fun a _ => (a * b) % p) (fun a _ => 𝒪.mpr                (𝔨          _ hp.pos)) ?_ ?_ (fun _ _ => rfl)
      · intro a ha c hc hac
        have hmod : a * b ≡ c * b [MOD p] := hac
        have hcancel : a ≡ c [MOD p] := 𝖉                                 hcop.symm hmod
        exact 𝓱                        hcancel (𝒪.mp                ha) (𝒪.mp                hc)
      · intro c hc
        have : Fact p.Prime := ⟨hp⟩
        have hb_ne : (b : ZMod p) ≠ 0 := by
          intro h0; exact hdiv ((𝔾                        b p).mp h0)
        let x : ZMod p := (c : ZMod p) * (b : ZMod p)⁻¹
        refine ⟨x.val, 𝒪.mpr                x.val_lt, ?_⟩
        have hprod : ((x.val * b : ℕ) : ZMod p) = (c : ZMod p) := by
          simp only [𝓔           , 𝔜                    , x]
          exact inv_mul_cancel_right₀ hb_ne _
        have hval : ((x.val * b : ℕ) : ZMod p).val = (c : ZMod p).val := congrArg 𝖇        hprod
        rw [𝔓               , 𝔓               , 𝓲                (𝒪.mp                hc)] at hval
        exact hval
    calc gaussSum p b = 1 * gaussSum p b := (one_mul _).symm
      _ = ((jacobiSym (b : ℤ) p : ℂ) * (jacobiSym (b : ℤ) p : ℂ)) * gaussSum p b := by rw [hjac_sq]
      _ = (jacobiSym (b : ℤ) p : ℂ) * ((jacobiSym (b : ℤ) p : ℂ) * gaussSum p b) := by ring
      _ = (jacobiSym (b : ℤ) p : ℂ) * gaussSum p 1 := by rw [hstep]

lemma gaussSum_norm_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ‖gaussSum p 1‖ ^ 2 = (p : ℝ) := by
  have hparseval : ∑ b ∈ 𝒩            p, (‖gaussSum p b‖ ^ 2 : ℂ) = (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    have hnorm : ∀ b ∈ 𝒩            p, (‖gaussSum p b‖ ^ 2 : ℂ) =
        gaussSum p b * starRingEnd ℂ (gaussSum p b) := fun b _ => by
      rw [𝔩               , 𝔃                        ]; push_cast; rfl
    rw [𝒢                rfl hnorm]
    have hexp : ∀ b ∈ 𝒩            p, gaussSum p b * starRingEnd ℂ (gaussSum p b) =
        ∑ a₁ ∈ 𝒩            p, ∑ a₂ ∈ 𝒩            p,
          (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) *
            eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) := fun b _ => by
      unfold gaussSum
      rw [map_sum, 𝓀             ]
      refine 𝒢                rfl fun a₁ _ => ?_
      rw [𝒯             ]
      refine 𝒢                rfl fun a₂ _ => ?_
      rw [map_mul, map_intCast, ← eC_neg]
      have he : eC (((a₁ * b : ℕ) : ℝ) / (p : ℝ)) * eC (-(((a₂ * b : ℕ) : ℝ) / (p : ℝ))) =
          eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) := by
        rw [← eC_add]; congr 1; push_cast; ring
      linear_combination (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) * he
    rw [𝒢                rfl hexp, 𝓇              ]
    have hswap : ∑ a₁ ∈ 𝒩            p, ∑ b ∈ 𝒩            p, ∑ a₂ ∈ 𝒩            p,
          (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) *
            eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) =
        ∑ a₁ ∈ 𝒩            p, ∑ a₂ ∈ 𝒩            p,
          (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) *
            ∑ b ∈ 𝒩            p, eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) := by
      refine 𝒢                rfl fun a₁ _ => ?_
      rw [𝓇              ]
      refine 𝒢                rfl fun a₂ _ => (𝒯              _ _ _).symm
    rw [hswap]
    have hdiag : ∀ a₁ ∈ 𝒩            p, ∑ a₂ ∈ 𝒩            p,
          (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) *
            ∑ b ∈ 𝒩            p, eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) =
        (p : ℂ) * (if a₁ = 0 then 0 else 1) := fun a₁ ha₁ => by
      have ha₁_lt := 𝒪.mp                ha₁
      have hterm : ∀ a₂ ∈ 𝒩            p,
          (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₂ : ℤ) p : ℂ) *
            ∑ b ∈ 𝒩            p, eC ((((b : ℤ) : ℝ) * ((((a₁ : ℤ) - (a₂ : ℤ) : ℤ) : ℝ))) / (p : ℝ)) =
          if a₂ = a₁ then (p : ℂ) * ((jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₁ : ℤ) p : ℂ)) else 0 := fun a₂ ha₂ => by
        rw [sum_eC_range_eq hp.pos ((a₁ : ℤ) - (a₂ : ℤ))]
        have ha₂_lt := 𝒪.mp                ha₂
        have hiff : ((p : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ)) ↔ a₂ = a₁ := by
          constructor
          · intro hd
            have hmod : a₁ ≡ a₂ [MOD p] := 𝕍.mp                     (Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hd))
            exact (𝓱                        hmod ha₁_lt ha₂_lt).symm
          · rintro rfl; simp
        by_cases h2 : a₂ = a₁
        · rw [if_pos (hiff.mpr h2), if_pos h2]; subst h2; ring
        · rw [if_neg (mt hiff.mp h2), if_neg h2]; ring
      rw [𝒢                rfl hterm, 𝔁                  _ _ _, if_pos ha₁]
      by_cases h0 : a₁ = 0
      · subst h0; simp [jacobiSym.zero_left hp.one_lt]
      · rw [if_neg h0]
        have hcop : 𝒵           a₁ p := (hp.coprime_iff_not_dvd.mpr
          (𝓅                        (𝓌                  h0) ha₁_lt)).symm
        have hsq : jacobiSym (a₁ : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd] using hcop)
        have hsqC : (jacobiSym (a₁ : ℤ) p : ℂ) * (jacobiSym (a₁ : ℤ) p : ℂ) = 1 := by
          exact_mod_cast (by rw [← sq]; exact hsq : (jacobiSym (a₁ : ℤ) p : ℤ) * jacobiSym (a₁ : ℤ) p = 1)
        rw [hsqC]
    rw [𝒢                rfl hdiag, ← 𝒯             ]
    congr 1
    have hsplit : ∑ a₁ ∈ 𝒩            p, (if a₁ = 0 then (0 : ℂ) else 1) =
        ∑ a₁ ∈ (𝒩            p).erase 0, (1 : ℂ) := by
      rw [← 𝓮                    _ _ (𝒪.mpr                hp.pos)]
      simp only [if_true, zero_add]
      refine 𝒢                rfl fun a ha => if_neg (𝓺.mp                ha).1
    rw [hsplit, 𝒹               , 𝔶                        (𝒪.mpr                hp.pos),
      𝓪                , nsmul_eq_mul, mul_one]
  have hlhs : ∑ b ∈ 𝒩            p, ‖gaussSum p b‖ ^ 2 = ((p - 1 : ℕ) : ℝ) * ‖gaussSum p 1‖ ^ 2 := by
    have hterm : ∀ b ∈ 𝒩            p, ‖gaussSum p b‖ ^ 2 =
        if b = 0 then 0 else ‖gaussSum p 1‖ ^ 2 := fun b hb => by
      rw [gaussSum_mul hp hp2 b, norm_mul, mul_pow]
      by_cases h0 : b = 0
      · subst h0; simp [jacobiSym.zero_left hp.one_lt]
      · rw [if_neg h0]
        have hcop : 𝒵           b p := (hp.coprime_iff_not_dvd.mpr
          (𝓅                        (𝓌                  h0) (𝒪.mp                hb))).symm
        have hsq : jacobiSym (b : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd] using hcop)
        have hnorm1 : ‖(jacobiSym (b : ℤ) p : ℂ)‖ ^ 2 = 1 := by
          rw [𝔚                   , sq_abs]; exact_mod_cast hsq
        rw [hnorm1, one_mul]
    rw [𝒢                rfl hterm, ← 𝓮                    _ _ (𝒪.mpr                hp.pos)]
    simp only [if_true, zero_add]
    rw [𝒢                rfl (fun b hb => if_neg (𝓺.mp                hb).1),
      𝒹               , 𝔶                        (𝒪.mpr                hp.pos), 𝓪                , nsmul_eq_mul]
  have hparsevalR : ∑ b ∈ 𝒩            p, ‖gaussSum p b‖ ^ 2 = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast hparseval
  rw [hlhs] at hparsevalR
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := 𝔖.mpr                (by have := hp.two_le; omega)
  exact mul_left_cancel₀ hp1_ne (by linarith)

lemma norm_eC_sub_one (t : ℝ) : ‖eC t - 1‖ = 2 * |𝔵        (Real.pi * t)| := by
  have h1 : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have ha : t / 2 + t / 2 = t := by ring
    have hb : t / 2 + -(t / 2) = 0 := by ring
    rw [ha, hb, eC_zero]
  have h2 : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (𝔵        (Real.pi * t) : ℂ) := by
    unfold eC
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, 𝕓                , 𝕓                ]
    push_cast
    rw [𝖜              , 𝖑              ]
    ring
  rw [h1, h2, norm_mul, eC_norm, one_mul, norm_mul, norm_mul, 𝕌                 , 𝕨             ,
    mul_one, 𝓴                , 𝓽               ]

lemma geom_eC_bound {q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hk2 : k < q) (M : ℕ) :
    ‖∑ n ∈ 𝒞          1 M, eC (((k * n : ℕ) : ℝ) / (q : ℝ))‖ ≤
      (q : ℝ) / (2 * ((min k (q - k) : ℕ) : ℝ)) := by
  let t : ℝ := (k : ℝ) / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have ht_pos : 0 < t := div_pos (by exact_mod_cast hk1) hq_pos
  have ht_lt1 : t < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hk2)
  have hsin_pos : 0 < 𝔵        (Real.pi * t) :=
    Ĩ                            (mul_pos 𝓊           ht_pos) (by nlinarith [𝓊          ])
  have hden_ne : eC t - 1 ≠ 0 := by
    intro h0
    have hnorm := norm_eC_sub_one t
    rw [h0, norm_zero, abs_of_pos hsin_pos] at hnorm
    linarith
  have hsum : ∑ n ∈ 𝒞          1 M, eC (((k * n : ℕ) : ℝ) / (q : ℝ)) =
      eC t * ∑ j ∈ 𝒩            M, (eC t) ^ j := by
    rw [𝒯             ]
    refine 𝓏              (fun n _ => n - 1)
      (fun n hn => 𝒪.mpr                (by have := 𝒦.mp              hn; omega))
      (fun a ha b hb hab => by have := 𝒦.mp              ha; have := 𝒦.mp              hb; omega)
      (fun j hj => ⟨j + 1, 𝒦.mpr              ⟨by omega, by have := 𝒪.mp                hj; omega⟩, by omega⟩)
      (fun n hn => ?_)
    have hn1 : 1 ≤ n := (𝒦.mp              hn).1
    rw [eC_pow_nat, ← eC_add]
    congr 1; dsimp [t]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using 𝕆            hn1
    rw [hsub]; push_cast; ring
  have hnorm_sum : ‖∑ n ∈ 𝒞          1 M, eC (((k * n : ℕ) : ℝ) / (q : ℝ))‖ ≤
      1 / 𝔵        (Real.pi * t) := by
    rw [hsum, norm_mul, eC_norm, one_mul, geom_sum_eq (sub_ne_zero.mp hden_ne), norm_div,
      norm_eC_sub_one, abs_of_pos hsin_pos]
    have hnum : ‖(eC t) ^ M - 1‖ ≤ 2 := by
      calc ‖(eC t) ^ M - 1‖ ≤ ‖(eC t) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, eC_norm, one_pow, norm_one]; norm_num
    rw [div_le_div_iff₀ (by positivity) hsin_pos]
    nlinarith
  have hsin_ge : 2 * ((min k (q - k) : ℕ) : ℝ) / (q : ℝ) ≤ 𝔵        (Real.pi * t) := by
    by_cases hhalf : k ≤ q - k
    · have hmin : ((min k (q - k) : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast min_eq_left hhalf
      rw [hmin]
      have hle : Real.pi * t ≤ Real.pi / 2 := by
        dsimp [t]
        rw [← mul_div_assoc, div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : (2 : ℝ) * (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ q)
        nlinarith [𝓊          ]
      have h1 := 𝕲               (mul_nonneg 𝓊.le           ht_pos.le) hle
      have heq : 2 / Real.pi * (Real.pi * t) = 2 * (k : ℝ) / (q : ℝ) := by
        dsimp [t]; field_simp [Real.pi_ne_zero, hq_pos.ne']
      linarith
    · have hlt : q - k ≤ k := by omega
      have hmin : ((min k (q - k) : ℕ) : ℝ) = ((q - k : ℕ) : ℝ) := by exact_mod_cast min_eq_right hlt
      rw [hmin, ← ĩ              ]
      have harg : Real.pi - Real.pi * t = Real.pi * (((q - k : ℕ) : ℝ) / (q : ℝ)) := by
        dsimp [t]; rw [𝕆            hk2.le]; field_simp [hq_pos.ne']
      rw [harg]
      have hle : Real.pi * (((q - k : ℕ) : ℝ) / (q : ℝ)) ≤ Real.pi / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : (2 : ℝ) * ((q - k : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * (q - k) ≤ q)
        nlinarith [𝓊          ]
      have h1 := 𝕲               (by positivity [𝓊          ]) hle
      have heq : 2 / Real.pi * (Real.pi * (((q - k : ℕ) : ℝ) / (q : ℝ))) =
          2 * ((q - k : ℕ) : ℝ) / (q : ℝ) := by field_simp [Real.pi_ne_zero, hq_pos.ne']
      linarith
  have hmin_pos : (0 : ℝ) < ((min k (q - k) : ℕ) : ℝ) := by
    have : 1 ≤ min k (q - k) := le_min hk1 (by omega)
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  refine hnorm_sum.trans ?_
  rw [div_le_div_iff₀ hsin_pos (by positivity), one_mul]
  have := (div_le_iff₀ hq_pos).mp hsin_ge
  linarith

lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ 𝒞          1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + 𝒥        (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := 𝓌                  hm
      have hsplit : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
        ext k; simp only [𝒦             , 𝔉                ]; omega
      rw [hsplit, 𝔇                 (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 𝒥        ((m + 1 : ℕ) : ℝ) - 𝒥        (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← 𝕿            hm1R.ne' hmR.ne']
        have h1 : 𝒥        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          𝓠                          (div_pos hmR hm1R)
        have hneg : 𝒥        (((m + 1 : ℕ) : ℝ) / (m : ℝ)) = -𝒥        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Į           , inv_div]
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1R.ne']; ring
        linarith
      linarith [ih hm1]

lemma polya_vinogradov_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (M : ℕ) :
    ‖∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ)‖ ≤ 𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hG_norm : ‖gaussSum p 1‖ = 𝒽         (p : ℝ) := by
    have hsq := gaussSum_norm_sq hp hp2
    rw [← 𝕽            (norm_nonneg (gaussSum p 1)), hsq]
  have hid : gaussSum p 1 * ∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ) =
      ∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
        ∑ n ∈ 𝒞          1 M, eC (((b * n : ℕ) : ℝ) / (p : ℝ)) := by
    rw [𝒯             ]
    have h1 : ∑ n ∈ 𝒞          1 M, gaussSum p 1 * (jacobiSym (n : ℤ) p : ℂ) =
        ∑ n ∈ 𝒞          1 M, gaussSum p n := by
      refine 𝒢                rfl fun n _ => ?_
      rw [mul_comm, ← gaussSum_mul hp hp2 n]
    rw [h1]
    have h2 : ∀ n ∈ 𝒞          1 M, gaussSum p n =
        ∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) * eC (((b * n : ℕ) : ℝ) / (p : ℝ)) := fun n _ => by
      unfold gaussSum
      rw [← 𝓮                    _ _ (𝒪.mpr                hp.pos)]
      simp only [𝔑            , jacobiSym.zero_left hp.one_lt, 𝔒            , zero_mul, zero_add]
      refine 𝒢                ?_ (fun _ _ => rfl)
      ext b; simp only [𝓺               , 𝒪               , 𝒶             ]; omega
    rw [𝒢                rfl h2, 𝓇              ]
    refine 𝒢                rfl fun b _ => (𝒯              _ _ _).symm
  have hbound : 𝒽         (p : ℝ) * ‖∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ)‖ ≤
      (p : ℝ) * (1 + 𝒥        (p : ℝ)) := by
    rw [← hG_norm, ← norm_mul, hid]
    calc ‖∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
            ∑ n ∈ 𝒞          1 M, eC (((b * n : ℕ) : ℝ) / (p : ℝ))‖
        ≤ ∑ b ∈ 𝒱          1 p, ‖(jacobiSym (b : ℤ) p : ℂ) *
            ∑ n ∈ 𝒞          1 M, eC (((b * n : ℕ) : ℝ) / (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ 𝒱          1 p, (p : ℝ) / (2 * ((min b (p - b) : ℕ) : ℝ)) := by
          refine 𝒴                 fun b hb => ?_
          rw [norm_mul]
          have hb1 : 1 ≤ b := (𝒶.mp              hb).1
          have hb2 : b < p := (𝒶.mp              hb).2
          have hj1 : ‖(jacobiSym (b : ℤ) p : ℂ)‖ ≤ 1 := by
            rw [𝔚                   ]
            have hcop : 𝒵           b p := (hp.coprime_iff_not_dvd.mpr
              (𝓅                        hb1 hb2)).symm
            have hsq : jacobiSym (b : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd] using hcop)
            have : |(jacobiSym (b : ℤ) p : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact_mod_cast hsq
            nlinarith [abs_nonneg (jacobiSym (b : ℤ) p : ℝ)]
          calc ‖(jacobiSym (b : ℤ) p : ℂ)‖ * ‖∑ n ∈ 𝒞          1 M, eC (((b * n : ℕ) : ℝ) / (p : ℝ))‖
              ≤ 1 * ((p : ℝ) / (2 * ((min b (p - b) : ℕ) : ℝ))) :=
                mul_le_mul hj1 (geom_eC_bound hp.two_le hb1 hb2 M) (norm_nonneg _) zero_le_one
            _ = (p : ℝ) / (2 * ((min b (p - b) : ℕ) : ℝ)) := one_mul _
      _ ≤ (p : ℝ) * (1 + 𝒥        (p : ℝ)) := by
          let h : ℕ := p / 2
          have hp_odd : Odd p := hp.odd_of_ne_two hp2
          have h2h : 2 * h + 1 = p := by rcases hp_odd with ⟨k, rfl⟩; dsimp [h]; omega
          have hsplit : 𝒱          1 p = 𝒞          1 h ∪ 𝒞          (h + 1) (2 * h) := by
            ext b; simp only [𝒶             , 𝔐               , 𝒦             ]; omega
          have hdisj : Disjoint (𝒞          1 h) (𝒞          (h + 1) (2 * h)) := by
            rw [𝓭                   ]; intro b hb1 hb2
            simp only [𝒦             ] at hb1 hb2; omega
          rw [hsplit, 𝔏                hdisj]
          have hs1 : ∑ b ∈ 𝒞          1 h, (p : ℝ) / (2 * ((min b (p - b) : ℕ) : ℝ)) =
              (p : ℝ) / 2 * ∑ b ∈ 𝒞          1 h, (1 : ℝ) / (b : ℝ) := by
            rw [𝒯             ]
            refine 𝒢                rfl fun b hb => ?_
            have hb' := 𝒦.mp              hb
            rw [min_eq_left (by omega : b ≤ p - b)]; ring
          have hs2 : ∑ b ∈ 𝒞          (h + 1) (2 * h), (p : ℝ) / (2 * ((min b (p - b) : ℕ) : ℝ)) =
              (p : ℝ) / 2 * ∑ b ∈ 𝒞          1 h, (1 : ℝ) / (b : ℝ) := by
            rw [𝒯             ]
            refine 𝓏              (fun b _ => p - b)
              (fun b hb => 𝒦.mpr              (by have := 𝒦.mp              hb; omega))
              (fun a ha b hb hab => by have := 𝒦.mp              ha; have := 𝒦.mp              hb; omega)
              (fun c hc => ⟨p - c, 𝒦.mpr              (by have := 𝒦.mp              hc; omega),
                by have := 𝒦.mp              hc; omega⟩)
              (fun b hb => ?_)
            have hb' := 𝒦.mp              hb
            rw [min_eq_right (by omega : p - b ≤ b)]; ring
          rw [hs1, hs2]
          have hh1 : 1 ≤ h := by omega
          have hharm := harmonic_le_one_add_log h hh1
          have hlog_le : 𝒥        (h : ℝ) ≤ 𝒥        (p : ℝ) :=
            𝓣               (by positivity) (by exact_mod_cast (by omega : h ≤ p))
          nlinarith [hp_pos]
  have hsq : 𝒽         (p : ℝ) * 𝒽         (p : ℝ) = (p : ℝ) := 𝕞                  hp_pos.le
  have hsq_pos : 0 < 𝒽         (p : ℝ) := ĥ.mpr             hp_pos
  have hbound' : 𝒽         (p : ℝ) * ‖∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ)‖ ≤
      𝒽         (p : ℝ) * (𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ))) := by
    calc 𝒽         (p : ℝ) * ‖∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ)‖
        ≤ (p : ℝ) * (1 + 𝒥        (p : ℝ)) := hbound
      _ = 𝒽         (p : ℝ) * (𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ))) := by
          rw [← mul_assoc, hsq]
  exact le_of_mul_le_mul_left hbound' hsq_pos

/- ### Section 2: Gallagher's Additive Large Sieve & Prime-Modulus Multiplicative Large Sieve -/

lemma intervalIntegral_eC_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, eC ((k : ℝ) * t) = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [eC_zero]
  · let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    let F : ℝ → ℂ := fun t => c⁻¹ * eC ((k : ℝ) * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eC ((k : ℝ) * t)) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (𝕒.hasDerivAt                 (x := t)).const_mul c
      have hexp : HasDerivAt (fun s : ℝ => 𝓫           (c * (s : ℂ))) (𝓫           (c * (t : ℂ)) * c) t :=
        hlin.cexp
      have hmul := hexp.const_mul c⁻¹
      have hF : (fun s : ℝ => c⁻¹ * 𝓫           (c * (s : ℂ))) = F := by
        ext s; dsimp [F, eC, c]; congr 2; push_cast; ring
      have hval : c⁻¹ * (𝓫           (c * (t : ℂ)) * c) = eC ((k : ℝ) * t) := by
        have harg : c * (t : ℂ) = 2 * Real.pi * Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := by
          dsimp [c]; push_cast; ring
        rw [harg, mul_comm (𝓫           _), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]; rfl
      rw [hF, hval] at hmul
      exact hmul
    have hint : IntervalIntegrable (fun t : ℝ => eC ((k : ℝ) * t)) 𝒻                    0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold eC
      exact 𝓵.comp                      (continuous_const.mul (𝓰.comp                         (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    rw [mul_one, mul_zero, eC_int k, eC_zero, sub_self]

lemma gallagher_sobolev {f f' : ℝ → ℂ} (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hf'_cont : Continuous f') (α δ : ℝ) (hδ : 0 < δ) :
    ‖f α‖ ^ 2 ≤ (1 / δ) * (∫ t in (α - δ / 2)..(α + δ / 2), ‖f t‖ ^ 2) +
      ∫ t in (α - δ / 2)..(α + δ / 2), ‖f t‖ * ‖f' t‖ := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  let g : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  let g' : ℝ → ℝ := fun t => 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have hre : HasDerivAt (fun s => (f s).re) (f' t).re t :=
      𝖒.hasFDerivAt.comp_hasDerivAt             t (hderiv t)
    have him : HasDerivAt (fun s => (f s).im) (f' t).im t :=
      𝖗.hasFDerivAt.comp_hasDerivAt             t (hderiv t)
    have hsq : HasDerivAt (fun s => (f s).re ^ 2 + (f s).im ^ 2)
        (2 * (f t).re ^ (2 - 1) * (f' t).re + 2 * (f t).im ^ (2 - 1) * (f' t).im) t :=
      (hre.pow 2).add (him.pow 2)
    have hgeq : (fun s => (f s).re ^ 2 + (f s).im ^ 2) = g := by
      ext s; dsimp [g]; rw [𝔭              , 𝔛                   ]; ring
    have hval : 2 * (f t).re ^ (2 - 1) * (f' t).re + 2 * (f t).im ^ (2 - 1) * (f' t).im = g' t := by
      dsimp [g']; ring
    rw [hgeq, hval] at hsq
    exact hsq
  have hg'_cont : Continuous g' := by
    dsimp [g']
    exact continuous_const.mul
      (((𝕀.comp                     hf_cont).mul (𝕀.comp                     hf'_cont)).add
       ((𝕁.comp                     hf_cont).mul (𝕁.comp                     hf'_cont)))
  have hg'_abs : ∀ t, |g' t| ≤ 2 * (‖f t‖ * ‖f' t‖) := fun t => by
    dsimp [g']
    have hcs : ((f t).re * (f' t).re + (f t).im * (f' t).im) ^ 2 ≤ (‖f t‖ * ‖f' t‖) ^ 2 := by
      rw [mul_pow, 𝔭              , 𝔭              , 𝔛                   , 𝔛                   ]
      nlinarith [sq_nonneg ((f t).re * (f' t).im - (f t).im * (f' t).re)]
    have habs : |(f t).re * (f' t).re + (f t).im * (f' t).im| ≤ ‖f t‖ * ‖f' t‖ := by
      rw [← sq_abs] at hcs
      nlinarith [abs_nonneg ((f t).re * (f' t).re + (f t).im * (f' t).im),
        mul_nonneg (norm_nonneg (f t)) (norm_nonneg (f' t))]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hg_cont : Continuous g := (continuous_norm.comp hf_cont).pow 2
  have hpt_right : ∀ t ∈ Set.Icc α (α + δ / 2),
      g α ≤ g t + ∫ s in α..(α + δ / 2), |g' s| := fun t ht => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv s)
      (hg'_cont.intervalIntegrable α t)
    have h1 : g α - g t = -(∫ s in α..t, g' s) := by linarith
    have h2 : -(∫ s in α..t, g' s) ≤ ∫ s in α..t, |g' s| := by
      calc -(∫ s in α..t, g' s) ≤ |∫ s in α..t, g' s| := neg_le_abs _
        _ ≤ ∫ s in α..t, |g' s| := intervalIntegral.abs_integral_le_integral_abs ht.1
    have h3 : ∫ s in α..t, |g' s| ≤ ∫ s in α..(α + δ / 2), |g' s| := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
        (hg'_cont.abs.intervalIntegrable α t) (hg'_cont.abs.intervalIntegrable t (α + δ / 2))
      have hnn : 0 ≤ ∫ s in t..(α + δ / 2), |g' s| :=
        intervalIntegral.integral_nonneg ht.2 fun s _ => abs_nonneg _
      linarith
    linarith
  have hpt_left : ∀ t ∈ Set.Icc (α - δ / 2) α,
      g α ≤ g t + ∫ s in (α - δ / 2)..α, |g' s| := fun t ht => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv s)
      (hg'_cont.intervalIntegrable t α)
    have h1 : g α - g t = ∫ s in t..α, g' s := by linarith
    have h2 : ∫ s in t..α, g' s ≤ ∫ s in t..α, |g' s| :=
      (le_abs_self _).trans (intervalIntegral.abs_integral_le_integral_abs ht.2)
    have h3 : ∫ s in t..α, |g' s| ≤ ∫ s in (α - δ / 2)..α, |g' s| := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
        (hg'_cont.abs.intervalIntegrable (α - δ / 2) t) (hg'_cont.abs.intervalIntegrable t α)
      have hnn : 0 ≤ ∫ s in (α - δ / 2)..t, |g' s| :=
        intervalIntegral.integral_nonneg ht.1 fun s _ => abs_nonneg _
      linarith
    linarith
  have hint_L : (δ / 2) * g α ≤ (∫ t in (α - δ / 2)..α, g t) + (δ / 2) * (∫ s in (α - δ / 2)..α, |g' s|) := by
    have h1 := intervalIntegral.integral_mono_on (μ := 𝒻                   ) (by linarith : α - δ / 2 ≤ α)
      intervalIntegrable_const ((hg_cont.add continuous_const).intervalIntegrable _ _) hpt_left
    simp only [Pi.add_apply] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : α - (α - δ / 2) = δ / 2 := by ring
    rw [hlen] at h1; exact h1
  have hint_R : (δ / 2) * g α ≤ (∫ t in α..(α + δ / 2), g t) + (δ / 2) * (∫ s in α..(α + δ / 2), |g' s|) := by
    have h1 := intervalIntegral.integral_mono_on (μ := 𝒻                   ) (by linarith : α ≤ α + δ / 2)
      intervalIntegrable_const ((hg_cont.add continuous_const).intervalIntegrable _ _) hpt_right
    simp only [Pi.add_apply] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : α + δ / 2 - α = δ / 2 := by ring
    rw [hlen] at h1; exact h1
  have hadd_g := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
    (hg_cont.intervalIntegrable (α - δ / 2) α) (hg_cont.intervalIntegrable α (α + δ / 2))
  have hadd_g' := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
    (hg'_cont.abs.intervalIntegrable (α - δ / 2) α) (hg'_cont.abs.intervalIntegrable α (α + δ / 2))
  have hcomb : δ * g α ≤ (∫ t in (α - δ / 2)..(α + δ / 2), g t) +
      (δ / 2) * (∫ s in (α - δ / 2)..(α + δ / 2), |g' s|) := by
    rw [← hadd_g, ← hadd_g']; linarith
  have hbound_g' : ∫ s in (α - δ / 2)..(α + δ / 2), |g' s| ≤
      2 * ∫ s in (α - δ / 2)..(α + δ / 2), ‖f s‖ * ‖f' s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) (hg'_cont.abs.intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_norm.comp hf_cont).mul (continuous_norm.comp hf'_cont))).intervalIntegrable _ _)
      (fun s _ => hg'_abs s)
  have hcomb2 : g α * δ ≤ (∫ t in (α - δ / 2)..(α + δ / 2), g t) +
      δ * ∫ s in (α - δ / 2)..(α + δ / 2), ‖f s‖ * ‖f' s‖ := by nlinarith
  have hdiv : g α ≤ ((∫ t in (α - δ / 2)..(α + δ / 2), g t) +
      δ * ∫ s in (α - δ / 2)..(α + δ / 2), ‖f s‖ * ‖f' s‖) / δ :=
    (le_div_iff₀ hδ).mpr hcomb2
  calc ‖f α‖ ^ 2 = g α := rfl
    _ ≤ ((∫ t in (α - δ / 2)..(α + δ / 2), g t) +
        δ * ∫ s in (α - δ / 2)..(α + δ / 2), ‖f s‖ * ‖f' s‖) / δ := hdiv
    _ = (1 / δ) * (∫ t in (α - δ / 2)..(α + δ / 2), ‖f t‖ ^ 2) +
        ∫ s in (α - δ / 2)..(α + δ / 2), ‖f s‖ * ‖f' s‖ := by dsimp [g]; field_simp [hδ.ne']

lemma sum_disjoint_intervals_le {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ t, 0 ≤ h t)
    {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (hord : ∀ i : Fin n, ∀ hi : i.1 + 1 < n, b i ≤ a ⟨i.1 + 1, hi⟩)
    (hlo : ∀ i, 0 ≤ a i) (hhi : ∀ i, b i ≤ 1) :
    ∑ i : Fin n, ∫ t in (a i)..(b i), h t ≤ ∫ t in (0 : ℝ)..1, h t := by
  induction n with
  | zero => simp; exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => hh_nn t
  | succ m ih =>
    have hsplit : ∀ k : ℕ, (hk : k ≤ m + 1) →
        ∑ i : Fin k, ∫ t in (a ⟨i.1, lt_of_lt_of_le i.2 hk⟩)..(b ⟨i.1, lt_of_lt_of_le i.2 hk⟩), h t ≤
        ∫ t in (0 : ℝ)..(if h0 : k = 0 then 0 else b ⟨k - 1, by omega⟩), h t := by
      intro k hk
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_castSucc]
        have hr_le : r ≤ m + 1 := by omega
        have hprev := ihr hr_le
        split_ifs at hprev with hr0
        · subst hr0
          simp only [𝖟                   , 𝕢               , zero_add, one_ne_zero, ↓reduceDIte,
            Fin.val_last, 𝔫           ]
          have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
            (hh_cont.intervalIntegrable 0 (a ⟨0, by omega⟩))
            (hh_cont.intervalIntegrable (a ⟨0, by omega⟩) (b ⟨0, by omega⟩))
          have hnn : 0 ≤ ∫ t in (0 : ℝ)..(a ⟨0, by omega⟩), h t :=
            intervalIntegral.integral_nonneg (hlo ⟨0, by omega⟩) fun t _ => hh_nn t
          linarith
        · simp only [𝕠                  , one_ne_zero, and_false, ↓reduceDIte, 𝓘                 ,
            Fin.val_castSucc, Fin.val_last]
          have hgap : b ⟨r - 1, by omega⟩ ≤ a ⟨r, by omega⟩ := by
            have hstep := hord ⟨r - 1, by omega⟩ (show (r - 1) + 1 < m + 1 by omega)
            have heq : (⟨(r - 1) + 1, show (r - 1) + 1 < m + 1 by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ :=
              Fin.ext (show (r - 1) + 1 = r by omega)
            rw [heq] at hstep; exact hstep
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
            (hh_cont.intervalIntegrable 0 (b ⟨r - 1, by omega⟩))
            (hh_cont.intervalIntegrable (b ⟨r - 1, by omega⟩) (a ⟨r, by omega⟩))
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
            (hh_cont.intervalIntegrable 0 (a ⟨r, by omega⟩))
            (hh_cont.intervalIntegrable (a ⟨r, by omega⟩) (b ⟨r, by omega⟩))
          have hnn : 0 ≤ ∫ t in (b ⟨r - 1, by omega⟩)..(a ⟨r, by omega⟩), h t :=
            intervalIntegral.integral_nonneg hgap fun t _ => hh_nn t
          linarith
    have hmain := hsplit (m + 1) le_rfl
    simp only [𝕠                  , one_ne_zero, and_false, ↓reduceDIte, 𝓘                 ] at hmain
    have htail := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒻                   )
      (hh_cont.intervalIntegrable 0 (b ⟨m, by omega⟩))
      (hh_cont.intervalIntegrable (b ⟨m, by omega⟩) 1)
    have hnn : 0 ≤ ∫ t in (b ⟨m, by omega⟩)..(1 : ℝ), h t :=
      intervalIntegral.integral_nonneg (hhi ⟨m, by omega⟩) fun t _ => hh_nn t
    linarith

lemma integral_cauchy_schwarz {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu_nn : ∀ t, 0 ≤ u t) (hv_nn : ∀ t, 0 ≤ v t) :
    ∫ t in (0 : ℝ)..1, u t * v t ≤
      𝒽         (∫ t in (0 : ℝ)..1, u t ^ 2) * 𝒽         (∫ t in (0 : ℝ)..1, v t ^ 2) := by
  let A : ℝ := ∫ t in (0 : ℝ)..1, u t ^ 2
  let B : ℝ := ∫ t in (0 : ℝ)..1, v t ^ 2
  let C : ℝ := ∫ t in (0 : ℝ)..1, u t * v t
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (by norm_num) fun t _ => mul_nonneg (hu_nn t) (hv_nn t)
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * C + B := fun s => by
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (s * u t + v t) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
        have hexp : ∫ t in (0 : ℝ)..1, (s * u t + v t) ^ 2 = s ^ 2 * A + 2 * s * C + B := by
          have h1 : ∀ t, (s * u t + v t) ^ 2 = s ^ 2 * u t ^ 2 + (2 * s * (u t * v t) + v t ^ 2) := fun t => by ring
          simp_rw [h1]
          rw [intervalIntegral.integral_add
                (f := fun t => s ^ 2 * u t ^ 2) (g := fun t => 2 * s * (u t * v t) + v t ^ 2)
                ((continuous_const.mul (hu.pow 2)).intervalIntegrable _ _)
                (((continuous_const.mul (hu.mul hv)).add (hv.pow 2)).intervalIntegrable _ _),
              intervalIntegral.integral_add
                (f := fun t => 2 * s * (u t * v t)) (g := fun t => v t ^ 2)
                ((continuous_const.mul (hu.mul hv)).intervalIntegrable _ _)
                ((hv.pow 2).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          dsimp [A, B, C]; ring
        linarith
      rw [hA] at hquad ⊢
      by_contra hCpos
      have hC_gt : 0 < C := by nlinarith
      have := hquad (-(B + 1) / (2 * C))
      have : (-(B + 1) / (2 * C)) ^ 2 * 0 + 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by
        field_simp [hC_gt.ne']; ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (C * u t - A * v t) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
      have hexp : ∫ t in (0 : ℝ)..1, (C * u t - A * v t) ^ 2 = C ^ 2 * A - 2 * C * A * C + A ^ 2 * B := by
        have h1 : ∀ t, (C * u t - A * v t) ^ 2 = C ^ 2 * u t ^ 2 + (-(2 * C * A) * (u t * v t) + A ^ 2 * v t ^ 2) := fun t => by ring
        simp_rw [h1]
        rw [intervalIntegral.integral_add
              (f := fun t => C ^ 2 * u t ^ 2) (g := fun t => -(2 * C * A) * (u t * v t) + A ^ 2 * v t ^ 2)
              ((continuous_const.mul (hu.pow 2)).intervalIntegrable _ _)
              (((continuous_const.mul (hu.mul hv)).add (continuous_const.mul (hv.pow 2))).intervalIntegrable _ _),
            intervalIntegral.integral_add
              (f := fun t => -(2 * C * A) * (u t * v t)) (g := fun t => A ^ 2 * v t ^ 2)
              ((continuous_const.mul (hu.mul hv)).intervalIntegrable _ _)
              ((continuous_const.mul (hv.pow 2)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp [A, B, C]; ring
      nlinarith
  have hrhs : (𝒽         A * 𝒽         B) ^ 2 = A * B := by
    rw [mul_pow, 𝕾            hA0, 𝕾            hB0]
  change C ≤ 𝒽         A * 𝒽         B
  nlinarith [𝓼                A, 𝓼                B, mul_nonneg (𝓼                A) (𝓼                B)]

lemma additive_large_sieve_unit_interval (N : ℕ) (a : ℕ → ℂ)
    {R : ℕ} (α : Fin R → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i j : Fin R, i ≠ j → δ ≤ |α i - α j|)
    (hlo : ∀ i : Fin R, δ / 2 ≤ α i) (hhi : ∀ i : Fin R, α i + δ / 2 ≤ 1) :
    ∑ i : Fin R, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * α i)‖ ^ 2 ≤
      (1 / δ + Real.pi * (N : ℝ)) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by
  let shift : ℝ := (N : ℝ) / 2
  let f : ℝ → ℂ := fun t => ∑ n ∈ 𝒞          1 N, a n * eC (((n : ℝ) - shift) * t)
  let f' : ℝ → ℂ := fun t =>
    ∑ n ∈ 𝒞          1 N, a n * (2 * Real.pi * Complex.I * (((n : ℝ) - shift : ℝ) : ℂ)) *
      eC (((n : ℝ) - shift) * t)
  have hf_norm : ∀ t : ℝ, ‖f t‖ = ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * t)‖ := fun t => by
    have h1 : f t = eC (-shift * t) * ∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * t) := by
      rw [𝒯             ]; refine 𝒢                rfl fun n _ => ?_
      rw [show ((n : ℝ) - shift) * t = -shift * t + (n : ℝ) * t by ring, eC_add]; ring
    rw [h1, norm_mul, eC_norm, one_mul]
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have hterm : ∀ n ∈ 𝒞          1 N,
        HasDerivAt (fun s : ℝ => a n * eC (((n : ℝ) - shift) * s))
          (a n * (2 * Real.pi * Complex.I * (((n : ℝ) - shift : ℝ) : ℂ)) * eC (((n : ℝ) - shift) * t)) t := by
      intro n _
      let c : ℂ := 2 * Real.pi * Complex.I * (((n : ℝ) - shift : ℝ) : ℂ)
      have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (𝕒.hasDerivAt                 (x := t)).const_mul c
      have hmul := (hlin.cexp).const_mul (a n)
      have hfn : (fun s : ℝ => a n * 𝓫           (c * (s : ℂ))) =
          (fun s : ℝ => a n * eC (((n : ℝ) - shift) * s)) := by
        ext s; dsimp [eC, c]; congr 2; push_cast; ring
      have hval : a n * (𝓫           (c * (t : ℂ)) * c) =
          a n * (2 * Real.pi * Complex.I * (((n : ℝ) - shift : ℝ) : ℂ)) * eC (((n : ℝ) - shift) * t) := by
        have harg : c * (t : ℂ) = 2 * Real.pi * Complex.I * ((((n : ℝ) - shift) * t : ℝ) : ℂ) := by
          dsimp [c]; push_cast; ring
        rw [harg]; dsimp [eC, c]; ring
      rw [hfn, hval] at hmul
      exact hmul
    simpa [f, f'] using HasDerivAt.fun_sum hterm
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hf'_cont : Continuous f' := by
    dsimp [f']
    refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
    unfold eC
    exact 𝓵.comp                      (continuous_const.mul (𝓰.comp                         (continuous_const.mul continuous_id)))
  -- Sort α into strictly increasing order
  have hinj : Function.Injective α := fun i j hij => by
    by_contra hne
    have := hsep i j hne
    rw [hij, sub_self, abs_zero] at this; linarith
  let S_img : Finset ℝ := Ā.image           α
  have hcard : S_img.card = R := by rw [𝔪                              _ hinj, Ĝ              ]
  let emb : Fin R ↪o ℝ := S_img.orderEmbOfFin hcard
  have hemb_mem : ∀ k : Fin R, emb k ∈ S_img := fun k => đ                        S_img hcard k
  have hbij : ∑ i : Fin R, ‖f (α i)‖ ^ 2 = ∑ k : Fin R, ‖f (emb k)‖ ^ 2 := by
    rw [← 𝕡                (f := fun y => ‖f y‖ ^ 2) (fun i _ j _ h => hinj h)]
    refine (𝓏              (fun k _ => emb k) (fun k _ => hemb_mem k)
      (fun k₁ _ k₂ _ h => emb.injective h)
      (fun y hy => by
        have hrange := Ĉ                          S_img hcard
        have : y ∈ Set.range emb := by rw [hrange]; exact hy
        rcases this with ⟨k, rfl⟩
        exact ⟨k, ē               k, rfl⟩)
      (fun _ _ => rfl)).symm
  have hsep_emb : ∀ k : Fin R, ∀ hk : k.1 + 1 < R, emb k + δ / 2 ≤ emb ⟨k.1 + 1, hk⟩ - δ / 2 := by
    intro k hk
    obtain ⟨i, _, hi⟩ := 𝓯.mp                (hemb_mem k)
    obtain ⟨j, _, hj⟩ := 𝓯.mp                (hemb_mem ⟨k.1 + 1, hk⟩)
    have hlt : emb k < emb ⟨k.1 + 1, hk⟩ := emb.strictMono (by show k.1 < k.1 + 1; omega)
    have hne : i ≠ j := fun h => by subst h; linarith
    have hd := hsep i j hne
    rw [hi, hj, abs_sub_comm, abs_of_pos (by linarith)] at hd
    linarith
  have hlo_emb : ∀ k : Fin R, 0 ≤ emb k - δ / 2 := fun k => by
    obtain ⟨i, _, hi⟩ := 𝓯.mp                (hemb_mem k)
    linarith [hlo i]
  have hhi_emb : ∀ k : Fin R, emb k + δ / 2 ≤ 1 := fun k => by
    obtain ⟨i, _, hi⟩ := 𝓯.mp                (hemb_mem k)
    linarith [hhi i]
  have hsum_le : ∑ k : Fin R, ‖f (emb k)‖ ^ 2 ≤
      (1 / δ) * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖f' t‖ := by
    calc ∑ k : Fin R, ‖f (emb k)‖ ^ 2
        ≤ ∑ k : Fin R, ((1 / δ) * (∫ t in (emb k - δ / 2)..(emb k + δ / 2), ‖f t‖ ^ 2) +
            ∫ t in (emb k - δ / 2)..(emb k + δ / 2), ‖f t‖ * ‖f' t‖) :=
          𝒴                 fun k _ => gallagher_sobolev hderiv hf'_cont (emb k) δ hδ
      _ = (1 / δ) * (∑ k : Fin R, ∫ t in (emb k - δ / 2)..(emb k + δ / 2), ‖f t‖ ^ 2) +
            ∑ k : Fin R, ∫ t in (emb k - δ / 2)..(emb k + δ / 2), ‖f t‖ * ‖f' t‖ := by
          rw [𝓚                     , ← 𝒯             ]
      _ ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖f' t‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
          · exact sum_disjoint_intervals_le ((continuous_norm.comp hf_cont).pow 2) (fun _ => sq_nonneg _)
              (fun k => emb k - δ / 2) (fun k => emb k + δ / 2) (fun _ => by linarith) hsep_emb hlo_emb hhi_emb
          · exact sum_disjoint_intervals_le ((continuous_norm.comp hf_cont).mul (continuous_norm.comp hf'_cont))
              (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (fun k => emb k - δ / 2) (fun k => emb k + δ / 2) (fun _ => by linarith) hsep_emb hlo_emb hhi_emb
  -- Parseval on [0, 1] for any finite sum ∑_{n=1}^N c_n e((n - shift) t)
  have hparseval : ∀ c : ℕ → ℂ,
      ∫ t in (0 : ℝ)..1, ‖∑ n ∈ 𝒞          1 N, c n * eC (((n : ℝ) - shift) * t)‖ ^ 2 =
        ∑ n ∈ 𝒞          1 N, ‖c n‖ ^ 2 := fun c => by
    have hC : ∫ t in (0 : ℝ)..1, ((‖∑ n ∈ 𝒞          1 N, c n * eC (((n : ℝ) - shift) * t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ 𝒞          1 N, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ t : ℝ, ((‖∑ n ∈ 𝒞          1 N, c n * eC (((n : ℝ) - shift) * t)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ 𝒞          1 N, ∑ n₂ ∈ 𝒞          1 N,
            (c n₁ * starRingEnd ℂ (c n₂)) * eC ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := fun t => by
        rw [← 𝔃                        , ← 𝔩               , map_sum, 𝓀             ]
        refine 𝒢                rfl fun n₁ _ => ?_
        rw [𝒯             ]
        refine 𝒢                rfl fun n₂ _ => ?_
        rw [map_mul, ← eC_neg]
        have he : eC (((n₁ : ℝ) - shift) * t) * eC (-(((n₂ : ℝ) - shift) * t)) =
            eC ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by
          rw [← eC_add]; congr 1; push_cast; ring
        linear_combination (c n₁ * starRingEnd ℂ (c n₂)) * he
      simp_rw [hexp]
      have hint1 : ∀ n₁ ∈ 𝒞          1 N, ∀ n₂ ∈ 𝒞          1 N,
          IntervalIntegrable (fun t : ℝ => (c n₁ * starRingEnd ℂ (c n₂)) *
            eC ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) 𝒻                    0 1 := fun n₁ _ n₂ _ => by
        refine (Continuous.intervalIntegrable ?_ 0 1)
        exact continuous_const.mul (𝓵.comp                     
          (continuous_const.mul (𝓰.comp                         (continuous_const.mul continuous_id))))
      have houter : ∀ n₁ ∈ 𝒞          1 N,
          IntervalIntegrable (fun t : ℝ => ∑ n₂ ∈ 𝒞          1 N, (c n₁ * starRingEnd ℂ (c n₂)) *
            eC ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) 𝒻                    0 1 := fun n₁ _ => by
        refine (Continuous.intervalIntegrable ?_ 0 1)
        exact continuous_finsetSum _ fun n₂ _ => continuous_const.mul (𝓵.comp                     
          (continuous_const.mul (𝓰.comp                         (continuous_const.mul continuous_id))))
      rw [intervalIntegral.integral_finsetSum houter]
      refine 𝒢                rfl fun n₁ hn₁ => ?_
      rw [intervalIntegral.integral_finsetSum (fun n₂ hn₂ => hint1 n₁ hn₁ n₂ hn₂)]
      have hterm : ∀ n₂ ∈ 𝒞          1 N,
          ∫ t in (0 : ℝ)..1, (c n₁ * starRingEnd ℂ (c n₂)) * eC ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) =
          if n₂ = n₁ then ((‖c n₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun n₂ _ => by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_eC_int]
        have hiff : (n₁ : ℤ) - (n₂ : ℤ) = 0 ↔ n₂ = n₁ := by omega
        by_cases h2 : n₂ = n₁
        · rw [if_pos (hiff.mpr h2), if_pos h2]; subst h2
          rw [mul_one, 𝔩               , 𝔃                        ]
        · rw [if_neg (mt hiff.mp h2), if_neg h2, mul_zero]
      rw [𝒢                rfl hterm, 𝔁                  _ _ _, if_pos hn₁]
    have hre := congrArg 𝖓          hC
    rw [intervalIntegral.integral_ofReal] at hC
    exact_mod_cast hC
  have hI0 : ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 = ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := hparseval a
  have hI1 : ∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by
    have h1 := hparseval (fun n => a n * (2 * Real.pi * Complex.I * (((n : ℝ) - shift : ℝ) : ℂ)))
    change ∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2 = _ at h1
    rw [h1, 𝒯             ]
    refine 𝒴                 fun n hn => ?_
    have hn1 := (𝒦.mp              hn).1
    have hn2 := (𝒦.mp              hn).2
    rw [norm_mul, norm_mul, norm_mul, norm_mul, 𝕌                 , 𝓴                , 𝕨             ,
      𝓴                , mul_one, 𝓽               , 𝓽               , abs_of_pos 𝓊          , mul_pow]
    have habs : |(n : ℝ) - shift| ≤ (N : ℝ) / 2 := by
      dsimp [shift]; rw [abs_le]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn2
      exact ⟨by linarith, by linarith⟩
    have hcoef : (2 * Real.pi * |(n : ℝ) - shift|) ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
      have hle : 2 * Real.pi * |(n : ℝ) - shift| ≤ Real.pi * (N : ℝ) := by nlinarith [𝓊          ]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (abs_nonneg ((n : ℝ) - shift)),
        mul_nonneg 𝓊.le           (𝓋               N)]
    rw [mul_comm (‖a n‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hcross : ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖f' t‖ ≤ Real.pi * (N : ℝ) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by
    have hcs := integral_cauchy_schwarz (continuous_norm.comp hf_cont) (continuous_norm.comp hf'_cont)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hS : 0 ≤ ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := 𝓐                 fun _ _ => sq_nonneg _
    have hsq1 : 𝒽         (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2) ≤ Real.pi * (N : ℝ) * 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) := by
      calc 𝒽         (∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2)
          ≤ 𝒽         ((Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) := 𝕣                 hI1
        _ = 𝒽         ((Real.pi * (N : ℝ)) ^ 2) * 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) :=
            Ħ             (sq_nonneg _) _
        _ = Real.pi * (N : ℝ) * 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) := by
            rw [𝕽            (by positivity [𝓊          ])]
    calc ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖f' t‖
        ≤ 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) * (Real.pi * (N : ℝ) * 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2)) := by
          dsimp only [Function.comp] at hcs
          rw [hI0] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_left hsq1 (𝓼                _))
      _ = Real.pi * (N : ℝ) * (𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) * 𝒽         (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2)) := by ring
      _ = Real.pi * (N : ℝ) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by rw [𝕞                  hS]
  have heq_lhs : ∑ i : Fin R, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * α i)‖ ^ 2 =
      ∑ k : Fin R, ‖f (emb k)‖ ^ 2 := by
    rw [← hbij]
    exact 𝒢                rfl fun i _ => by rw [hf_norm]
  rw [heq_lhs]
  calc ∑ k : Fin R, ‖f (emb k)‖ ^ 2
      ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖f' t‖ := hsum_le
    _ ≤ (1 / δ) * (∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2) + Real.pi * (N : ℝ) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by
        rw [hI0]; linarith
    _ = (1 / δ + Real.pi * (N : ℝ)) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by ring

lemma prime_quad_large_sieve {X : ℕ} (hX : 3 ≤ X) (N : ℕ) (a : ℕ → ℂ) :
    ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        ‖∑ n ∈ 𝒞          1 N, a n * (jacobiSym (n : ℤ) p : ℂ)‖ ^ 2 ≤
      ((X : ℝ) ^ 2 + Real.pi * (N : ℝ)) * ∑ n ∈ 𝒞          1 N, ‖a n‖ ^ 2 := by
  let P := (𝒬               X).filter (· ≠ 2)
  -- Step 1: Bound each prime via Gauss sum + Cauchy-Schwarz
  have hstep1 : ∀ p ∈ P,
      ‖∑ n ∈ 𝒞          1 N, a n * (jacobiSym (n : ℤ) p : ℂ)‖ ^ 2 ≤
      ∑ b ∈ 𝒱          1 p, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 := by
    intro p hpP
    have hp_below := (𝒜.mp                 hpP).1
    have hp2 := (𝒜.mp                 hpP).2
    have hp := (𝒷.mp                   hp_below).2
    have hG_sq := gaussSum_norm_sq hp hp2
    have hid : gaussSum p 1 * ∑ n ∈ 𝒞          1 N, a n * (jacobiSym (n : ℤ) p : ℂ) =
        ∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
          ∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ))) := by
      rw [𝒯             ]
      have h1 : ∀ n ∈ 𝒞          1 N, gaussSum p 1 * (a n * (jacobiSym (n : ℤ) p : ℂ)) =
          a n * gaussSum p n := fun n _ => by rw [gaussSum_mul hp hp2 n]; ring
      rw [𝒢                rfl h1]
      have h2' : ∀ n ∈ 𝒞          1 N, a n * gaussSum p n =
          ∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
            (a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))) := fun n _ => by
        unfold gaussSum
        rw [← 𝓮                    _ _ (𝒪.mpr                hp.pos)]
        simp only [𝔑            , jacobiSym.zero_left hp.one_lt, 𝔒            , zero_mul, zero_add,
          𝒯             ]
        refine 𝒢                (by ext b; simp only [𝓺               , 𝒪               , 𝒶             ]; omega) fun b _ => ?_
        have he : eC (((b * n : ℕ) : ℝ) / (p : ℝ)) = eC ((n : ℝ) * ((b : ℝ) / (p : ℝ))) := by
          congr 1; push_cast; ring
        rw [he]; ring
      rw [𝒢                rfl h2', 𝓇              ]
      refine 𝒢                rfl fun b _ => (𝒯              _ _ _).symm
    have hcs : (p : ℝ) * ‖∑ n ∈ 𝒞          1 N, a n * (jacobiSym (n : ℤ) p : ℂ)‖ ^ 2 ≤
        ((p - 1 : ℕ) : ℝ) * ∑ b ∈ 𝒱          1 p,
          ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 := by
      conv_lhs => rw [← hG_sq, ← mul_pow, ← norm_mul, hid]
      have htri : ‖∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
            ∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ≤
          ∑ b ∈ 𝒱          1 p, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ := by
        refine (norm_sum_le _ _).trans (𝒴                 fun b hb => ?_)
        rw [norm_mul]
        have hb1 := (𝒶.mp              hb).1
        have hb2 := (𝒶.mp              hb).2
        have hcop : 𝒵           b p := (hp.coprime_iff_not_dvd.mpr (𝓅                        hb1 hb2)).symm
        have hsq : jacobiSym (b : ℤ) p ^ 2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd] using hcop)
        have hnorm1 : ‖(jacobiSym (b : ℤ) p : ℂ)‖ = 1 := by
          rw [𝔚                   ]
          have : |(jacobiSym (b : ℤ) p : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact_mod_cast hsq
          nlinarith [abs_nonneg (jacobiSym (b : ℤ) p : ℝ)]
        rw [hnorm1, one_mul]
      have hsq_le : ‖∑ b ∈ 𝒱          1 p, (jacobiSym (b : ℤ) p : ℂ) *
            ∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 ≤
          (∑ b ∈ 𝒱          1 p, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (𝓐                 fun _ _ => norm_nonneg _)]
          exact htri)
      have hcs_fin := sq_sum_le_card_mul_sum_sq (s := 𝒱          1 p)
        (f := fun b => ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖)
      rw [𝕊           ] at hcs_fin
      exact hsq_le.trans hcs_fin
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hsum_nn : 0 ≤ ∑ b ∈ 𝒱          1 p, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 :=
      𝓐                 fun _ _ => sq_nonneg _
    nlinarith
  -- Step 2: Apply additive large sieve to the Farey fractions {b / p : p ∈ P, 1 ≤ b < p}
  let pairs : Finset (ℕ × ℕ) := P.sigma (fun p => 𝒱          1 p) |>.map
    ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by cases s₁; cases s₂; cases h; rfl⟩
  let ePairs : Fin pairs.card ≃ pairs := (𝖍                        (𝖐                pairs)).symm
  let α : Fin pairs.card → ℝ := fun i => ((ePairs i).1.2 : ℝ) / ((ePairs i).1.1 : ℝ)
  let δ : ℝ := 1 / (X : ℝ) ^ 2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hδ : 0 < δ := by positivity
  have hmem_pair : ∀ x ∈ pairs, x.1 ∈ P ∧ 1 ≤ x.2 ∧ x.2 < x.1 := fun x hx => by
    simp only [pairs, Ė             , ĕ               , 𝒶             ] at hx
    rcases hx with ⟨⟨p, b⟩, ⟨hp, hb1, hb2⟩, rfl⟩
    exact ⟨hp, hb1, hb2⟩
  have hsep : ∀ i j : Fin pairs.card, i ≠ j → δ ≤ |α i - α j| := by
    intro i j hij
    have hne : (ePairs i).1 ≠ (ePairs j).1 := fun h => hij (ePairs.injective (Subtype.ext h))
    obtain ⟨hp1P, hb1_lo, hb1_hi⟩ := hmem_pair _ (ePairs i).2
    obtain ⟨hp2P, hb2_lo, hb2_hi⟩ := hmem_pair _ (ePairs j).2
    have hp1_lt : (ePairs i).1.1 < X := (𝒷.mp                   (𝒜.mp                 hp1P).1).1
    have hp1_pr : (ePairs i).1.1.Prime := (𝒷.mp                   (𝒜.mp                 hp1P).1).2
    have hp2_lt : (ePairs j).1.1 < X := (𝒷.mp                   (𝒜.mp                 hp2P).1).1
    have hp2_pr : (ePairs j).1.1.Prime := (𝒷.mp                   (𝒜.mp                 hp2P).1).2
    let p₁ := (ePairs i).1.1; let b₁ := (ePairs i).1.2
    let p₂ := (ePairs j).1.1; let b₂ := (ePairs j).1.2
    have hnum_ne : (b₁ : ℤ) * (p₂ : ℤ) - (b₂ : ℤ) * (p₁ : ℤ) ≠ 0 := by
      intro h0
      have heqN : b₁ * p₂ = b₂ * p₁ := by
        have : (b₁ : ℤ) * (p₂ : ℤ) = (b₂ : ℤ) * (p₁ : ℤ) := sub_eq_zero.mp h0
        exact_mod_cast this
      by_cases hp_eq : p₁ = p₂
      · have hb_eq : b₁ = b₂ := 𝔷                          hp2_pr.pos (by rwa [hp_eq] at heqN)
        exact hne (Prod.ext hp_eq hb_eq)
      · have hdvd : p₁ ∣ b₁ * p₂ := ⟨b₂, by linarith⟩
        have hcop12 : 𝒵           p₁ p₂ := (Nat.coprime_primes hp1_pr hp2_pr).mpr hp_eq
        have hdvd_b1 : p₁ ∣ b₁ := hcop12.dvd_of_dvd_mul_right hdvd
        exact 𝓅                        hb1_lo hb1_hi hdvd_b1
    have hnum_ge : (1 : ℝ) ≤ |(b₁ : ℝ) * (p₂ : ℝ) - (b₂ : ℝ) * (p₁ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(b₁ : ℤ) * (p₂ : ℤ) - (b₂ : ℤ) * (p₁ : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2_pr.pos
    have hdiff : |α i - α j| = |(b₁ : ℝ) * (p₂ : ℝ) - (b₂ : ℝ) * (p₁ : ℝ)| / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      dsimp [α, p₁, p₂, b₁, b₂]
      rw [div_sub_div _ _ hp1_pos.ne' hp2_pos.ne', abs_div, abs_of_pos (mul_pos hp1_pos hp2_pos)]
      congr 2; ring
    rw [hdiff]
    have hden_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (X : ℝ) ^ 2 := by
      have h1 : (p₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp1_lt.le
      have h2 : (p₂ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp2_lt.le
      nlinarith
    dsimp [δ]
    rw [div_le_div_iff₀ (sq_pos_of_pos hX_pos) (mul_pos hp1_pos hp2_pos)]
    nlinarith
  have hlo : ∀ i : Fin pairs.card, δ / 2 ≤ α i := fun i => by
    obtain ⟨hp1P, hb1_lo, _⟩ := hmem_pair _ (ePairs i).2
    have hp1_lt : (ePairs i).1.1 < X := (𝒷.mp                   (𝒜.mp                 hp1P).1).1
    have hp1_pr : (ePairs i).1.1.Prime := (𝒷.mp                   (𝒜.mp                 hp1P).1).2
    dsimp [α, δ]
    have hp1_pos : (0 : ℝ) < ((ePairs i).1.1 : ℝ) := by exact_mod_cast hp1_pr.pos
    have hb1_ge : (1 : ℝ) ≤ ((ePairs i).1.2 : ℝ) := by exact_mod_cast hb1_lo
    have hp1_le : ((ePairs i).1.1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp1_lt.le
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    rw [div_div, div_le_div_iff₀ (by positivity) hp1_pos]
    nlinarith
  have hhi : ∀ i : Fin pairs.card, α i + δ / 2 ≤ 1 := fun i => by
    obtain ⟨hp1P, _, hb1_hi⟩ := hmem_pair _ (ePairs i).2
    have hp1_lt : (ePairs i).1.1 < X := (𝒷.mp                   (𝒜.mp                 hp1P).1).1
    have hp1_pr : (ePairs i).1.1.Prime := (𝒷.mp                   (𝒜.mp                 hp1P).1).2
    dsimp [α, δ]
    have hp1_pos : (0 : ℝ) < ((ePairs i).1.1 : ℝ) := by exact_mod_cast hp1_pr.pos
    have hb1_le : ((ePairs i).1.2 : ℝ) ≤ ((ePairs i).1.1 : ℝ) - 1 := by
      have : (ePairs i).1.2 + 1 ≤ (ePairs i).1.1 := hb1_hi
      have : ((ePairs i).1.2 : ℝ) + 1 ≤ ((ePairs i).1.1 : ℝ) := by exact_mod_cast this
      linarith
    have hp1_le : ((ePairs i).1.1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp1_lt.le
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hsub : 1 / (X : ℝ) ^ 2 / 2 ≤ 1 / ((ePairs i).1.1 : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hp1_pos]; nlinarith
    have h1 : ((ePairs i).1.2 : ℝ) / ((ePairs i).1.1 : ℝ) ≤ 1 - 1 / ((ePairs i).1.1 : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hp1_pos]; linarith
    linarith
  have hls := additive_large_sieve_unit_interval N a α δ hδ hsep hlo hhi
  have hinv_δ : 1 / δ = (X : ℝ) ^ 2 := by dsimp [δ]; field_simp [hX_pos.ne']
  rw [hinv_δ] at hls
  have hsum_eq : ∑ p ∈ P, ∑ b ∈ 𝒱          1 p,
        ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 =
      ∑ i : Fin pairs.card, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * α i)‖ ^ 2 := by
    have hsig : ∑ x ∈ P.sigma (fun p => 𝒱          1 p),
          ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2 =
        ∑ p ∈ P, ∑ b ∈ 𝒱          1 p,
          ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((b : ℝ) / (p : ℝ)))‖ ^ 2 :=
      ā                P (fun p => 𝒱          1 p)
        (fun x => ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2)
    rw [← hsig]
    have h1 : ∑ x ∈ P.sigma (fun p => 𝒱          1 p),
          ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ)))‖ ^ 2 =
        ∑ y ∈ pairs, ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((y.2 : ℝ) / (y.1 : ℝ)))‖ ^ 2 := by
      dsimp [pairs]; rw [Ą             ]; rfl
    rw [h1, ← 𝔡                   pairs]
    exact (Equiv.sum_comp ePairs (fun y : pairs =>
      ‖∑ n ∈ 𝒞          1 N, a n * eC ((n : ℝ) * ((y.1.2 : ℝ) / (y.1.1 : ℝ)))‖ ^ 2)).symm
  exact (𝒴                 hstep1).trans (hsum_eq.le.trans hls)

/- ### Section 3: Elementary Divisor Bound, Representation Counts, and Square-Pair Bound -/

lemma nat_succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma divisors_card_le_pow (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hprime_pow : ∀ (p e : ℕ), p.Prime → 1 ≤ e →
      ((p ^ e).divisors.card : ℝ) / ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤
        if p < 2 ^ K then (K : ℝ) else 1 := by
    intro p e hp he
    have hcard : (p ^ e).divisors.card = e + 1 := by
      rw [Nat.divisors_prime_pow hp, Ě              , 𝓪                ]
    have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos e
    have hden_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := 𝓎                    hpe_pos _
    rw [hcard, div_le_iff₀ hden_pos]
    split_ifs with hlt
    · let t : ℕ := e / K
      have ht_le : t * K ≤ e := 𝓨                   e K
      have he_le : e + 1 ≤ K * (t + 1) := by
        have hlt' : e < (t + 1) * K := by
          dsimp [t]
          have := 𝕧                  (a := e) (b := K) (by omega)
          linarith
        nlinarith
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ (K : ℝ) * ((2 : ℝ) ^ t) := by
        have hnat : e + 1 ≤ K * 2 ^ t := he_le.trans (𝔧                   K (nat_succ_le_two_pow t))
        exact_mod_cast hnat
      have h2 : (2 : ℝ) ^ t ≤ ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        have hpow : (((2 : ℝ) ^ t) ^ (K : ℝ)) ^ ((1 : ℝ) / (K : ℝ)) = (2 : ℝ) ^ t := by
          rw [one_div, 𝕝                  (by positivity) hK_pos.ne']
        rw [← hpow]
        refine 𝓓                 (by positivity) ?_ (by positivity)
        rw [𝓒                , ← pow_mul]
        have h2e : (2 : ℝ) ^ (t * K) ≤ (2 : ℝ) ^ e :=
          pow_le_pow_right₀ (by norm_num) ht_le
        have h2p : (2 : ℝ) ^ e ≤ ((p ^ e : ℕ) : ℝ) := by
          rw [𝓩           ]
          exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) e
        exact h2e.trans h2p
      nlinarith
    · push Not at hlt
      rw [one_mul]
      have h1 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast nat_succ_le_two_pow e
      have h2 : (2 : ℝ) ^ e ≤ ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        have hpow : (((2 : ℝ) ^ e) ^ (K : ℝ)) ^ ((1 : ℝ) / (K : ℝ)) = (2 : ℝ) ^ e := by
          rw [one_div, 𝕝                  (by positivity) hK_pos.ne']
        rw [← hpow]
        refine 𝓓                 (by positivity) ?_ (by positivity)
        rw [𝓒                , ← pow_mul, mul_comm e K, pow_mul]
        have h2Kp : ((2 ^ K : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt
        rw [𝓩           ]
        have : ((2 : ℝ) ^ K) ^ e ≤ (p : ℝ) ^ e :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlt) e
        exact this
      exact h1.trans h2
  have hmult : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) / (n : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤
        ∏ p ∈ n.primeFactors, if p < 2 ^ K then (K : ℝ) else 1 := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => intro h0; omega
    | one => intro _; simp
    | prime_pow p e hp he =>
      intro _
      rw [Nat.primeFactors_prime_pow he.ne' hp, Ċ                    ]
      exact hprime_pow p e hp he
    | coprime a b ha hb hcop iha ihb =>
      intro _
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hcard : ((a * b).divisors.card : ℝ) = (a.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
        exact_mod_cast hcop.card_divisors_mul
      have hrpow : ((a * b : ℕ) : ℝ) ^ ((1 : ℝ) / (K : ℝ)) =
          (a : ℝ) ^ ((1 : ℝ) / (K : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        rw [𝓔           , 𝕻             (by positivity) (by positivity)]
      have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
      have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
        Nat.primeFactors_mul (by omega) (by omega)
      rw [hcard, hrpow, mul_div_mul_comm, hpf, ĉ                 hdisj]
      exact mul_le_mul (iha ha1) (ihb hb1) (by positivity)
        (Č                  fun p _ => by split_ifs <;> positivity)
  refine ⟨(K : ℝ) ^ (2 ^ K), by positivity, fun n hn => ?_⟩
  have hbound := hmult n hn
  have hprod_le : (∏ p ∈ n.primeFactors, if p < 2 ^ K then (K : ℝ) else 1) ≤ (K : ℝ) ^ (2 ^ K) := by
    let S1 := n.primeFactors.filter (· < 2 ^ K)
    let S2 := n.primeFactors.filter (fun p => ¬ p < 2 ^ K)
    have hsplit : ∏ p ∈ n.primeFactors, (if p < 2 ^ K then (K : ℝ) else 1) =
        (∏ p ∈ S1, (if p < 2 ^ K then (K : ℝ) else 1)) *
        (∏ p ∈ S2, (if p < 2 ^ K then (K : ℝ) else 1)) := by
      exact (Ď                                      n.primeFactors (· < 2 ^ K) _).symm
    have hS1 : ∏ p ∈ S1, (if p < 2 ^ K then (K : ℝ) else 1) = (K : ℝ) ^ S1.card := by
      rw [𝔈                 rfl (fun p hp => if_pos (𝒜.mp                 hp).2), 𝕛                ]
    have hS2 : ∏ p ∈ S2, (if p < 2 ^ K then (K : ℝ) else 1) = 1 := by
      rw [𝔈                 rfl (fun p hp => if_neg (𝒜.mp                 hp).2), Đ                    ]
    have hcard_le : S1.card ≤ 2 ^ K := by
      have hsub : S1 ⊆ 𝒩            (2 ^ K) := fun p hp =>
        𝒪.mpr                (𝒜.mp                 hp).2
      exact (𝓦                   hsub).trans (by rw [𝓪                ])
    rw [hsplit, hS1, hS2, mul_one]
    exact pow_le_pow_right₀ hK_ge1 hcard_le
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    𝓎                    (by exact_mod_cast hn) _
  exact (div_le_iff₀ hden_pos).mp (hbound.trans hprod_le)

lemma isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p : ℕ, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by intro h; subst h; simp at hn
    rw [𝔟                     hr hr, Finsupp.add_apply]
    exact ⟨r.factorization p, rfl⟩
  · intro heven
    let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    refine ⟨r, ?_⟩
    have hr2 : r * r = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      dsimp [r]
      rw [← č                      ]
      refine 𝔈                 rfl fun p _ => ?_
      rw [← pow_add]
      obtain ⟨t, ht⟩ := heven p
      congr 1; omega
    exact (𝔢                                       hn).trans hr2.symm

lemma coprime_isSquare_of_mul {a b : ℕ} (hcop : 𝒵           a b) (hsq : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hcop
    subst hb; exact ⟨⟨0, by ring⟩, ⟨1, by ring⟩⟩
  by_cases hb : b = 0
  · subst hb
    have ha1 : a = 1 := by simpa using hcop
    subst ha1; exact ⟨⟨1, by ring⟩, ⟨0, by ring⟩⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hev := (isSquare_iff_even_factorization hab).mp hsq
  have hadd : ∀ p, (a * b).factorization p = a.factorization p + b.factorization p := fun p => by
    rw [𝔟                     ha hb, Finsupp.add_apply]
  have hzero : ∀ p, a.factorization p = 0 ∨ b.factorization p = 0 := fun p => by
    by_contra h
    push Not at h
    have hp_a : p ∈ a.primeFactors := 𝕙.mpr                   
      ⟨𝓂                             (𝓥                         a ▸ Finsupp.mem_support_iff.mpr h.1),
       (𝓂                             (𝓥                         a ▸ Finsupp.mem_support_iff.mpr h.1)).dvd_iff_one_le_factorization ha |>.mpr (𝓌                  h.1), ha⟩
    have hp_b : p ∈ b.primeFactors := 𝕙.mpr                   
      ⟨𝓂                             (𝓥                         b ▸ Finsupp.mem_support_iff.mpr h.2),
       (𝓂                             (𝓥                         b ▸ Finsupp.mem_support_iff.mpr h.2)).dvd_iff_one_le_factorization hb |>.mpr (𝓌                  h.2), hb⟩
    exact 𝓭.mp                    hcop.disjoint_primeFactors hp_a hp_b
  constructor
  · rw [isSquare_iff_even_factorization ha]
    intro p
    rcases hzero p with h0 | h0
    · rw [h0]; exact ⟨0, rfl⟩
    · have := hev p; rw [hadd p, h0, add_zero] at this; exact this
  · rw [isSquare_iff_even_factorization hb]
    intro p
    rcases hzero p with h0 | h0
    · have := hev p; rw [hadd p, h0, zero_add] at this; exact this
    · rw [h0]; exact ⟨0, rfl⟩

def repCount (k m u : ℕ) : ℕ :=
  ((𝓹                (fun _ : Fin k => 𝒞          1 m)).filter (fun f => ∏ i : Fin k, f i = u)).card

lemma sum_repCount (k m : ℕ) (_hm : 1 ≤ m) :
    ∑ u ∈ 𝒞          1 (m ^ k), repCount k m u = m ^ k := by
  let S := 𝓹                (fun _ : Fin k => 𝒞          1 m)
  have hmaps : ∀ f ∈ S, (∏ i : Fin k, f i) ∈ 𝒞          1 (m ^ k) := fun f hf => by
    have hmem : ∀ i : Fin k, 1 ≤ f i ∧ f i ≤ m := fun i => 𝒦.mp              (𝓻.mp                    hf i)
    refine 𝒦.mpr              ⟨?_, ?_⟩
    · calc 1 = ∏ _i : Fin k, 1 := by simp
        _ ≤ ∏ i : Fin k, f i := 𝓬                    fun i _ => (hmem i).1
    · calc ∏ i : Fin k, f i ≤ ∏ _i : Fin k, m := 𝓬                    fun i _ => (hmem i).2
        _ = m ^ k := by simp
  have hcard : S.card = m ^ k := by
    dsimp [S]
    rw [𝖎                    , 𝕛                , Ę               , 𝖏               , 𝓸           ]
    simp
  exact (𝓳                                 hmaps).symm.trans hcard

lemma jacobiSym_prod_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) (q : ℕ) :
    jacobiSym ((∏ i ∈ s, f i : ℕ) : ℤ) q = ∏ i ∈ s, jacobiSym (f i : ℤ) q := by
  classical
  induction s using ė                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝕏                  ha, 𝕏                  ha, 𝓔           , jacobiSym.mul_left, ih]

lemma S_pow_eq_sum_repCount_complex (k m q : ℕ) (_hm : 1 ≤ m) :
    (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) q : ℂ)) ^ k =
      ∑ u ∈ 𝒞          1 (m ^ k), (repCount k m u : ℂ) * (jacobiSym (u : ℤ) q : ℂ) := by
  let S := 𝓹                (fun _ : Fin k => 𝒞          1 m)
  have hmaps : ∀ f ∈ S, (∏ i : Fin k, f i) ∈ 𝒞          1 (m ^ k) := fun f hf => by
    have hmem : ∀ i : Fin k, 1 ≤ f i ∧ f i ≤ m := fun i => 𝒦.mp              (𝓻.mp                    hf i)
    refine 𝒦.mpr              ⟨?_, ?_⟩
    · calc 1 = ∏ _i : Fin k, 1 := by simp
        _ ≤ ∏ i : Fin k, f i := 𝓬                    fun i _ => (hmem i).1
    · calc ∏ i : Fin k, f i ≤ ∏ _i : Fin k, m := 𝓬                    fun i _ => (hmem i).2
        _ = m ^ k := by simp
  rw [ă              ]
  have hprod : ∑ f ∈ S, ∏ i : Fin k, (jacobiSym (f i : ℤ) q : ℂ) =
      ∑ f ∈ S, (jacobiSym ((∏ i : Fin k, f i : ℕ) : ℤ) q : ℂ) := by
    refine 𝒢                rfl fun f _ => ?_
    rw [jacobiSym_prod_left, Int.cast_prod]
  rw [hprod, ← ą                               hmaps]
  refine 𝒢                rfl fun u _ => ?_
  have hconst : ∑ f ∈ S.filter (fun f => ∏ i : Fin k, f i = u),
      (jacobiSym ((∏ i : Fin k, f i : ℕ) : ℤ) q : ℂ) =
      ∑ _f ∈ S.filter (fun f => ∏ i : Fin k, f i = u), (jacobiSym (u : ℤ) q : ℂ) :=
    𝒢                rfl fun f hf => by rw [(𝒜.mp                 hf).2]
  rw [hconst, 𝒹               , nsmul_eq_mul]; rfl

lemma S_pow_eq_sum_repCount_real (k m q : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) q : ℝ)) ^ k =
      ∑ u ∈ 𝒞          1 (m ^ k), (repCount k m u : ℝ) * (jacobiSym (u : ℤ) q : ℝ) := by
  apply 𝔴                       
  push_cast
  exact S_pow_eq_sum_repCount_complex k m q hm

lemma repCount_le_divisors_pow (k m u : ℕ) (hk : 1 ≤ k) (hu : 1 ≤ u) :
    repCount k m u ≤ u.divisors.card ^ (k - 1) := by
  induction k generalizing u with
  | zero => omega
  | succ r ih =>
    by_cases hr : r = 0
    · subst hr
      simp only [zero_add, 𝔫           , pow_zero]
      unfold repCount
      refine ě.mpr                  fun f₁ hf₁ f₂ hf₂ => ?_
      have h1 := (𝒜.mp                 hf₁).2
      have h2 := (𝒜.mp                 hf₂).2
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Fin.prod_univ_one] at h1 h2
      omega
    · have hr1 : 1 ≤ r := 𝓌                  hr
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]
      let S := 𝓹                (fun _ : Fin (r + 1) => 𝒞          1 m)
      let F := S.filter (fun f => ∏ i : Fin (r + 1), f i = u)
      have hmaps : ∀ f ∈ F, f (Fin.last r) ∈ u.divisors := fun f hf => by
        have hprod := (𝒜.mp                 hf).2
        rw [Fin.prod_univ_castSucc] at hprod
        exact 𝒸.mpr                ⟨⟨∏ i : Fin r, f i.castSucc, by linarith⟩, by omega⟩
      have hfib := 𝓳                                 hmaps
      change F.card ≤ u.divisors.card ^ r
      rw [hfib]
      have hterm : ∀ d ∈ u.divisors, (F.filter (fun f => f (Fin.last r) = d)).card ≤ u.divisors.card ^ (r - 1) := by
        intro d hd
        have hdvd : d ∣ u := (𝒸.mp                hd).1
        have hd_pos : 1 ≤ d := 𝓢                     hdvd (by omega)
        have hud_pos : 1 ≤ u / d := 𝓜           (𝓃             (by omega) hdvd) hd_pos
        let F' := (𝓹                (fun _ : Fin r => 𝒞          1 m)).filter (fun g => ∏ i : Fin r, g i = u / d)
        have hinj : (F.filter (fun f => f (Fin.last r) = d)).card ≤ F'.card := by
          refine 𝔯                            (fun f => Fin.init f) ?_ ?_
          · intro f hf
            have hfF := (𝒜.mp                 hf).1
            have hflast := (𝒜.mp                 hf).2
            have hfS := (𝒜.mp                 hfF).1
            have hprod := (𝒜.mp                 hfF).2
            rw [Fin.prod_univ_castSucc, hflast] at hprod
            refine 𝒜.mpr                 ⟨𝓻.mpr                    fun i =>
              𝓻.mp                    hfS i.castSucc, ?_⟩
            exact Nat.eq_div_of_mul_eq_left (by omega) hprod
          · intro f₁ hf₁ f₂ hf₂ heq
            have h1 := (𝒜.mp                 hf₁).2
            have h2 := (𝒜.mp                 hf₂).2
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [h1, h2]
            · exact congrFun heq j
        have hrec := ih (u / d) hr1 hud_pos
        have hdiv_le : (u / d).divisors.card ≤ u.divisors.card := by
          refine 𝓦                   fun x hx => ?_
          have hx1 := (𝒸.mp                hx).1
          exact 𝒸.mpr                ⟨hx1.trans (𝔅                  hdvd), by omega⟩
        calc (F.filter (fun f => f (Fin.last r) = d)).card
            ≤ repCount r m (u / d) := hinj
          _ ≤ (u / d).divisors.card ^ (r - 1) := hrec
          _ ≤ u.divisors.card ^ (r - 1) := Nat.pow_le_pow_left hdiv_le _
      calc ∑ d ∈ u.divisors, (F.filter (fun f => f (Fin.last r) = d)).card
          ≤ ∑ _d ∈ u.divisors, u.divisors.card ^ (r - 1) := 𝒴                 hterm
        _ = u.divisors.card * u.divisors.card ^ (r - 1) := by rw [𝒹               , smul_eq_mul]
        _ = u.divisors.card ^ r := by
            rw [mul_comm, ← pow_succ]
            congr 1; omega

lemma square_pair_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
        (if IsSquare (u * v) then (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) else 0) ≤
      C * (m : ℝ) ^ ((11 : ℝ) / 4) := by
  obtain ⟨C8, hC8_pos, hC8⟩ := divisors_card_le_pow 8 (by norm_num)
  refine ⟨9 * C8 ^ 2, by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrep_le : ∀ u ∈ 𝒞          1 (m ^ 2), (repCount 2 m u : ℝ) ≤ C8 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
    intro u hu
    have hu1 := (𝒦.mp              hu).1
    have hu2 := (𝒦.mp              hu).2
    have h1 : (repCount 2 m u : ℝ) ≤ (u.divisors.card : ℝ) := by
      have := repCount_le_divisors_pow 2 m u (by norm_num) hu1
      simpa using (𝔍           (α := ℝ)).mpr this
    have h2 := hC8 u hu1
    have h3 : (u : ℝ) ^ ((1 : ℝ) / 8) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (u : ℝ) ^ ((1 : ℝ) / 8)
          ≤ ((m ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := 𝓓                 (by positivity) (by exact_mod_cast hu2) (by positivity)
        _ = ((m : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 8) := by rw [𝓩           , 𝔸            ]
        _ = (m : ℝ) ^ ((1 : ℝ) / 4) := by rw [← 𝓛             hm_pos.le]; norm_num
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC8_pos.le))
  -- Count pairs (u, v) ∈ Icc 1 (m^2) × Icc 1 (m^2) with IsSquare (u * v)
  let sqPairs := (𝒞          1 (m ^ 2) ×ˢ 𝒞          1 (m ^ 2)).filter (fun p => IsSquare (p.1 * p.2))
  have hsum_le : ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
        (if IsSquare (u * v) then (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) else 0) ≤
      (sqPairs.card : ℝ) * (C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [← Ă                  ]
    have hrew : ∑ p ∈ 𝒞          1 (m ^ 2) ×ˢ 𝒞          1 (m ^ 2),
          (if IsSquare (p.1 * p.2) then (repCount 2 m p.1 : ℝ) * (repCount 2 m p.2 : ℝ) else 0) =
        ∑ p ∈ sqPairs, (repCount 2 m p.1 : ℝ) * (repCount 2 m p.2 : ℝ) := by
      rw [𝓑                ]
    rw [hrew]
    have hterm : ∀ p ∈ sqPairs, (repCount 2 m p.1 : ℝ) * (repCount 2 m p.2 : ℝ) ≤
        C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := fun p hp => by
      have hp_mem := 𝒾.mp                  (𝒜.mp                 hp).1
      have h1 := hrep_le p.1 hp_mem.1
      have h2 := hrep_le p.2 hp_mem.2
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hr : (C8 * (m : ℝ) ^ ((1 : ℝ) / 4)) * (C8 * (m : ℝ) ^ ((1 : ℝ) / 4)) =
          C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hp2 : (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) = (m : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← 𝒿             hm_pos]; norm_num
        calc (C8 * (m : ℝ) ^ ((1 : ℝ) / 4)) * (C8 * (m : ℝ) ^ ((1 : ℝ) / 4))
            = C8 ^ 2 * ((m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ = C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by rw [hp2]
      linarith
    exact (𝒴                 hterm).trans (by rw [𝒹               , nsmul_eq_mul])
  -- Bound sqPairs.card by ∑ g ∈ Icc 1 (m^2), (m^2 / g)
  have hcard_sq : (sqPairs.card : ℝ) ≤ (m : ℝ) ^ 2 * (1 + 2 * 𝒥        (m : ℝ)) := by
    have hmaps : ∀ p ∈ sqPairs, Nat.gcd p.1 p.2 ∈ 𝒞          1 (m ^ 2) := fun p hp => by
      have hp_mem := 𝒾.mp                  (𝒜.mp                 hp).1
      have h1 := (𝒦.mp              hp_mem.1).1
      have h2 := (𝒦.mp              hp_mem.1).2
      exact 𝒦.mpr              ⟨𝕃                       p.2 (by omega),
        (Nat.gcd_le_left p.2 (by omega)).trans h2⟩
    have hfib : sqPairs.card = ∑ g ∈ 𝒞          1 (m ^ 2), (sqPairs.filter (fun p => Nat.gcd p.1 p.2 = g)).card :=
      𝓳                                 hmaps
    rw [hfib, 𝖃           ]
    have hfib_le : ∀ g ∈ 𝒞          1 (m ^ 2),
        ((sqPairs.filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ) ≤ (m : ℝ) ^ 2 / (g : ℝ) := by
      intro g hg
      have hg1 := (𝒦.mp              hg).1
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      let B := 𝓷        (m ^ 2 / g)
      have hinj : (sqPairs.filter (fun p => Nat.gcd p.1 p.2 = g)).card ≤ (𝒞          1 B ×ˢ 𝒞          1 B).card := by
        refine 𝔯                            (fun p => (𝓷        (p.1 / g), 𝓷        (p.2 / g))) ?_ ?_
        · intro p hp
          have hp_sq := (𝒜.mp                 hp).1
          have hgcd := (𝒜.mp                 hp).2
          have hp_mem := 𝒾.mp                  (𝒜.mp                 hp_sq).1
          have hp1 := 𝒦.mp              hp_mem.1
          have hp2 := 𝒦.mp              hp_mem.2
          have hd1 : g ∣ p.1 := hgcd ▸ 𝔔                p.1 p.2
          have hd2 : g ∣ p.2 := hgcd ▸ 𝔎                 p.1 p.2
          have hq1_pos : 1 ≤ p.1 / g := 𝓜           (𝓃             (by omega) hd1) hg1
          have hq2_pos : 1 ≤ p.2 / g := 𝓜           (𝓃             (by omega) hd2) hg1
          have hq1_le : p.1 / g ≤ m ^ 2 / g := 𝓿                    hp1.2
          have hq2_le : p.2 / g ≤ m ^ 2 / g := 𝓿                    hp2.2
          exact 𝒾.mpr                 
            ⟨𝒦.mpr              ⟨𝖆.mpr           (by omega), 𝕴                hq1_le⟩,
             𝒦.mpr              ⟨𝖆.mpr           (by omega), 𝕴                hq2_le⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hpair_eq : ∀ p ∈ sqPairs.filter (fun p => Nat.gcd p.1 p.2 = g),
              p.1 = g * (𝓷        (p.1 / g)) ^ 2 ∧ p.2 = g * (𝓷        (p.2 / g)) ^ 2 := by
            intro p hp
            have hp_sq := (𝒜.mp                 hp).1
            have hgcd := (𝒜.mp                 hp).2
            have hisq := (𝒜.mp                 hp_sq).2
            have hd1 : g ∣ p.1 := hgcd ▸ 𝔔                p.1 p.2
            have hd2 : g ∣ p.2 := hgcd ▸ 𝔎                 p.1 p.2
            have hcop : 𝒵           (p.1 / g) (p.2 / g) := by
              rw [← hgcd]; exact Nat.coprime_div_gcd_div_gcd (by omega)
            have hprod_eq : p.1 * p.2 = g ^ 2 * ((p.1 / g) * (p.2 / g)) := by
              have h1 := 𝒰                   hd1
              have h2 := 𝒰                   hd2
              calc p.1 * p.2 = (g * (p.1 / g)) * (g * (p.2 / g)) := by rw [h1, h2]
                _ = g ^ 2 * ((p.1 / g) * (p.2 / g)) := by ring
            have hq_sq : IsSquare ((p.1 / g) * (p.2 / g)) := by
              rcases hisq with ⟨r, hr⟩
              have hgr : g ^ 2 ∣ r ^ 2 := ⟨(p.1 / g) * (p.2 / g), by linarith [sq r]⟩
              have hgd : g ∣ r := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgr
              obtain ⟨s, rfl⟩ := hgd
              refine ⟨s, ?_⟩
              have hmul : g ^ 2 * ((p.1 / g) * (p.2 / g)) = g ^ 2 * (s * s) := by linarith
              exact 𝔊                         (by positivity : 0 < g ^ 2) hmul
            obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := coprime_isSquare_of_mul hcop hq_sq
            have ha_sq : 𝓷        (p.1 / g) = a := by rw [ha, 𝖅          ]
            have hb_sq : 𝓷        (p.2 / g) = b := by rw [hb, 𝖅          ]
            constructor
            · rw [ha_sq, sq, ← ha, 𝒰                   hd1]
            · rw [hb_sq, sq, ← hb, 𝒰                   hd2]
          have h1 := hpair_eq p₁ hp₁
          have h2 := hpair_eq p₂ hp₂
          have hfst : 𝓷        (p₁.1 / g) = 𝓷        (p₂.1 / g) := congrArg Prod.fst heq
          have hsnd : 𝓷        (p₁.2 / g) = 𝓷        (p₂.2 / g) := congrArg Prod.snd heq
          exact Prod.ext (by rw [h1.1, h2.1, hfst]) (by rw [h1.2, h2.2, hsnd])
      have hcardB : ((𝒞          1 B ×ˢ 𝒞          1 B).card : ℝ) ≤ (m : ℝ) ^ 2 / (g : ℝ) := by
        rw [ę                  , 𝓸           , 𝓘                 ]
        have hB2 : B * B ≤ m ^ 2 / g := Nat.sqrt_le (m ^ 2 / g)
        have hB2g : B * B * g ≤ m ^ 2 := (𝕘                    g hB2).trans (𝓨                   (m ^ 2) g)
        have hB2R : ((B * B : ℕ) : ℝ) * (g : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hB2g
        exact (le_div_iff₀ hg_pos).mpr hB2R
      exact ((𝔍           (α := ℝ)).mpr hinj).trans hcardB
    calc ∑ g ∈ 𝒞          1 (m ^ 2), ((sqPairs.filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ)
        ≤ ∑ g ∈ 𝒞          1 (m ^ 2), (m : ℝ) ^ 2 / (g : ℝ) := 𝒴                 hfib_le
      _ = (m : ℝ) ^ 2 * ∑ g ∈ 𝒞          1 (m ^ 2), (1 : ℝ) / (g : ℝ) := by
          rw [𝒯             ]; refine 𝒢                rfl fun g _ => by ring
      _ ≤ (m : ℝ) ^ 2 * (1 + 𝒥        ((m ^ 2 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (m ^ 2) (by nlinarith)) (sq_nonneg _)
      _ = (m : ℝ) ^ 2 * (1 + 2 * 𝒥        (m : ℝ)) := by
          rw [𝓩           , ĭ           ]; ring
  -- Bound 1 + 2 log m ≤ 9 * m^(1/4)
  have hlog_le : 1 + 2 * 𝒥        (m : ℝ) ≤ 9 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hq_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 4) := 𝓎                    hm_pos _
    have hq_ge1 : 1 ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := 𝕩                hm_ge1 (by positivity)
    have hl : 𝒥        ((m : ℝ) ^ ((1 : ℝ) / 4)) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
      𝓠                          hq_pos
    rw [𝔹             hm_pos] at hl
    linarith
  calc ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
        (if IsSquare (u * v) then (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) else 0)
      ≤ (sqPairs.card : ℝ) * (C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2)) := hsum_le
    _ ≤ ((m : ℝ) ^ 2 * (1 + 2 * 𝒥        (m : ℝ))) * (C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hcard_sq (by positivity)
    _ ≤ ((m : ℝ) ^ 2 * (9 * (m : ℝ) ^ ((1 : ℝ) / 4))) * (C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)) (by positivity)
    _ = 9 * C8 ^ 2 * (m : ℝ) ^ ((11 : ℝ) / 4) := by
        have hrpow : (m : ℝ) ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2) =
            (m : ℝ) ^ ((11 : ℝ) / 4) := by
          rw [← 𝔸             (m : ℝ), ← 𝒿             hm_pos, ← 𝒿             hm_pos]
          congr 1; norm_num
        calc (m : ℝ) ^ 2 * (9 * (m : ℝ) ^ ((1 : ℝ) / 4)) * (C8 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2))
            = 9 * C8 ^ 2 * ((m : ℝ) ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by ring
          _ = 9 * C8 ^ 2 * (m : ℝ) ^ ((11 : ℝ) / 4) := by rw [hrpow]

/- ### Section 4: Periodicity and Vanishing Period Sum of Non-Square Jacobi Symbols -/

lemma jacobi_odd_periodic {D k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (hmod : k₁ ≡ k₂ [MOD 8 * D]) :
    jacobiSym (D : ℤ) k₁ = jacobiSym (D : ℤ) k₂ := by
  rw [jacobiSym.mod_right' D hk₁, jacobiSym.mod_right' D hk₂]
  have h4 : k₁ ≡ k₂ [MOD 4 * D] := hmod.of_dvd ⟨2, by ring⟩
  rw [h4]

lemma exists_odd_jacobi_neg_one {D : ℕ} (hD : 1 ≤ D) (hnsq : ¬ IsSquare D) :
    ∃ a : ℕ, Odd a ∧ 𝒵           a (8 * D) ∧ jacobiSym (D : ℤ) a = -1 := by
  have hD0 : D ≠ 0 := by omega
  have hex : ∃ q : ℕ, q.Prime ∧ Odd (D.factorization q) := by
    by_contra hall
    push Not at hall
    apply hnsq
    rw [isSquare_iff_even_factorization hD0]
    intro q
    by_cases hq : q.Prime
    · exact 𝓁.mp                    (hall q hq)
    · rw [Nat.factorization_eq_zero_of_not_prime D hq]; exact ⟨0, rfl⟩
  obtain ⟨q, hq_prime, hq_odd_exp⟩ := hex
  let e : ℕ := D.factorization q
  have he_pos : 1 ≤ e := by rcases hq_odd_exp with ⟨t, ht⟩; dsimp [e]; omega
  have hqe_dvd : q ^ e ∣ D := 𝕸               D q
  let R : ℕ := D / q ^ e
  have hDR : D = q ^ e * R := (𝒰                   hqe_dvd).symm
  have hR_pos : 1 ≤ R := 𝓜           (𝓃             (by omega) hqe_dvd) (pow_pos hq_prime.pos e)
  have hq_ndvd_R : ¬ q ∣ R := by
    intro hdvd
    have h1 : q ^ (e + 1) ∣ D := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hDR, ht, pow_succ]; ring
    have h2 : e + 1 ≤ D.factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hD0).mp h1
    dsimp [e] at h2; omega
  have hcop_qR : 𝒵           q R := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_R
  by_cases hq2 : q = 2
  · -- Case 1: q = 2, so R is odd
    subst hq2
    have hR_odd : Odd R := 𝓗.mpr           (by omega : R % 2 = 1)
    have hcop_8R : 𝒵           8 R := by
      have : 𝒵           (2 ^ 3) R := hcop_qR.pow_left 3
      simpa using this
    obtain ⟨a, ha8, haR⟩ := 𝕚                    hcop_8R 5 1
    have ha_mod8 : a % 8 = 5 := by simpa [Nat.ModEq] using ha8
    have ha_odd : Odd a := 𝓗.mpr           (by omega)
    have ha_mod4 : a % 4 = 1 := by omega
    have hcop_a8 : 𝒵           a 8 := by
      rw [𝓖                         , 𝔘           , 𝔣          , ha_mod8]; decide
    have hcop_a2 : 𝒵           a 2 := hcop_a8.coprime_dvd_right (by decide : 2 ∣ 8)
    have hcop_aR : 𝒵           a R := by
      rw [𝓖                         , 𝔘           , 𝔣          ]
      have : a % R = 1 % R := haR
      rw [this]
      by_cases hR1 : R = 1
      · rw [hR1]; simp
      · rw [𝓲                (by omega : 1 < R), 𝕶               ]
    have hcop_a8D : 𝒵           a (8 * D) := by
      rw [hDR]; exact hcop_a8.mul_right ((hcop_a2.pow_right e).mul_right hcop_aR)
    have hjac2 : jacobiSym (2 : ℤ) a = -1 := by
      rw [jacobiSym.at_two ha_odd]
      have h8 : (a : ZMod 8) = 5 := by
        rw [← 𝔮               , ha_mod8]; decide
      rw [h8]; decide
    have hjacR : jacobiSym (R : ℤ) a = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hR_odd ha_mod4, jacobiSym.mod_left]
      have hmodZ : (a : ℤ) % (R : ℤ) = (1 : ℤ) % (R : ℤ) := by
        have : (a % R : ℕ) = (1 % R : ℕ) := haR
        exact_mod_cast this
      rw [hmodZ, ← jacobiSym.mod_left, jacobiSym.one_left]
    refine ⟨a, ha_odd, hcop_a8D, ?_⟩
    rw [hDR, 𝓔           , 𝓩           , 𝕼             , jacobiSym.mul_left, jacobiSym.pow_left,
      hjac2, hjacR, mul_one]
    exact hq_odd_exp.neg_one_pow
  · -- Case 2: q is an odd prime
    have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
    obtain ⟨g, hg_lt, hg_jac⟩ := exists_jacobi_neg_one hq_prime hq2
    have hg_pos : 0 < g := by
      by_contra h0; push Not at h0
      have : g = 0 := by omega
      subst this; rw [𝔑            , jacobiSym.zero_left hq_prime.one_lt] at hg_jac; norm_num at hg_jac
    have hcop_gq : 𝒵           g q := (hq_prime.coprime_iff_not_dvd.mpr
      (𝓅                        hg_pos hg_lt)).symm
    have hcop_q8 : 𝒵           q 8 := by
      have : 𝒵           q (2 ^ 3) := (hq_prime.coprime_iff_not_dvd.mpr
        (by intro hd; exact hq2 ((Nat.prime_dvd_prime_iff_eq hq_prime 𝖁            ).mp hd))).pow_right 3
      simpa using this
    have hcop_q8R : 𝒵           q (8 * R) := hcop_q8.mul_right hcop_qR
    obtain ⟨a, haq, ha8R⟩ := 𝕚                    hcop_q8R g 1
    have ha8 : a ≡ 1 [MOD 8] := ha8R.of_dvd ⟨R, by ring⟩
    have haR : a ≡ 1 [MOD R] := ha8R.of_dvd ⟨8, by ring⟩
    have ha_mod8 : a % 8 = 1 := by simpa [Nat.ModEq] using ha8
    have ha_odd : Odd a := 𝓗.mpr           (by omega)
    have ha_mod4 : a % 4 = 1 := by omega
    have hcop_a8 : 𝒵           a 8 := by
      rw [𝓖                         , 𝔘           , 𝔣          , ha_mod8]; decide
    have hcop_aq : 𝒵           a q := by
      rw [𝓖                         , 𝔘           , 𝔣          ]
      have : a % q = g % q := haq
      rw [this, 𝓲                hg_lt]
      exact hcop_gq.gcd_eq_one
    have hcop_aR : 𝒵           a R := by
      rw [𝓖                         , 𝔘           , 𝔣          ]
      have : a % R = 1 % R := haR
      rw [this]
      by_cases hR1 : R = 1
      · rw [hR1]; simp
      · rw [𝓲                (by omega : 1 < R), 𝕶               ]
    have hcop_a8D : 𝒵           a (8 * D) := by
      rw [hDR]; exact hcop_a8.mul_right ((hcop_aq.pow_right e).mul_right hcop_aR)
    -- Factor R = 2^v * R_odd
    let v : ℕ := R.factorization 2
    have h2v_dvd : 2 ^ v ∣ R := 𝕸               R 2
    let R_odd : ℕ := R / 2 ^ v
    have hR_eq : R = 2 ^ v * R_odd := (𝒰                   h2v_dvd).symm
    have hR_odd_odd : Odd R_odd := by
      have h2_ndvd : ¬ 2 ∣ R_odd := by
        intro hd
        have h1 : 2 ^ (v + 1) ∣ R := by
          rcases hd with ⟨t, ht⟩; refine ⟨t, ?_⟩; rw [hR_eq, ht, pow_succ]; ring
        have h2 : v + 1 ≤ R.factorization 2 :=
          (𝖁.pow_dvd_iff_le_factorization             (by omega)).mp h1
        dsimp [v] at h2; omega
      exact 𝓗.mpr           (by omega)
    have hjac2 : jacobiSym (2 : ℤ) a = 1 := by
      rw [jacobiSym.at_two ha_odd]
      have h8 : (a : ZMod 8) = 1 := by
        rw [← 𝔮               , ha_mod8]; decide
      rw [h8]; decide
    have hjac_Rodd : jacobiSym (R_odd : ℤ) a = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hR_odd_odd ha_mod4, jacobiSym.mod_left]
      have ha_Rodd : a ≡ 1 [MOD R_odd] := haR.of_dvd ⟨2 ^ v, by linarith⟩
      have hmodZ : (a : ℤ) % (R_odd : ℤ) = (1 : ℤ) % (R_odd : ℤ) := by
        have : (a % R_odd : ℕ) = (1 % R_odd : ℕ) := ha_Rodd
        exact_mod_cast this
      rw [hmodZ, ← jacobiSym.mod_left, jacobiSym.one_left]
    have hjac_q : jacobiSym (q : ℤ) a = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd ha_mod4, jacobiSym.mod_left]
      have hmodZ : (a : ℤ) % (q : ℤ) = (g : ℤ) % (q : ℤ) := by
        have : (a % q : ℕ) = (g % q : ℕ) := haq
        exact_mod_cast this
      rw [hmodZ, ← jacobiSym.mod_left, hg_jac]
    refine ⟨a, ha_odd, hcop_a8D, ?_⟩
    rw [hDR, hR_eq, 𝓔           , 𝓔           , 𝓩           , 𝓩           , 𝕼             ,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left,
      hjac_q, hjac2, hjac_Rodd, one_pow, mul_one, mul_one]
    exact hq_odd_exp.neg_one_pow

lemma jacobi_odd_period_zero {D : ℕ} (hD : 1 ≤ D) (hnsq : ¬ IsSquare D) :
    ∑ k ∈ (𝒩            (8 * D)).filter Odd, (jacobiSym (D : ℤ) k : ℝ) = 0 := by
  obtain ⟨a, ha_odd, ha_cop, ha_jac⟩ := exists_odd_jacobi_neg_one hD hnsq
  have ha_ne : a ≠ 0 := by rcases ha_odd with ⟨t, rfl⟩; omega
  let P : ℕ := 8 * D
  have hP_pos : 0 < P := by dsimp [P]; omega
  let S : ℝ := ∑ k ∈ (𝒩            P).filter Odd, (jacobiSym (D : ℤ) k : ℝ)
  have hS : (jacobiSym (D : ℤ) a : ℝ) * S = S := by
    rw [𝒯             ]
    have hrew : ∑ k ∈ (𝒩            P).filter Odd, (jacobiSym (D : ℤ) a : ℝ) * (jacobiSym (D : ℤ) k : ℝ) =
        ∑ k ∈ (𝒩            P).filter Odd, (jacobiSym (D : ℤ) ((a * k) % P) : ℝ) := by
      refine 𝒢                rfl fun k hk => ?_
      have hk_odd : Odd k := (𝒜.mp                 hk).2
      have hk_ne : k ≠ 0 := by rcases hk_odd with ⟨t, rfl⟩; omega
      rw [← 𝔂           , ← jacobiSym.mul_right' (D : ℤ) ha_ne hk_ne]
      have hak_odd : Odd (a * k) := ha_odd.mul hk_odd
      have hmod_odd : Odd ((a * k) % P) := by
        rw [𝓗          ] at hak_odd ⊢
        have h2P : 2 ∣ P := ⟨4 * D, by dsimp [P]; ring⟩
        rw [𝕦                  (a * k) h2P]; exact hak_odd
      congr 1
      exact jacobi_odd_periodic hak_odd hmod_odd (𝖂             (a * k) P).symm
    rw [hrew]
    refine 𝓏              (fun k _ => (a * k) % P) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hk_odd := (𝒜.mp                 hk).2
      have hak_odd := ha_odd.mul hk_odd
      refine 𝒜.mpr                 ⟨𝒪.mpr                (𝔨          _ hP_pos), ?_⟩
      rw [𝓗          ] at hak_odd ⊢
      rw [𝕦                  (a * k) ⟨4 * D, by dsimp [P]; ring⟩]; exact hak_odd
    · intro k₁ hk₁ k₂ hk₂ heq
      have hmod : a * k₁ ≡ a * k₂ [MOD P] := heq
      have hcancel : k₁ ≡ k₂ [MOD P] := 𝔥                                ha_cop.symm hmod
      exact 𝓱                        hcancel
        (𝒪.mp                (𝒜.mp                 hk₁).1)
        (𝒪.mp                (𝒜.mp                 hk₂).1)
    · intro b hb
      have hb_lt := 𝒪.mp                (𝒜.mp                 hb).1
      have hb_odd := (𝒜.mp                 hb).2
      have : NeZero P := ⟨hP_pos.ne'⟩
      let inv_a : ℕ := (𝕜                  a ha_cop)⁻¹.val.val
      let k : ℕ := (inv_a * b) % P
      have hprod : a * k ≡ b [MOD P] := by
        have h1 : ((a * k : ℕ) : ZMod P) = (b : ZMod P) := by
          dsimp [k, inv_a]
          rw [𝓔           , 𝔮               , 𝓔           , 𝔜                    ]
          have hunit : (a : ZMod P) * ((𝕜                  a ha_cop)⁻¹ : (ZMod P)ˣ) = 1 := by
            simp [Ĥ                     ]
          rw [← mul_assoc, hunit, one_mul]
        exact (ģ                           _ _ _).mp h1
      have hk_odd : Odd k := by
        by_contra hev
        have h2k : 2 ∣ k := even_iff_two_dvd.mp (𝓁.mp                    hev)
        have h2ak : 2 ∣ a * k := dvd_mul_of_dvd_right h2k a
        have h2mod : a * k ≡ b [MOD 2] := hprod.of_dvd ⟨4 * D, by dsimp [P]; ring⟩
        have hb2 : b % 2 = 0 := by rw [← h2mod]; exact Nat.mod_eq_zero_of_dvd h2ak
        have := 𝓗.mp           hb_odd; omega
      refine ⟨k, 𝒜.mpr                 ⟨𝒪.mpr                (𝔨          _ hP_pos), hk_odd⟩, ?_⟩
      rw [hprod, 𝓲                hb_lt]
  rw [ha_jac] at hS
  norm_num at hS
  change S = 0
  linarith

lemma jacobi_odd_partial_sum_le {D : ℕ} (hD : 1 ≤ D) (hnsq : ¬ IsSquare D) (Y : ℕ) :
    |∑ k ∈ (𝒞          1 Y).filter Odd, (jacobiSym (D : ℤ) k : ℝ)| ≤ 8 * (D : ℝ) := by
  let P : ℕ := 8 * D
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hq_zero : ∀ q : ℕ, ∑ k ∈ (𝒩            (q * P)).filter Odd, (jacobiSym (D : ℤ) k : ℝ) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ r ih =>
      have hsplit : (𝒩            ((r + 1) * P)).filter Odd =
          (𝒩            (r * P)).filter Odd ∪ (𝒱          (r * P) ((r + 1) * P)).filter Odd := by
        ext k; simp only [𝒜                , 𝒪               , 𝔐               , 𝒶             ]
        constructor
        · rintro ⟨hk, hodd⟩
          by_cases hlt : k < r * P
          · exact Or.inl ⟨hlt, hodd⟩
          · exact Or.inr ⟨⟨by omega, hk⟩, hodd⟩
        · rintro (⟨hlt, hodd⟩ | ⟨⟨_, hk⟩, hodd⟩)
          · exact ⟨by nlinarith, hodd⟩
          · exact ⟨hk, hodd⟩
      have hdisj : Disjoint ((𝒩            (r * P)).filter Odd)
          ((𝒱          (r * P) ((r + 1) * P)).filter Odd) := by
        rw [𝓭                   ]; intro k h1 h2
        have := (𝒪.mp                (𝒜.mp                 h1).1)
        have := (𝒶.mp              (𝒜.mp                 h2).1).1; omega
      rw [hsplit, 𝔏                hdisj, ih, zero_add]
      have hshift : ∑ k ∈ (𝒱          (r * P) ((r + 1) * P)).filter Odd, (jacobiSym (D : ℤ) k : ℝ) =
          ∑ k ∈ (𝒩            P).filter Odd, (jacobiSym (D : ℤ) k : ℝ) := by
        refine 𝓏              (fun k _ => k - r * P) ?_ ?_ ?_ ?_
        · intro k hk
          have hIco := 𝒶.mp              (𝒜.mp                 hk).1
          have hodd := (𝒜.mp                 hk).2
          have hlt' : k < r * P + P := by linarith [hIco.2]
          refine 𝒜.mpr                 ⟨𝒪.mpr                (by omega), ?_⟩
          have hev : Even (r * P) := ⟨r * (4 * D), by dsimp [P]; ring⟩
          rcases hodd with ⟨t, ht⟩; rcases hev with ⟨s, hs⟩
          exact ⟨t - s, by omega⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (𝒶.mp              (𝒜.mp                 hk₁).1).1
          have h2 := (𝒶.mp              (𝒜.mp                 hk₂).1).1
          omega
        · intro j hj
          have hj_lt := 𝒪.mp                (𝒜.mp                 hj).1
          have hj_odd := (𝒜.mp                 hj).2
          have hev : Even (r * P) := ⟨r * (4 * D), by dsimp [P]; ring⟩
          refine ⟨j + r * P, 𝒜.mpr                 ⟨𝒶.mpr              ⟨by omega, by nlinarith⟩,
            by rcases hj_odd with ⟨t, rfl⟩; rcases hev with ⟨s, hs⟩; exact ⟨t + s, by omega⟩⟩, by omega⟩
        · intro k hk
          have hIco := 𝒶.mp              (𝒜.mp                 hk).1
          have hodd := (𝒜.mp                 hk).2
          have hev : Even (r * P) := ⟨r * (4 * D), by dsimp [P]; ring⟩
          have hodd' : Odd (k - r * P) := by
            rcases hodd with ⟨t, ht⟩; rcases hev with ⟨s, hs⟩; exact ⟨t - s, by omega⟩
          have hmod : k ≡ k - r * P [MOD P] := by
            have : k = (k - r * P) + r * P := by omega
            conv_lhs => rw [this]
            exact 𝖊                  (k - r * P) (Nat.modEq_zero_iff_dvd.mpr ⟨r, by ring⟩)
          exact congrArg (Int.cast (R := ℝ)) (jacobi_odd_periodic hodd hodd' hmod)
      rw [hshift, jacobi_odd_period_zero hD hnsq]
  have hIcc_eq : (𝒞          1 Y).filter Odd = (𝒩            (Y + 1)).filter Odd := by
    ext k; simp only [𝒜                , 𝒦             , 𝒪               ]
    constructor
    · rintro ⟨⟨_, hle⟩, hodd⟩; exact ⟨by omega, hodd⟩
    · rintro ⟨hlt, hodd⟩; exact ⟨⟨by rcases hodd with ⟨t, rfl⟩; omega, by omega⟩, hodd⟩
  rw [hIcc_eq]
  let q : ℕ := (Y + 1) / P
  have hqP_le : q * P ≤ Y + 1 := 𝓨                   (Y + 1) P
  have hrem_le : Y + 1 - q * P ≤ P := by
    have hlt : (Y + 1) % P < P := 𝔨          _ hP_pos
    have hdiv : q * P + (Y + 1) % P = Y + 1 := by
      dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod (Y + 1) P
    omega
  have hsplit : (𝒩            (Y + 1)).filter Odd =
      (𝒩            (q * P)).filter Odd ∪ (𝒱          (q * P) (Y + 1)).filter Odd := by
    ext k; simp only [𝒜                , 𝒪               , 𝔐               , 𝒶             ]
    constructor
    · rintro ⟨hk, hodd⟩
      by_cases hlt : k < q * P
      · exact Or.inl ⟨hlt, hodd⟩
      · exact Or.inr ⟨⟨by omega, hk⟩, hodd⟩
    · rintro (⟨hlt, hodd⟩ | ⟨⟨_, hk⟩, hodd⟩)
      · exact ⟨lt_of_lt_of_le hlt hqP_le, hodd⟩
      · exact ⟨hk, hodd⟩
  have hdisj : Disjoint ((𝒩            (q * P)).filter Odd)
      ((𝒱          (q * P) (Y + 1)).filter Odd) := by
    rw [𝓭                   ]; intro k h1 h2
    have := 𝒪.mp                (𝒜.mp                 h1).1
    have := (𝒶.mp              (𝒜.mp                 h2).1).1; omega
  rw [hsplit, 𝔏                hdisj, hq_zero q, zero_add]
  have htri : |∑ k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, (jacobiSym (D : ℤ) k : ℝ)| ≤
      ∑ k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, |(jacobiSym (D : ℤ) k : ℝ)| :=
    𝔳                         _ _
  have h1 : ∀ k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, |(jacobiSym (D : ℤ) k : ℝ)| ≤ 1 := fun k _ => by
    rcases jacobiSym.trichotomy (D : ℤ) k with h | h | h <;> rw [h] <;> norm_num
  have hcard : (((𝒱          (q * P) (Y + 1)).filter Odd).card : ℝ) ≤ 8 * (D : ℝ) := by
    have hsub : ((𝒱          (q * P) (Y + 1)).filter Odd).card ≤ (𝒱          (q * P) (Y + 1)).card :=
      ĝ                     _ _
    rw [𝕊           ] at hsub
    have : ((𝒱          (q * P) (Y + 1)).filter Odd).card ≤ 8 * D := hsub.trans hrem_le
    exact_mod_cast this
  calc |∑ k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, (jacobiSym (D : ℤ) k : ℝ)|
      ≤ ∑ k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, |(jacobiSym (D : ℤ) k : ℝ)| := htri
    _ ≤ ∑ _k ∈ (𝒱          (q * P) (Y + 1)).filter Odd, (1 : ℝ) := 𝒴                 h1
    _ = (((𝒱          (q * P) (Y + 1)).filter Odd).card : ℝ) := by rw [𝒹               , nsmul_eq_mul, mul_one]
    _ ≤ 8 * (D : ℝ) := hcard

/- ### Section 5: Classical Selberg Sieve and Weighted Fourth Moment Bound -/

lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β)
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hinj : Set.InjOn φ s)
    (hle : ∀ a ∈ s, f a ≤ g (φ a)) (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (φ a) := 𝒴                 hle
    _ = ∑ b ∈ s.image φ, g b := (𝕡                hinj).symm
    _ ≤ ∑ b ∈ t, g b := 𝓈                                    
        (fun b hb => by rcases 𝓯.mp                hb with ⟨a, ha, rfl⟩; exact hmaps a ha)
        (fun b hb _ => hnn b hb)

lemma coprime_of_mul_squarefree {a b : ℕ} (h : Squarefree (a * b)) : 𝒵           a b := by
  rw [𝓖                         ]
  have hdvd : Nat.gcd a b * Nat.gcd a b ∣ a * b :=
    mul_dvd_mul (𝔔                a b) (𝔎                 a b)
  exact isUnit_iff_eq_one.mp (h (Nat.gcd a b) hdvd)

def Dset (z : ℕ) : Finset ℕ :=
  (𝒞          1 z).filter (fun d => Odd d ∧ Squarefree d)

noncomputable def G_sel (z : ℕ) : ℝ :=
  ∑ d ∈ Dset z, (1 : ℝ) / (𝒲           d : ℝ)

lemma mem_Dset_iff {z d : ℕ} : d ∈ Dset z ↔ 1 ≤ d ∧ d ≤ z ∧ Odd d ∧ Squarefree d := by
  simp only [Dset, 𝒜                , 𝒦             , and_assoc]

lemma dvd_mem_Dset {z d c : ℕ} (hd : d ∈ Dset z) (hcd : c ∣ d) : c ∈ Dset z := by
  obtain ⟨hd1, hdz, hd_odd, hd_sqf⟩ := mem_Dset_iff.mp hd
  have hc1 : 1 ≤ c := 𝓢                     hcd (by omega)
  have hcz : c ≤ z := (𝓃             (by omega) hcd).trans hdz
  have hc_odd : Odd c := by
    by_contra hev
    have h2c : 2 ∣ c := even_iff_two_dvd.mp (𝓁.mp                    hev)
    have h2d : 2 ∣ d := h2c.trans hcd
    have := 𝓗.mp           hd_odd; omega
  exact mem_Dset_iff.mpr ⟨hc1, hcz, hc_odd, hd_sqf.squarefree_of_dvd hcd⟩

lemma log_succ_le_harmonic (n : ℕ) (hn : 1 ≤ n) :
    𝒥        ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ 𝒞          1 n, (1 : ℝ) / (k : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [zero_add, Ġ              , 𝕄                   , Nat.cast_one, div_one]
      have h := 𝓠                          (by norm_num : (0 : ℝ) < 2)
      push_cast; linarith
    · have hm1 : 1 ≤ m := 𝓌                  hm
      have hsplit : 𝒞          1 (m + 1) = insert (m + 1) (𝒞          1 m) := by
        ext k; simp only [𝒦             , 𝔉                ]; omega
      rw [hsplit, 𝔇                 (by simp)]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hstep : 𝒥        ((m + 2 : ℕ) : ℝ) - 𝒥        ((m + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← 𝕿            hm2_pos.ne' hm1_pos.ne']
        have h1 := 𝓠                          (div_pos hm2_pos hm1_pos)
        have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith [ih hm1]

lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ s ∈ 𝒞          1 n, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∑ s ∈ 𝒞          1 m, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; norm_num
      · have hr1 : 1 ≤ r := 𝓌                  hr
        have hsplit : 𝒞          1 (r + 1) = insert (r + 1) (𝒞          1 r) := by
          ext k; simp only [𝒦             , 𝔉                ]; omega
        rw [hsplit, 𝔇                 (by simp)]
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring
          rw [hdiff, div_le_div_iff₀ (sq_pos_of_pos hr1_pos) (mul_pos hr_pos hr1_pos)]
          push_cast; nlinarith
        linarith [ih hr1]
  have h1 := hstrong n (𝓌                  hn)
  have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

lemma odd_squarefree_decomp (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    ∃ d s : ℕ, 1 ≤ d ∧ d ≤ n ∧ Odd d ∧ Squarefree d ∧ 1 ≤ s ∧ s ≤ n ∧ Odd s ∧ n = d * s ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hs_pos : 1 ≤ s := by
    dsimp [s]
    calc 1 = ∏ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2) :=
          𝓬                    fun p hp => Nat.one_le_pow _ _ (𝓂                             hp).pos
  have hs2_dvd : s ^ 2 ∣ n := by
    have hs2 : s ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2)) := by
      dsimp [s]; rw [← ċ              ]
      refine 𝔈                 rfl fun p _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hs2]
    conv_rhs => rw [𝔢                                       hn0]
    exact ď                           _ _ fun p _ => Nat.pow_dvd_pow p (by omega)
  let d : ℕ := n / s ^ 2
  have hnd : n = d * s ^ 2 := (Nat.div_mul_cancel hs2_dvd).symm
  have hd_pos : 1 ≤ d := 𝓜           (𝓃             (by omega) hs2_dvd) (by positivity)
  have hd_le : d ≤ n := Nat.div_le_self n (s ^ 2)
  have hs_le : s ≤ n := by
    have hs2_le : s ^ 2 ≤ n := 𝓃             (by omega) hs2_dvd
    nlinarith
  have hd_odd : Odd d := by
    by_contra hev
    have h2 : 2 ∣ d := even_iff_two_dvd.mp (𝓁.mp                    hev)
    have h2n : 2 ∣ n := by rw [hnd]; exact dvd_mul_of_dvd_left h2 _
    have := 𝓗.mp           hodd; omega
  have hs_odd : Odd s := by
    by_contra hev
    have h2 : 2 ∣ s := even_iff_two_dvd.mp (𝓁.mp                    hev)
    have h2n : 2 ∣ n := by rw [hnd, sq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2 s) d
    have := 𝓗.mp           hodd; omega
  have hs_fact : ∀ p : ℕ, s.factorization p = n.factorization p / 2 := fun p => by
    dsimp [s]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (𝓂                             hq).ne_zero),
      Ć                ]
    have hterm : ∀ q ∈ n.primeFactors, (q ^ (n.factorization q / 2)).factorization p =
        if q = p then n.factorization p / 2 else 0 := fun q hq => by
      have hq_pr := 𝓂                             hq
      rw [hq_pr.factorization_pow, Finsupp.single_apply]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    rw [𝒢                rfl hterm, 𝔁                 ]
    split_ifs with hp_mem
    · rfl
    · have h0 : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, 𝓥                        ]; exact hp_mem
      rw [h0]; simp
  have hd_sqf : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hd0 : d ≠ 0 := by omega
    have h2le : 2 ≤ d.factorization p := by
      have : p ^ 2 ∣ d := by simpa [sq] using hdvd
      exact (hp.pow_dvd_iff_le_factorization hd0).mp this
    have hfact_eq : n.factorization p = d.factorization p + 2 * (n.factorization p / 2) := by
      have h1 : n.factorization p = (d * s ^ 2).factorization p := by rw [← hnd]
      rw [𝔟                     hd0 (pow_ne_zero 2 (by omega)), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hs_fact p] at h1
      exact h1
    omega
  exact ⟨d, s, hd_pos, hd_le, hd_odd, hd_sqf, hs_pos, hs_le, hs_odd, hnd⟩

lemma G_sel_ge_one {z : ℕ} (hz : 1 ≤ z) : 1 ≤ G_sel z := by
  have h1 : 1 ∈ Dset z := mem_Dset_iff.mpr ⟨le_rfl, hz, odd_one, squarefree_one⟩
  have hterm : (1 : ℝ) / (𝒲           1 : ℝ) ≤ ∑ d ∈ Dset z, (1 : ℝ) / (𝒲           d : ℝ) :=
    ć                    (f := fun d => (1 : ℝ) / (𝒲           d : ℝ)) (fun d _ => by positivity) h1
  simpa [G_sel] using hterm

lemma G_sel_ge_quarter_log {z : ℕ} (hz : 2 ≤ z) :
    (1 / 4 : ℝ) * 𝒥        (z : ℝ) ≤ G_sel z := by
  -- Step 1: ∑_{n ≤ z, odd} 1/n ≥ (1/2) * log z
  have hodd_ge : (1 / 2 : ℝ) * 𝒥        (z : ℝ) ≤
      ∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ) := by
    have hsplit : ∑ n ∈ 𝒞          1 z, (1 : ℝ) / (n : ℝ) =
        (∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ)) +
        (∑ n ∈ (𝒞          1 z).filter (fun n => ¬ Odd n), (1 : ℝ) / (n : ℝ)) := by
      exact (𝓙                                    (𝒞          1 z) Odd _).symm
    have heven_le : ∑ n ∈ (𝒞          1 z).filter (fun n => ¬ Odd n), (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ) := by
      refine sum_le_sum_of_injOn (fun n => n - 1) ?_ ?_ ?_ (fun _ _ => by positivity)
      · intro n hn
        have hIcc := 𝒦.mp              (𝒜.mp                 hn).1
        have hev := 𝓁.mp                    (𝒜.mp                 hn).2
        rcases hev with ⟨t, ht⟩
        exact 𝒜.mpr                 ⟨𝒦.mpr              ⟨by omega, by omega⟩, ⟨t - 1, by omega⟩⟩
      · intro a ha b hb hab
        dsimp only at hab
        have ha1 := (𝒦.mp              (𝒜.mp                 (𝓧.mp              ha)).1).1
        have hb1 := (𝒦.mp              (𝒜.mp                 (𝓧.mp              hb)).1).1
        omega
      · intro n hn
        have hIcc := 𝒦.mp              (𝒜.mp                 hn).1
        have hev := 𝓁.mp                    (𝒜.mp                 hn).2
        rcases hev with ⟨t, ht⟩
        have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        exact one_div_le_one_div_of_le h1 (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hlog_le : 𝒥        (z : ℝ) ≤ ∑ n ∈ 𝒞          1 z, (1 : ℝ) / (n : ℝ) := by
      have h1 := log_succ_le_harmonic z (by omega)
      have h2 : 𝒥        (z : ℝ) ≤ 𝒥        ((z + 1 : ℕ) : ℝ) :=
        𝓣               (by positivity) (by exact_mod_cast (by omega : z ≤ z + 1))
      linarith
    linarith
  -- Step 2: ∑_{n ≤ z, odd} 1/n ≤ 2 * G_sel z
  have hodd_le : ∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ) ≤ 2 * G_sel z := by
    let S_prod := Dset z ×ˢ 𝒞          1 z
    have hsub : ∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ) ≤
        ∑ p ∈ S_prod, (1 : ℝ) / ((p.1 * p.2 ^ 2 : ℕ) : ℝ) := by
      have hex : ∀ n ∈ (𝒞          1 z).filter Odd,
          ∃ p ∈ S_prod, p.1 * p.2 ^ 2 = n := fun n hn => by
        have hIcc := 𝒦.mp              (𝒜.mp                 hn).1
        have hodd := (𝒜.mp                 hn).2
        obtain ⟨d, s, hd1, hdn, hd_odd, hd_sqf, hs1, hsn, _, hnd⟩ :=
          odd_squarefree_decomp n hIcc.1 hodd
        exact ⟨(d, s), 𝒾.mpr                 
          ⟨mem_Dset_iff.mpr ⟨hd1, hdn.trans hIcc.2, hd_odd, hd_sqf⟩,
           𝒦.mpr              ⟨hs1, hsn.trans hIcc.2⟩⟩, hnd.symm⟩
      choose f hf_mem hf_eq using hex
      refine sum_le_sum_of_injOn (fun n => if h : n ∈ (𝒞          1 z).filter Odd then f n h else (1, 1))
        ?_ ?_ ?_ (fun _ _ => by positivity)
      · intro n hn; simp only [dif_pos hn]; exact hf_mem n hn
      · intro a ha b hb hab
        have ha' := 𝓧.mp              ha
        have hb' := 𝓧.mp              hb
        dsimp only at hab
        rw [dif_pos ha', dif_pos hb'] at hab
        have h1 := hf_eq a ha'; have h2 := hf_eq b hb'
        rw [hab] at h1; linarith
      · intro n hn; simp only [dif_pos hn, hf_eq n hn]; exact le_rfl
    have hfact : ∑ p ∈ S_prod, (1 : ℝ) / ((p.1 * p.2 ^ 2 : ℕ) : ℝ) =
        (∑ d ∈ Dset z, (1 : ℝ) / (d : ℝ)) * (∑ s ∈ 𝒞          1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) := by
      dsimp [S_prod]
      rw [𝕎                 , 𝓀             ]
      refine 𝒢                rfl fun d _ => ?_
      rw [𝒯             ]
      refine 𝒢                rfl fun s _ => ?_
      push_cast; ring
    have hd_le_G : ∑ d ∈ Dset z, (1 : ℝ) / (d : ℝ) ≤ G_sel z := by
      refine 𝒴                 fun d hd => ?_
      have hd1 := (mem_Dset_iff.mp hd).1
      have hphi_pos : (0 : ℝ) < (𝒲           d : ℝ) := by
        exact_mod_cast 𝔀.mpr               (by omega)
      exact one_div_le_one_div_of_le hphi_pos (by exact_mod_cast Nat.totient_le d)
    have hs_le : ∑ s ∈ 𝒞          1 z, (1 : ℝ) / ((s : ℝ) ^ 2) ≤ 2 := sum_inv_sq_le_two z
    have hnn1 : 0 ≤ ∑ d ∈ Dset z, (1 : ℝ) / (d : ℝ) := 𝓐                 fun _ _ => by positivity
    have hnn2 : 0 ≤ ∑ s ∈ 𝒞          1 z, (1 : ℝ) / ((s : ℝ) ^ 2) := 𝓐                 fun _ _ => by positivity
    calc ∑ n ∈ (𝒞          1 z).filter Odd, (1 : ℝ) / (n : ℝ)
        ≤ (∑ d ∈ Dset z, (1 : ℝ) / (d : ℝ)) * (∑ s ∈ 𝒞          1 z, (1 : ℝ) / ((s : ℝ) ^ 2)) :=
          hsub.trans hfact.le
      _ ≤ G_sel z * 2 := mul_le_mul hd_le_G hs_le hnn2 (by linarith [G_sel_ge_one (by omega : 1 ≤ z)])
      _ = 2 * G_sel z := by ring
  linarith

noncomputable def lam (z d : ℕ) : ℝ :=
  if d ∈ Dset z then
    ((𝒳                          d : ℝ) / G_sel z) * (d : ℝ) *
      ∑ m ∈ (Dset z).filter (d ∣ ·), (1 : ℝ) / (𝒲           m : ℝ)
  else 0

lemma lam_one {z : ℕ} (hz : 1 ≤ z) : lam z 1 = 1 := by
  have h1 : 1 ∈ Dset z := mem_Dset_iff.mpr ⟨le_rfl, hz, odd_one, squarefree_one⟩
  have hG : G_sel z ≠ 0 := by linarith [G_sel_ge_one hz]
  have hfilt : (Dset z).filter (1 ∣ ·) = Dset z := by
    ext m; simp
  unfold lam
  rw [if_pos h1, 𝕯                                   , hfilt]
  push_cast
  change 1 / G_sel z * 1 * G_sel z = 1
  field_simp [hG]

lemma squarefree_div_totient_eq_sum {d : ℕ} (hd1 : 1 ≤ d) (hd_sqf : Squarefree d) :
    (d : ℝ) / (𝒲           d : ℝ) = ∑ c ∈ d.divisors, (1 : ℝ) / (𝒲           c : ℝ) := by
  have hphi_pos : (0 : ℝ) < (𝒲           d : ℝ) := by exact_mod_cast 𝔀.mpr               (by omega)
  rw [div_eq_iff hphi_pos.ne', 𝓀             ]
  have hterm : ∀ c ∈ d.divisors, (1 : ℝ) / (𝒲           c : ℝ) * (𝒲           d : ℝ) =
      (𝒲           (d / c) : ℝ) := fun c hc => by
    have hcd : c ∣ d := (𝒸.mp                hc).1
    have hc1 : 1 ≤ c := 𝓢                     hcd (by omega)
    have hphic_pos : (0 : ℝ) < (𝒲           c : ℝ) := by exact_mod_cast 𝔀.mpr               (by omega)
    have hcop : 𝒵           c (d / c) := by
      have hmul : c * (d / c) = d := 𝒰                   hcd
      exact coprime_of_mul_squarefree (by rwa [hmul])
    have hphimul : 𝒲           d = 𝒲           c * 𝒲           (d / c) := by
      conv_lhs => rw [← 𝒰                   hcd]
      exact 𝔲               hcop
    rw [hphimul, 𝓔           ]
    field_simp [hphic_pos.ne']
  rw [𝒢                rfl hterm]
  have hbij : ∑ c ∈ d.divisors, (𝒲           (d / c) : ℝ) = ∑ c ∈ d.divisors, (𝒲           c : ℝ) := by
    refine 𝓏              (fun c _ => d / c) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c hc
      exact 𝒸.mpr                ⟨𝔅                  (𝒸.mp                hc).1, by omega⟩
    · intro a ha b hb hab
      have ha_d := (𝒸.mp                ha).1
      have hb_d := (𝒸.mp                hb).1
      have h1 : a * (d / a) = d := 𝒰                   ha_d
      have h2 : b * (d / b) = d := 𝒰                   hb_d
      have hpos : 0 < d / b := 𝓜           (𝓃             (by omega) hb_d) (𝓢                     hb_d (by omega))
      rw [hab] at h1
      exact 𝔷                          hpos (h1.trans h2.symm)
    · intro k hk
      have hkd := (𝒸.mp                hk).1
      refine ⟨d / k, 𝒸.mpr                ⟨𝔅                  hkd, by omega⟩, ?_⟩
      exact Nat.div_div_self hkd (by omega)
  rw [hbij]
  exact_mod_cast (𝕷               d).symm

lemma abs_lam_le_one {z : ℕ} (hz : 1 ≤ z) (d : ℕ) : |lam z d| ≤ 1 := by
  by_cases hd : d ∈ Dset z
  · obtain ⟨hd1, hdz, hd_odd, hd_sqf⟩ := mem_Dset_iff.mp hd
    have hG_pos : 0 < G_sel z := by linarith [G_sel_ge_one hz]
    have hmu : |(𝒳                          d : ℝ)| = 1 := by
      exact_mod_cast 𝕱                                                   hd_sqf
    have hsum_nn : 0 ≤ ∑ m ∈ (Dset z).filter (d ∣ ·), (1 : ℝ) / (𝒲           m : ℝ) :=
      𝓐                 fun _ _ => by positivity
    unfold lam
    rw [if_pos hd, abs_mul, abs_mul, abs_div, hmu, abs_of_pos hG_pos,
      abs_of_pos (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ)), abs_of_nonneg hsum_nn]
    let K := (Dset z).filter (fun k => 𝒵           d k ∧ d * k ≤ z)
    have hphi_d_pos : (0 : ℝ) < (𝒲           d : ℝ) := by exact_mod_cast 𝔀.mpr               (by omega)
    have hsum_eq : ∑ m ∈ (Dset z).filter (d ∣ ·), (1 : ℝ) / (𝒲           m : ℝ) =
        (1 / (𝒲           d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (𝒲           k : ℝ) := by
      rw [𝒯             ]
      refine 𝓏              (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        have hmD := (𝒜.mp                 hm).1
        have hdm := (𝒜.mp                 hm).2
        have hkmD : m / d ∈ Dset z := dvd_mem_Dset hmD (𝔅                  hdm)
        have hm_sqf := (mem_Dset_iff.mp hmD).2.2.2
        have hmul : d * (m / d) = m := 𝒰                   hdm
        have hcop : 𝒵           d (m / d) := coprime_of_mul_squarefree (by rwa [hmul])
        exact 𝒜.mpr                 ⟨hkmD, hcop, hmul.le.trans (mem_Dset_iff.mp hmD).2.1⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := 𝒰                   (𝒜.mp                 hm₁).2
        have h2 := 𝒰                   (𝒜.mp                 hm₂).2
        rw [← h1, ← h2, heq]
      · intro k hk
        have hkD := (𝒜.mp                 hk).1
        have hcop := (𝒜.mp                 hk).2.1
        have hdkz := (𝒜.mp                 hk).2.2
        obtain ⟨hk1, _, hk_odd, hk_sqf⟩ := mem_Dset_iff.mp hkD
        have hdkD : d * k ∈ Dset z := mem_Dset_iff.mpr
          ⟨by nlinarith, hdkz, hd_odd.mul hk_odd, (𝕥                  hcop).mpr ⟨hd_sqf, hk_sqf⟩⟩
        exact ⟨d * k, 𝒜.mpr                 ⟨hdkD, dvd_mul_right d k⟩, 𝓶                       k (by omega)⟩
      · intro m hm
        have hmD := (𝒜.mp                 hm).1
        have hdm := (𝒜.mp                 hm).2
        have hmul : d * (m / d) = m := 𝒰                   hdm
        have hm_sqf := (mem_Dset_iff.mp hmD).2.2.2
        have hcop : 𝒵           d (m / d) := coprime_of_mul_squarefree (by rwa [hmul])
        have hphi : 𝒲           m = 𝒲           d * 𝒲           (m / d) := by
          conv_lhs => rw [← hmul]
          exact 𝔲               hcop
        rw [hphi, 𝓔           ]; ring
    have hprod_le_G : ((d : ℝ) / (𝒲           d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (𝒲           k : ℝ) ≤ G_sel z := by
      rw [squarefree_div_totient_eq_sum hd1 hd_sqf, 𝓀             ]
      have hrew : ∑ c ∈ d.divisors, (1 : ℝ) / (𝒲           c : ℝ) * ∑ k ∈ K, (1 : ℝ) / (𝒲           k : ℝ) =
          ∑ p ∈ d.divisors ×ˢ K, (1 : ℝ) / (𝒲           (p.1 * p.2) : ℝ) := by
        rw [𝕎                 ]
        refine 𝒢                rfl fun c hc => ?_
        rw [𝒯             ]
        refine 𝒢                rfl fun k hk => ?_
        have hcd := (𝒸.mp                hc).1
        have hcop_dk := (𝒜.mp                 hk).2.1
        have hcop_ck : 𝒵           c k := hcop_dk.coprime_dvd_left hcd
        rw [𝔲               hcop_ck, 𝓔           ]; ring
      rw [hrew]
      refine sum_le_sum_of_injOn (fun p => p.1 * p.2) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ => by positivity)
      · intro p hp
        have hcD := dvd_mem_Dset hd (𝒸.mp                (𝒾.mp                  hp).1).1
        have hcd := (𝒸.mp                (𝒾.mp                  hp).1).1
        have hkD := (𝒜.mp                 (𝒾.mp                  hp).2).1
        have hcop_dk := (𝒜.mp                 (𝒾.mp                  hp).2).2.1
        have hdkz := (𝒜.mp                 (𝒾.mp                  hp).2).2.2
        have hcop_ck : 𝒵           p.1 p.2 := hcop_dk.coprime_dvd_left hcd
        obtain ⟨hc1, _, hc_odd, hc_sqf⟩ := mem_Dset_iff.mp hcD
        obtain ⟨hk1, _, hk_odd, hk_sqf⟩ := mem_Dset_iff.mp hkD
        have hc_le_d : p.1 ≤ d := 𝓃             (by omega) hcd
        exact mem_Dset_iff.mpr ⟨by nlinarith, (𝕘                    p.2 hc_le_d).trans hdkz,
          hc_odd.mul hk_odd, (𝕥                  hcop_ck).mpr ⟨hc_sqf, hk_sqf⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hc1_d := (𝒸.mp                (𝒾.mp                  (𝓧.mp              hp₁)).1).1
        have hc2_d := (𝒸.mp                (𝒾.mp                  (𝓧.mp              hp₂)).1).1
        have hk1_cop := (𝒜.mp                 (𝒾.mp                  (𝓧.mp              hp₁)).2).2.1
        have hk2_cop := (𝒜.mp                 (𝒾.mp                  (𝓧.mp              hp₂)).2).2.1
        have hgcd1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
          rw [hk1_cop.symm.gcd_mul_right_cancel p₁.1, 𝕹               hc1_d]
        have hgcd2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
          rw [hk2_cop.symm.gcd_mul_right_cancel p₂.1, 𝕹               hc2_d]
        have hf : p₁.1 = p₂.1 := by rw [← hgcd1, heq, hgcd2]
        have hc1_pos : 0 < p₁.1 := 𝓢                     hc1_d (by omega)
        have hs : p₁.2 = p₂.2 := 𝔊                         hc1_pos (by rwa [← hf] at heq)
        exact Prod.ext hf hs
    rw [hsum_eq]
    have hrew2 : 1 / G_sel z * (d : ℝ) * (1 / (𝒲           d : ℝ) * ∑ k ∈ K, (1 : ℝ) / (𝒲           k : ℝ)) =
        (((d : ℝ) / (𝒲           d : ℝ)) * ∑ k ∈ K, (1 : ℝ) / (𝒲           k : ℝ)) / G_sel z := by ring
    rw [hrew2, div_le_one hG_pos]
    exact hprod_le_G
  · unfold lam; rw [if_neg hd, abs_zero]; norm_num

lemma sum_moebius_divisors_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (𝒳                          d : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (𝒳                          * (𝓾                       : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [𝕮                                      ]
  rw [𝕬                           ,
    Nat.sum_divisorsAntidiagonal (f := fun x y => 𝒳                          x * ((𝓾                       : ArithmeticFunction ℤ) y))] at h1
  have hsum : ∑ d ∈ n.divisors, 𝒳                          d * (𝓾                       : ArithmeticFunction ℤ) (n / d) =
      ∑ d ∈ n.divisors, 𝒳                          d := by
    refine 𝒢                rfl fun d hd => ?_
    have hdn := (𝒸.mp                hd).1
    have hpos : n / d ≠ 0 := (𝓜           (𝓃             (by omega) hdn) (𝓢                     hdn (by omega))).ne'
    simp [𝕪                                hpos]
  rw [hsum] at h1
  have hrhs : ((1 : ArithmeticFunction ℤ) n : ℝ) = if n = 1 then 1 else 0 := by
    rw [𝕫                           ]; split_ifs <;> simp
  rw [← hrhs]
  exact_mod_cast h1

lemma selberg_quad_form {z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / G_sel z := by
  have hG_pos : 0 < G_sel z := by linarith [G_sel_ge_one hz]
  -- Step 1: Rewrite 1 / lcm(d₁, d₂) = (∑_{r ∈ Dset z, r ∣ d₁ ∧ r ∣ d₂} φ(r)) / (d₁ * d₂)
  have hlcm_id : ∀ d₁ ∈ Dset z, ∀ d₂ ∈ Dset z,
      lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ r ∈ Dset z, if r ∣ d₁ ∧ r ∣ d₂ then
          (𝒲           r : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ))
        else 0 := fun d₁ hd₁ d₂ hd₂ => by
    have hd1_pos : 1 ≤ d₁ := (mem_Dset_iff.mp hd₁).1
    have hd2_pos : 1 ≤ d₂ := (mem_Dset_iff.mp hd₂).1
    have hmul : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast 𝕖           (by omega) (by omega)
    have hd1_ne : (d₁ : ℝ) ≠ 0 := by positivity
    have hd2_ne : (d₂ : ℝ) ≠ 0 := by positivity
    have hfilt : (Dset z).filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext r; simp only [𝒜                , 𝒸               ]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, (𝕃                       d₂ (by omega)).ne'⟩
      · rintro ⟨hgd, _⟩
        have h1 : r ∣ d₁ := hgd.trans (𝔔                d₁ d₂)
        have h2 : r ∣ d₂ := hgd.trans (𝔎                 d₁ d₂)
        exact ⟨dvd_mem_Dset hd₁ h1, h1, h2⟩
    rw [← 𝓑                , hfilt, ← 𝓀             , ← 𝓀             ]
    have htot : ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (𝒲           r : ℝ) = (Nat.gcd d₁ d₂ : ℝ) := by
      exact_mod_cast 𝕷               (Nat.gcd d₁ d₂)
    rw [htot]
    have hmulR : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hmul
    field_simp [hlcm_pos.ne', hd1_ne, hd2_ne]
    linarith [show lam z d₁ * lam z d₂ * ((d₁ : ℝ) * (d₂ : ℝ)) =
      lam z d₁ * lam z d₂ * ((Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) by rw [hmulR]]
  have hdiag : ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ r ∈ Dset z, (𝒲           r : ℝ) * (∑ d ∈ (Dset z).filter (r ∣ ·), lam z d / (d : ℝ)) ^ 2 := by
    calc ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, ∑ r ∈ Dset z,
            if r ∣ d₁ ∧ r ∣ d₂ then (𝒲           r : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ)) else 0 := by
          refine 𝒢                rfl fun d₁ hd₁ => 𝒢                rfl fun d₂ hd₂ => hlcm_id d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ Dset z, ∑ r ∈ Dset z, ∑ d₂ ∈ Dset z,
            if r ∣ d₁ ∧ r ∣ d₂ then (𝒲           r : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ)) else 0 :=
          𝒢                rfl fun _ _ => 𝓇              
      _ = ∑ r ∈ Dset z, ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
            if r ∣ d₁ ∧ r ∣ d₂ then (𝒲           r : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ)) else 0 :=
          𝓇              
      _ = ∑ r ∈ Dset z, (𝒲           r : ℝ) * (∑ d ∈ (Dset z).filter (r ∣ ·), lam z d / (d : ℝ)) ^ 2 := by
          refine 𝒢                rfl fun r _ => ?_
          rw [sq, 𝓀             , 𝒯             ]
          have h1 : ∀ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
                (if r ∣ d₁ ∧ r ∣ d₂ then (𝒲           r : ℝ) * (lam z d₁ / (d₁ : ℝ)) * (lam z d₂ / (d₂ : ℝ)) else 0) =
              if r ∣ d₁ then (𝒲           r : ℝ) * ((lam z d₁ / (d₁ : ℝ)) * ∑ d₂ ∈ (Dset z).filter (r ∣ ·), lam z d₂ / (d₂ : ℝ)) else 0 := by
            intro d₁ _
            by_cases hr1 : r ∣ d₁
            · rw [if_pos hr1, 𝒯             , 𝒯             , 𝓑                ]
              refine 𝒢                rfl fun d₂ _ => ?_
              by_cases hr2 : r ∣ d₂
              · rw [if_pos ⟨hr1, hr2⟩, if_pos hr2]; ring
              · rw [if_neg (fun h => hr2 h.2), if_neg hr2]
            · rw [if_neg hr1]
              refine 𝔦                  fun d₂ _ => if_neg (fun h => hr1 h.1)
          rw [𝒢                rfl h1, ← 𝓑                ]
  -- Step 2: Evaluate Y(r) = ∑_{d ∈ Dset z, r ∣ d} lam z d / d = μ(r) / (G_sel z * φ(r))
  have hY : ∀ r ∈ Dset z, ∑ d ∈ (Dset z).filter (r ∣ ·), lam z d / (d : ℝ) =
      (𝒳                          r : ℝ) / (G_sel z * (𝒲           r : ℝ)) := by
    intro r hr
    have hrew1 : ∑ d ∈ (Dset z).filter (r ∣ ·), lam z d / (d : ℝ) =
        (1 / G_sel z) * ∑ d ∈ (Dset z).filter (r ∣ ·), ∑ m ∈ (Dset z).filter (r ∣ ·),
          if d ∣ m then (𝒳                          d : ℝ) * ((1 : ℝ) / (𝒲           m : ℝ)) else 0 := by
      rw [𝒯             ]
      refine 𝒢                rfl fun d hd => ?_
      have hdD := (𝒜.mp                 hd).1
      have hrd := (𝒜.mp                 hd).2
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Dset_iff.mp hdD).1; omega : d ≠ 0)
      unfold lam
      rw [if_pos hdD]
      have hsub_filt : ((Dset z).filter (r ∣ ·)).filter (d ∣ ·) = (Dset z).filter (d ∣ ·) := by
        ext m; simp only [𝒜                ]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hrd.trans h.2⟩, h.2⟩⟩
      rw [← 𝓑                , hsub_filt, ← 𝒯             ]
      field_simp [hd_ne]
    rw [hrew1, 𝓇              ]
    have hinner : ∀ m ∈ (Dset z).filter (r ∣ ·),
        ∑ d ∈ (Dset z).filter (r ∣ ·),
          (if d ∣ m then (𝒳                          d : ℝ) * ((1 : ℝ) / (𝒲           m : ℝ)) else 0) =
        if m = r then (𝒳                          r : ℝ) * ((1 : ℝ) / (𝒲           r : ℝ)) else 0 := by
      intro m hm
      have hmD := (𝒜.mp                 hm).1
      have hrm := (𝒜.mp                 hm).2
      obtain ⟨hm1, _, _, hm_sqf⟩ := mem_Dset_iff.mp hmD
      have hr1 := (mem_Dset_iff.mp hr).1
      rw [← 𝓑                , ← 𝓀             ]
      have hmoeb_sum : ∑ d ∈ ((Dset z).filter (r ∣ ·)).filter (· ∣ m), (𝒳                          d : ℝ) =
          (𝒳                          r : ℝ) * ∑ t ∈ (m / r).divisors, (𝒳                          t : ℝ) := by
        rw [𝒯             ]
        refine 𝓏              (fun d _ => d / r) ?_ ?_ ?_ ?_
        · intro d hd
          have hdm := (𝒜.mp                 hd).2
          have hrd := (𝒜.mp                 (𝒜.mp                 hd).1).2
          refine 𝒸.mpr                ⟨?_, (𝓜           (𝓃             (by omega) hrm) hr1).ne'⟩
          rcases hdm with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hmul : r * (d / r) = d := 𝒰                   hrd
          have hm_eq : r * (m / r) = r * ((d / r) * q) := by
            rw [𝒰                   hrm, ← mul_assoc, hmul, hq]
          exact 𝔊                         (by omega) hm_eq
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 := 𝒰                   (𝒜.mp                 (𝒜.mp                 hd₁).1).2
          have h2 := 𝒰                   (𝒜.mp                 (𝒜.mp                 hd₂).1).2
          rw [← h1, ← h2, heq]
        · intro t ht
          have htd := (𝒸.mp                ht).1
          have hrt_dvd_m : r * t ∣ m := by
            rcases htd with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            calc m = r * (m / r) := (𝒰                   hrm).symm
              _ = r * (t * q) := by rw [hq]
              _ = (r * t) * q := by ring
          refine ⟨r * t, 𝒜.mpr                
            ⟨𝒜.mpr                 ⟨dvd_mem_Dset hmD hrt_dvd_m, dvd_mul_right r t⟩, hrt_dvd_m⟩,
            𝓶                       t (by omega)⟩
        · intro d hd
          have hdD := (𝒜.mp                 (𝒜.mp                 hd).1).1
          have hrd := (𝒜.mp                 (𝒜.mp                 hd).1).2
          have hd_sqf := (mem_Dset_iff.mp hdD).2.2.2
          have hmul : r * (d / r) = d := 𝒰                   hrd
          have hcop : 𝒵           r (d / r) := coprime_of_mul_squarefree (by rwa [hmul])
          have hmu_mul : 𝒳                          d =
              𝒳                          r * 𝒳                          (d / r) := by
            conv_lhs => rw [← hmul]
            exact 𝕰.map_mul_of_coprime                                           hcop
          rw [hmu_mul, 𝔂           ]
      rw [hmoeb_sum, sum_moebius_divisors_eq (m / r) (𝓜           (𝓃             (by omega) hrm) hr1)]
      have hiff : m / r = 1 ↔ m = r := by
        constructor
        · intro h1; rw [← 𝒰                   hrm, h1, mul_one]
        · rintro rfl; exact Nat.div_self (by omega)
      by_cases hmr : m = r
      · rw [if_pos (hiff.mpr hmr), if_pos hmr, mul_one, hmr]
      · rw [if_neg (mt hiff.mp hmr), if_neg hmr, mul_zero, zero_mul]
    rw [𝒢                rfl hinner, 𝔁                  _ r _,
      if_pos (𝒜.mpr                 ⟨hr, dvd_refl r⟩)]
    ring
  -- Step 3: Plug hY into hdiag
  rw [hdiag]
  have hterm : ∀ r ∈ Dset z,
      (𝒲           r : ℝ) * (∑ d ∈ (Dset z).filter (r ∣ ·), lam z d / (d : ℝ)) ^ 2 =
        (1 / G_sel z ^ 2) * ((1 : ℝ) / (𝒲           r : ℝ)) := fun r hr => by
    rw [hY r hr]
    obtain ⟨hr1, _, _, hr_sqf⟩ := mem_Dset_iff.mp hr
    have hphi_ne : (𝒲           r : ℝ) ≠ 0 := by
      exact_mod_cast (𝔀.mpr               (by omega)).ne'
    have hmu2 : (𝒳                          r : ℝ) ^ 2 = 1 := by
      exact_mod_cast 𝕭                                                  hr_sqf
    rw [div_pow, hmu2, mul_pow]
    field_simp [hG_pos.ne', hphi_ne]
  rw [𝒢                rfl hterm, ← 𝒯             ]
  change 1 / G_sel z ^ 2 * G_sel z = 1 / G_sel z
  field_simp [hG_pos.ne']

lemma odd_multiples_card_approx (X L : ℕ) (hX : 1 ≤ X) (hL : 1 ≤ L) (hL_odd : Odd L) :
    |(((𝒱          1 X).filter (fun n => Odd n ∧ L ∣ n)).card : ℝ) - (X : ℝ) / (2 * (L : ℝ))| ≤ 1 := by
  let q : ℕ := (X - 1) / L
  have hbij : ((𝒱          1 X).filter (fun n => Odd n ∧ L ∣ n)).card =
      ((𝒞          1 q).filter Odd).card := by
    refine ğ               (fun n _ => n / L) ?_ ?_ ?_
    · intro n hn
      have hIco := 𝒶.mp              (𝒜.mp                 hn).1
      have hodd := (𝒜.mp                 hn).2.1
      have hdvd := (𝒜.mp                 hn).2.2
      have hmul : L * (n / L) = n := 𝒰                   hdvd
      have hq1 : 1 ≤ n / L := 𝓜           (𝓃             (by omega) hdvd) hL
      have hq2 : n / L ≤ q := 𝓿                    (by omega)
      have hk_odd : Odd (n / L) := by
        by_contra hev
        have h2 : 2 ∣ n / L := even_iff_two_dvd.mp (𝓁.mp                    hev)
        have h2n : 2 ∣ n := by rw [← hmul]; exact dvd_mul_of_dvd_right h2 L
        have := 𝓗.mp           hodd; omega
      exact 𝒜.mpr                 ⟨𝒦.mpr              ⟨hq1, hq2⟩, hk_odd⟩
    · intro a ha b hb heq
      have h1 := 𝒰                   (𝒜.mp                 ha).2.2
      have h2 := 𝒰                   (𝒜.mp                 hb).2.2
      rw [← h1, ← h2, heq]
    · intro k hk
      have hIcc := 𝒦.mp              (𝒜.mp                 hk).1
      have hk_odd := (𝒜.mp                 hk).2
      have hLk_le : L * k ≤ X - 1 := by
        calc L * k ≤ L * q := 𝔧                   L hIcc.2
          _ ≤ X - 1 := by dsimp [q]; rw [mul_comm]; exact 𝓨                   (X - 1) L
      refine ⟨L * k, 𝒜.mpr                 ⟨𝒶.mpr              ⟨by nlinarith, by omega⟩,
        hL_odd.mul hk_odd, dvd_mul_right L k⟩, 𝓶                       k (by omega)⟩
  have hodd_card : ((𝒞          1 q).filter Odd).card = (q + 1) / 2 := by
    have heq : (𝒞          1 q).filter Odd = (𝒩            ((q + 1) / 2)).image (fun j => 2 * j + 1) := by
      ext k; simp only [𝒜                , 𝒦             , 𝓯               , 𝒪               ]
      constructor
      · rintro ⟨⟨hk1, hkq⟩, ⟨j, rfl⟩⟩
        exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    rw [heq, 𝔪                              _ (fun a b h => by omega), 𝓪                ]
  rw [hbij, hodd_card]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hqL_le : q * L ≤ X - 1 := 𝓨                   (X - 1) L
  have hqL_gt : X - 1 < (q + 1) * L := by
    dsimp [q]
    have := 𝕧                  (a := X - 1) (b := L) (by omega)
    linarith
  have hc_lo : (q : ℝ) / 2 ≤ (((q + 1) / 2 : ℕ) : ℝ) := by
    have : q ≤ 2 * ((q + 1) / 2) := by omega
    have : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc_hi : (((q + 1) / 2 : ℕ) : ℝ) ≤ ((q : ℝ) + 1) / 2 := by
    have : 2 * ((q + 1) / 2) ≤ q + 1 := by omega
    have : 2 * (((q + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hq_hi : (q : ℝ) ≤ (X : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    have : q * L ≤ X := by omega
    exact_mod_cast this
  have hq_lo : (X : ℝ) / (L : ℝ) - 1 - 1 / (L : ℝ) ≤ (q : ℝ) := by
    have h1 : (X : ℝ) - 1 ≤ ((q : ℝ) + 1) * (L : ℝ) := by
      have : X ≤ (q + 1) * L + 1 := by omega
      have : (X : ℝ) ≤ ((q : ℝ) + 1) * (L : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h2 : ((X : ℝ) - 1) / (L : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hL_pos).mpr h1
    have h3 : ((X : ℝ) - 1) / (L : ℝ) = (X : ℝ) / (L : ℝ) - 1 / (L : ℝ) := sub_div _ _ _
    linarith
  have h1L : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_pos]; exact_mod_cast hL
  rw [abs_le]
  have hdiv2 : (X : ℝ) / (2 * (L : ℝ)) = ((X : ℝ) / (L : ℝ)) / 2 := by ring
  rw [hdiv2]
  constructor <;> linarith

lemma selberg_fourth_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X z m : ℕ), 2 ≤ z → z < X → 1 ≤ m →
      ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 4 ≤
      (z : ℝ) * (m : ℝ) ^ 4 +
        (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * C * (m : ℝ) ^ ((11 : ℝ) / 4) +
        8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 8 := by
  obtain ⟨Csq, hCsq_pos, hCsq⟩ := square_pair_bound
  refine ⟨Csq, hCsq_pos, fun X z m hz hzX hm => ?_⟩
  let S : ℕ → ℝ := fun q => ∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) q : ℝ)
  let P_odd := (𝒬               X).filter (· ≠ 2)
  let P_small := P_odd.filter (· ≤ z)
  let P_large := P_odd.filter (fun p => ¬ p ≤ z)
  have hsplit_P : ∑ p ∈ P_odd, (S p) ^ 4 =
      (∑ p ∈ P_small, (S p) ^ 4) + (∑ p ∈ P_large, (S p) ^ 4) :=
    (𝓙                                    P_odd (· ≤ z) (fun p => (S p) ^ 4)).symm
  -- Bound small primes p ≤ z
  have hsmall_le : ∑ p ∈ P_small, (S p) ^ 4 ≤ (z : ℝ) * (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ P_small, (S p) ^ 4 ≤ (m : ℝ) ^ 4 := fun p _ => by
      have habs : |S p| ≤ (m : ℝ) := by
        calc |S p| ≤ ∑ n ∈ 𝒞          1 m, |(jacobiSym (n : ℤ) p : ℝ)| := 𝔳                         _ _
          _ ≤ ∑ _n ∈ 𝒞          1 m, (1 : ℝ) := 𝒴                 fun n _ => by
              rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;> rw [h] <;> norm_num
          _ = (m : ℝ) := by rw [𝒹               , 𝓸           , 𝓘                 , nsmul_eq_mul, mul_one]
      have h1 : |S p| ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
      have h2 : (S p) ^ 4 = |S p| ^ 4 := by
        have : (S p) ^ 4 = ((S p) ^ 2) ^ 2 := by ring
        rw [this, ← sq_abs (S p)]; ring
      linarith
    have hcard : P_small.card ≤ z := by
      have hsub : P_small ⊆ 𝒞          1 z := fun p hp => by
        have hp_pr := (𝒷.mp                   (𝒜.mp                 (𝒜.mp                 hp).1).1).2
        exact 𝒦.mpr              ⟨hp_pr.one_le, (𝒜.mp                 hp).2⟩
      exact (𝓦                   hsub).trans (by rw [𝓸           , 𝓘                 ])
    calc ∑ p ∈ P_small, (S p) ^ 4
        ≤ ∑ _p ∈ P_small, (m : ℝ) ^ 4 := 𝒴                 hterm
      _ = (P_small.card : ℝ) * (m : ℝ) ^ 4 := by rw [𝒹               , nsmul_eq_mul]
      _ ≤ (z : ℝ) * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  -- Bound large primes z < p < X via Selberg weight
  let w : ℕ → ℝ := fun n => ∑ d ∈ (Dset z).filter (· ∣ n), lam z d
  let W : ℝ := ∑ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 * (S n) ^ 4
  have hlarge_le_W : ∑ p ∈ P_large, (S p) ^ 4 ≤ W := by
    have hsub : P_large ⊆ (𝒱          1 X).filter Odd := fun p hp => by
      have hp_odd_mem := (𝒜.mp                 hp).1
      have hp_below := (𝒜.mp                 hp_odd_mem).1
      have hp2 := (𝒜.mp                 hp_odd_mem).2
      have hp_lt := (𝒷.mp                   hp_below).1
      have hp_pr := (𝒷.mp                   hp_below).2
      exact 𝒜.mpr                 ⟨𝒶.mpr              ⟨hp_pr.one_le, hp_lt⟩, hp_pr.odd_of_ne_two hp2⟩
    have hw_one : ∀ p ∈ P_large, w p = 1 := fun p hp => by
      have hp_gt : z < p := 𝕵                (𝒜.mp                 hp).2
      have hp_pr := (𝒷.mp                   (𝒜.mp                 (𝒜.mp                 hp).1).1).2
      have hfilt : (Dset z).filter (· ∣ p) = {1} := by
        ext d; simp only [𝒜                , Ĕ                   ]
        constructor
        · rintro ⟨hdD, hdp⟩
          have hdz := (mem_Dset_iff.mp hdD).2.1
          rcases hp_pr.eq_one_or_self_of_dvd d hdp with rfl | rfl
          · rfl
          · omega
        · rintro rfl
          exact ⟨mem_Dset_iff.mpr ⟨le_rfl, by omega, odd_one, squarefree_one⟩, one_dvd p⟩
      dsimp [w]; rw [hfilt, 𝕄                   , lam_one (by omega)]
    calc ∑ p ∈ P_large, (S p) ^ 4
        = ∑ p ∈ P_large, (w p) ^ 2 * (S p) ^ 4 :=
          𝒢                rfl fun p hp => by rw [hw_one p hp, one_pow, one_mul]
      _ ≤ W := 𝓈                                     hsub (fun n _ _ => by positivity)
  -- Expand W using S(n)^4 = ∑_{u, v ≤ m^2} c_2(u) c_2(v) J(u*v | n)
  have hS4 : ∀ n : ℕ, (S n) ^ 4 =
      ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
        (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * (jacobiSym ((u * v : ℕ) : ℤ) n : ℝ) := fun n => by
    have h2 := S_pow_eq_sum_repCount_real 2 m n hm
    have h4 : (S n) ^ 4 = ((S n) ^ 2) * ((S n) ^ 2) := by ring
    rw [h4, h2, 𝓀             ]
    refine 𝒢                rfl fun u _ => ?_
    rw [𝒯             ]
    refine 𝒢                rfl fun v _ => ?_
    rw [𝓔           , jacobiSym.mul_left, 𝔂           ]; ring
  let inner : ℕ → ℝ := fun D => ∑ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 * (jacobiSym (D : ℤ) n : ℝ)
  have hW_exp : W = ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
      (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * inner (u * v) := by
    dsimp [W]
    have h1 : ∀ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 * (S n) ^ 4 =
        ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * ((w n) ^ 2 * (jacobiSym ((u * v : ℕ) : ℤ) n : ℝ)) := by
      intro n _
      rw [hS4 n, 𝒯             ]
      refine 𝒢                rfl fun u _ => ?_
      rw [𝒯             ]
      refine 𝒢                rfl fun v _ => by ring
    rw [𝒢                rfl h1, 𝓇              ]
    refine 𝒢                rfl fun u _ => ?_
    rw [𝓇              ]
    refine 𝒢                rfl fun v _ => (𝒯              _ _ _).symm
  -- Helper: expand ∑_{n < X odd} (w n)^2 * f(n) over d₁, d₂ ∈ Dset z
  have hw2_sum : ∀ f : ℕ → ℝ, ∑ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 * f n =
      ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ *
        ∑ n ∈ (𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n), f n := fun f => by
    have h1 : ∀ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 * f n =
        ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          if Nat.lcm d₁ d₂ ∣ n then lam z d₁ * lam z d₂ * f n else 0 := fun n _ => by
      dsimp [w]
      rw [sq, 𝓀             , 𝓀             ]
      have hleft : ∑ d₁ ∈ (Dset z).filter (· ∣ n),
            (lam z d₁ * ∑ d₂ ∈ (Dset z).filter (· ∣ n), lam z d₂) * f n =
          ∑ d₁ ∈ Dset z, if d₁ ∣ n then
            (lam z d₁ * ∑ d₂ ∈ (Dset z).filter (· ∣ n), lam z d₂) * f n else 0 := by
        rw [𝓑                ]
      rw [hleft]
      refine 𝒢                rfl fun d₁ _ => ?_
      by_cases h1d : d₁ ∣ n
      · rw [if_pos h1d, 𝒯             , 𝓀             , 𝓑                ]
        refine 𝒢                rfl fun d₂ _ => ?_
        by_cases h2d : d₂ ∣ n
        · rw [if_pos h2d, if_pos (𝕗           h1d h2d)]
        · rw [if_neg h2d, if_neg (fun hl => h2d ((Nat.dvd_lcm_right d₁ d₂).trans hl))]
      · rw [if_neg h1d]
        exact (𝔦                  fun d₂ _ =>
          if_neg (fun hl => h1d ((Nat.dvd_lcm_left d₁ d₂).trans hl))).symm
    rw [𝒢                rfl h1, 𝓇              ]
    refine 𝒢                rfl fun d₁ _ => ?_
    rw [𝓇              ]
    refine 𝒢                rfl fun d₂ _ => ?_
    rw [← 𝓑                , 𝒯             ]
    refine 𝒢                ?_ (fun _ _ => rfl)
    ext n; simp only [𝒜                , and_assoc]
  have hDset_card : ((Dset z).card : ℝ) ≤ (z : ℝ) := by
    have hsub : Dset z ⊆ 𝒞          1 z := 𝔞                    _ _
    have hle : (Dset z).card ≤ z := (𝓦                   hsub).trans (by rw [𝓸           , 𝓘                 ])
    exact_mod_cast hle
  -- Case A bound: ∑_{n < X odd} (w n)^2 ≤ 2 * X / log z + z^2
  have hdiag_bound : ∑ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 ≤
      2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2 := by
    have h1 := hw2_sum (fun _ => (1 : ℝ))
    simp only [mul_one, 𝒹               , nsmul_eq_mul] at h1
    rw [h1]
    have herr : ∀ d₁ ∈ Dset z, ∀ d₂ ∈ Dset z,
        lam z d₁ * lam z d₂ * (((𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
        (X : ℝ) / 2 * (lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) + 1 := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨hd1_1, _, hd1_odd, _⟩ := mem_Dset_iff.mp hd₁
      obtain ⟨hd2_1, _, hd2_odd, _⟩ := mem_Dset_iff.mp hd₂
      let L := Nat.lcm d₁ d₂
      have hL1 : 1 ≤ L := 𝕖           (by omega) (by omega)
      have hL_odd : Odd L := by
        have hdiv : L ∣ d₁ * d₂ := 𝕗           (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
        by_contra hev
        have h2L : 2 ∣ L := even_iff_two_dvd.mp (𝓁.mp                    hev)
        have h2d : 2 ∣ d₁ * d₂ := h2L.trans hdiv
        have := 𝓗.mp           (hd1_odd.mul hd2_odd); omega
      have happrox := odd_multiples_card_approx X L (by omega) hL1 hL_odd
      have hlam12 : |lam z d₁ * lam z d₂| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (abs_lam_le_one (by omega) d₁) (abs_nonneg _) (abs_lam_le_one (by omega) d₂)
      have hdiff : |lam z d₁ * lam z d₂ *
            ((((𝒱          1 X).filter (fun n => Odd n ∧ L ∣ n)).card : ℝ) - (X : ℝ) / (2 * (L : ℝ)))| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ hlam12 (abs_nonneg _) happrox
      have hle := (abs_le.mp hdiff).2
      have hrew : (X : ℝ) / 2 * (lam z d₁ * lam z d₂ / (L : ℝ)) =
          lam z d₁ * lam z d₂ * ((X : ℝ) / (2 * (L : ℝ))) := by ring
      linarith
    have hsum_le : ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          lam z d₁ * lam z d₂ * (((𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
        (X : ℝ) / 2 * (∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
          ((Dset z).card : ℝ) ^ 2 := by
      calc ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
            lam z d₁ * lam z d₂ * (((𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
          ≤ ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, ((X : ℝ) / 2 * (lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) + 1) :=
            𝒴                 fun d₁ hd₁ => 𝒴                 fun d₂ hd₂ => herr d₁ hd₁ d₂ hd₂
        _ = (X : ℝ) / 2 * (∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
            ((Dset z).card : ℝ) ^ 2 := by
            simp_rw [𝓚                     , ← 𝒯             , 𝒹               , nsmul_eq_mul, mul_one]
            ring
    rw [selberg_quad_form (by omega)] at hsum_le
    have hlogz_pos : 0 < 𝒥        (z : ℝ) := 𝔗            (by exact_mod_cast hz)
    have hG_ge := G_sel_ge_quarter_log hz
    have hG_pos : 0 < G_sel z := by linarith [G_sel_ge_one (by omega : 1 ≤ z)]
    have hinv_le : 1 / G_sel z ≤ 4 / 𝒥        (z : ℝ) := by
      rw [div_le_div_iff₀ hG_pos hlogz_pos]; linarith
    have hmain_le : (X : ℝ) / 2 * (1 / G_sel z) ≤ 2 * (X : ℝ) / 𝒥        (z : ℝ) := by
      calc (X : ℝ) / 2 * (1 / G_sel z)
          ≤ (X : ℝ) / 2 * (4 / 𝒥        (z : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 2 * (X : ℝ) / 𝒥        (z : ℝ) := by ring
    have hcard_sq : ((Dset z).card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDset_card 2
    linarith
  -- Case A: IsSquare (u * v) -> inner (u * v) ≤ 2 * X / log z + z^2
  have hinner_sq : ∀ D : ℕ, inner D ≤ 2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2 := fun D => by
    calc inner D ≤ ∑ n ∈ (𝒱          1 X).filter Odd, (w n) ^ 2 := by
          refine 𝒴                 fun n _ => ?_
          have hj : (jacobiSym (D : ℤ) n : ℝ) ≤ 1 := by
            rcases jacobiSym.trichotomy (D : ℤ) n with h | h | h <;> rw [h] <;> norm_num
          nlinarith [sq_nonneg (w n)]
      _ ≤ 2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2 := hdiag_bound
  -- Case B: ¬ IsSquare D (1 ≤ D ≤ m^4) -> inner D ≤ 8 * z^2 * m^4
  have hinner_nsq : ∀ D : ℕ, 1 ≤ D → D ≤ m ^ 4 → ¬ IsSquare D →
      inner D ≤ 8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 4 := fun D hD1 hDm4 hnsq => by
    dsimp [inner]
    rw [hw2_sum (fun n => (jacobiSym (D : ℤ) n : ℝ))]
    have hterm : ∀ d₁ ∈ Dset z, ∀ d₂ ∈ Dset z,
        lam z d₁ * lam z d₂ *
          ∑ n ∈ (𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n), (jacobiSym (D : ℤ) n : ℝ) ≤
        8 * (m : ℝ) ^ 4 := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨hd1_1, _, hd1_odd, _⟩ := mem_Dset_iff.mp hd₁
      obtain ⟨hd2_1, _, hd2_odd, _⟩ := mem_Dset_iff.mp hd₂
      let L := Nat.lcm d₁ d₂
      have hL1 : 1 ≤ L := 𝕖           (by omega) (by omega)
      have hL_odd : Odd L := by
        have hdiv : L ∣ d₁ * d₂ := 𝕗           (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
        by_contra hev
        have h2L : 2 ∣ L := even_iff_two_dvd.mp (𝓁.mp                    hev)
        have h2d : 2 ∣ d₁ * d₂ := h2L.trans hdiv
        have := 𝓗.mp           (hd1_odd.mul hd2_odd); omega
      have hreindex : ∑ n ∈ (𝒱          1 X).filter (fun n => Odd n ∧ L ∣ n), (jacobiSym (D : ℤ) n : ℝ) =
          (jacobiSym (D : ℤ) L : ℝ) * ∑ k ∈ (𝒞          1 ((X - 1) / L)).filter Odd, (jacobiSym (D : ℤ) k : ℝ) := by
        rw [𝒯             ]
        refine 𝓏              (fun n _ => n / L) ?_ ?_ ?_ ?_
        · intro n hn
          have hIco := 𝒶.mp              (𝒜.mp                 hn).1
          have hodd := (𝒜.mp                 hn).2.1
          have hdvd := (𝒜.mp                 hn).2.2
          have hmul : L * (n / L) = n := 𝒰                   hdvd
          have hk_odd : Odd (n / L) := by
            by_contra hev
            have h2 : 2 ∣ n / L := even_iff_two_dvd.mp (𝓁.mp                    hev)
            have h2n : 2 ∣ n := by rw [← hmul]; exact dvd_mul_of_dvd_right h2 L
            have := 𝓗.mp           hodd; omega
          exact 𝒜.mpr                
            ⟨𝒦.mpr              ⟨𝓜           (𝓃             (by omega) hdvd) hL1,
              𝓿                    (by omega)⟩, hk_odd⟩
        · intro a ha b hb heq
          rw [← 𝒰                   (𝒜.mp                 ha).2.2,
              ← 𝒰                   (𝒜.mp                 hb).2.2, heq]
        · intro k hk
          have hIcc := 𝒦.mp              (𝒜.mp                 hk).1
          have hk_odd := (𝒜.mp                 hk).2
          have hLk_le : L * k ≤ X - 1 :=
            (𝔧                   L hIcc.2).trans (by rw [mul_comm]; exact 𝓨                   (X - 1) L)
          exact ⟨L * k, 𝒜.mpr                 ⟨𝒶.mpr              ⟨by nlinarith, by omega⟩,
            hL_odd.mul hk_odd, dvd_mul_right L k⟩, 𝓶                       k (by omega)⟩
        · intro n hn
          have hIco := 𝒶.mp              (𝒜.mp                 hn).1
          have hdvd := (𝒜.mp                 hn).2.2
          have hk_ne : n / L ≠ 0 := (𝓜           (𝓃             (by omega) hdvd) hL1).ne'
          conv_lhs => rw [← 𝒰                   hdvd]
          rw [jacobiSym.mul_right' (D : ℤ) (by omega) hk_ne, 𝔂           ]
      rw [hreindex]
      have hlam12 : |lam z d₁ * lam z d₂| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (abs_lam_le_one (by omega) d₁) (abs_nonneg _) (abs_lam_le_one (by omega) d₂)
      have hjL : |(jacobiSym (D : ℤ) L : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy (D : ℤ) L with h | h | h <;> rw [h] <;> norm_num
      have hpart := jacobi_odd_partial_sum_le hD1 hnsq ((X - 1) / L)
      have hD_le : 8 * (D : ℝ) ≤ 8 * (m : ℝ) ^ 4 := by
        have : (D : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hDm4
        linarith
      calc lam z d₁ * lam z d₂ * ((jacobiSym (D : ℤ) L : ℝ) *
              ∑ k ∈ (𝒞          1 ((X - 1) / L)).filter Odd, (jacobiSym (D : ℤ) k : ℝ))
          ≤ |lam z d₁ * lam z d₂ * ((jacobiSym (D : ℤ) L : ℝ) *
              ∑ k ∈ (𝒞          1 ((X - 1) / L)).filter Odd, (jacobiSym (D : ℤ) k : ℝ))| := le_abs_self _
        _ = |lam z d₁ * lam z d₂| * (|(jacobiSym (D : ℤ) L : ℝ)| *
              |∑ k ∈ (𝒞          1 ((X - 1) / L)).filter Odd, (jacobiSym (D : ℤ) k : ℝ)|) := by
              rw [abs_mul (lam z d₁ * lam z d₂), abs_mul (jacobiSym (D : ℤ) L : ℝ)]
        _ ≤ 1 * (1 * (8 * (D : ℝ))) := by
              refine mul_le_mul hlam12 (mul_le_mul hjL hpart (abs_nonneg _) zero_le_one)
                (by positivity) zero_le_one
        _ ≤ 8 * (m : ℝ) ^ 4 := by linarith
    calc ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, lam z d₁ * lam z d₂ *
          ∑ n ∈ (𝒱          1 X).filter (fun n => Odd n ∧ Nat.lcm d₁ d₂ ∣ n), (jacobiSym (D : ℤ) n : ℝ)
        ≤ ∑ _d₁ ∈ Dset z, ∑ _d₂ ∈ Dset z, (8 * (m : ℝ) ^ 4) :=
          𝒴                 fun d₁ hd₁ => 𝒴                 fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      _ = ((Dset z).card : ℝ) ^ 2 * (8 * (m : ℝ) ^ 4) := by
          simp only [𝒹               , nsmul_eq_mul]; ring
      _ ≤ (z : ℝ) ^ 2 * (8 * (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDset_card 2) (by positivity)
      _ = 8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 4 := by ring
  -- Combine Case A and Case B in W
  have hW_le : W ≤ (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq * (m : ℝ) ^ ((11 : ℝ) / 4) +
      8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 8 := by
    rw [hW_exp]
    have hsplit_uv : ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * inner (u * v) ≤
        (∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (if IsSquare (u * v) then (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) else 0) *
            (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2)) +
        (∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * (8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 4)) := by
      rw [← 𝓚                     ]
      refine 𝒴                 fun u hu => ?_
      rw [← 𝓚                     ]
      refine 𝒴                 fun v hv => ?_
      have huI := 𝒦.mp              hu
      have hvI := 𝒦.mp              hv
      have hcc_nn : 0 ≤ (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) := by positivity
      by_cases hsq : IsSquare (u * v)
      · rw [if_pos hsq]
        have h1 := mul_le_mul_of_nonneg_left (hinner_sq (u * v)) hcc_nn
        have h2 : 0 ≤ (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * (8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 4) := by positivity
        linarith
      · rw [if_neg hsq, zero_mul, zero_add]
        have huv1 : 1 ≤ u * v := by nlinarith [huI.1, hvI.1]
        have huv4 : u * v ≤ m ^ 4 := by
          calc u * v ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul huI.2 hvI.2
            _ = m ^ 4 := by ring
        exact mul_le_mul_of_nonneg_left (hinner_nsq (u * v) huv1 huv4 hsq) hcc_nn
    have hA_le : ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (if IsSquare (u * v) then (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) else 0) *
            (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) ≤
        (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq * (m : ℝ) ^ ((11 : ℝ) / 4) := by
      simp_rw [← 𝓀             ]
      have hfac_nn : 0 ≤ 2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2 := by
        have : 0 < 𝒥        (z : ℝ) := 𝔗            (by exact_mod_cast hz)
        positivity
      have h1 := mul_le_mul_of_nonneg_right (hCsq m hm) hfac_nn
      linarith [show Csq * (m : ℝ) ^ ((11 : ℝ) / 4) * (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) =
        (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq * (m : ℝ) ^ ((11 : ℝ) / 4) by ring]
    have hB_eq : ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
          (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) * (8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 4) =
        8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 8 := by
      have hsum2 : ∑ u ∈ 𝒞          1 (m ^ 2), (repCount 2 m u : ℝ) = (m : ℝ) ^ 2 := by
        exact_mod_cast sum_repCount 2 m hm
      simp_rw [← 𝓀             ]
      have hprod : ∑ u ∈ 𝒞          1 (m ^ 2), ∑ v ∈ 𝒞          1 (m ^ 2),
            (repCount 2 m u : ℝ) * (repCount 2 m v : ℝ) = (m : ℝ) ^ 4 := by
        simp_rw [← 𝒯             , hsum2, ← 𝓀             , hsum2]; ring
      rw [hprod]; ring
    linarith
  linarith [hsplit_P, hsmall_le, hlarge_le_W, hW_le]

/- ### Section 6: Range 1 + Range 2 Assembly and Main Theorem -/

lemma log_le_inv_eta_rpow {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    𝒥        x ≤ (1 / η) * x ^ η := by
  have hx_pos : 0 < x := by linarith
  have h1 := 𝓠                          (𝓎                    hx_pos η)
  rw [𝔹             hx_pos] at h1
  have h2 : η * 𝒥        x ≤ x ^ η := by linarith
  calc 𝒥        x = (1 / η) * (η * 𝒥        x) := by field_simp [hη.ne']
    _ ≤ (1 / η) * x ^ η := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma odd_prime_sum_Iic_eq_Icc {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((∑ n ∈ 𝔰          m, jacobiSym (n : ℤ) p : ℤ) : ℝ) =
      ∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ) := by
  rw [𝖄           ]
  have h0 : 0 ∈ 𝔰          m := 𝔱.mpr              (Nat.zero_le m)
  rw [← 𝓮                    _ _ h0, 𝔑            , jacobiSym.zero_left hp.one_lt,
    𝔒            , zero_add]
  refine 𝒢                ?_ (fun _ _ => rfl)
  ext n; simp only [𝓺               , 𝔱             , 𝒦             ]; omega

lemma erdos981_property_at_prime {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Erdos981.Erdos981Property ε p p := by
  unfold Erdos981.Erdos981Property
  have hsum0 : (∑ n ∈ 𝔰          p, jacobiSym (n : ℤ) p) = 0 := by
    have hsplit : 𝔰          p = insert p (𝒩            p) := by
      ext n; simp only [𝔱             , 𝔉                , 𝒪               ]; omega
    rw [hsplit, 𝔇                 (by simp)]
    have hpp : jacobiSym (p : ℤ) p = 0 := by
      rw [jacobiSym.mod_left, Int.emod_self, jacobiSym.zero_left hp.one_lt]
    have hrange : (∑ n ∈ 𝒩            p, (jacobiSym (n : ℤ) p : ℂ)) = 0 :=
      sum_jacobi_range_prime hp hp2
    have hrangeZ : ∑ n ∈ 𝒩            p, jacobiSym (n : ℤ) p = 0 := by
      have hcast : ((∑ n ∈ 𝒩            p, jacobiSym (n : ℤ) p : ℤ) : ℂ) = 0 := by
        rw [𝖄           ]; exact hrange
      exact_mod_cast hcast
    rw [hpp, hrangeZ, zero_add]
  rw [hsum0, 𝔒            ]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  positivity

lemma lt_f'_imp_ge_sum {ε : ℝ} (_hε : 0 < ε) {p m : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    (hm : m < Erdos981.f' ε p) :
    ε * (m : ℝ) ≤ ∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ) := by
  have hnot : ¬ Erdos981.Erdos981Property ε p m := fun hmem =>
    absurd (Nat.sInf_le hmem) (not_le_of_gt hm)
  unfold Erdos981.Erdos981Property at hnot
  push Not at hnot
  rw [odd_prime_sum_Iic_eq_Icc hp m] at hnot
  exact hnot

lemma f'_le_cutoff {ε : ℝ} (hε : 0 < ε) {X p : ℕ} (hX : 16 ≤ X) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpX : p < X) :
    Erdos981.f' ε p ≤ 𝔄         ((32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16)) + 1 := by
  let M : ℕ := 𝔄         ((32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16)) + 1
  by_contra hgt
  push Not at hgt
  have hge := lt_f'_imp_ge_sum hε hp hp2 hgt
  have hpv := polya_vinogradov_prime hp hp2 M
  have hnorm_eq : ‖∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ)‖ =
      |∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℝ)| := by
    have hc : ∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℂ) =
        ((∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, 𝓴                , 𝓽               ]
  rw [hnorm_eq] at hpv
  have hsum_le : ∑ n ∈ 𝒞          1 M, (jacobiSym (n : ℤ) p : ℝ) ≤
      𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ)) := (le_abs_self _).trans hpv
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_ge1 : 1 ≤ 𝒥        (X : ℝ) := by
    have he : 𝖈        1 ≤ (X : ℝ) := by
      have := ı                 
      linarith
    calc (1 : ℝ) = 𝒥        (𝖈        1) := (į            1).symm
      _ ≤ 𝒥        (X : ℝ) := 𝓣               (İ            1) he
  have hsqrt_le : 𝒽         (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← ħ                ]
    exact 𝕣                 (by exact_mod_cast hpX.le)
  have hlogp_le : 1 + 𝒥        (p : ℝ) ≤ 2 * 𝒥        (X : ℝ) := by
    have := 𝓣               hp_pos (by exact_mod_cast hpX.le : (p : ℝ) ≤ (X : ℝ))
    linarith
  have hlogX_rpow : 𝒥        (X : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 16) := by
    have h1 := log_le_inv_eta_rpow (x := (X : ℝ)) (η := (1 : ℝ) / 16) (by linarith) (by positivity)
    norm_num at h1; exact h1
  have hrhs_le : 𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ)) ≤ 32 * (X : ℝ) ^ ((9 : ℝ) / 16) := by
    calc 𝒽         (p : ℝ) * (1 + 𝒥        (p : ℝ))
        ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (2 * 𝒥        (X : ℝ)) :=
          mul_le_mul hsqrt_le hlogp_le (by have := 𝕳               (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ (p : ℝ)); linarith)
            (𝓍                hX_pos.le _)
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (2 * (16 * (X : ℝ) ^ ((1 : ℝ) / 16))) :=
          mul_le_mul_of_nonneg_left (by linarith) (𝓍                hX_pos.le _)
      _ = 32 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 16)) := by ring
      _ = 32 * (X : ℝ) ^ ((9 : ℝ) / 16) := by
          rw [← 𝒿             hX_pos]; congr 2; norm_num
  have hM_gt : (32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16) < (M : ℝ) := by
    dsimp [M]; push_cast
    exact 𝔤                    _
  have hεM : 32 * (X : ℝ) ^ ((9 : ℝ) / 16) < ε * (M : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hM_gt hε
    have heq : ε * ((32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16)) = 32 * (X : ℝ) ^ ((9 : ℝ) / 16) := by
      field_simp [hε.ne']
    linarith
  linarith

lemma large_sieve_80th_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (X m : ℕ), 3 ≤ X → 1 ≤ m →
      ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 ≤
      C * ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := divisors_card_le_pow 6400 (by norm_num)
  refine ⟨Cd ^ 39, by positivity, fun X m hX hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let a : ℕ → ℂ := fun u => (repCount 40 m u : ℂ)
  have hls := prime_quad_large_sieve hX (m ^ 40) a
  have hlhs : ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        ‖∑ u ∈ 𝒞          1 (m ^ 40), a u * (jacobiSym (u : ℤ) p : ℂ)‖ ^ 2 =
      ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 := by
    refine 𝒢                rfl fun p _ => ?_
    have hpow := (S_pow_eq_sum_repCount_complex 40 m p hm).symm
    have hreal : ∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℂ) =
        ((∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow, hreal, norm_pow, 𝓴                , 𝓽               , ← pow_mul]
    have h80 : |(∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ))| ^ (40 * 2) =
        ((|(∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ))| ^ 2) ^ 40) := by ring
    rw [h80, sq_abs]; ring
  rw [hlhs] at hls
  have hcoeff : ∑ u ∈ 𝒞          1 (m ^ 40), ‖a u‖ ^ 2 ≤
      Cd ^ 39 * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hrep_le : ∀ u ∈ 𝒞          1 (m ^ 40),
        (repCount 40 m u : ℝ) ≤ Cd ^ 39 * (m : ℝ) ^ ((1 : ℝ) / 4) := by
      intro u hu
      have hu1 := (𝒦.mp              hu).1
      have hu2 := (𝒦.mp              hu).2
      have h1 : (repCount 40 m u : ℝ) ≤ (u.divisors.card : ℝ) ^ 39 := by
        exact_mod_cast repCount_le_divisors_pow 40 m u (by norm_num) hu1
      have h2 := pow_le_pow_left₀ (by positivity) (hCd u hu1) 39
      rw [mul_pow] at h2
      have h3 : ((u : ℝ) ^ ((1 : ℝ) / (6400 : ℕ))) ^ 39 ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
        have hpow_eq : ((u : ℝ) ^ ((1 : ℝ) / (6400 : ℕ))) ^ 39 = (u : ℝ) ^ ((39 : ℝ) / 6400) := by
          rw [← 𝓒                , ← 𝓛             (by positivity)]; congr 1; norm_num
        rw [hpow_eq]
        calc (u : ℝ) ^ ((39 : ℝ) / 6400)
            ≤ ((m ^ 40 : ℕ) : ℝ) ^ ((39 : ℝ) / 6400) :=
              𝓓                 (by positivity) (by exact_mod_cast hu2) (by positivity)
          _ = ((m : ℝ) ^ (40 : ℝ)) ^ ((39 : ℝ) / 6400) := by rw [𝓩           , ← 𝓒                 (m : ℝ) 40]; norm_num
          _ = (m : ℝ) ^ ((39 : ℝ) / 160) := by rw [← 𝓛             hm_pos.le]; congr 1; norm_num
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := 𝓆                                hm_ge1 (by norm_num)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have hsum40 : ∑ u ∈ 𝒞          1 (m ^ 40), (repCount 40 m u : ℝ) = (m : ℝ) ^ 40 := by
      exact_mod_cast sum_repCount 40 m hm
    calc ∑ u ∈ 𝒞          1 (m ^ 40), ‖a u‖ ^ 2
        = ∑ u ∈ 𝒞          1 (m ^ 40), (repCount 40 m u : ℝ) * (repCount 40 m u : ℝ) := by
          refine 𝒢                rfl fun u _ => ?_
          dsimp [a]; rw [𝖕                   , sq]
      _ ≤ ∑ u ∈ 𝒞          1 (m ^ 40), (Cd ^ 39 * (m : ℝ) ^ ((1 : ℝ) / 4)) * (repCount 40 m u : ℝ) :=
          𝒴                 fun u hu => mul_le_mul_of_nonneg_right (hrep_le u hu) (by positivity)
      _ = Cd ^ 39 * (m : ℝ) ^ ((1 : ℝ) / 4) * ∑ u ∈ 𝒞          1 (m ^ 40), (repCount 40 m u : ℝ) :=
          (𝒯              _ _ _).symm
      _ = Cd ^ 39 * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4) := by rw [hsum40]; ring
  calc ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80
      ≤ ((X : ℝ) ^ 2 + Real.pi * ((m ^ 40 : ℕ) : ℝ)) * ∑ u ∈ 𝒞          1 (m ^ 40), ‖a u‖ ^ 2 := hls
    _ ≤ ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (Cd ^ 39 * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [𝓩           ]
        exact mul_le_mul_of_nonneg_left hcoeff (by positivity [𝓊          ])
    _ = Cd ^ 39 * ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4) := by ring

lemma tail_pseries_small {η : ℝ} (hη : 0 < η) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B M : ℕ, B₀ ≤ B →
      ∑ m ∈ 𝒞          B M, (m : ℝ) ^ (-(5 : ℝ) / 4) ≤ η := by
  have hsum : Summable (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4)) :=
    𝕂.mpr                      (by norm_num)
  have hnn : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-(5 : ℝ) / 4) := fun m => 𝓍                (𝓋               m) _
  have htend := hsum.hasSum.tendsto_sum_nat
  have hev := (Metric.tendsto_atTop.mp htend) η hη
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max 1 N₀, le_max_left _ _, fun B M hB => ?_⟩
  by_cases hBM : M < B
  · have : 𝒞          B M = ∅ := ġ                   (by omega)
    rw [this, 𝕢               ]; exact hη.le
  · push Not at hBM
    have hsplit : 𝒩            (M + 1) = 𝒩            B ∪ 𝒞          B M := by
      ext m; simp only [𝒪               , 𝔐               , 𝒦             ]; omega
    have hdisj : Disjoint (𝒩            B) (𝒞          B M) := by
      rw [𝓭                   ]; intro m h1 h2
      have := 𝒪.mp                h1; have := (𝒦.mp              h2).1; omega
    have htot := 𝔏                hdisj (f := fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4))
    rw [← hsplit] at htot
    have hle_tsum : ∑ m ∈ 𝒩            (M + 1), (m : ℝ) ^ (-(5 : ℝ) / 4) ≤
        ∑' m : ℕ, (m : ℝ) ^ (-(5 : ℝ) / 4) := hsum.sum_le_tsum _ (fun m _ => hnn m)
    have hB_ge : N₀ ≤ B := (le_max_right 1 N₀).trans hB
    have hdist := hN₀ B hB_ge
    rw [𝖀           , abs_lt] at hdist
    linarith

lemma layer_cake_nat (P : Finset ℕ) (g : ℕ → ℕ) (B M : ℕ) (hle : ∀ p ∈ P, g p ≤ M) :
    ∑ p ∈ P, (g p - min B (g p)) = ∑ m ∈ 𝒞          B M, (P.filter (fun p => m < g p)).card := by
  have hpoint : ∀ p ∈ P, g p - min B (g p) = ∑ m ∈ 𝒞          B M, if m < g p then 1 else 0 := by
    intro p hp
    have hgp := hle p hp
    rw [← 𝕐                 ]
    by_cases hlt : B < g p
    · have hmin : min B (g p) = B := min_eq_left hlt.le
      rw [hmin]
      have hfilt : (𝒞          B M).filter (fun m => m < g p) = 𝒱          B (g p) := by
        ext m; simp only [𝒜                , 𝒦             , 𝒶             ]; omega
      rw [hfilt, 𝕊           ]
    · have hmin : min B (g p) = g p := min_eq_right (by omega)
      rw [hmin, 𝔫           ]
      have hfilt : (𝒞          B M).filter (fun m => m < g p) = ∅ := by
        ext m; simp only [𝒜                , 𝒦             , Ē                  , iff_false]; omega
      rw [hfilt, Ğ                ]
  rw [𝒢                rfl hpoint, 𝓇              ]
  refine 𝒢                rfl fun m _ => ?_
  rw [← 𝕐                 ]

lemma range1_bound {ε δ Csq L_p x : ℝ} {B M_max : ℕ}
    (hε : 0 < ε) (hCsq_pos : 0 < Csq)
    (hselberg : ∀ (X z m : ℕ), 2 ≤ z → z < X → 1 ≤ m →
      ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 4 ≤
      (z : ℝ) * (m : ℝ) ^ 4 +
        (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq * (m : ℝ) ^ ((11 : ℝ) / 4) +
        8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 8)
    (htail : ∀ M : ℕ, ∑ m ∈ 𝒞          B M, (m : ℝ) ^ (-(5 : ℝ) / 4) ≤ (δ / 2) / (32 * Csq / ε ^ 4))
    (hsum_all : Summable (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4)))
    (hLp_eq : L_p = ∑' m : ℕ, (m : ℝ) ^ (-(5 : ℝ) / 4))
    (hB1 : 1 ≤ B) (hx65 : (65536 : ℝ) ≤ x) :
    let X : ℕ := ⌈x⌉₊
    let P_odd := (𝒬               X).filter (· ≠ 2)
    let M1 : ℕ := 𝔄         ((X : ℝ) ^ ((1 : ℝ) / 20))
    let R1 := (𝒞          B M_max).filter (· ≤ M1)
    (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x ≤
      δ / 2 + (32 / ε ^ 4 + 32 * Csq * L_p / ε ^ 4 + 256 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by
  intro X P_odd M1 R1
  have hx_pos : 0 < x := by linarith
  have hX_ge_x : x ≤ (X : ℝ) := 𝕕           x
  have hX_lt : (X : ℝ) < x + 1 := 𝕟                   hx_pos.le
  have hX_le_2x : (X : ℝ) ≤ 2 * x := by linarith
  have hX_ge65536 : 65536 ≤ X := by
    have : (65536 : ℝ) ≤ (X : ℝ) := hx65.trans hX_ge_x
    exact_mod_cast this
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogx_pos : 0 < 𝒥        x := 𝔗            (by linarith)
  have hlogX_pos : 0 < 𝒥        (X : ℝ) := 𝔗            (by linarith)
  have hlogx_div_x : 𝒥        x / x ≤ 32 * (X : ℝ) ^ (-(15 : ℝ) / 16) := by
    have hlog_le : 𝒥        x ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 16) := by
      have h1 := log_le_inv_eta_rpow (x := (X : ℝ)) (η := (1 : ℝ) / 16) hX_ge1 (by positivity)
      norm_num at h1
      exact (𝓣               hx_pos hX_ge_x).trans h1
    have hinv_le : 1 / x ≤ 2 / (X : ℝ) := by
      rw [div_le_div_iff₀ hx_pos hX_pos]; linarith
    calc 𝒥        x / x = 𝒥        x * (1 / x) := by ring
      _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 16)) * (2 / (X : ℝ)) :=
          mul_le_mul hlog_le hinv_le (by positivity) (by positivity)
      _ = 32 * ((X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ (-(1 : ℝ))) := by
          rw [𝕤                ]; ring
      _ = 32 * (X : ℝ) ^ (-(15 : ℝ) / 16) := by
          rw [← 𝒿             hX_pos]; congr 2; norm_num
  let z : ℕ := 𝔄         ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hX14_ge16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (16 : ℝ) = ((65536 : ℝ) ^ ((1 : ℝ) / 4)) := by
      have h2 : (65536 : ℝ) = (16 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h2, ← 𝓛             (by norm_num)]; norm_num
    rw [h1]
    exact 𝓓                 (by norm_num) (by exact_mod_cast hX_ge65536) (by positivity)
  have hz_ge16 : 16 ≤ z := Nat.le_floor hX14_ge16
  have hz_le_X14 : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := 𝔬            (by positivity)
  have hz_lt_X : z < X := by
    have hX14_lt : (X : ℝ) ^ ((1 : ℝ) / 4) < (X : ℝ) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 4) < (X : ℝ) ^ (1 : ℝ) :=
        Ĭ                                (by linarith : (1 : ℝ) < (X : ℝ)) (by norm_num)
      simpa using h1
    have : (z : ℝ) < (X : ℝ) := hz_le_X14.trans_lt hX14_lt
    exact_mod_cast this
  have hlogz_ge : (1 / 8 : ℝ) * 𝒥        (X : ℝ) ≤ 𝒥        (z : ℝ) := by
    have hX18_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : (4 : ℝ) = ((65536 : ℝ) ^ ((1 : ℝ) / 8)) := by
        have h2 : (65536 : ℝ) = (4 : ℝ) ^ (8 : ℝ) := by norm_num
        rw [h2, ← 𝓛             (by norm_num)]; norm_num
      rw [h1]
      exact 𝓓                 (by norm_num) (by exact_mod_cast hX_ge65536) (by positivity)
    have hz_ge_X18 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (z : ℝ) := by
      have hgt : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (z : ℝ) := by
        have := 𝔤                    ((X : ℝ) ^ ((1 : ℝ) / 4))
        dsimp [z]; linarith
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [← 𝒿             hX_pos]; congr 1; norm_num
      have h4 : 4 * (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_right hX18_ge4 (𝓍                hX_pos.le _)
      linarith
    calc (1 / 8 : ℝ) * 𝒥        (X : ℝ) = 𝒥        ((X : ℝ) ^ ((1 : ℝ) / 8)) := (𝔹             hX_pos _).symm
      _ ≤ 𝒥        (z : ℝ) := 𝓣               (𝓎                    hX_pos _) hz_ge_X18
  have hlogz_pos : 0 < 𝒥        (z : ℝ) := by linarith
  have hNm_le : ∀ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
      ((z : ℝ) / ε ^ 4) +
      ((2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq / ε ^ 4) * (m : ℝ) ^ (-(5 : ℝ) / 4) +
      (8 * (z : ℝ) ^ 2 / ε ^ 4) * (m : ℝ) ^ 4 := by
    intro m hmR1
    have hmB := (𝒦.mp              (𝒜.mp                 hmR1).1).1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hmarkov : (ε * (m : ℝ)) ^ 4 * ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
        ∑ p ∈ P_odd, (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 4 := by
      calc (ε * (m : ℝ)) ^ 4 * ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)
          = ∑ _p ∈ P_odd.filter (fun p => m < Erdos981.f' ε p), (ε * (m : ℝ)) ^ 4 := by
            rw [𝒹               , nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P_odd.filter (fun p => m < Erdos981.f' ε p),
              (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 4 := by
            refine 𝒴                 fun p hp => ?_
            have hp_odd := (𝒜.mp                 hp).1
            have hmlt := (𝒜.mp                 hp).2
            have hp_pr := (𝒷.mp                   (𝒜.mp                 hp_odd).1).2
            have hp2 := (𝒜.mp                 hp_odd).2
            exact pow_le_pow_left₀ (by positivity) (lt_f'_imp_ge_sum hε hp_pr hp2 hmlt) 4
        _ ≤ ∑ p ∈ P_odd, (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 4 :=
            𝓈                                     (𝔞                    _ _)
              (fun _ _ _ => Even.pow_nonneg (by decide) _)
    have hsel := hselberg X z m (by omega) hz_lt_X hm1
    have hden_pos : 0 < (ε * (m : ℝ)) ^ 4 := by positivity
    have hdiv := (le_div_iff₀' hden_pos).mpr (hmarkov.trans hsel)
    have hrpow_div : (m : ℝ) ^ ((11 : ℝ) / 4) / (m : ℝ) ^ 4 = (m : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [← 𝓒                 (m : ℝ) 4, ← 𝕺             hm_pos]; congr 1; norm_num
    have hrew : ((z : ℝ) * (m : ℝ) ^ 4 +
          (2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq * (m : ℝ) ^ ((11 : ℝ) / 4) +
          8 * (z : ℝ) ^ 2 * (m : ℝ) ^ 8) / (ε * (m : ℝ)) ^ 4 =
        ((z : ℝ) / ε ^ 4) +
          ((2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq / ε ^ 4) * (m : ℝ) ^ (-(5 : ℝ) / 4) +
          (8 * (z : ℝ) ^ 2 / ε ^ 4) * (m : ℝ) ^ 4 := by
      rw [mul_pow, ← hrpow_div]
      field_simp [hε.ne', hm_pos.ne']
    linarith
  have hR1_sub : R1 ⊆ 𝒞          B M1 := fun m hm =>
    𝒦.mpr              ⟨(𝒦.mp              (𝒜.mp                 hm).1).1, (𝒜.mp                 hm).2⟩
  have hR1_card : (R1.card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20) := by
    have hsub : R1 ⊆ 𝒞          1 M1 := fun m hm =>
      𝒦.mpr              ⟨by have := (𝒦.mp              (𝒜.mp                 hm).1).1; omega,
        (𝒜.mp                 hm).2⟩
    have h1 : R1.card ≤ M1 := (𝓦                   hsub).trans (by rw [𝓸           , 𝓘                 ])
    exact ((𝔍           (α := ℝ)).mpr h1).trans (𝔬            (by positivity))
  have hsum_p54_tail : ∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4) ≤ (δ / 2) / (32 * Csq / ε ^ 4) := by
    calc ∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)
        ≤ ∑ m ∈ 𝒞          B M1, (m : ℝ) ^ (-(5 : ℝ) / 4) :=
          𝓈                                     hR1_sub (fun m _ _ => 𝓍                (𝓋               m) _)
      _ ≤ (δ / 2) / (32 * Csq / ε ^ 4) := htail M1
  have hsum_p54_all : ∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4) ≤ L_p := by
    rw [hLp_eq]
    exact hsum_all.sum_le_tsum R1 (fun m _ => 𝓍                (𝓋               m) _)
  have hsum_m4 : ∑ m ∈ R1, (m : ℝ) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hterm : ∀ m ∈ R1, (m : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ 4 := fun m hm => by
      have hm_le : (m : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20) :=
        ((𝔍           (α := ℝ)).mpr (𝒜.mp                 hm).2).trans (𝔬            (by positivity))
      exact pow_le_pow_left₀ (𝓋               m) hm_le 4
    calc ∑ m ∈ R1, (m : ℝ) ^ 4
        ≤ ∑ _m ∈ R1, ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ 4 := 𝒴                 hterm
      _ = (R1.card : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ 4 := by rw [𝒹               , nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ 4 :=
          mul_le_mul_of_nonneg_right hR1_card (by positivity)
      _ = ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ 5 := by ring
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← 𝓒                , ← 𝓛             hX_pos.le]; congr 1; norm_num
  have hz2_le : (z : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (z : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (𝓋               z) hz_le_X14 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← 𝓒                , ← 𝓛             hX_pos.le]; congr 1; norm_num
  have hR1_sum : ∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
      ((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) +
      ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
      (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
      (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4) := by
    calc ∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)
        ≤ ∑ m ∈ R1, (((z : ℝ) / ε ^ 4) +
            ((2 * (X : ℝ) / 𝒥        (z : ℝ) + (z : ℝ) ^ 2) * Csq / ε ^ 4) * (m : ℝ) ^ (-(5 : ℝ) / 4) +
            (8 * (z : ℝ) ^ 2 / ε ^ 4) * (m : ℝ) ^ 4) := 𝒴                 hNm_le
      _ = ((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) +
            ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
            (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
            (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4) := by
          simp_rw [𝓚                     , 𝒹               , nsmul_eq_mul, ← 𝒯             ]
          ring
  have hT0 : ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) *
      (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x ≤ δ / 2 := by
    have hfac : (2 * (X : ℝ) / 𝒥        (z : ℝ)) * 𝒥        x / x ≤ 32 := by
      have h1 : 𝒥        x ≤ 𝒥        (X : ℝ) := 𝓣               hx_pos hX_ge_x
      have h2 : (X : ℝ) / 𝒥        (z : ℝ) ≤ (2 * x) / ((1 / 8 : ℝ) * 𝒥        x) := by
        rw [div_le_div_iff₀ hlogz_pos (by positivity)]
        have hlogx_z : (1 / 8 : ℝ) * 𝒥        x ≤ 𝒥        (z : ℝ) := by linarith
        exact mul_le_mul hX_le_2x hlogx_z (by positivity) (by positivity)
      have h3 : (2 * x) / ((1 / 8 : ℝ) * 𝒥        x) * 𝒥        x / x = 16 := by
        field_simp [hlogx_pos.ne', hx_pos.ne']; ring
      have h4 : (2 * (X : ℝ) / 𝒥        (z : ℝ)) * 𝒥        x / x =
          2 * (((X : ℝ) / 𝒥        (z : ℝ)) * (𝒥        x / x)) := by ring
      have h5 : ((X : ℝ) / 𝒥        (z : ℝ)) * (𝒥        x / x) ≤
          ((2 * x) / ((1 / 8 : ℝ) * 𝒥        x)) * (𝒥        x / x) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h6 : ((2 * x) / ((1 / 8 : ℝ) * 𝒥        x)) * (𝒥        x / x) = 16 := by
        have : ((2 * x) / ((1 / 8 : ℝ) * 𝒥        x)) * (𝒥        x / x) =
            (2 * x) / ((1 / 8 : ℝ) * 𝒥        x) * 𝒥        x / x := by ring
        rw [this, h3]
      linarith
    have hrew : ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) *
          (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x =
        ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * 𝒥        x / x) * (Csq / ε ^ 4) *
          (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) := by ring
    rw [hrew]
    have hsum_nn : 0 ≤ ∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4) :=
      𝓐                 fun m _ => 𝓍                (𝓋               m) _
    calc ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * 𝒥        x / x) * (Csq / ε ^ 4) *
            (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4))
        ≤ 32 * (Csq / ε ^ 4) * ((δ / 2) / (32 * Csq / ε ^ 4)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hsum_p54_tail hsum_nn (by positivity)
      _ = δ / 2 := by field_simp [hCsq_pos.ne', hε.ne']
  have hT1 : ((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) * 𝒥        x / x ≤ (32 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hprod : (R1.card : ℝ) * (z : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 10) := by
      calc (R1.card : ℝ) * (z : ℝ)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hR1_card hz_le_X14 (𝓋               z) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 10) := by rw [← 𝒿             hX_pos]; congr 1; norm_num
    have hexp : (X : ℝ) ^ ((3 : ℝ) / 10) * (X : ℝ) ^ (-(15 : ℝ) / 16) ≤ (X : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← 𝒿             hX_pos]
      exact 𝓆                                hX_ge1 (by norm_num)
    calc ((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) * 𝒥        x / x
        = ((R1.card : ℝ) * (z : ℝ)) / ε ^ 4 * (𝒥        x / x) := by ring
      _ ≤ ((X : ℝ) ^ ((3 : ℝ) / 10) / ε ^ 4) * (32 * (X : ℝ) ^ (-(15 : ℝ) / 16)) :=
          mul_le_mul (div_le_div_of_nonneg_right hprod (by positivity)) hlogx_div_x (by positivity) (by positivity)
      _ = (32 / ε ^ 4) * ((X : ℝ) ^ ((3 : ℝ) / 10) * (X : ℝ) ^ (-(15 : ℝ) / 16)) := by ring
      _ ≤ (32 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hT2 : (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x ≤
      (32 * Csq * L_p / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hexp : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(15 : ℝ) / 16) ≤ (X : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← 𝒿             hX_pos]
      exact 𝓆                                hX_ge1 (by norm_num)
    have hsum_nn : 0 ≤ ∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4) :=
      𝓐                 fun m _ => 𝓍                (𝓋               m) _
    have hLp_nn : 0 ≤ L_p := by rw [hLp_eq]; exact tsum_nonneg fun m => 𝓍                (𝓋               m) _
    calc (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x
        = ((z : ℝ) ^ 2 * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4))) * (Csq / ε ^ 4) * (𝒥        x / x) := by ring
      _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 2) * L_p) * (Csq / ε ^ 4) * (32 * (X : ℝ) ^ (-(15 : ℝ) / 16)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul hz2_le hsum_p54_all hsum_nn (by positivity)) (by positivity))
            hlogx_div_x (by positivity) (by positivity)
      _ = (32 * Csq * L_p / ε ^ 4) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(15 : ℝ) / 16)) := by ring
      _ ≤ (32 * Csq * L_p / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hT3 : (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4) * 𝒥        x / x ≤
      (256 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hprod : (z : ℝ) ^ 2 * (∑ m ∈ R1, (m : ℝ) ^ 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (z : ℝ) ^ 2 * (∑ m ∈ R1, (m : ℝ) ^ 4)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hz2_le hsum_m4 (𝓐                 fun _ _ => by positivity) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← 𝒿             hX_pos]; congr 1; norm_num
    have hexp : (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ (-(15 : ℝ) / 16) ≤ (X : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← 𝒿             hX_pos]
      exact 𝓆                                hX_ge1 (by norm_num)
    calc (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4) * 𝒥        x / x
        = (8 / ε ^ 4) * ((z : ℝ) ^ 2 * (∑ m ∈ R1, (m : ℝ) ^ 4)) * (𝒥        x / x) := by ring
      _ ≤ (8 / ε ^ 4) * (X : ℝ) ^ ((3 : ℝ) / 4) * (32 * (X : ℝ) ^ (-(15 : ℝ) / 16)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hlogx_div_x (by positivity) (by positivity)
      _ = (256 / ε ^ 4) * ((X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ (-(15 : ℝ) / 16)) := by ring
      _ ≤ (256 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := mul_le_mul_of_nonneg_left hexp (by positivity)
  calc (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x
      = (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * (𝒥        x / x) := by ring
    _ ≤ (((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) +
          ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
          (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) +
          (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4)) * (𝒥        x / x) :=
        mul_le_mul_of_nonneg_right hR1_sum (by positivity)
    _ = ((R1.card : ℝ) * ((z : ℝ) / ε ^ 4)) * 𝒥        x / x +
          ((2 * (X : ℝ) / 𝒥        (z : ℝ)) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x +
          (((z : ℝ) ^ 2) * Csq / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ (-(5 : ℝ) / 4)) * 𝒥        x / x +
          (8 * (z : ℝ) ^ 2 / ε ^ 4) * (∑ m ∈ R1, (m : ℝ) ^ 4) * 𝒥        x / x := by ring
    _ ≤ (32 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) + δ / 2 +
          (32 * Csq * L_p / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) +
          (256 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by linarith [hT0, hT1, hT2, hT3]
    _ = δ / 2 + (32 / ε ^ 4 + 32 * Csq * L_p / ε ^ 4 + 256 / ε ^ 4) * (X : ℝ) ^ (-(1 : ℝ) / 8) := by ring

lemma range2_bound {ε Cls x : ℝ} {B : ℕ}
    (hε : 0 < ε) (hCls_pos : 0 < Cls)
    (hls80 : ∀ (X m : ℕ), 3 ≤ X → 1 ≤ m →
      ∑ p ∈ (𝒬               X).filter (· ≠ 2),
        (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 ≤
      Cls * ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4))
    (hB1 : 1 ≤ B) (hx65 : (65536 : ℝ) ≤ x) :
    let X : ℕ := ⌈x⌉₊
    let P_odd := (𝒬               X).filter (· ≠ 2)
    let M_max : ℕ := 𝔄         ((32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16)) + 1
    let M1 : ℕ := 𝔄         ((X : ℝ) ^ ((1 : ℝ) / 20))
    let R2 := (𝒞          B M_max).filter (fun m => ¬ m ≤ M1)
    let A_cut : ℝ := 32 / ε + 1
    (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x ≤
      (32 * Cls * A_cut / ε ^ 80 + 32 * Cls * Real.pi * A_cut ^ ((5 : ℝ) / 4) / ε ^ 80) *
        (X : ℝ) ^ (-(1 : ℝ) / 8) := by
  intro X P_odd M_max M1 R2 A_cut
  have hx_pos : 0 < x := by linarith
  have hX_ge_x : x ≤ (X : ℝ) := 𝕕           x
  have hX_lt : (X : ℝ) < x + 1 := 𝕟                   hx_pos.le
  have hX_le_2x : (X : ℝ) ≤ 2 * x := by linarith
  have hX_ge65536 : 65536 ≤ X := by
    have : (65536 : ℝ) ≤ (X : ℝ) := hx65.trans hX_ge_x
    exact_mod_cast this
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hA_pos : 0 < A_cut := by dsimp [A_cut]; positivity
  have hlogx_div_x : 𝒥        x / x ≤ 32 * (X : ℝ) ^ (-(15 : ℝ) / 16) := by
    have hlog_le : 𝒥        x ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 16) := by
      have h1 := log_le_inv_eta_rpow (x := (X : ℝ)) (η := (1 : ℝ) / 16) hX_ge1 (by positivity)
      norm_num at h1
      exact (𝓣               hx_pos hX_ge_x).trans h1
    have hinv_le : 1 / x ≤ 2 / (X : ℝ) := by
      rw [div_le_div_iff₀ hx_pos hX_pos]; linarith
    calc 𝒥        x / x = 𝒥        x * (1 / x) := by ring
      _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 16)) * (2 / (X : ℝ)) :=
          mul_le_mul hlog_le hinv_le (by positivity) (by positivity)
      _ = 32 * ((X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ (-(1 : ℝ))) := by
          rw [𝕤                ]; ring
      _ = 32 * (X : ℝ) ^ (-(15 : ℝ) / 16) := by
          rw [← 𝒿             hX_pos]; congr 2; norm_num
  have hMmax_le : (M_max : ℝ) ≤ A_cut * (X : ℝ) ^ ((9 : ℝ) / 16) := by
    have h1 : (M_max : ℝ) ≤ (32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16) + 1 := by
      dsimp [M_max]; push_cast
      linarith [𝔬            (by positivity : 0 ≤ (32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16))]
    have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 16) := 𝕩                hX_ge1 (by positivity)
    have hexpA : A_cut * (X : ℝ) ^ ((9 : ℝ) / 16) =
        (32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16) + (X : ℝ) ^ ((9 : ℝ) / 16) := by
      dsimp [A_cut]; ring
    linarith
  have hR2_card : (R2.card : ℝ) ≤ A_cut * (X : ℝ) ^ ((9 : ℝ) / 16) := by
    have hsub : R2 ⊆ 𝒞          1 M_max := fun m hm =>
      𝒦.mpr              ⟨by have := (𝒦.mp              (𝒜.mp                 hm).1).1; omega,
        (𝒦.mp              (𝒜.mp                 hm).1).2⟩
    have h1 : R2.card ≤ M_max := (𝓦                   hsub).trans (by rw [𝓸           , 𝓘                 ])
    exact ((𝔍           (α := ℝ)).mpr h1).trans hMmax_le
  have hNm_le2 : ∀ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
      (Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
        Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64)) := by
    intro m hmR2
    have hmIcc := 𝒦.mp              (𝒜.mp                 hmR2).1
    have hm_gt_M1 : M1 < m := 𝕵                (𝒜.mp                 hmR2).2
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_gt_X20 : (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (m : ℝ) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 20) < (M1 : ℝ) + 1 := 𝔤                    _
      have h2 : (M1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt_M1
      linarith
    have hm_le_Mmax : (m : ℝ) ≤ A_cut * (X : ℝ) ^ ((9 : ℝ) / 16) :=
      ((𝔍           (α := ℝ)).mpr hmIcc.2).trans hMmax_le
    have hmarkov : (ε * (m : ℝ)) ^ 80 * ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
        ∑ p ∈ P_odd, (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 := by
      calc (ε * (m : ℝ)) ^ 80 * ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)
          = ∑ _p ∈ P_odd.filter (fun p => m < Erdos981.f' ε p), (ε * (m : ℝ)) ^ 80 := by
            rw [𝒹               , nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P_odd.filter (fun p => m < Erdos981.f' ε p),
              (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 := by
            refine 𝒴                 fun p hp => ?_
            have hp_odd := (𝒜.mp                 hp).1
            have hmlt := (𝒜.mp                 hp).2
            have hp_pr := (𝒷.mp                   (𝒜.mp                 hp_odd).1).2
            have hp2 := (𝒜.mp                 hp_odd).2
            exact pow_le_pow_left₀ (by positivity) (lt_f'_imp_ge_sum hε hp_pr hp2 hmlt) 80
        _ ≤ ∑ p ∈ P_odd, (∑ n ∈ 𝒞          1 m, (jacobiSym (n : ℤ) p : ℝ)) ^ 80 :=
            𝓈                                     (𝔞                    _ _)
              (fun _ _ _ => Even.pow_nonneg (by decide) _)
    have hmom := hls80 X m (by omega) hm1
    have hden_pos : 0 < (ε * (m : ℝ)) ^ 80 := by positivity
    have hdiv := (le_div_iff₀' hden_pos).mpr (hmarkov.trans hmom)
    have hrew : Cls * ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ 40 * (m : ℝ) ^ ((1 : ℝ) / 4) /
          (ε * (m : ℝ)) ^ 80 =
        (Cls / ε ^ 80) * ((X : ℝ) ^ 2 / (m : ℝ) ^ ((159 : ℝ) / 4) + Real.pi * (m : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hm159 : (m : ℝ) ^ ((159 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) = (m : ℝ) ^ 40 := by
        rw [← 𝒿             hm_pos, show (159 : ℝ) / 4 + 1 / 4 = (40 : ℕ) by norm_num, 𝓒                ]
      have hm159_pos : 0 < (m : ℝ) ^ ((159 : ℝ) / 4) := 𝓎                    hm_pos _
      rw [mul_pow]
      field_simp [hε.ne', hm_pos.ne', hm159_pos.ne']
      calc ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((159 : ℝ) / 4)
          = ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * ((m : ℝ) ^ ((159 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ 40) * (m : ℝ) ^ 40 := by rw [hm159]
        _ = (m : ℝ) ^ 40 * ((X : ℝ) ^ 2 + Real.pi * (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((159 : ℝ) / 4)) := by
            rw [mul_assoc Real.pi, mul_comm ((m : ℝ) ^ ((1 : ℝ) / 4)), hm159]; ring
    have ht1 : (X : ℝ) ^ 2 / (m : ℝ) ^ ((159 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 80) := by
      have hden_ge : (X : ℝ) ^ ((159 : ℝ) / 80) ≤ (m : ℝ) ^ ((159 : ℝ) / 4) := by
        calc (X : ℝ) ^ ((159 : ℝ) / 80)
            = ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ ((159 : ℝ) / 4) := by
              rw [← 𝓛             hX_pos.le]; congr 1; norm_num
          _ ≤ (m : ℝ) ^ ((159 : ℝ) / 4) :=
              𝓓                 (by positivity) hm_gt_X20 (by positivity)
      have hden_pos1 : 0 < (X : ℝ) ^ ((159 : ℝ) / 80) := 𝓎                    hX_pos _
      calc (X : ℝ) ^ 2 / (m : ℝ) ^ ((159 : ℝ) / 4)
          ≤ (X : ℝ) ^ 2 / (X : ℝ) ^ ((159 : ℝ) / 80) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos1 hden_ge
        _ = (X : ℝ) ^ ((1 : ℝ) / 80) := by
            rw [← 𝔸             (X : ℝ), ← 𝕺             hX_pos]; congr 1; norm_num
    have ht2 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64) := by
      calc (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (A_cut * (X : ℝ) ^ ((9 : ℝ) / 16)) ^ ((1 : ℝ) / 4) :=
            𝓓                 hm_pos.le hm_le_Mmax (by positivity)
        _ = A_cut ^ ((1 : ℝ) / 4) * ((X : ℝ) ^ ((9 : ℝ) / 16)) ^ ((1 : ℝ) / 4) :=
            𝕻             hA_pos.le (by positivity)
        _ = A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64) := by
            rw [← 𝓛             hX_pos.le]; congr 2; norm_num
    rw [hrew] at hdiv
    refine hdiv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add ht1 (by
      calc Real.pi * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ Real.pi * (A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_left ht2 𝓊.le          
        _ = Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64) := by ring)
  have hR2_sum : ∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) ≤
      (A_cut * (X : ℝ) ^ ((9 : ℝ) / 16)) * ((Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
        Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64))) := by
    calc ∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)
        ≤ ∑ _m ∈ R2, (Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
            Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64)) := 𝒴                 hNm_le2
      _ = (R2.card : ℝ) * ((Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
            Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64))) := by
          rw [𝒹               , nsmul_eq_mul]
      _ ≤ (A_cut * (X : ℝ) ^ ((9 : ℝ) / 16)) * ((Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
            Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64))) :=
          mul_le_mul_of_nonneg_right hR2_card (by positivity [𝓊          ])
  have hexp4 : (X : ℝ) ^ ((9 : ℝ) / 16) * (X : ℝ) ^ ((1 : ℝ) / 80) * (X : ℝ) ^ (-(15 : ℝ) / 16) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [← 𝒿             hX_pos, ← 𝒿             hX_pos]
    exact 𝓆                                hX_ge1 (by norm_num)
  have hexp5 : (X : ℝ) ^ ((9 : ℝ) / 16) * (X : ℝ) ^ ((9 : ℝ) / 64) * (X : ℝ) ^ (-(15 : ℝ) / 16) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [← 𝒿             hX_pos, ← 𝒿             hX_pos]
    exact 𝓆                                hX_ge1 (by norm_num)
  have hA54 : A_cut * A_cut ^ ((1 : ℝ) / 4) = A_cut ^ ((5 : ℝ) / 4) := by
    calc A_cut * A_cut ^ ((1 : ℝ) / 4) = A_cut ^ (1 : ℝ) * A_cut ^ ((1 : ℝ) / 4) := by rw [Ī            ]
      _ = A_cut ^ ((5 : ℝ) / 4) := by rw [← 𝒿             hA_pos]; congr 1; norm_num
  have hlogx_nn : 0 ≤ 𝒥        x := 𝕳               (by linarith)
  calc (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x
      = (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * (𝒥        x / x) := by ring
    _ ≤ (A_cut * (X : ℝ) ^ ((9 : ℝ) / 16)) * ((Cls / ε ^ 80) * ((X : ℝ) ^ ((1 : ℝ) / 80) +
          Real.pi * A_cut ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((9 : ℝ) / 64))) *
          (32 * (X : ℝ) ^ (-(15 : ℝ) / 16)) :=
        mul_le_mul hR2_sum hlogx_div_x (by positivity) (by positivity [𝓊          ])
    _ = (32 * Cls * A_cut / ε ^ 80) * ((X : ℝ) ^ ((9 : ℝ) / 16) * (X : ℝ) ^ ((1 : ℝ) / 80) * (X : ℝ) ^ (-(15 : ℝ) / 16)) +
        (32 * Cls * Real.pi * A_cut ^ ((5 : ℝ) / 4) / ε ^ 80) *
          ((X : ℝ) ^ ((9 : ℝ) / 16) * (X : ℝ) ^ ((9 : ℝ) / 64) * (X : ℝ) ^ (-(15 : ℝ) / 16)) := by
        rw [← hA54]; ring
    _ ≤ (32 * Cls * A_cut / ε ^ 80) * (X : ℝ) ^ (-(1 : ℝ) / 8) +
        (32 * Cls * Real.pi * A_cut ^ ((5 : ℝ) / 4) / ε ^ 80) * (X : ℝ) ^ (-(1 : ℝ) / 8) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp4 (by positivity))
          (mul_le_mul_of_nonneg_left hexp5 (by positivity [𝓊          ]))
    _ = (32 * Cls * A_cut / ε ^ 80 + 32 * Cls * Real.pi * A_cut ^ ((5 : ℝ) / 4) / ε ^ 80) *
          (X : ℝ) ^ (-(1 : ℝ) / 8) := by ring

lemma H2_proof : OMA.R_Erdos981_erdos_981_variants_first_time_R1.H2 := by
  intro ε hε δ hδ
  obtain ⟨Csq, hCsq_pos, hselberg⟩ := selberg_fourth_moment_bound
  obtain ⟨Cls, hCls_pos, hls80⟩ := large_sieve_80th_moment
  have hmain_coef_pos : 0 < 32 * Csq / ε ^ 4 := by positivity
  obtain ⟨B₀, hB₀_ge1, htail⟩ := tail_pseries_small (η := (δ / 2) / (32 * Csq / ε ^ 4)) (by positivity)
  have hsum_all : Summable (fun m : ℕ => (m : ℝ) ^ (-(5 : ℝ) / 4)) :=
    𝕂.mpr                      (by norm_num)
  let L_p : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(5 : ℝ) / 4)
  have hLp_nn : 0 ≤ L_p := tsum_nonneg fun m => 𝓍                (𝓋               m) _
  let B : ℕ := max (max B₀ 2) (Erdos981.f' ε 2)
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hB_ge_B0 : B₀ ≤ B := (le_max_left B₀ 2).trans (le_max_left _ _)
  have hB_ge_f2 : Erdos981.f' ε 2 ≤ B := le_max_right _ _
  refine ⟨B, hB_pos, ?_⟩
  let A_cut : ℝ := 32 / ε + 1
  have hA_pos : 0 < A_cut := by positivity
  let C_err1 : ℝ := 32 / ε ^ 4
  let C_err2 : ℝ := 32 * Csq * L_p / ε ^ 4
  let C_err3 : ℝ := 256 / ε ^ 4
  let C_err4 : ℝ := 32 * Cls * A_cut / ε ^ 80
  let C_err5 : ℝ := 32 * Cls * Real.pi * A_cut ^ ((5 : ℝ) / 4) / ε ^ 80
  let C_err : ℝ := C_err1 + C_err2 + C_err3 + C_err4 + C_err5
  have hCerr_pos : 0 < C_err := by
    have h1 : 0 < C_err1 := by positivity
    have h2 : 0 ≤ C_err2 := by positivity
    have h3 : 0 < C_err3 := by positivity
    have h4 : 0 < C_err4 := by positivity
    have h5 : 0 < C_err5 := by positivity [𝓊          ]
    linarith
  let X₀ : ℝ := max 65536 (((2 * C_err / δ + 1) : ℝ) ^ 8)
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hx_ge65536 : (65536 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_ge_err : ((2 * C_err / δ + 1) : ℝ) ^ 8 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  let X : ℕ := ⌈x⌉₊
  have hX_ge_x : x ≤ (X : ℝ) := 𝕕           x
  have hX_ge65536 : 65536 ≤ X := by
    have : (65536 : ℝ) ≤ (X : ℝ) := hx_ge65536.trans hX_ge_x
    exact_mod_cast this
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogx_pos : 0 < 𝒥        x := 𝔗            (by linarith)
  let P_odd := (𝒬               X).filter (· ≠ 2)
  have hdist_eq :
      dist
        ((↑(∑ p : 𝒬               X, Erdos981.f' ε p) : ℝ) * 𝒥        x / x)
        ((↑(∑ p : 𝒬               X, min B (Erdos981.f' ε p)) : ℝ) * 𝒥        x / x) =
      ((∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) : ℕ) : ℝ) * 𝒥        x / x := by
    have hs1 : ∑ p : 𝒬               X, Erdos981.f' ε p =
        ∑ p ∈ 𝒬               X, Erdos981.f' ε p :=
      𝔡                   (𝒬               X) (fun p => Erdos981.f' ε p)
    have hs2 : ∑ p : 𝒬               X, min B (Erdos981.f' ε p) =
        ∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) :=
      𝔡                   (𝒬               X) (fun p => min B (Erdos981.f' ε p))
    rw [hs1, hs2, 𝖀           ]
    have hle_sum : ∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) ≤
        ∑ p ∈ 𝒬               X, Erdos981.f' ε p :=
      𝒴                 fun p _ => min_le_right _ _
    have hdiff_nat : ∑ p ∈ 𝒬               X, Erdos981.f' ε p -
          ∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) =
        ∑ p ∈ 𝒬               X, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) := by
      have hadd : ∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) +
            ∑ p ∈ 𝒬               X, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) =
          ∑ p ∈ 𝒬               X, Erdos981.f' ε p := by
        rw [← 𝓚                     ]
        exact 𝒢                rfl fun p _ => Nat.add_sub_of_le (min_le_right _ _)
      omega
    have hdrop2 : ∑ p ∈ 𝒬               X, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) =
        ∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) := by
      have hsplit := (𝓙                                    (𝒬               X) (· ≠ 2)
        (fun p => Erdos981.f' ε p - min B (Erdos981.f' ε p))).symm
      rw [hsplit]
      have h2zero : ∑ p ∈ (𝒬               X).filter (fun p => ¬ p ≠ 2),
          (Erdos981.f' ε p - min B (Erdos981.f' ε p)) = 0 := by
        refine 𝔦                  fun p hp => ?_
        have hp2 : p = 2 := by have := (𝒜.mp                 hp).2; omega
        subst hp2
        rw [min_eq_right hB_ge_f2, 𝔫           ]
      rw [h2zero, add_zero]
    have hdiffR : ((∑ p ∈ 𝒬               X, Erdos981.f' ε p : ℕ) : ℝ) * 𝒥        x / x -
          ((∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) : ℕ) : ℝ) * 𝒥        x / x =
        ((∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) : ℕ) : ℝ) * 𝒥        x / x := by
      have hsubR : ((∑ p ∈ 𝒬               X, Erdos981.f' ε p : ℕ) : ℝ) -
            ((∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) : ℕ) : ℝ) =
          ((∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) : ℕ) : ℝ) := by
        rw [← hdrop2, ← hdiff_nat, 𝕆            hle_sum]
      calc ((∑ p ∈ 𝒬               X, Erdos981.f' ε p : ℕ) : ℝ) * 𝒥        x / x -
              ((∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) : ℕ) : ℝ) * 𝒥        x / x
          = (((∑ p ∈ 𝒬               X, Erdos981.f' ε p : ℕ) : ℝ) -
              ((∑ p ∈ 𝒬               X, min B (Erdos981.f' ε p) : ℕ) : ℝ)) * 𝒥        x / x := by ring
        _ = ((∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) : ℕ) : ℝ) * 𝒥        x / x := by
            rw [hsubR]
    rw [hdiffR, abs_of_nonneg (by positivity)]
  rw [hdist_eq]
  let M_max : ℕ := 𝔄         ((32 / ε) * (X : ℝ) ^ ((9 : ℝ) / 16)) + 1
  have hf'_le : ∀ p ∈ P_odd, Erdos981.f' ε p ≤ M_max := fun p hp => by
    have hp_below := (𝒜.mp                 hp).1
    have hp2 := (𝒜.mp                 hp).2
    exact f'_le_cutoff hε (by omega) (𝒷.mp                   hp_below).2 hp2 (𝒷.mp                   hp_below).1
  have hlc : ((∑ p ∈ P_odd, (Erdos981.f' ε p - min B (Erdos981.f' ε p)) : ℕ) : ℝ) =
      ∑ m ∈ 𝒞          B M_max, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) := by
    rw [layer_cake_nat P_odd (Erdos981.f' ε) B M_max hf'_le, 𝖃           ]
  rw [hlc]
  let M1 : ℕ := 𝔄         ((X : ℝ) ^ ((1 : ℝ) / 20))
  let R1 := (𝒞          B M_max).filter (· ≤ M1)
  let R2 := (𝒞          B M_max).filter (fun m => ¬ m ≤ M1)
  have hsplit_R : ∑ m ∈ 𝒞          B M_max, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ) =
      (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) +
      (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) :=
    (𝓙                                    (𝒞          B M_max) (· ≤ M1) _).symm
  have hR1 := range1_bound (M_max := M_max) hε hCsq_pos hselberg (fun M => htail B M hB_ge_B0)
    hsum_all rfl (by omega) hx_ge65536
  have hR2 := range2_bound hε hCls_pos hls80 (by omega : 1 ≤ B) hx_ge65536
  have herr_small : C_err * (X : ℝ) ^ (-(1 : ℝ) / 8) < δ / 2 := by
    have hX18_gt : 2 * C_err / δ < (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : 2 * C_err / δ + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have hpow : (((2 * C_err / δ + 1) : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 2 * C_err / δ + 1 := by
          rw [← 𝓒                , ← 𝓛             (by positivity)]; norm_num
        rw [← hpow]
        exact 𝓓                 (by positivity) (hx_ge_err.trans hX_ge_x) (by positivity)
      linarith
    have hpos8 : 0 < (X : ℝ) ^ ((1 : ℝ) / 8) := 𝓎                    hX_pos _
    have hinv : (X : ℝ) ^ (-(1 : ℝ) / 8) = 1 / (X : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, ī             hX_pos.le,
        one_div ((X : ℝ) ^ ((1 : ℝ) / 8))]
    rw [hinv, mul_one_div, div_lt_iff₀ hpos8]
    have hmul := (div_lt_iff₀ hδ).mp hX18_gt
    linarith
  have hcomb : (∑ m ∈ 𝒞          B M_max, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) *
        𝒥        x / x =
      (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x +
      (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x := by
    rw [hsplit_R]; ring
  rw [hcomb]
  have hR1' : (∑ m ∈ R1, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x ≤
      δ / 2 + (C_err1 + C_err2 + C_err3) * (X : ℝ) ^ (-(1 : ℝ) / 8) := hR1
  have hR2' : (∑ m ∈ R2, ((P_odd.filter (fun p => m < Erdos981.f' ε p)).card : ℝ)) * 𝒥        x / x ≤
      (C_err4 + C_err5) * (X : ℝ) ^ (-(1 : ℝ) / 8) := hR2
  have hsum_err : (C_err1 + C_err2 + C_err3) * (X : ℝ) ^ (-(1 : ℝ) / 8) +
      (C_err4 + C_err5) * (X : ℝ) ^ (-(1 : ℝ) / 8) = C_err * (X : ℝ) ^ (-(1 : ℝ) / 8) := by
    dsimp [C_err]; ring
  linarith [hR1', hR2', herr_small, hsum_err]

end Erdos981H2

theorem OMA.solution : OMA.R_Erdos981_erdos_981_variants_first_time_R1.H2 :=
  Erdos981H2.H2_proof
