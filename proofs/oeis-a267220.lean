import OMAStatements.S_oeis_a267220
import Mathlib
open ArithmeticFunction renaming sum_eq_iff_sum_mul_moebius_eq → 𝔗,moebius_eq_zero_of_not_squarefree → 𝔘,moebius_apply_prime → 𝔙,isMultiplicative_moebius → 𝔚
open Finset renaming range → 𝒜,Icc → 𝒞,mem_range → 𝒦,mem_Icc → 𝒩,sum_congr → 𝒬,mem_filter → 𝒲,prod_congr → 𝒶,prod_range_succ → 𝒽,mul_sum → 𝒾,sum_insert → 𝓀,mem_finsuppAntidiag → 𝓁,Icc_subset_Icc_right → 𝓅,dvd_sum → 𝓈,prod_range_succ' → 𝓍,prod_mul_distrib → 𝓗,sum_bij → 𝓘,finsuppAntidiag → 𝓙,induction_on → 𝓜,sum_subset → 𝓥,mem_insert_of_mem → 𝓦,sum_union → 𝓨,mem_union → 𝓩,sum_sub_distrib → 𝓬,mem_insert_self → 𝓭,disjoint_filter → 𝓮,mul_prod_erase → 𝓲,prod_product → 𝓴,sum_product → 𝓵,mem_product → 𝓶,sum_filter → 𝓷,sum_attach → 𝓸,mem_insert → 𝓹,decidableDforallFinset → 𝓿,prod_bij → 𝔀,mem_coe → 𝔁,prod_ne_zero_iff → 𝔂,sum_add_distrib → 𝔄,prod_range_add → 𝔇,add_sum_erase → 𝔉,prod_eq_zero → 𝔍,sum_eq_zero → 𝔏,prod_insert → 𝔐,prod_eq_one → 𝔑,sum_image → 𝔓,mem_image → 𝔔,mem_Ico → 𝔖,Ico → 𝔞,sum_range_succ → 𝔩,sum_mul → 𝔪,sum_ite_eq → 𝔫,sum_empty → 𝔬,single_le_sum → 𝔭,prod_subset → 𝔮,prod_singleton → 𝔯,prod_const → 𝔰,mem_of_mem_erase → 𝔱,mem_erase → 𝔲,disjoint_left → 𝔳,card_range → 𝔴
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝒯,antidiagonal → 𝒱
open Function renaming mem_support → 𝓱,comp_apply → 𝔅
open Int renaming cast_natCast → 𝓃,cast_sub → 𝓑,cast_sum → 𝓔,cast_prod → 𝓛,natCast_pow → 𝓠,natCast_dvd → 𝓢,cast_mul → 𝓳,natAbs_ne_zero → 𝓻,toNat_of_nonneg → 𝔒,cast_add → 𝔟,cast → 𝔨
open Nat renaming sub_add_cancel → 𝒢,choose_mul_factorial_mul_factorial → 𝒪,cast_ne_zero → 𝒰,factorial_succ → 𝒳,eq_of_mul_eq_mul_right → 𝒴,coprime_one_left → 𝒵,mul_div_cancel_left → 𝒷,factorial_pos → 𝒸,Coprime → 𝒹,mul_div_cancel' → 𝒻,cast_one → 𝒿,add_one_mul_choose_eq → 𝓂,cast_sub → 𝓆,mul_pos → 𝓇,factorial_ne_zero → 𝓉,cast_mul → 𝓊,mul_dvd_mul_left → 𝓋,prime_two → 𝓌,coprime_comm → 𝓏,dvd_of_mem_divisors → 𝓐,add_sub_cancel → 𝓒,le_of_dvd → 𝓓,mul_dvd_mul_iff_left → 𝓖,cast_add → 𝓚,mem_divisorsAntidiagonal → 𝓣,dvd_add_right → 𝓧,cast_zero → 𝓪,choose_eq_zero_of_lt → 𝓫,dvd_add_left → 𝓯,pos_of_mem_divisors → 𝓰,pos_of_ne_zero → 𝓺,cast_pow → 𝓽,add_sub_of_le → 𝓾,eq_of_mul_eq_mul_left → 𝔃,strong_induction_on → 𝔈,cast_sum → 𝔊,factorization_def → 𝔎,mem_divisors → 𝔛,lt_succ_self → 𝔜,mul_add → 𝔡,dvd_sub → 𝔢
open Polynomial renaming smeval_sub → 𝔤,smeval_natCast → 𝔥,smeval_mul → 𝔦,smeval_X → 𝔧
open Ring renaming choose → 𝒥,choose_natCast → 𝓎,descPochhammer_eq_factorial_smul_choose → 𝔵,choose_succ_succ → 𝔶
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → 𝓼


/-!
# Proof of OEIS A267220

-- Credit: Daniel Whorlow (@draonbioetl)

We prove both supercongruences of Peter Bala for `A(x) = exp(∑_{k>=1} A005259(k) x^k / k)`
and `F(x) = A(x / F(x))` for every integer `m`, prime `p >= 5`, and positive integers `n, r`:
1. `[x^(n p^r)] A(x)^(m n p^r) ≡ [x^(n p^(r-1))] A(x)^(m n p^(r-1)) (mod p^(2r))`
2. `[x^(n p^r)] F(x)^(m n p^r) ≡ [x^(n p^(r-1))] F(x)^(m n p^(r-1)) (mod p^(2r))`

Proof outline:
1. Apéry supercongruences `p^(2s) ∣ A005259(m p^s) - A005259(m p^(s-1))` for odd primes `p`
   and `2^s ∣ A005259(m 2^s) - A005259(m 2^(s-1))` for `p = 2`, yielding via Möbius inversion
   integer Euler exponents `b k` with `p^(v_p(k)) ∣ b k` for every odd prime `p`.
2. Generalized integer-exponent partition sum for `zpowS A (c * N)` and supercongruence
   `p^(2r + v) ∣ partSum c (n p^r) - partSum c (n p^(r-1))` whenever `p^v ∣ c` and `p` is odd.
   Setting `c = m, v = 0` proves Part 1.
3. Strong induction proves `F` and `F⁻¹` have integer coefficients; elementary power-series
   Lagrange inversion proves `[x^N] F(x)^N = A005259(N)` (`m = 1`) and
   `(m - 1) [x^N] F(x)^(m N) = m [x^N] A(x)^((m - 1) N)` (`m != 1`). Applying Step 2 with
   `c = m - 1` and `v = v_p(m - 1)` and canceling `m - 1` proves Part 2.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

namespace OMA_A267220

-- Step 1: p-divisibility in ℚ and elementary product-pairing congruence
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 𝒹           b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, 𝒵                    p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, 𝒵                    p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, 𝒵                    p, by simp⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, 𝒵                    p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, 𝒢                  hle]

private lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

private lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

private lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using 𝓜                   with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [𝓀                 ha]
    exact (h a (𝓭                      a s)).add hp
      (ih fun i hi => h i (𝓦                        hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : 𝒹           d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

private lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : 𝒹           (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using 𝓜                   with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [𝔐                  ha, 𝓀                 ha]
    have hfa : PDiv p k (f a) := hf a (𝓭                      a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (𝓦                        hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
      have hrew : (∏ i ∈ s, (1 + f i)) - 1 =
          ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + ∑ i ∈ s, f i := by ring
      rw [hrew]
      exact (hih.mono (by omega)).add hp (PDiv.sum hp s f hfs)
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * 𝒥           r n = ∏ i ∈ 𝒜            n, (r - (i : ℤ)) := by
  have h1 := 𝔵                                            r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, 𝒽                     , ← ih]
    simp only [𝔦                    , 𝔤                    , 𝔧                  ,
      𝔥                        , pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma ring_choose_succ_mul (r : ℤ) (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * 𝒥           (r + 1) (n + 1) = (r + 1) * 𝒥           r n := by
  have hf0 : (n.factorial : ℤ) ≠ 0 := 𝒰.mpr                (𝓉                     n)
  apply mul_left_cancel₀ hf0
  have h1 := factorial_mul_ring_choose (r + 1) (n + 1)
  have h2 := factorial_mul_ring_choose r n
  rw [𝒳                 , 𝓊           , mul_comm ((n + 1 : ℕ) : ℤ) (n.factorial : ℤ), mul_assoc] at h1
  have hprod : (∏ i ∈ 𝒜            (n + 1), (r + 1 - (i : ℤ))) =
      (r + 1) * ∏ i ∈ 𝒜            n, (r - (i : ℤ)) := by
    rw [𝓍                      ]
    simp only [𝓪            , sub_zero, mul_comm (r + 1)]
    congr 1
    refine 𝒶                 rfl fun i _ => by push_cast; ring
  calc (n.factorial : ℤ) * (((n + 1 : ℕ) : ℤ) * 𝒥           (r + 1) (n + 1))
      = ∏ i ∈ 𝒜            (n + 1), (r + 1 - (i : ℤ)) := h1
    _ = (r + 1) * ∏ i ∈ 𝒜            n, (r - (i : ℤ)) := hprod
    _ = (r + 1) * ((n.factorial : ℤ) * 𝒥           r n) := by rw [← h2]
    _ = (n.factorial : ℤ) * ((r + 1) * 𝒥           r n) := by ring

private lemma ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * 𝒥           (X + (l : ℤ) - 1) l = ∏ t ∈ 𝒜            l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine 𝔀               (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [𝒦               ] at hi ⊢; omega
  · intro a ha b hb hab; rw [𝒦               ] at ha hb; omega
  · intro t ht; rw [𝒦               ] at ht; exact ⟨l - 1 - t, 𝒦.mpr                (by omega), by omega⟩
  · intro i hi; rw [𝒦               ] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [𝓆            (by omega), 𝓆            (by omega), 𝒿           ]
    rw [hcast]; ring

private lemma prod_range_mul_split {R : Type*} [CommSemiring R] (p l : ℕ) (hp : 1 ≤ p) (f : ℕ → R) :
    (∏ t ∈ 𝒜            (p * l), f t) =
      (∏ u ∈ 𝒜            l, f (u * p)) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), f (u * p + j)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show p * (l + 1) = p * l + p by ring, 𝔇                    , ih,
      𝒽                     , 𝒽                     ]
    have hblock : (∏ t ∈ 𝒜            p, f (p * l + t)) =
        f (l * p) * ∏ j ∈ 𝒞          1 (p - 1), f (l * p + j) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hp1]
      rw [𝓍                      ]
      simp only [add_zero]
      rw [mul_comm, mul_comm p l]
      congr 1
      refine 𝔀               (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [𝒦               ] at ht; rw [𝒩             ]; omega
      · intro a _ b _ hab; omega
      · intro j hj; rw [𝒩             ] at hj; exact ⟨j - 1, 𝒦.mpr                (by omega), by omega⟩
      · intro t _; rfl
    rw [hblock]; ring

private lemma ring_choose_mul_p_eq_prod {p : ℕ} (hp : p.Prime) (X : ℤ) (l : ℕ) :
    ((𝒥           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) *
      ∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  have h1 := congrArg (𝔨        (R := ℚ)) (ring_choose_add_sub_one_eq_prod ((p : ℤ) * X) (p * l))
  have h2 := congrArg (𝔨        (R := ℚ)) (ring_choose_add_sub_one_eq_prod X l)
  have hpl_fac : ((p * l).factorial : ℚ) =
      (p : ℚ) ^ l * (l.factorial : ℚ) *
      ∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ) := by
    have hrec : ∀ k : ℕ, k.factorial = ∏ t ∈ 𝒜            k, (t + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [𝒳                 , 𝒽                     , ih, mul_comm]
    have hnat2 : ∀ m : ℕ, (p * m).factorial =
        (∏ u ∈ 𝒜            m, ((u + 1) * p)) *
        (∏ u ∈ 𝒜            m, ∏ j ∈ 𝒞          1 (p - 1), (u * p + j)) := by
      have hshift : ∀ u : ℕ, (∏ t ∈ 𝒜            p, (u * p + t + 1)) =
          ((u + 1) * p) * ∏ j ∈ 𝒞          1 (p - 1), (u * p + j) := by
        intro u
        have hp1 : p = (p - 1) + 1 := (𝒢                  hp.one_le).symm
        conv_lhs => arg 1; rw [hp1]
        rw [𝒽                     ]
        rw [show u * p + (p - 1) + 1 = (u + 1) * p by
          rw [add_assoc, ← hp1]; ring]
        rw [mul_comm]
        congr 1
        refine 𝔀               (fun t _ => t + 1) ?_ ?_ ?_ ?_
        · intro t ht; rw [𝒦               ] at ht; rw [𝒩             ]; omega
        · intro a _ b _ hab; omega
        · intro j hj; rw [𝒩             ] at hj; exact ⟨j - 1, 𝒦.mpr                (by omega), by omega⟩
        · intro t _; omega
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [hrec (p * (m + 1)), show p * (m + 1) = p * m + p by ring, 𝔇                    ,
          ← hrec (p * m), ihm]
        have hstep : (∏ t ∈ 𝒜            p, (p * m + t + 1)) =
            ((m + 1) * p) * ∏ j ∈ 𝒞          1 (p - 1), (m * p + j) := by
          simpa [mul_comm p m] using hshift m
        rw [hstep, 𝒽                     , 𝒽                     ]
        ring
    rw [hnat2 l]
    push_cast
    have hfac_l : (∏ u ∈ 𝒜            l, (((u : ℚ) + 1) * (p : ℚ))) = (p : ℚ) ^ l * (l.factorial : ℚ) := by
      rw [𝓗                      , 𝔰                , 𝔴                , mul_comm]
      congr 1
      clear h1 h2 hrec hnat2
      induction l with
      | zero => simp
      | succ l ih => rw [𝒽                     , ih, 𝒳                 ]; push_cast; ring
    rw [hfac_l]
  have hnum : (∏ t ∈ 𝒜            (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ))) =
      (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) := by
    rw [prod_range_mul_split p l hp.one_le (fun t => (p : ℚ) * (X : ℚ) + (t : ℚ))]
    have h0 : (∏ u ∈ 𝒜            l, ((p : ℚ) * (X : ℚ) + ((u * p : ℕ) : ℚ))) =
        (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) := by
      rw [show (p : ℚ) ^ l = ∏ _u ∈ 𝒜            l, (p : ℚ) by simp, ← 𝓗                      ]
      refine 𝒶                 rfl fun u _ => by push_cast; ring
    rw [h0]
  have h1' : ((p * l).factorial : ℚ) * ((𝒥           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ∏ t ∈ 𝒜            (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ)) := by
    simpa only [𝓳           , 𝓃               , 𝓛            , 𝔟           ] using h1
  have h2' : (l.factorial : ℚ) * ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ∏ t ∈ 𝒜            l, ((X : ℚ) + (t : ℚ)) := by
    simpa only [𝓳           , 𝓃               , 𝓛            , 𝔟           ] using h2
  have hpl0 : ((p * l).factorial : ℚ) ≠ 0 := 𝒰.mpr                (𝓉                     _)
  have hl0 : (l.factorial : ℚ) ≠ 0 := 𝒰.mpr                (𝓉                     _)
  have hp0 : (p : ℚ) ^ l ≠ 0 := pow_ne_zero l (𝒰.mpr                hp.ne_zero)
  have hden0 : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) ≠ 0 := by
    refine 𝔂.mpr                       fun u _ => 𝔂.mpr                       fun j hj => ?_
    rw [𝒩             ] at hj
    exact 𝒰.mpr                (by omega)
  have hrat : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) =
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by
    rw [← 𝓗                      ]
    refine 𝒶                 rfl fun u _ => ?_
    rw [← 𝓗                      ]
    refine 𝒶                 rfl fun j hj => ?_
    rw [𝒩             ] at hj
    have h0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
    field_simp [h0]; ring
  apply mul_left_cancel₀ hpl0
  rw [h1', hnum, hrat, hpl_fac]
  calc (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) *
        ((∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))))
      = (p : ℚ) ^ l * ((l.factorial : ℚ) * ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ)) *
        ((∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)))) := by
          rw [← h2']
    _ = _ := by ring

private lemma sum_inv_block_pdiv {p : ℕ} (hp : p.Prime) (l : ℕ) :
    PDiv p (if p = 2 then 0 else 1)
      ((1 / (l : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  by_cases hl : l = 0
  · subst hl; simp; exact PDiv.zero p _
  have hl0 : (l : ℚ) ≠ 0 := 𝒰.mpr                hl
  have hcop : ∀ u : ℕ, ∀ j ∈ 𝒞          1 (p - 1), 𝒹           (u * p + j) p := by
    intro u j hj
    rw [𝒩             ] at hj
    rw [𝓏               , hp.coprime_iff_not_dvd]
    intro hd
    have hdj : p ∣ j := (𝓧                 (dvd_mul_left p u)).mp hd
    have := 𝓓             (by omega) hdj
    omega
  set S : ℚ := ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)
  have hsym : S = ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
      (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) := by
    simp only [S]
    refine 𝓘              (fun u _ => l - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [𝒦               ] at hu ⊢; omega
    · intro a ha b hb hab; rw [𝒦               ] at ha hb; omega
    · intro u hu; rw [𝒦               ] at hu; exact ⟨l - 1 - u, 𝒦.mpr                (by omega), by omega⟩
    · intro u hu
      rw [𝒦               ] at hu
      refine 𝓘              (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [𝒩             ] at hj ⊢; omega
      · intro a ha b hb hab; rw [𝒩             ] at ha hb; omega
      · intro j hj; rw [𝒩             ] at hj; exact ⟨p - j, 𝒩.mpr              (by omega), by omega⟩
      · intro j hj; rw [𝒩             ] at hj
        rw [show l - 1 - (l - 1 - u) = u by omega, show p - (p - j) = j by omega]
  have h2S : 2 * S = (l : ℚ) * (p : ℚ) *
      ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    calc 2 * S = S + S := by ring
      _ = (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) +
          (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by conv_rhs => rw [← hsym]
      _ = ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            ((1 : ℚ) / ((u * p + j : ℕ) : ℚ) +
             (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ)) := by
            simp only [← 𝔄                     ]
      _ = _ := by
            rw [𝒾             ]
            refine 𝒬                rfl fun u hu => ?_
            rw [𝒾             ]
            refine 𝒬                rfl fun j hj => ?_
            rw [𝒦               ] at hu; rw [𝒩             ] at hj
            have hadd : (u * p + j) + ((l - 1 - u) * p + (p - j)) = l * p := by
              have h1 : (l - 1 - u) * p + u * p + p = l * p := by
                rw [← add_mul, show l - 1 - u + u = l - 1 by omega, ← add_one_mul,
                  𝒢                  (by omega)]
              omega
            have hadd_q : ((u * p + j : ℕ) : ℚ) + (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) = (l : ℚ) * (p : ℚ) := by
              exact_mod_cast hadd
            have ha0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
            have hb0 : (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
            rw [𝓊           ]
            field_simp [ha0, hb0]
            linarith
  have hsum_pdiv : PDiv p 0 (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
      (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ)) := by
    refine PDiv.sum hp _ _ fun u hu => PDiv.sum hp _ _ fun j hj => ?_
    rw [𝒦               ] at hu; rw [𝒩             ] at hj
    have hc1 := hcop u j (𝒩.mpr              hj)
    have hc2 := hcop (l - 1 - u) (p - j) (𝒩.mpr              (by omega))
    simpa using (PDiv.natCast p 1).div_nat_coprime (hc1.mul_left hc2)
  have hrew : (1 / (l : ℚ)) * S =
      ((p : ℚ) / 2) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
        (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ) := by
    field_simp [hl0]
    linarith
  rw [hrew]
  split_ifs with hp2
  · subst hp2
    rw [show ((2 : ℕ) : ℚ) / 2 = 1 by norm_num, one_mul]
    exact hsum_pdiv
  · have h2cop : 𝒹           2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))).symm
    have hp1' : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
    have hp1 : PDiv p 1 ((p : ℚ) / 2) := by
      simpa using hp1'.div_nat_coprime h2cop
    simpa using hp1.mul hsum_pdiv

private lemma ring_choose_mul_p_sub_dvd {p v : ℕ} (hp : p.Prime)
    {X : ℤ} (hX : ((p : ℤ) ^ v) ∣ X) (l : ℕ) :
    ((p : ℤ) ^ ((if p = 2 then 1 else 2) + 2 * v)) ∣
      (𝒥           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) -
       𝒥           (X + (l : ℤ) - 1) l) := by
  by_cases hl : l = 0
  · subst hl; simp
  have hl1 : 1 ≤ l := by omega
  apply PDiv.int_dvd_of_pdiv hp
  rw [𝓑           ]
  rw [ring_choose_mul_p_eq_prod hp X l]
  set I : Finset (ℕ × ℕ) := 𝒜            l ×ˢ 𝒞          1 (p - 1)
  set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
  have hprod_eq : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
    rw [𝓴                  ]
  have hsum_eq : (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
        (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
    rw [𝓵                 ]
  have hf_pdiv : ∀ q ∈ I, PDiv p (v + 1) (f q) := by
    intro q hq
    simp only [I, 𝓶                 , 𝒦               , 𝒩             ] at hq
    have hcop : 𝒹           (q.1 * p + q.2) p := by
      rw [𝓏               , hp.coprime_iff_not_dvd]
      intro hd
      have hdj : p ∣ q.2 := (𝓧                 (dvd_mul_left p q.1)).mp hd
      have := 𝓓             (by omega) hdj
      omega
    have hpX : PDiv p (v + 1) ((p : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [add_comm] using hp1.mul hXv
    exact hpX.div_nat_coprime hcop
  have hquad : PDiv p (2 * (v + 1)) ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) :=
    prod_one_add_sub_linear hp I f hf_pdiv
  have hB : ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      (X : ℚ) / (l : ℚ) * ((𝒥           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by
    have hmul_z : (l : ℤ) * 𝒥           (X + (l : ℤ) - 1) l =
        X * 𝒥           (X + (l : ℤ) - 1) (l - 1) := by
      have hf0 : ((l - 1).factorial : ℤ) ≠ 0 := 𝒰.mpr                (𝓉                     _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod X l
      have hb := ring_choose_add_sub_one_eq_prod (X + 1) (l - 1)
      rw [show (X + 1) + ((l - 1 : ℕ) : ℤ) - 1 = X + (l : ℤ) - 1 by
        rw [𝓆            hl1, 𝒿           ]; ring] at hb
      have hfac : (l.factorial : ℤ) = ((l - 1).factorial : ℤ) * (l : ℤ) := by
        have : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [← 𝒢                  hl1, 𝒳                 ]
          rw [𝒢                  hl1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ 𝒜            l, (X + (t : ℤ))) =
          X * ∏ t ∈ 𝒜            (l - 1), ((X + 1) + (t : ℤ)) := by
        conv_lhs => rw [← 𝒢                  hl1, 𝓍                      ]
        simp only [𝓪            , add_zero, mul_comm X]
        congr 1
        refine 𝒶                 rfl fun t _ => by push_cast; ring
      calc ((l - 1).factorial : ℤ) * ((l : ℤ) * 𝒥           (X + (l : ℤ) - 1) l)
          = (l.factorial : ℤ) * 𝒥           (X + (l : ℤ) - 1) l := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ 𝒜            l, (X + (t : ℤ)) := ha
        _ = X * ∏ t ∈ 𝒜            (l - 1), ((X + 1) + (t : ℤ)) := hprod
        _ = X * (((l - 1).factorial : ℤ) * 𝒥           (X + (l : ℤ) - 1) (l - 1)) := by rw [← hb]
        _ = ((l - 1).factorial : ℤ) * (X * 𝒥           (X + (l : ℤ) - 1) (l - 1)) := by ring
    have hmul_q : (l : ℚ) * ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
        (X : ℚ) * ((𝒥           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    have hl0 : (l : ℚ) ≠ 0 := 𝒰.mpr                hl
    field_simp [hl0]
    linarith
  have hsplit : ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∏ q ∈ I, (1 + f q)) -
        ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
      ((𝒥           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∑ q ∈ I, f q) := by ring
  rw [hprod_eq, hsplit]
  refine PDiv.add hp ?_ ?_
  · have hq := (PDiv.intCast p (𝒥           (X + (l : ℤ) - 1) l)).mul hquad
    rw [zero_add] at hq
    exact hq.mono (by split_ifs <;> omega)
  · rw [← hsum_eq, hB]
    have hrew : (X : ℚ) / (l : ℚ) * ((𝒥           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) *
          (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
        ((𝒥           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) * ((p : ℚ) * (X : ℚ) * (X : ℚ)) *
          ((1 / (l : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
      have hfactor : (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
          ((p : ℚ) * (X : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [𝒾             ]
        refine 𝒬                rfl fun u _ => ?_
        rw [𝒾             ]
        refine 𝒬                rfl fun j _ => by ring
      rw [hfactor]; ring
    rw [hrew]
    have hpXX : PDiv p (1 + 2 * v) ((p : ℚ) * (X : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [two_mul, add_assoc] using (hp1.mul hXv).mul hXv
    have hlin := ((PDiv.intCast p (𝒥           (X + (l : ℤ) - 1) (l - 1))).mul hpXX).mul
      (sum_inv_block_pdiv hp l)
    exact hlin.mono (by split_ifs <;> omega)

-- ============================================================
-- Step 2: Franel number supercongruences `p ^ (2 * s) ∣ franel (m * p ^ s) - franel (m * p ^ (s - 1))`
-- ============================================================



private lemma choose_dvd_of_not_dvd {p s m j : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ j) : p ^ s ∣ (m * p ^ s).choose j := by
  by_cases hj : j = 0
  · subst hj; exact absurd (dvd_zero p) hnd
  by_cases hle : j ≤ m * p ^ s
  · have hmul : m * p ^ s * (m * p ^ s - 1).choose (j - 1) = (m * p ^ s).choose j * j := by
      have h := 𝓂                         (m * p ^ s - 1) (j - 1)
      have hmpos : 1 ≤ m * p ^ s := by omega
      rw [𝒢                  hmpos, 𝒢                  (by omega : 1 ≤ j)] at h
      exact h
    have hdvd : p ^ s ∣ j * (m * p ^ s).choose j := by
      rw [mul_comm, ← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hcop : 𝒹           (p ^ s) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left s
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rw [𝓫                        (by omega)]; exact dvd_zero _


private lemma apery_term_mul_p_sub_dvd {p s m i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣
      ((((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((m * p ^ s + p * i).choose (p * i) : ℤ) ^ 2) -
       (((m * p ^ (s - 1)).choose i : ℤ) ^ 2 * ((m * p ^ (s - 1) + i).choose i : ℤ) ^ 2)) := by
  set M := m * p ^ (s - 1)
  have hMp : m * p ^ s = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, 𝒢                  hs]
  rw [hMp]
  by_cases hi0 : i = 0
  · subst hi0; simp
  by_cases hiM : M < i
  · rw [𝓫                        (Nat.mul_lt_mul_of_pos_left hiM hp.pos),
      𝓫                        hiM]
    simp
  have hi_le : i ≤ M := by omega
  have hM_pos : 1 ≤ M := by omega
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p i
  have hMdvd : p ^ (s - 1) ∣ M := dvd_mul_left _ _
  -- Product identity for A_2 = C(p*M + p*i, p*i) = B_2 * prod (1 + p*M / (u*p + j))
  have hA2_prod : ((p * M + p * i).choose (p * i) : ℚ) =
      ((M + i).choose i : ℚ) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
    have hXp : ((𝒥           ((p : ℤ) * (M : ℤ) + ((p * i : ℕ) : ℤ) - 1) (p * i) : ℤ) : ℚ) =
        ((p * M + p * i - 1).choose (p * i) : ℚ) := by
      have : (p : ℤ) * (M : ℤ) + ((p * i : ℕ) : ℤ) - 1 = ((p * M + p * i - 1 : ℕ) : ℤ) := by
        have hle : 1 ≤ p * M + p * i := by nlinarith [hp.pos, hM_pos]
        rw [𝓆            hle, 𝓚           , 𝓊            p M, 𝒿           ]
      rw [this, 𝓎                  ]; simp
    have hX0 : ((𝒥           ((M : ℤ) + (i : ℤ) - 1) i : ℤ) : ℚ) = ((M + i - 1).choose i : ℚ) := by
      have : (M : ℤ) + (i : ℤ) - 1 = ((M + i - 1 : ℕ) : ℤ) := by
        rw [𝓆            (by omega : 1 ≤ M + i), 𝓚           , 𝒿           ]
      rw [this, 𝓎                  ]; simp
    have hbase := ring_choose_mul_p_eq_prod hp (M : ℤ) i
    rw [hXp, hX0] at hbase
    simp only [𝓃               ] at hbase
    have hrel1 : (M : ℚ) * ((p * M + p * i).choose (p * i) : ℚ) =
        ((M + i : ℕ) : ℚ) * ((p * M + p * i - 1).choose (p * i) : ℚ) := by
      have h1 : (p * M) * (p * M + p * i).choose (p * i) =
          (p * M + p * i) * (p * M + p * i - 1).choose (p * i) := by
        have hpM_pos : 1 ≤ p * M := 𝓇           hp.pos hM_pos
        have ha := 𝒪                                      (show p * i ≤ p * M + p * i by omega)
        have hb := 𝒪                                      (show p * i ≤ p * M + p * i - 1 by omega)
        have hsub : p * M + p * i - 1 - p * i + 1 = p * M := by omega
        have hf1 : (p * M).factorial = (p * M) * (p * M + p * i - 1 - p * i).factorial := by
          conv_lhs => rw [← hsub, 𝒳                 ]
          rw [hsub]
        have hf2 : (p * M + p * i).factorial = (p * M + p * i) * (p * M + p * i - 1).factorial := by
          conv_lhs => rw [← 𝒢                  (by omega : 1 ≤ p * M + p * i), 𝒳                 ]
          rw [𝒢                  (by omega : 1 ≤ p * M + p * i)]
        apply 𝒴                          (𝓇           (𝒸                 (p * i))
          (𝒸                 (p * M + p * i - 1 - p * i)))
        calc p * M * (p * M + p * i).choose (p * i) *
              ((p * i).factorial * (p * M + p * i - 1 - p * i).factorial)
            = (p * M + p * i).choose (p * i) * (p * i).factorial *
              (p * M * (p * M + p * i - 1 - p * i).factorial) := by ring
          _ = (p * M + p * i).choose (p * i) * (p * i).factorial * (p * M).factorial := by rw [hf1]
          _ = (p * M + p * i).choose (p * i) * (p * i).factorial * (p * M + p * i - p * i).factorial := by
                rw [𝓒                 ]
          _ = (p * M + p * i).factorial := ha
          _ = (p * M + p * i) * (p * M + p * i - 1).factorial := hf2
          _ = (p * M + p * i) * ((p * M + p * i - 1).choose (p * i) * (p * i).factorial *
                (p * M + p * i - 1 - p * i).factorial) := by rw [hb]
          _ = _ := by ring
      have h1q : ((p * M : ℕ) : ℚ) * ((p * M + p * i).choose (p * i) : ℚ) =
          ((p * (M + i) : ℕ) : ℚ) * ((p * M + p * i - 1).choose (p * i) : ℚ) := by
        rw [show p * (M + i) = p * M + p * i by ring]
        exact_mod_cast h1
      push_cast at h1q
      have hp0 : (p : ℚ) ≠ 0 := 𝒰.mpr                hp.ne_zero
      apply mul_left_cancel₀ hp0
      push_cast
      linarith
    have hrel2 : (M : ℚ) * ((M + i).choose i : ℚ) = ((M + i : ℕ) : ℚ) * ((M + i - 1).choose i : ℚ) := by
      have h1 : M * (M + i).choose i = (M + i) * (M + i - 1).choose i := by
        have ha := 𝒪                                      (show i ≤ M + i by omega)
        have hb := 𝒪                                      (show i ≤ M + i - 1 by omega)
        have hsub : M + i - 1 - i + 1 = M := by omega
        have hf1 : M.factorial = M * (M + i - 1 - i).factorial := by
          conv_lhs => rw [← hsub, 𝒳                 ]
          rw [hsub]
        have hf2 : (M + i).factorial = (M + i) * (M + i - 1).factorial := by
          conv_lhs => rw [← 𝒢                  (by omega : 1 ≤ M + i), 𝒳                 ]
          rw [𝒢                  (by omega : 1 ≤ M + i)]
        apply 𝒴                          (𝓇           (𝒸                 i)
          (𝒸                 (M + i - 1 - i)))
        calc M * (M + i).choose i * (i.factorial * (M + i - 1 - i).factorial)
            = (M + i).choose i * i.factorial * (M * (M + i - 1 - i).factorial) := by ring
          _ = (M + i).choose i * i.factorial * M.factorial := by rw [hf1]
          _ = (M + i).choose i * i.factorial * (M + i - i).factorial := by rw [𝓒                 ]
          _ = (M + i).factorial := ha
          _ = (M + i) * (M + i - 1).factorial := hf2
          _ = (M + i) * ((M + i - 1).choose i * i.factorial * (M + i - 1 - i).factorial) := by rw [hb]
          _ = _ := by ring
      exact_mod_cast h1
    have hM0 : (M : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
    apply mul_left_cancel₀ hM0
    calc (M : ℚ) * ((p * M + p * i).choose (p * i) : ℚ)
        = ((M + i : ℕ) : ℚ) * ((p * M + p * i - 1).choose (p * i) : ℚ) := hrel1
      _ = ((M + i : ℕ) : ℚ) * (((M + i - 1).choose i : ℚ) *
            ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
              (1 + (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ))) := by rw [hbase]
      _ = (((M + i : ℕ) : ℚ) * ((M + i - 1).choose i : ℚ)) *
            ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
              (1 + (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ)) := by ring
      _ = ((M : ℚ) * ((M + i).choose i : ℚ)) *
            ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
              (1 + (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ)) := by rw [← hrel2]
      _ = _ := by ring
  -- Now prove p^(if e >= s - 1 then 2 * s else s + e + 1) | A2 - B2
  have hD2_dvd : ((p : ℤ) ^ (if e ≥ s - 1 then 2 * s else s + e + 1)) ∣
      (((p * M + p * i).choose (p * i) : ℤ) - ((M + i).choose i : ℤ)) := by
    apply PDiv.int_dvd_of_pdiv hp
    push_cast
    rw [hA2_prod]
    set I : Finset (ℕ × ℕ) := 𝒜            i ×ˢ 𝒞          1 (p - 1)
    set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (M : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
    have hprod_eq : (∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
          (1 + (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
      rw [𝓴                  ]
    have hsum_eq : (∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1),
          (p : ℚ) * (M : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
      rw [𝓵                 ]
    have hf_pdiv : ∀ q ∈ I, PDiv p s (f q) := by
      intro q hq
      simp only [I, 𝓶                 , 𝒦               , 𝒩             ] at hq
      have hcop : 𝒹           (q.1 * p + q.2) p := by
        rw [𝓏               , hp.coprime_iff_not_dvd]
        intro hd
        have := 𝓓             (by omega) ((𝓧                 (dvd_mul_left p q.1)).mp hd)
        omega
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
      have hM1 : PDiv p (s - 1) (M : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hMdvd)
      have hpM : PDiv p s ((p : ℚ) * (M : ℚ)) := by
        have := hp1.mul hM1
        rwa [show 1 + (s - 1) = s by omega] at this
      exact hpM.div_nat_coprime hcop
    have hquad := prod_one_add_sub_linear hp I f hf_pdiv
    have hsplit : ((M + i).choose i : ℚ) * (∏ q ∈ I, (1 + f q)) - ((M + i).choose i : ℚ) =
        ((M + i).choose i : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
        ((M + i).choose i : ℚ) * (∑ q ∈ I, f q) := by ring
    rw [hprod_eq, hsplit]
    refine PDiv.add hp ?_ ?_
    · have hq := (PDiv.natCast p ((M + i).choose i)).mul hquad
      rw [zero_add] at hq
      exact hq.mono (by split_ifs <;> omega)
    · have hmul_i : (i : ℚ) * ((M + i).choose i : ℚ) =
          ((M + i : ℕ) : ℚ) * ((M + i - 1).choose (i - 1) : ℚ) := by
        have h := 𝓂                         (M + i - 1) (i - 1)
        rw [𝒢                  (by omega : 1 ≤ M + i), 𝒢                  (by omega : 1 ≤ i)] at h
        have hq : ((M + i : ℕ) : ℚ) * ((M + i - 1).choose (i - 1) : ℚ) =
            ((M + i).choose i : ℚ) * (i : ℚ) := by exact_mod_cast h
        linarith
      have hi0' : (i : ℚ) ≠ 0 := 𝒰.mpr                hi0
      have hfactor : ∑ q ∈ I, f q = ((p : ℚ) * (M : ℚ)) *
          ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [← hsum_eq, 𝒾             ]
        refine 𝒬                rfl fun u _ => ?_
        rw [𝒾             ]
        refine 𝒬                rfl fun j _ => by ring
      have hlin_rew : ((M + i).choose i : ℚ) * (∑ q ∈ I, f q) =
          ((M + i - 1).choose (i - 1) : ℚ) * ((p : ℚ) * (M : ℚ) * ((M + i : ℕ) : ℚ)) *
            ((1 / (i : ℚ)) * ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1),
              (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
        rw [hfactor]
        have hdiv : ((M + i).choose i : ℚ) =
            ((M + i : ℕ) : ℚ) * ((M + i - 1).choose (i - 1) : ℚ) / (i : ℚ) := by
          rw [eq_div_iff hi0', mul_comm, hmul_i]
        rw [hdiv]; ring
      rw [hlin_rew]
      have hMi_dvd : p ^ (min (s - 1) e) ∣ (M + i) :=
        dvd_add (dvd_trans (pow_dvd_pow p (min_le_left _ _)) hMdvd)
          (dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd)
      have hpMMi : PDiv p (s + min (s - 1) e) ((p : ℚ) * (M : ℚ) * ((M + i : ℕ) : ℚ)) := by
        have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
        have hM1 : PDiv p (s - 1) (M : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hMdvd)
        have hMi1 : PDiv p (min (s - 1) e) ((M + i : ℕ) : ℚ) :=
          PDiv.intCast_pow_dvd (by exact_mod_cast hMi_dvd)
        have h12 := (hp1.mul hM1).mul hMi1
        rwa [show 1 + (s - 1) + min (s - 1) e = s + min (s - 1) e by omega] at h12
      have hS := sum_inv_block_pdiv hp i
      rw [if_neg hp2] at hS
      have hlin := ((PDiv.natCast p ((M + i - 1).choose (i - 1))).mul hpMMi).mul hS
      exact hlin.mono (by split_ifs <;> omega)
  -- Now handle i = M vs i < M
  by_cases hiEq : i = M
  · subst hiEq
    simp only [Nat.choose_self, 𝒿           , one_pow, one_mul]
    have hfac : ((p * M + p * M).choose (p * M) : ℤ) ^ 2 - ((M + M).choose M : ℤ) ^ 2 =
        (((p * M + p * M).choose (p * M) : ℤ) - ((M + M).choose M : ℤ)) *
        (((p * M + p * M).choose (p * M) : ℤ) + ((M + M).choose M : ℤ)) := by ring
    rw [hfac]
    have he_ge : e ≥ s - 1 := (padicValNat_dvd_iff_le (by omega : M ≠ 0)).mp hMdvd
    rw [if_pos he_ge] at hD2_dvd
    exact dvd_mul_of_dvd_left hD2_dvd _
  -- Case 1 <= i < M: prove B_1 divisibility and A_1 - B_1 divisibility!
  have hXpos : 1 ≤ M - i := by omega
  set X : ℕ := M - i
  have hM_eq : M = X + i := by omega
  have hB1_dvd : p ^ ((s - 1) - e) ∣ M.choose i := by
    have hmul : M * (M - 1).choose (i - 1) = M.choose i * i := by
      have h := 𝓂                         (M - 1) (i - 1)
      rw [𝒢                  hM_pos, 𝒢                  (by omega : 1 ≤ i)] at h
      exact h
    have hi_eq : i = p ^ e * (i / p ^ e) := (𝒻                   pow_padicValNat_dvd).symm
    have hcop : 𝒹           (p ^ ((s - 1) - e)) (i / p ^ e) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
      intro hd
      have hd1 : p ^ (e + 1) ∣ i := by
        rw [pow_succ, hi_eq]; exact 𝓋                    (p ^ e) hd
      have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1
      omega
    by_cases hse : e ≤ s - 1
    · have hd1 : p ^ (s - 1) ∣ M.choose i * (p ^ e * (i / p ^ e)) := by
        rw [← hi_eq, ← hmul]; exact dvd_mul_of_dvd_left hMdvd _
      have hd2 : p ^ ((s - 1) - e) ∣ M.choose i * (i / p ^ e) := by
        have hsplit : p ^ (s - 1) = p ^ e * p ^ ((s - 1) - e) := by
          rw [← pow_add, 𝓾                 hse]
        rw [hsplit, mul_left_comm] at hd1
        exact (𝓖                        (pow_pos hp.pos e)).mp hd1
      exact hcop.dvd_of_dvd_mul_right hd2
    · rw [show (s - 1) - e = 0 by omega, pow_zero]; exact one_dvd _
  have hX_dvd : p ^ (min (s - 1) e) ∣ X := by
    have hi_d : p ^ (min (s - 1) e) ∣ i := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
    have hM_d : p ^ (min (s - 1) e) ∣ M := dvd_trans (pow_dvd_pow p (min_le_left _ _)) hMdvd
    exact (Nat.dvd_sub_iff_left hi_le hi_d).mpr hM_d
  have hA1_prod : ((p * M).choose (p * i) : ℚ) =
      (M.choose i : ℚ) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
    have hXp : ((𝒥           ((p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1) (p * i) : ℤ) : ℚ) =
        ((p * M - 1).choose (p * i) : ℚ) := by
      have : (p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1 = ((p * M - 1 : ℕ) : ℤ) := by
        have hle : 1 ≤ p * M := 𝓇           hp.pos hM_pos
        rw [𝓆            hle, 𝓊           , 𝒿           , hM_eq]; push_cast; ring
      rw [this, 𝓎                  ]; simp
    have hX0 : ((𝒥           ((X : ℤ) + (i : ℤ) - 1) i : ℤ) : ℚ) = ((M - 1).choose i : ℚ) := by
      have : (X : ℤ) + (i : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by
        rw [𝓆            hM_pos, 𝒿           , hM_eq]; push_cast; ring
      rw [this, 𝓎                  ]; simp
    have hbase := ring_choose_mul_p_eq_prod hp (X : ℤ) i
    rw [hXp, hX0] at hbase
    simp only [𝓃               ] at hbase
    have hrel1 : ((p * M).choose (p * i) : ℚ) * (X : ℚ) = (M : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by
      have h1 : (p * M - p * i) * (p * M).choose (p * i) = p * M * (p * M - 1).choose (p * i) := by
        have hpi_le : p * i + p ≤ p * M := by
          have : i + 1 ≤ M := by omega
          calc p * i + p = p * (i + 1) := by ring
            _ ≤ p * M := Nat.mul_le_mul_left p this
        have hp1 : 1 ≤ p := hp.one_le
        have ha := 𝒪                                      (show p * i ≤ p * M by omega)
        have hb := 𝒪                                      (show p * i ≤ p * M - 1 by omega)
        have hsub1 : p * M - 1 - p * i + 1 = p * M - p * i := by omega
        have hf1 : (p * M - p * i).factorial = (p * M - p * i) * (p * M - 1 - p * i).factorial := by
          conv_lhs => rw [← hsub1, 𝒳                 ]
          rw [hsub1]
        have hf2 : (p * M).factorial = (p * M) * (p * M - 1).factorial := by
          have hle : 1 ≤ p * M := 𝓇           hp.pos hM_pos
          conv_lhs => rw [← 𝒢                  hle, 𝒳                 ]
          rw [𝒢                  hle]
        apply 𝒴                          (𝓇           (𝒸                 (p * i))
          (𝒸                 (p * M - 1 - p * i)))
        calc (p * M - p * i) * (p * M).choose (p * i) * ((p * i).factorial * (p * M - 1 - p * i).factorial)
            = (p * M).choose (p * i) * (p * i).factorial * ((p * M - p * i) * (p * M - 1 - p * i).factorial) := by ring
          _ = (p * M).choose (p * i) * (p * i).factorial * (p * M - p * i).factorial := by rw [hf1]
          _ = (p * M).factorial := ha
          _ = p * M * (p * M - 1).factorial := hf2
          _ = p * M * ((p * M - 1).choose (p * i) * (p * i).factorial * (p * M - 1 - p * i).factorial) := by rw [hb]
          _ = _ := by ring
      have h1q : ((p * M - p * i : ℕ) : ℚ) * ((p * M).choose (p * i) : ℚ) =
          ((p * M : ℕ) : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by exact_mod_cast h1
      rw [show p * M - p * i = p * X by rw [hM_eq, mul_add]; omega] at h1q
      push_cast at h1q
      have hp0 : (p : ℚ) ≠ 0 := 𝒰.mpr                hp.ne_zero
      apply mul_left_cancel₀ hp0
      linarith
    have hrel2 : (M.choose i : ℚ) * (X : ℚ) = (M : ℚ) * ((M - 1).choose i : ℚ) := by
      have h1 : X * M.choose i = M * (M - 1).choose i := by
        have ha := 𝒪                                      hi_le
        have hb := 𝒪                                      (show i ≤ M - 1 by omega)
        have hf1 : X.factorial = X * (M - 1 - i).factorial := by
          have : M - 1 - i + 1 = X := by omega
          conv_lhs => rw [← this, 𝒳                 ]
          rw [this]
        have hf2 : M.factorial = M * (M - 1).factorial := by
          conv_lhs => rw [← 𝒢                  hM_pos, 𝒳                 ]
          rw [𝒢                  hM_pos]
        apply 𝒴                          (𝓇           (𝒸                 i) (𝒸                 (M - 1 - i)))
        calc X * M.choose i * (i.factorial * (M - 1 - i).factorial)
            = M.choose i * i.factorial * (X * (M - 1 - i).factorial) := by ring
          _ = M.choose i * i.factorial * (M - i).factorial := by rw [hf1]
          _ = M.factorial := ha
          _ = M * (M - 1).factorial := hf2
          _ = M * ((M - 1).choose i * i.factorial * (M - 1 - i).factorial) := by rw [hb]
          _ = _ := by ring
      exact_mod_cast (show M.choose i * X = M * (M - 1).choose i by linarith)
    have hX0' : (X : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
    apply mul_right_cancel₀ hX0'
    calc ((p * M).choose (p * i) : ℚ) * (X : ℚ)
        = (M : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := hrel1
      _ = (M : ℚ) * (((M - 1).choose i : ℚ) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by rw [hbase]
      _ = ((M : ℚ) * ((M - 1).choose i : ℚ)) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by ring
      _ = (M.choose i : ℚ) * (X : ℚ) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
            (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by rw [← hrel2]
      _ = _ := by ring
  have hD1_dvd : ((p : ℤ) ^ (if e ≥ s - 1 then 2 * s else s + e + 1)) ∣
      (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) := by
    apply PDiv.int_dvd_of_pdiv hp
    push_cast
    rw [hA1_prod]
    set I : Finset (ℕ × ℕ) := 𝒜            i ×ˢ 𝒞          1 (p - 1)
    set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
    set vX := min (s - 1) e
    have hprod_eq : (∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
          (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
      rw [𝓴                  ]
    have hsum_eq : (∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1),
          (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
      rw [𝓵                 ]
    have hf_pdiv : ∀ q ∈ I, PDiv p (vX + 1) (f q) := by
      intro q hq
      simp only [I, 𝓶                 , 𝒦               , 𝒩             ] at hq
      have hcop : 𝒹           (q.1 * p + q.2) p := by
        rw [𝓏               , hp.coprime_iff_not_dvd]
        intro hd
        have := 𝓓             (by omega) ((𝓧                 (dvd_mul_left p q.1)).mp hd)
        omega
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
      have hXv : PDiv p vX (X : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hX_dvd)
      exact (by simpa [add_comm] using hp1.mul hXv : PDiv p (vX + 1) ((p : ℚ) * (X : ℚ))).div_nat_coprime hcop
    have hquad := prod_one_add_sub_linear hp I f hf_pdiv
    have hsplit : (M.choose i : ℚ) * (∏ q ∈ I, (1 + f q)) - (M.choose i : ℚ) =
        (M.choose i : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
        (M.choose i : ℚ) * (∑ q ∈ I, f q) := by ring
    rw [hprod_eq, hsplit]
    have hB_pdiv : PDiv p ((s - 1) - e) (M.choose i : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hB1_dvd)
    refine PDiv.add hp ?_ ?_
    · have hq := hB_pdiv.mul hquad
      exact hq.mono (by split_ifs <;> (simp only [vX]; omega))
    · have hmul : (i : ℚ) * (M.choose i : ℚ) = (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) := by
        have h := 𝓂                         (M - 1) (i - 1)
        rw [𝒢                  hM_pos, 𝒢                  (by omega : 1 ≤ i)] at h
        have hq : (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) = (M.choose i : ℚ) * (i : ℚ) := by exact_mod_cast h
        linarith
      have hi0' : (i : ℚ) ≠ 0 := 𝒰.mpr                hi0
      have hfactor : ∑ q ∈ I, f q = ((p : ℚ) * (X : ℚ)) *
          ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [← hsum_eq, 𝒾             ]
        refine 𝒬                rfl fun u _ => ?_
        rw [𝒾             ]
        refine 𝒬                rfl fun j _ => by ring
      have hlin_rew : (M.choose i : ℚ) * (∑ q ∈ I, f q) =
          ((M - 1).choose (i - 1) : ℚ) * ((p : ℚ) * (M : ℚ) * (X : ℚ)) *
            ((1 / (i : ℚ)) * ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
        rw [hfactor]
        have hM_div : (M.choose i : ℚ) = (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) / (i : ℚ) := by
          rw [eq_div_iff hi0', mul_comm, hmul]
        rw [hM_div]; ring
      rw [hlin_rew]
      have hpMX : PDiv p (1 + (s - 1) + vX) ((p : ℚ) * (M : ℚ) * (X : ℚ)) := by
        have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒵                    p, by simp⟩
        have hM1 : PDiv p (s - 1) (M : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hMdvd)
        have hX1 : PDiv p vX (X : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hX_dvd)
        simpa [add_assoc] using (hp1.mul hM1).mul hX1
      have hS := sum_inv_block_pdiv hp i
      rw [if_neg hp2] at hS
      have hlin := ((PDiv.natCast p ((M - 1).choose (i - 1))).mul hpMX).mul hS
      exact hlin.mono (by split_ifs <;> (simp only [vX]; omega))
  -- Combine A_1^2 * A_2^2 - B_1^2 * B_2^2
  have hsplit_sq :
      (((p * M).choose (p * i) : ℤ) ^ 2 * ((p * M + p * i).choose (p * i) : ℤ) ^ 2) -
      ((M.choose i : ℤ) ^ 2 * ((M + i).choose i : ℤ) ^ 2) =
      (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) *
        (((p * M).choose (p * i) : ℤ) + (M.choose i : ℤ)) *
        ((p * M + p * i).choose (p * i) : ℤ) ^ 2 +
      (M.choose i : ℤ) ^ 2 *
        ((((p * M + p * i).choose (p * i) : ℤ) - ((M + i).choose i : ℤ)) *
         (((p * M + p * i).choose (p * i) : ℤ) + ((M + i).choose i : ℤ))) := by ring
  rw [hsplit_sq]
  by_cases he : e ≥ s - 1
  · rw [if_pos he] at hD1_dvd hD2_dvd
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD1_dvd _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD2_dvd _) _)
  · rw [if_neg he] at hD1_dvd hD2_dvd
    have hB1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_dvd
    have hA1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ ((p * M).choose (p * i) : ℤ) := by
      have hsub : ((p : ℤ) ^ ((s - 1) - e)) ∣ (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hD1_dvd
      simpa using dvd_add hsub hB1_z
    refine dvd_add ?_ ?_
    · have h1 := mul_dvd_mul hD1_dvd (dvd_add hA1_z hB1_z)
      rw [← pow_add] at h1
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h1) _
    · have hB1_sq : ((p : ℤ) ^ (2 * ((s - 1) - e))) ∣ (M.choose i : ℤ) ^ 2 := by
        rw [two_mul, pow_add, sq]; exact mul_dvd_mul hB1_z hB1_z
      have h2 := mul_dvd_mul hB1_sq
        (dvd_mul_of_dvd_left hD2_dvd (((p * M + p * i).choose (p * i) : ℤ) + ((M + i).choose i : ℤ)))
      rw [← pow_add] at h2
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h2


private lemma choose_mul_two_sub_dvd_of_dvd {v A B : ℕ} (hAB : B ≤ A) (hv : 2 ^ v ∣ (A - B)) :
    ((2 : ℤ) ^ (v + 1)) ∣ (((2 * A).choose (2 * B) : ℤ) - (A.choose B : ℤ)) := by
  by_cases hB0 : B = 0
  · subst hB0; simp
  by_cases hABeq : A = B
  · subst hABeq; simp
  set X : ℕ := A - B
  have hXpos : 1 ≤ X := by omega
  have hAeq : A = X + B := by omega
  rw [hAeq]
  have h2X : 2 * (X + B) = 2 * X + 2 * B := by ring
  rw [h2X]
  apply PDiv.int_dvd_of_pdiv 𝓌            
  have hprod : ((2 * X + 2 * B).choose (2 * B) : ℚ) =
      ((X + B).choose B : ℚ) * ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    have hXp : ((𝒥           ((2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1) (2 * B) : ℤ) : ℚ) =
        ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have : (2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1 = ((2 * X + 2 * B - 1 : ℕ) : ℤ) := by
        rw [𝓆            (by omega : 1 ≤ 2 * X + 2 * B), 𝓚           , 𝓊            2 X, 𝒿           ]
        simp
      rw [this, 𝓎                  ]; simp
    have hX0 : ((𝒥           ((X : ℤ) + (B : ℤ) - 1) B : ℤ) : ℚ) = ((X + B - 1).choose B : ℚ) := by
      have : (X : ℤ) + (B : ℤ) - 1 = ((X + B - 1 : ℕ) : ℤ) := by
        rw [𝓆            (by omega : 1 ≤ X + B), 𝓚           , 𝒿           ]
      rw [this, 𝓎                  ]; simp
    have hbase := ring_choose_mul_p_eq_prod 𝓌             (X : ℤ) B
    simp only [Nat.cast_ofNat] at hbase
    rw [hXp, hX0] at hbase
    simp only [𝓃               ] at hbase
    have hIcc : 𝒞          1 (2 - 1) = {1} := by decide
    simp only [hIcc, 𝔯                    ] at hbase
    have hrel1 : (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
        ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have h1 : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
          (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) := by
        have ha := 𝒪                                      (show 2 * B ≤ 2 * X + 2 * B by omega)
        have hb := 𝒪                                      (show 2 * B ≤ 2 * X + 2 * B - 1 by omega)
        have hsub : 2 * X + 2 * B - 1 - 2 * B + 1 = 2 * X := by omega
        have hf1 : (2 * X).factorial = (2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial := by
          conv_lhs => rw [← hsub, 𝒳                 ]
          rw [hsub]
        have hf2 : (2 * X + 2 * B).factorial = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := by
          conv_lhs => rw [← 𝒢                  (by omega : 1 ≤ 2 * X + 2 * B), 𝒳                 ]
          rw [𝒢                  (by omega : 1 ≤ 2 * X + 2 * B)]
        apply 𝒴                          (𝓇           (𝒸                 (2 * B))
          (𝒸                 (2 * X + 2 * B - 1 - 2 * B)))
        calc 2 * X * (2 * X + 2 * B).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial)
            = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * ((2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
          _ = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * (2 * X).factorial := by rw [← hf1]
          _ = (2 * X + 2 * B).factorial := by simpa [𝓒                 ] using ha
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := hf2
          _ = (2 * X + 2 * B) * ((2 * X + 2 * B - 1).choose (2 * B) * (2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by rw [hb]
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
      have hq : (2 : ℚ) * (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
          (2 : ℚ) * ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
        have h1' : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
            (2 * (X + B)) * (2 * X + 2 * B - 1).choose (2 * B) := by
          simpa [𝔡          ] using h1
        have hcast := congrArg (fun n : ℕ => (n : ℚ)) h1'
        simpa [𝓊           , mul_assoc] using hcast
      linarith
    have hrel2 : (X : ℚ) * ((X + B).choose B : ℚ) = ((X + B : ℕ) : ℚ) * ((X + B - 1).choose B : ℚ) := by
      have h1 : X * (X + B).choose B = (X + B) * (X + B - 1).choose B := by
        have ha := 𝒪                                      (show B ≤ X + B by omega)
        have hb := 𝒪                                      (show B ≤ X + B - 1 by omega)
        have hsub : X + B - 1 - B + 1 = X := by omega
        have hf1 : X.factorial = X * (X + B - 1 - B).factorial := by
          conv_lhs => rw [← hsub, 𝒳                 ]
          rw [hsub]
        have hf2 : (X + B).factorial = (X + B) * (X + B - 1).factorial := by
          conv_lhs => rw [← 𝒢                  (by omega : 1 ≤ X + B), 𝒳                 ]
          rw [𝒢                  (by omega : 1 ≤ X + B)]
        apply 𝒴                          (𝓇           (𝒸                 B)
          (𝒸                 (X + B - 1 - B)))
        calc X * (X + B).choose B * (B.factorial * (X + B - 1 - B).factorial)
            = (X + B).choose B * B.factorial * (X * (X + B - 1 - B).factorial) := by ring
          _ = (X + B).choose B * B.factorial * X.factorial := by rw [← hf1]
          _ = (X + B).factorial := by simpa [𝓒                 ] using ha
          _ = (X + B) * (X + B - 1).factorial := hf2
          _ = (X + B) * ((X + B - 1).choose B * B.factorial * (X + B - 1 - B).factorial) := by rw [hb]
          _ = (X + B) * (X + B - 1).choose B * (B.factorial * (X + B - 1 - B).factorial) := by ring
      exact_mod_cast h1
    have hX0' : (X : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
    apply mul_left_cancel₀ hX0'
    calc (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ)
        = ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := hrel1
      _ = ((X + B : ℕ) : ℚ) * (((X + B - 1).choose B : ℚ) *
            ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) := by rw [hbase]
      _ = (((X + B : ℕ) : ℚ) * ((X + B - 1).choose B : ℚ)) *
            ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by ring
      _ = ((X : ℚ) * ((X + B).choose B : ℚ)) *
            ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by rw [← hrel2]
      _ = (X : ℚ) * (((X + B).choose B : ℚ) *
            ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) := by ring
  have hcast : (((((2 * X + 2 * B).choose (2 * B) : ℤ) - ((X + B).choose B : ℤ) : ℤ)) : ℚ) =
      ((X + B).choose B : ℚ) *
        ((∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1) := by
    rw [𝓑           , 𝓃               , 𝓃               , hprod]; ring
  rw [hcast]
  have hf : ∀ u ∈ 𝒜            B, PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    intro u _
    have h2X_dvd : ((2 : ℤ) ^ (v + 1)) ∣ (2 * (X : ℤ)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (by exact_mod_cast hv)
    have hnum : PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ)) := by
      have := PDiv.intCast_pow_dvd h2X_dvd
      simpa using this
    have hcop : 𝒹           (u * 2 + 1) 2 := by
      rw [𝓏               , 𝓌.coprime_iff_not_dvd            ]; omega
    exact hnum.div_nat_coprime hcop
  have hlin := prod_one_add_sub_linear 𝓌             (𝒜            B)
    (fun u => (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) hf
  have hsub1 : PDiv 2 (v + 1) ((∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1) := by
    have hrew : (∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 =
        ((∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 -
          ∑ u ∈ 𝒜            B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) +
        ∑ u ∈ 𝒜            B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ) := by ring
    rw [hrew]
    exact (hlin.mono (by omega)).add 𝓌             (PDiv.sum 𝓌             _ _ hf)
  simpa using (PDiv.natCast 2 ((X + B).choose B)).mul hsub1


private def A5259 (k : ℕ) : ℕ :=
  ∑ j ∈ 𝒜            (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2

private lemma A5259_cast_eq (k : ℕ) : (A5259 k : ℚ) = OMA.S_oeis_a267220.apery k := by
  simp only [A5259, OMA.S_oeis_a267220.apery, 𝔊           , 𝓊           , 𝓽           ]

private lemma A5259_supercong_odd {p s m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣ ((A5259 (m * p ^ s) : ℤ) - (A5259 (m * p ^ (s - 1)) : ℤ)) := by
  simp only [A5259, 𝔊           , 𝓊           , 𝓽           ]
  have hsplit : 𝒜            (m * p ^ s + 1) =
      (𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j) ∪
      (𝒜            (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j) := by
    ext j; simp only [𝓩               , 𝒲                ]; tauto
  have hdisj : Disjoint ((𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j))
      ((𝒜            (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j)) :=
    𝓮.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplit, 𝓨                hdisj]
  have hdiv_sum : (∑ j ∈ (𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j),
        (((m * p ^ s).choose j : ℤ) ^ 2 * ((m * p ^ s + j).choose j : ℤ) ^ 2)) =
      ∑ i ∈ 𝒜            (m * p ^ (s - 1) + 1),
        (((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((m * p ^ s + p * i).choose (p * i) : ℤ) ^ 2) := by
    have hMp : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_comm p, mul_assoc, ← pow_succ, 𝒢                  hs]
    refine 𝓘              (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝒲                , 𝒦               ] at hj
      rw [𝒦               ]
      rcases hj.2 with ⟨i, rfl⟩
      rw [𝒷                       i hp.pos]
      nlinarith [hp.pos]
    · intro a ha b hb hab; rw [𝒲                ] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩
      rw [𝒷                       _ hp.pos, 𝒷                       _ hp.pos] at hab
      rw [hab]
    · intro i hi; rw [𝒦               ] at hi
      refine ⟨p * i, 𝒲.mpr                 ⟨𝒦.mpr                ?_, dvd_mul_right p i⟩,
        𝒷                       i hp.pos⟩
      nlinarith [hp.pos]
    · intro j hj; rw [𝒲                ] at hj
      rcases hj.2 with ⟨i, rfl⟩
      rw [𝒷                       i hp.pos]
  rw [hdiv_sum, add_sub_right_comm, ← 𝓬                     ]
  refine dvd_add ?_ ?_
  · refine 𝓈              fun i _ => apery_term_mul_p_sub_dvd hp hp2 hs
  · refine 𝓈              fun j hj => ?_
    rw [𝒲                ] at hj
    have hd : ((p : ℤ) ^ s) ∣ ((m * p ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((p : ℤ) ^ (2 * s)) ∣ ((m * p ^ s).choose j : ℤ) ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hd hd
    exact dvd_mul_of_dvd_left hd2 _

private lemma A5259_supercong_two {s m : ℕ} (hs : 1 ≤ s) :
    ((2 : ℤ) ^ s) ∣ ((A5259 (m * 2 ^ s) : ℤ) - (A5259 (m * 2 ^ (s - 1)) : ℤ)) := by
  simp only [A5259, 𝔊           , 𝓊           , 𝓽           ]
  have hp := 𝓌            
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  set M := m * 2 ^ (s - 1)
  have hMp : m * 2 ^ s = 2 * M := by
    simp only [M, mul_comm 2, mul_assoc, ← pow_succ, 𝒢                  hs]
  have hsplit : 𝒜            (m * 2 ^ s + 1) =
      (𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j) ∪
      (𝒜            (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j) := by
    ext j; simp only [𝓩               , 𝒲                ]; tauto
  have hdisj : Disjoint ((𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j))
      ((𝒜            (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j)) :=
    𝓮.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplit, 𝓨                hdisj]
  have hdiv_sum : (∑ j ∈ (𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j),
        (((m * 2 ^ s).choose j : ℤ) ^ 2 * ((m * 2 ^ s + j).choose j : ℤ) ^ 2)) =
      ∑ i ∈ 𝒜            (M + 1),
        (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * M + 2 * i).choose (2 * i) : ℤ) ^ 2) := by
    rw [hMp]
    refine 𝓘              (fun j _ => j / 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝒲                , 𝒦               ] at hj
      rw [𝒦               ]; rcases hj.2 with ⟨i, rfl⟩; omega
    · intro a ha b hb hab; rw [𝒲                ] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩; omega
    · intro i hi; rw [𝒦               ] at hi
      exact ⟨2 * i, 𝒲.mpr                 ⟨𝒦.mpr                (by omega), dvd_mul_right 2 i⟩, by omega⟩
    · intro j hj; rw [𝒲                ] at hj
      rcases hj.2 with ⟨i, rfl⟩; simp
  rw [hdiv_sum, add_sub_right_comm, ← 𝓬                     ]
  refine dvd_add ?_ ?_
  · refine 𝓈              fun i hi => ?_
    rw [𝒦               ] at hi
    have hi_le : i ≤ M := by omega
    have hsplit_sq :
        (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * M + 2 * i).choose (2 * i) : ℤ) ^ 2) -
        ((M.choose i : ℤ) ^ 2 * ((M + i).choose i : ℤ) ^ 2) =
        (((2 * M).choose (2 * i) : ℤ) - (M.choose i : ℤ)) *
          (((2 * M).choose (2 * i) : ℤ) + (M.choose i : ℤ)) *
          ((2 * M + 2 * i).choose (2 * i) : ℤ) ^ 2 +
        (M.choose i : ℤ) ^ 2 *
          ((((2 * M + 2 * i).choose (2 * i) : ℤ) - ((M + i).choose i : ℤ)) *
           (((2 * M + 2 * i).choose (2 * i) : ℤ) + ((M + i).choose i : ℤ))) := by ring
    rw [hsplit_sq]
    have hMdvd : 2 ^ (s - 1) ∣ M := dvd_mul_left _ _
    have hD2 : ((2 : ℤ) ^ s) ∣ (((2 * M + 2 * i).choose (2 * i) : ℤ) - ((M + i).choose i : ℤ)) := by
      have h1 := choose_mul_two_sub_dvd_of_dvd (v := s - 1) (A := M + i) (B := i) (by omega)
        (by simpa [𝓒                 ] using hMdvd)
      simpa [𝔡          , 𝒢                  hs] using h1
    refine dvd_add ?_ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD2 _) _)
    by_cases hi0 : i = 0
    · subst hi0; simp
    set e := padicValNat 2 i
    by_cases he : s - 1 ≤ e
    · have hi_dvd : 2 ^ (s - 1) ∣ i := dvd_trans (pow_dvd_pow 2 he) pow_padicValNat_dvd
      have hD1 := choose_mul_two_sub_dvd_of_dvd (v := s - 1) (A := M) (B := i) hi_le
        (𝔢           hMdvd hi_dvd)
      rw [𝒢                  hs] at hD1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD1 _) _
    · have hX_dvd : 2 ^ e ∣ (M - i) :=
        𝔢           (dvd_trans (pow_dvd_pow 2 (by omega)) hMdvd) pow_padicValNat_dvd
      have hD1 := choose_mul_two_sub_dvd_of_dvd (v := e) (A := M) (B := i) hi_le hX_dvd
      have hB1_nat : 2 ^ (s - 1 - e) ∣ M.choose i := by
        have hmul : i * M.choose i = M * (M - 1).choose (i - 1) := by
          have h := 𝓂                         (M - 1) (i - 1)
          rw [𝒢                  (by omega : 1 ≤ M), 𝒢                  (by omega : 1 ≤ i)] at h
          linarith
        have h2i : 2 ^ (s - 1) ∣ i * M.choose i := by
          rw [hmul]; exact dvd_mul_of_dvd_left hMdvd _
        rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
        have hcop_q : 𝒹           (2 ^ (s - 1 - e)) q := by
          refine (𝓌.coprime_iff_not_dvd.mpr             ?_).pow_left _
          intro hd; rcases hd with ⟨c, hc⟩
          have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
          have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
        have h2i' : 2 ^ e * 2 ^ (s - 1 - e) ∣ 2 ^ e * (q * M.choose i) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_assoc, ← hq]; exact h2i
        have h2i'' := (𝓖                        (pow_pos (by norm_num) e)).mp h2i'
        exact hcop_q.dvd_of_dvd_mul_left h2i''
      have hB1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_nat
      have hA1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ ((2 * M).choose (2 * i) : ℤ) := by
        have hmul2 : (2 * i) * (2 * M).choose (2 * i) = (2 * M) * (2 * M - 1).choose (2 * i - 1) := by
          have h := 𝓂                         (2 * M - 1) (2 * i - 1)
          rw [𝒢                  (by omega : 1 ≤ 2 * M), 𝒢                  (by omega : 1 ≤ 2 * i)] at h
          linarith
        have h2i2 : 2 ^ s ∣ (2 * i) * (2 * M).choose (2 * i) := by
          rw [hmul2]
          have h2M : 2 ^ s ∣ 2 * M := by rw [← hMp]; exact dvd_mul_left _ _
          exact dvd_mul_of_dvd_left h2M _
        rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
        have hcop_q : 𝒹           (2 ^ (s - 1 - e)) q := by
          refine (𝓌.coprime_iff_not_dvd.mpr             ?_).pow_left _
          intro hd; rcases hd with ⟨c, hc⟩
          have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
          have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
        have h2i2' : 2 ^ (e + 1) * 2 ^ (s - 1 - e) ∣ 2 ^ (e + 1) * (q * (2 * M).choose (2 * i)) := by
          rw [← pow_add, show e + 1 + (s - 1 - e) = s by omega]
          have : 2 * i = 2 ^ (e + 1) * q := by rw [hq, pow_succ']; ring
          rwa [← mul_assoc, ← this]
        have h2i2'' := (𝓖                        (pow_pos (by norm_num) (e + 1))).mp h2i2'
        exact_mod_cast hcop_q.dvd_of_dvd_mul_left h2i2''
      have h1 := mul_dvd_mul hD1 (dvd_add hA1_z hB1_z)
      rw [← pow_add] at h1
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h1) _
  · refine 𝓈              fun j hj => ?_
    rw [𝒲                ] at hj
    have hd : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) ^ 2 := by
      rw [sq]; exact dvd_mul_of_dvd_left hd _
    exact dvd_mul_of_dvd_left hd2 _

-- Step 3: Möbius inversion & Euler exponents `b k`
-- ============================================================

private def S_mob (k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (A5259 x.2 : ℤ)

private lemma S_mob_dvd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ (if p = 2 then padicValNat p k else 2 * padicValNat p k)) ∣ S_mob k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · split_ifs <;> simp [hs]
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (𝓓             (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  -- Split divisorsAntidiagonal of k = m0 * p^s: μ(x.1) = 0 unless p^2 ∤ x.1!
  have hsum_eq : S_mob k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((A5259 (y.2 * p ^ s) : ℤ) -
        (A5259 (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hcop_m0 : ∀ a ∈ m0.divisors, 𝒹           a p := fun a ha => by
      rw [𝓏               , hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd (𝓐                       ha))
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (A5259 x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (A5259 x.2 : ℤ) := by
      rw [𝓷                ]
      refine 𝒬                rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [𝔘                                                    hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [𝒲                , 𝓣                           , 𝓩               , 𝔔               ,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact 𝓋                    p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', 𝒢                  hs1], mul_assoc] at h1
            have h2 := (𝓖                        hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply 𝒴                          (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', 𝒢                  hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply 𝒴                          (pow_pos hp.pos s)
          calc a * b0 * p ^ s = a * (p ^ s * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
      · rintro (⟨a0, b0, ⟨hab0, _⟩, heq⟩ | ⟨a0, b0, ⟨hab0, _⟩, heq⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hk_eq, ← hab0]; ring
          · intro hd
            have hpa : p ∣ a0 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · calc a0 * p * (b0 * p ^ (s - 1)) = (a0 * b0) * (p * p ^ (s - 1)) := by ring
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', 𝒢                  hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [𝔳                   ]
      intro x hx1 hx2
      simp only [𝔔               , 𝓣                           , Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, 𝓨                hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (𝒴                          (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (𝒴                          hp.pos h1) (𝒴                          (pow_pos hp.pos _) h2)
    rw [𝔓                hinj1, 𝔓                hinj2, ← 𝔄                     ]
    refine 𝒬                rfl fun y hy => ?_
    rw [𝓣                           ] at hy
    have hcop_y : 𝒹           y.1 p := by
      rw [𝓏               , hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [𝔚.map_mul_of_coprime                                           hcop_y,
        𝔙                                      hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  split_ifs with hp2
  · subst hp2
    exact 𝓈              fun y _ => dvd_mul_of_dvd_right (A5259_supercong_two hs1) _
  · exact 𝓈              fun y _ => dvd_mul_of_dvd_right (A5259_supercong_odd hp hp2 hs1) _

private lemma S_mob_dvd_self (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob k := by
  by_cases h0 : S_mob k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (𝓻.mpr                  h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [𝔎                     _ hp, 𝔎                     _ hp]
      have hd := S_mob_dvd_prime_pow hp hk
      have hd1 : ((p : ℤ) ^ padicValNat p k) ∣ S_mob k := by
        split_ifs at hd
        · exact hd
        · exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : padicValNat p k ≤ 2 * padicValNat p k)) hd
      have hd_nat : p ^ padicValNat p k ∣ (S_mob k).natAbs := by
        rwa [← 𝓢              , 𝓠              ]
      exact (padicValNat_dvd_iff_le (𝓻.mpr                  h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact 𝓢.mpr               habs

private def b (k : ℕ) : ℤ := S_mob k / (k : ℤ)

private lemma mul_b_eq_S_mob (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) * b k = S_mob k :=
  Int.mul_ediv_cancel' (S_mob_dvd_self k hk)

private lemma sum_divisors_mul_b (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (d : ℤ) * b d = (A5259 m : ℤ) := by
  have h1 : ∀ n > 0, ∑ d ∈ n.divisors, S_mob d = (A5259 n : ℤ) :=
    (𝔗                                                (R := ℤ)).mpr (fun n _ => rfl)
  rw [← h1 m (by omega)]
  refine 𝒬                rfl fun d hd => ?_
  exact mul_b_eq_S_mob d (𝓰                       hd)

private lemma prime_pow_dvd_b {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ((p : ℤ) ^ padicValNat p k) ∣ b k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  have hd := S_mob_dvd_prime_pow hp hk
  rw [if_neg hp2] at hd
  rw [← mul_b_eq_S_mob k hk] at hd
  have hk_eq : (k : ℤ) = (p : ℤ) ^ s * ((k / p ^ s : ℕ) : ℤ) := by
    exact_mod_cast (𝒻                   pow_padicValNat_dvd).symm
  rw [hk_eq, two_mul, pow_add, mul_assoc] at hd
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero s (𝒰.mpr                hp.ne_zero))).mp hd
  have hcop_nat : 𝒹           (p ^ s) (k / p ^ s) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left s
    intro hdiv
    have h1 : p ^ (s + 1) ∣ k := by
      have hk' : k = p ^ s * (k / p ^ s) := (𝒻                   pow_padicValNat_dvd).symm
      rw [pow_succ, hk']; exact 𝓋                    (p ^ s) hdiv
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp h1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ s) ((k / p ^ s : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hd2

-- ============================================================
-- Step 4: Euler product representation of `E` and `a E N`
-- ============================================================

private noncomputable def negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((𝒥           (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ 𝒜            m, 𝒥           (c + (t : ℤ) - 1) t = 𝒥           (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [𝔩                    , ih (by omega)]
      have h1 := 𝔶                     (c + (m : ℤ) - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega] at h1
      have h2 : c + (m : ℤ) - 1 + 1 = c + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h2] at h1
      rw [show m + 1 - 1 = m by omega]
      linarith

private lemma negBinomSeries_logDeriv (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k) =
      negBinomSeries c k * PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hcast_n : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast 𝒢                  (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [𝒷                       m (by omega : 0 < k)]
    have hsum : (∑ p ∈ 𝒱                                   (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((𝒥           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ 𝒜            m, ((𝒥           (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [𝒾             ]
      have hfilter : (∑ p ∈ 𝒱                                   (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((𝒥           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (𝒱                                   (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((𝒥           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [𝓷                ]
        refine 𝒬                rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine 𝓘              (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [𝒲                , 𝒯                                      ] at hp
        rw [𝒦               ]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, 𝒷                       _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [𝒲                , 𝒯                                      ] at ha hb
        have hka : k ∣ a.1 := (𝓯                ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (𝓯                hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← 𝒻                   hka, ← 𝒻                   hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [𝒦               ] at ht
        refine ⟨(k * t, k * (m - t)), ?_, 𝒷                       t (by omega : 0 < k)⟩
        rw [𝒲                , 𝒯                                      ]
        exact ⟨by rw [← mul_add, 𝓾                 (by omega)],
          ⟨𝓇           (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [𝒲                , 𝒯                                      ] at hp
        have hkp1 : k ∣ p.1 := (𝓯                hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← 𝓔           , hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * 𝒥           (c + (m : ℤ) - 1) m =
        c * 𝒥           (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := 𝒰.mpr                (𝓉                     _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [𝓆            hm1, 𝒿           ]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← 𝒢                  hm1, 𝒳                 ]
          rw [𝒢                  hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ 𝒜            m, (c + (t : ℤ))) =
          c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← 𝒢                  hm1, 𝓍                      ]
        simp only [𝓪            , add_zero, mul_comm c]
        congr 1
        refine 𝒶                 rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * 𝒥           (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * 𝒥           (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ 𝒜            m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * 𝒥           (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * 𝒥           (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((𝒥           (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((𝒥           (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [𝓊           , 𝓳           , 𝓃               ]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine 𝔏                  fun p hp => ?_
    rw [𝒯                                      ] at hp
    simp only [PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · exact absurd (hp.symm ▸ dvd_add h1 h2.2) hkn
    · simp
    · simp
    · simp

private lemma logDeriv_unique_up_to {E₁ E₂ G₁ G₂ : PowerSeries ℚ} (N : ℕ)
    (hc1 : PowerSeries.constantCoeff E₁ = 1) (hc2 : PowerSeries.constantCoeff E₂ = 1)
    (hD1 : PowerSeries.X * PowerSeries.derivative ℚ E₁ = E₁ * G₁)
    (hD2 : PowerSeries.X * PowerSeries.derivative ℚ E₂ = E₂ * G₂)
    (hG0 : PowerSeries.constantCoeff G₁ = 0)
    (hGeq : ∀ m ≤ N, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) :
    ∀ m ≤ N, PowerSeries.coeff m E₁ = PowerSeries.coeff m E₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc1, hc2]
    · have h1 := congrArg (PowerSeries.coeff m) hD1
      have h2 := congrArg (PowerSeries.coeff m) hD2
      have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast 𝒢                  (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := 𝒰.mpr                hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine 𝒬                rfl fun q hq => ?_
      rw [𝒯                                      ] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma negBinomSeries_pow (c : ℤ) (k N : ℕ) (hk : 1 ≤ k) :
    negBinomSeries c k ^ N = negBinomSeries ((N : ℤ) * c) k := by
  ext m
  have hD1 : PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k ^ N) =
      negBinomSeries c k ^ N *
        PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * ((N : ℤ) * c) : ℤ) : ℚ) else 0) := by
    by_cases hN : N = 0
    · subst hN
      simp only [pow_zero, mul_zero, one_mul, 𝓪            , zero_mul, Int.cast_zero, ite_self]
      ext j; simp
    · rw [PowerSeries.derivative_pow]
      have h1 := negBinomSeries_logDeriv c k hk
      have hrew : PowerSeries.X * ((N : PowerSeries ℚ) * negBinomSeries c k ^ (N - 1) *
            PowerSeries.derivative ℚ (negBinomSeries c k)) =
          PowerSeries.C (N : ℚ) * (negBinomSeries c k ^ (N - 1) *
            (PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k))) := by
        rw [← map_natCast PowerSeries.C N]; ring
      rw [hrew, h1]
      have hpow : negBinomSeries c k ^ (N - 1) * negBinomSeries c k = negBinomSeries c k ^ N := by
        rw [← pow_succ, 𝒢                  (by omega)]
      have hsc : PowerSeries.C (N : ℚ) *
            PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0) =
          PowerSeries.mk (fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * ((N : ℤ) * c) : ℤ) : ℚ) else 0) := by
        ext j
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        split_ifs <;> push_cast <;> ring
      rw [← hsc]
      calc PowerSeries.C (N : ℚ) * (negBinomSeries c k ^ (N - 1) *
              (negBinomSeries c k * PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0))
          = (negBinomSeries c k ^ (N - 1) * negBinomSeries c k) *
              (PowerSeries.C (N : ℚ) * PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by ring
        _ = _ := by rw [hpow]
  have hD2 := negBinomSeries_logDeriv ((N : ℤ) * c) k hk
  refine logDeriv_unique_up_to m ?_ ?_ hD1 hD2 ?_ (fun _ _ => rfl) m le_rfl
  · rw [map_pow, negBinomSeries_constantCoeff, one_pow]
  · exact negBinomSeries_constantCoeff _ _
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using 𝓜                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝔐                  ha, 𝓀                 ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (𝓭                      a s)
    have h2 := ih (fun i hi => h i (𝓦                        hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring


-- ============================================================
-- Step 5: zpowS, integer coefficients, partition sum & supercongruence
-- ============================================================

private lemma zpowS_constantCoeff {G : PowerSeries ℚ} (hc : constantCoeff G = 1) (e : ℤ) :
    constantCoeff (OMA.S_oeis_a267220.zpowS G e) = 1 := by
  simp only [OMA.S_oeis_a267220.zpowS]
  split_ifs
  · rw [map_pow, hc, one_pow]
  · rw [map_pow, PowerSeries.constantCoeff_inv, hc, inv_one, one_pow]

private lemma deriv_inv_eq {G : PowerSeries ℚ} (hc : constantCoeff G = 1) :
    derivative ℚ (G⁻¹) = -(G⁻¹ ^ 2 * derivative ℚ G) := by
  have hne : constantCoeff G ≠ 0 := by rw [hc]; exact one_ne_zero
  have hmul : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hne
  have hd : derivative ℚ (G * G⁻¹) = 0 := by rw [hmul, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at hd
  have h1 : G * derivative ℚ G⁻¹ = -(G⁻¹ * derivative ℚ G) := by
    simp only [smul_eq_mul] at hd
    linear_combination hd
  have h2 := congrArg (fun x => G⁻¹ * x) h1
  rw [← mul_assoc, PowerSeries.inv_mul_cancel G hne, one_mul] at h2
  rw [h2]; ring

private lemma zpowS_logDeriv {A L : PowerSeries ℚ} (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * L) (e : ℤ) :
    X * derivative ℚ (OMA.S_oeis_a267220.zpowS A e) =
      OMA.S_oeis_a267220.zpowS A e * (C (e : ℚ) * L) := by
  have hne : constantCoeff A ≠ 0 := by rw [hc]; exact one_ne_zero
  have hinv_D : X * derivative ℚ (A⁻¹) = -(A⁻¹ * L) := by
    rw [deriv_inv_eq hc]
    calc X * -(A⁻¹ ^ 2 * derivative ℚ A)
        = -(A⁻¹ ^ 2 * (X * derivative ℚ A)) := by ring
      _ = -(A⁻¹ ^ 2 * (A * L)) := by rw [hD]
      _ = -(A⁻¹ * (A⁻¹ * A) * L) := by ring
      _ = -(A⁻¹ * 1 * L) := by rw [PowerSeries.inv_mul_cancel A hne]
      _ = -(A⁻¹ * L) := by ring
  have hpow_D : ∀ (G M : PowerSeries ℚ) (k : ℕ), X * derivative ℚ G = G * M →
      X * derivative ℚ (G ^ k) = G ^ k * (C (k : ℚ) * M) := by
    intro G M k hG
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz]
      simp only [smul_eq_mul]
      calc X * (G ^ k * derivative ℚ G + G * derivative ℚ (G ^ k))
          = G ^ k * (X * derivative ℚ G) + G * (X * derivative ℚ (G ^ k)) := by ring
        _ = G ^ k * (G * M) + G * (G ^ k * (C (k : ℚ) * M)) := by rw [hG, ih]
        _ = G ^ k * G * ((1 + C (k : ℚ)) * M) := by ring
        _ = G ^ k * G * (C ((k + 1 : ℕ) : ℚ) * M) := by
            rw [𝓚           , 𝒿           , map_add, map_one, add_comm]
  simp only [OMA.S_oeis_a267220.zpowS]
  split_ifs with he
  · have hcast : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : (e.toNat : ℤ) = e := 𝔒                   he
      exact_mod_cast this
    rw [hpow_D A L e.toNat hD, hcast]
  · have hcast : -(((-e).toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : ((-e).toNat : ℤ) = -e := 𝔒                   (by omega)
      have hq : (((-e).toNat : ℕ) : ℚ) = -(e : ℚ) := by exact_mod_cast this
      linarith
    have hDinv : X * derivative ℚ (A⁻¹) = A⁻¹ * (-L) := by rw [hinv_D]; ring
    rw [hpow_D (A⁻¹) (-L) (-e).toNat hDinv]
    have hC : C (((-e).toNat : ℕ) : ℚ) * (-L) = C (e : ℚ) * L := by
      rw [← hcast, map_neg]; ring
    rw [hC]

private def partSum (c : ℤ) (N : ℕ) : ℤ :=
  ∑ l ∈ 𝓙                      (𝒞          1 N) N,
    ∏ k ∈ 𝒞          1 N,
      if k ∣ l k then 𝒥           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0

private lemma zpowS_eq_partition_sum {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ))
    (c : ℤ) (N : ℕ) :
    coeff N (OMA.S_oeis_a267220.zpowS A (c * (N : ℤ))) = (partSum c N : ℚ) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ)
  let Q : PowerSeries ℚ := ∏ k ∈ 𝒞          1 N, negBinomSeries (c * (N : ℤ) * b k) k
  have hQ_c : constantCoeff Q = 1 := by
    simp only [Q, map_prod]
    exact 𝔑                  fun k _ => negBinomSeries_constantCoeff _ _
  let GQ : PowerSeries ℚ :=
    ∑ k ∈ 𝒞          1 N,
      PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0)
  have hQ_D : X * derivative ℚ Q = Q * GQ :=
    derivative_finset_prod (𝒞          1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (c * (N : ℤ) * b k) k (𝒩.mp              hk).1
  have hG_match : ∀ m ≤ N, coeff m (C ((c * (N : ℤ) : ℤ) : ℚ) * L) = coeff m GQ := by
    intro m hm
    simp only [L, GQ, coeff_C_mul, map_sum, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hdiv_sub : m.divisors ⊆ 𝒞          1 N := fun d hd => by
        rw [𝒩             ]
        exact ⟨𝓰                       hd, le_trans (𝓓             (by omega) (𝓐                       hd)) hm⟩
      have hsum_eq : (∑ k ∈ 𝒞          1 N,
            if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0) =
          ∑ k ∈ m.divisors, (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) := by
        rw [← 𝓥                 hdiv_sub]
        · refine 𝒬                rfl fun k hk => by rw [if_pos ⟨by omega, 𝓐                       hk⟩]
        · intro k _ hk_not
          rw [if_neg]
          intro ⟨_, hdiv⟩
          exact hk_not (𝔛.mpr                ⟨hdiv, hm0⟩)
      rw [hsum_eq]
      have hsum_z := sum_divisors_mul_b m (by omega)
      have hsum_q : (∑ d ∈ m.divisors, ((d : ℚ) * (b d : ℚ))) = (A5259 m : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hsum_z
        simpa [𝓔           , 𝓳           ] using this
      rw [← hsum_q, 𝒾             ]
      refine 𝒬                rfl fun d _ => by push_cast; ring
  have hcoeff_eq := logDeriv_unique_up_to N
    (zpowS_constantCoeff hc (c * (N : ℤ))) hQ_c
    (zpowS_logDeriv hc hD (c * (N : ℤ))) hQ_D
    (by simp) hG_match N (le_refl N)
  rw [hcoeff_eq]
  simp only [Q, partSum, PowerSeries.coeff_prod, 𝓔           , 𝓛            ]
  refine 𝒬                rfl fun l _ => ?_
  refine 𝒶                 rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma A_eq_euler_up_to {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ))
    (N : ℕ) :
    ∀ m ≤ N, coeff m A = coeff m (∏ k ∈ 𝒞          1 N, negBinomSeries (b k) k) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ)
  let Q : PowerSeries ℚ := ∏ k ∈ 𝒞          1 N, negBinomSeries (b k) k
  have hQ_c : constantCoeff Q = 1 := by
    simp only [Q, map_prod]
    exact 𝔑                  fun k _ => negBinomSeries_constantCoeff _ _
  let GQ : PowerSeries ℚ :=
    ∑ k ∈ 𝒞          1 N,
      PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0)
  have hQ_D : X * derivative ℚ Q = Q * GQ :=
    derivative_finset_prod (𝒞          1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (b k) k (𝒩.mp              hk).1
  have hG_match : ∀ m ≤ N, coeff m L = coeff m GQ := by
    intro m hm
    simp only [L, GQ, map_sum, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hdiv_sub : m.divisors ⊆ 𝒞          1 N := fun d hd => by
        rw [𝒩             ]
        exact ⟨𝓰                       hd, le_trans (𝓓             (by omega) (𝓐                       hd)) hm⟩
      have hsum_eq : (∑ k ∈ 𝒞          1 N,
            if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0) =
          ∑ k ∈ m.divisors, (((k : ℤ) * b k : ℤ) : ℚ) := by
        rw [← 𝓥                 hdiv_sub]
        · refine 𝒬                rfl fun k hk => by rw [if_pos ⟨by omega, 𝓐                       hk⟩]
        · intro k _ hk_not
          rw [if_neg]
          intro ⟨_, hdiv⟩
          exact hk_not (𝔛.mpr                ⟨hdiv, hm0⟩)
      rw [hsum_eq, ← 𝓔           , sum_divisors_mul_b m (by omega)]
      simp
  exact logDeriv_unique_up_to N hc hQ_c hD hQ_D (by simp) hG_match

private lemma A_coeff_int {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ))
    (N : ℕ) : ∃ z : ℤ, coeff N A = (z : ℚ) := by
  rw [A_eq_euler_up_to hc hD N N (le_refl N), PowerSeries.coeff_prod]
  refine ⟨∑ l ∈ 𝓙                      (𝒞          1 N) N,
      ∏ k ∈ 𝒞          1 N,
        if k ∣ l k then 𝒥           (b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0, ?_⟩
  simp only [𝓔           , 𝓛            ]
  refine 𝒬                rfl fun l _ => 𝒶                 rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma ring_choose_div_pdiv {p a : ℕ} {c : ℤ} (hp : p.Prime)
    (hc : ((p : ℤ) ^ a) ∣ c) (m : ℕ) (hm : 1 ≤ m) :
    ((p : ℤ) ^ (a - padicValNat p m)) ∣ 𝒥           (c + (m : ℤ) - 1) m := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p m
  by_cases hva : a ≤ v
  · rw [show a - v = 0 by omega, pow_zero]; exact one_dvd _
  have hmul_z : (m : ℤ) * 𝒥           (c + (m : ℤ) - 1) m =
      c * 𝒥           (c + (m : ℤ) - 1) (m - 1) := by
    have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := 𝒰.mpr                (𝓉                     _)
    apply mul_left_cancel₀ hf0
    have ha := ring_choose_add_sub_one_eq_prod c m
    have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
    rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
      rw [𝓆            hm, 𝒿           ]; ring] at hb
    have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
      have : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [← 𝒢                  hm, 𝒳                 ]
        rw [𝒢                  hm]
      exact_mod_cast this.trans (mul_comm _ _)
    have hprod : (∏ t ∈ 𝒜            m, (c + (t : ℤ))) =
        c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := by
      conv_lhs => rw [← 𝒢                  hm, 𝓍                      ]
      simp only [𝓪            , add_zero, mul_comm c]
      congr 1
      refine 𝒶                 rfl fun t _ => by push_cast; ring
    calc ((m - 1).factorial : ℤ) * ((m : ℤ) * 𝒥           (c + (m : ℤ) - 1) m)
        = (m.factorial : ℤ) * 𝒥           (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
      _ = ∏ t ∈ 𝒜            m, (c + (t : ℤ)) := ha
      _ = c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := hprod
      _ = c * (((m - 1).factorial : ℤ) * 𝒥           (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
      _ = ((m - 1).factorial : ℤ) * (c * 𝒥           (c + (m : ℤ) - 1) (m - 1)) := by ring
  have hd : ((p : ℤ) ^ a) ∣ (m : ℤ) * 𝒥           (c + (m : ℤ) - 1) m := by
    rw [hmul_z]; exact dvd_mul_of_dvd_left hc _
  have hm_eq : (m : ℤ) = (p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ) := by
    exact_mod_cast (𝒻                   pow_padicValNat_dvd).symm
  have hd' : ((p : ℤ) ^ v * (p : ℤ) ^ (a - v)) ∣
      ((p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ)) * 𝒥           (c + (m : ℤ) - 1) m := by
    rw [← pow_add, 𝓾                 (by omega), ← hm_eq]; exact hd
  rw [mul_assoc] at hd'
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero v (𝒰.mpr                hp.ne_zero))).mp hd'
  have hcop_nat : 𝒹           (p ^ (a - v)) (m / p ^ v) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
    intro hdiv
    have h1 : p ^ (v + 1) ∣ m := by
      have hm' : m = p ^ v * (m / p ^ v) := (𝒻                   pow_padicValNat_dvd).symm
      rw [pow_succ, hm']; exact 𝓋                    (p ^ v) hdiv
    have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp h1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ (a - v)) ((m / p ^ v : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hd2

private lemma partition_sum_supercong (c : ℤ) {p n r v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hn : 0 < n) (hr : 0 < r) (hcv : ((p : ℤ) ^ v) ∣ c) :
    ((p : ℤ) ^ (2 * r + v)) ∣ (partSum c (n * p ^ r) - partSum c (n * p ^ (r - 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hN_eq : N = p * M := by
    simp only [N, M]
    rw [mul_comm p, mul_assoc, ← pow_succ, 𝒢                  hr]
  have hM_le : M ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left M hp.pos
  let S_N := 𝓙                      (𝒞          1 N) N
  let S_M := 𝓙                      (𝒞          1 M) M
  let termN : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ 𝒞          1 N, if k ∣ l k then 𝒥           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  let termM : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ 𝒞          1 M, if k ∣ l k then 𝒥           (c * (M : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  change ((p : ℤ) ^ (2 * r + v)) ∣ ((∑ l ∈ S_N, termN l) - ∑ l ∈ S_M, termM l)
  let Q : (ℕ →₀ ℕ) → Prop := fun l => ∀ k ∈ 𝒞          1 N, (p * k) ∣ l k
  have : DecidablePred Q := fun _ => 𝓿                            
  have hsplitN : S_N = S_N.filter Q ∪ S_N.filter (fun l => ¬ Q l) := by
    ext l; simp only [𝓩               , 𝒲                ]; tauto
  have hdisjN : Disjoint (S_N.filter Q) (S_N.filter (fun l => ¬ Q l)) :=
    𝓮.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplitN, 𝓨                hdisjN]
  let Q_M : (ℕ →₀ ℕ) → Prop := fun l' => ∀ k ∈ 𝒞          1 M, k ∣ l' k
  have : DecidablePred Q_M := fun _ => 𝓿                            
  let S_M_div := S_M.filter Q_M
  have hM_eq : (∑ l' ∈ S_M, termM l') = ∑ l' ∈ S_M_div, termM l' := by
    rw [𝓷                ]
    refine 𝒬                rfl fun l' _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_forall] at h
      rcases h with ⟨k, hk, hnd⟩
      exact 𝔍                   hk (if_neg hnd)
  rw [hM_eq, add_sub_right_comm]
  refine dvd_add ?_ ?_
  · have hbij : (∑ l ∈ S_N.filter Q, termN l) = ∑ l' ∈ S_M_div, termN (p • l') := by
      refine (𝓘              (fun l' _ => p • l') ?_ ?_ ?_ ?_).symm
      · intro l' hl'
        rw [𝒲                , 𝓁                         ] at hl'
        rw [𝒲                , 𝓁                         ]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓅                           hM_le
          have hsupp : (p • l').support ⊆ 𝒞          1 M :=
            subset_trans Finsupp.support_smul hl'.1.2
          have hsum_smul : (𝒞          1 N).sum (⇑(p • l')) = (𝒞          1 M).sum (⇑(p • l')) := by
            refine (𝓥                 hsub ?_).symm
            intro k _ hkM
            by_contra hne
            exact hkM (hsupp (Finsupp.mem_support_iff.mpr hne))
          rw [hsum_smul]
          have hpull : (𝒞          1 M).sum (⇑(p • l')) = p * (𝒞          1 M).sum ⇑l' := by
            rw [𝒾             ]; rfl
          rw [hpull, hl'.1.1, ← hN_eq]
        · exact subset_trans Finsupp.support_smul (subset_trans hl'.1.2 (𝓅                           hM_le))
        · intro k hk
          by_cases hkM : k ∈ 𝒞          1 M
          · exact 𝓋                    p (hl'.2 k hkM)
          · have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hl'.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
      · intro a _ b _ hab
        ext k
        have hk : (p • a) k = (p • b) k := congrArg (fun f : ℕ →₀ ℕ => f k) hab
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
        exact 𝔃                         hp.pos hk
      · intro l hl
        rw [𝒲                , 𝓁                         ] at hl
        let l' : ℕ →₀ ℕ := l.mapRange (fun x => x / p) (Nat.zero_div p)
        have hpl : p • l' = l := by
          ext k
          simp only [l', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
          by_cases hk : k ∈ 𝒞          1 N
          · exact 𝒻                   (dvd_trans (dvd_mul_right p k) (hl.2 k hk))
          · have h0 : l k = 0 := by
              by_contra hne; exact hk (hl.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
        refine ⟨l', ?_, hpl⟩
        rw [𝒲                , 𝓁                         ]
        have hsuppM : l'.support ⊆ 𝒞          1 M := by
          intro k hk
          have hk_ne : l' k ≠ 0 := Finsupp.mem_support_iff.mp hk
          have hlk_ne : l k ≠ 0 := by
            intro h0; apply hk_ne; simp [l', h0]
          have hkN : k ∈ 𝒞          1 N := hl.1.2 (Finsupp.mem_support_iff.mpr hlk_ne)
          have hk1 : 1 ≤ k := (𝒩.mp              hkN).1
          have hpk_le : p * k ≤ l k := 𝓓             (𝓺                  hlk_ne) (hl.2 k hkN)
          have hlk_le : l k ≤ N := by
            have := 𝔭                    (f := fun j => l j) (fun _ _ => Nat.zero_le _) hkN
            exact le_trans this (le_of_eq hl.1.1)
          have hkM : k ≤ M := by
            have : p * k ≤ p * M := by rw [← hN_eq]; exact le_trans hpk_le hlk_le
            exact Nat.le_of_mul_le_mul_left this hp.pos
          exact 𝒩.mpr              ⟨hk1, hkM⟩
        refine ⟨⟨?_, hsuppM⟩, ?_⟩
        · apply 𝔃                         hp.pos
          rw [← hN_eq, ← hl.1.1]
          have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓅                           hM_le
          have hsum_eq : (𝒞          1 N).sum ⇑l = (𝒞          1 M).sum (⇑(p • l')) := by
            rw [← hpl]
            refine (𝓥                 hsub ?_).symm
            intro k _ hkM
            have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hsuppM (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
          rw [hsum_eq, 𝒾             ]; rfl
        · intro k hk
          have hkN : k ∈ 𝒞          1 N := 𝓅                           hM_le hk
          rcases hl.2 k hkN with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          simp only [l', Finsupp.mapRange_apply, hq]
          rw [mul_assoc, 𝒷                       _ hp.pos]
      · intro _ _; rfl
    rw [hbij, ← 𝓬                     ]
    refine 𝓈              fun l' hl' => ?_
    rw [𝒲                , 𝓁                         ] at hl'
    have hprodN : termN (p • l') =
        ∏ k ∈ 𝒞          1 M,
          𝒥           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) := by
      simp only [termN]
      have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓅                           hM_le
      rw [← 𝔮                  hsub]
      · refine 𝒶                 rfl fun k hk => ?_
        have hdk : k ∣ l' k := hl'.2 k hk
        have hdk' : k ∣ (p • l') k := by
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact dvd_mul_of_dvd_right hdk p
        rw [if_pos hdk']
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.mul_div_assoc p hdk]
      · intro k _ hkM
        have h0 : l' k = 0 := by
          by_contra hne; exact hkM (hl'.1.2 (Finsupp.mem_support_iff.mpr hne))
        simp [h0]
    have hprodM : termM l' =
        ∏ k ∈ 𝒞          1 M,
          𝒥           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) := by
      simp only [termM]
      refine 𝒶                 rfl fun k hk => by rw [if_pos (hl'.2 k hk)]
    rw [hprodN, hprodM]
    have hmod_all : ∀ k ∈ 𝒞          1 M,
        ((p : ℤ) ^ (2 * r + v)) ∣
          (𝒥           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
           𝒥           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) := by
      intro k hk
      rw [𝒩             ] at hk
      rw [show c * (N : ℤ) * b k = (p : ℤ) * (c * (M : ℤ) * b k) by rw [hN_eq]; push_cast; ring]
      have hX : ((p : ℤ) ^ (v + (r - 1))) ∣ (c * (M : ℤ) * b k) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_left (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ (r - 1)) n))) _
      have h1 := ring_choose_mul_p_sub_dvd hp hX (l' k / k)
      rw [if_neg hp2] at h1
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * r + v ≤ 2 + 2 * (v + (r - 1)))) h1
    rw [← 𝓠              , ← 𝓼                                , 𝓑           , 𝓛            , 𝓛            ]
    have hprod_eq : (∏ k ∈ 𝒞          1 M,
          ((𝒥           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v)))) =
        ∏ k ∈ 𝒞          1 M,
          ((𝒥           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) : ℤ) : ZMod (p ^ (2 * r + v))) := by
      refine 𝒶                 rfl fun k hk => ?_
      have h0 : (((𝒥           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
          𝒥           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v))) = 0 :=
        (𝓼                                 _ (p ^ (2 * r + v))).mpr (by rw [𝓠              ]; exact hmod_all k hk)
      rw [𝓑           ] at h0
      exact sub_eq_zero.mp h0
    rw [hprod_eq, sub_self]
  · refine 𝓈              fun l hl => ?_
    rw [𝒲                , 𝓁                         ] at hl
    by_cases hall_div : ∀ k ∈ 𝒞          1 N, k ∣ l k
    · simp only [Q, not_forall] at hl
      rcases hl.2 with ⟨kstar, hkstar, hnpk⟩
      have hk_div : kstar ∣ l kstar := hall_div kstar hkstar
      set mstar := l kstar / kstar
      have hmstar_eq : l kstar = kstar * mstar := (𝒻                   hk_div).symm
      have hnp_mstar : ¬ p ∣ mstar := by
        intro hd; apply hnpk
        rw [hmstar_eq, mul_comm p kstar]
        exact 𝓋                    kstar hd
      have hmstar_pos : 1 ≤ mstar := by
        by_cases hm0 : mstar = 0
        · exact absurd (hm0 ▸ dvd_zero p) hnp_mstar
        · exact 𝓺                  hm0
      have hvmstar : padicValNat p mstar = 0 := padicValNat.eq_zero_of_not_dvd hnp_mstar
      have hNb : ∀ k ∈ 𝒞          1 N, ((p : ℤ) ^ (v + r + padicValNat p k)) ∣ (c * (N : ℤ) * b k) := by
        intro k hk
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ r) n)))
          (prime_pow_dvd_b hp hp2 (𝒩.mp              hk).1)
      have hfac_star : ((p : ℤ) ^ (v + r + padicValNat p kstar)) ∣
          (if kstar ∣ l kstar then 𝒥           (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) := by
        rw [if_pos hk_div]
        simpa [hvmstar] using ring_choose_div_pdiv hp (hNb kstar hkstar) mstar hmstar_pos
      by_cases hvk : r ≤ padicValNat p kstar
      · have hd1 : ((p : ℤ) ^ (2 * r + v)) ∣
            (if kstar ∣ l kstar then 𝒥           (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hfac_star
        rw [show termN l = (if kstar ∣ l kstar then 𝒥           (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) *
            ∏ k ∈ (𝒞          1 N).erase kstar,
              if k ∣ l k then 𝒥           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0 from
          (𝓲                     _ _ hkstar).symm]
        exact dvd_mul_of_dvd_left hd1 _
      · set vk := padicValNat p kstar
        have hnot_star : ¬ p ^ (vk + 1) ∣ l kstar := by
          intro hd
          rw [hmstar_eq] at hd
          have hcop : 𝒹           (p ^ (vk + 1)) mstar := (hp.coprime_iff_not_dvd.mpr hnp_mstar).pow_left _
          have hdk := hcop.dvd_of_dvd_mul_right hd
          have hk0 : kstar ≠ 0 := by have := (𝒩.mp              hkstar).1; omega
          have := (padicValNat_dvd_iff_le hk0).mp hdk
          omega
        have hex_other : ∃ k' ∈ (𝒞          1 N).erase kstar, ¬ p ^ (vk + 1) ∣ l k' := by
          by_contra hall
          push Not at hall
          have hsum_eq : ∑ k ∈ 𝒞          1 N, l k = N := hl.1.1
          have hN_dvd : p ^ (vk + 1) ∣ N :=
            dvd_trans (pow_dvd_pow p (by omega : vk + 1 ≤ r)) (dvd_mul_left _ _)
          have hrest_dvd : p ^ (vk + 1) ∣ ∑ k ∈ (𝒞          1 N).erase kstar, l k :=
            𝓈              hall
          have hsum_split : l kstar + ∑ k ∈ (𝒞          1 N).erase kstar, l k = N := by
            rw [𝔉                    _ _ hkstar, hsum_eq]
          exact hnot_star ((𝓯                hrest_dvd).mp (hsum_split.symm ▸ hN_dvd))
        rcases hex_other with ⟨k', hk'er, hnot_k'⟩
        have hk' : k' ∈ 𝒞          1 N := 𝔱                       hk'er
        have hk'_ne : l k' ≠ 0 := fun h0 => hnot_k' (h0 ▸ dvd_zero _)
        have hk'_div : k' ∣ l k' := hall_div k' hk'
        set m' := l k' / k'
        have hm'_eq : l k' = k' * m' := (𝒻                   hk'_div).symm
        have hm'_pos : 1 ≤ m' := by
          by_cases hm0 : m' = 0
          · rw [hm0, mul_zero] at hm'_eq; exact absurd hm'_eq hk'_ne
          · exact 𝓺                  hm0
        have hvk'm' : padicValNat p k' + padicValNat p m' ≤ vk := by
          have hk'0 : k' ≠ 0 := by have := (𝒩.mp              hk').1; omega
          have hv_lt : padicValNat p (l k') < vk + 1 := by
            by_contra hge
            exact hnot_k' (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
          rw [hm'_eq, padicValNat.mul hk'0 (by omega : m' ≠ 0)] at hv_lt
          omega
        have hfac_k' : ((p : ℤ) ^ (v + r + padicValNat p k' - padicValNat p m')) ∣
            (if k' ∣ l k' then 𝒥           (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) := by
          rw [if_pos hk'_div]
          exact ring_choose_div_pdiv hp (hNb k' hk') m' hm'_pos
        have hprod_split : termN l =
            (if kstar ∣ l kstar then 𝒥           (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) *
            ((if k' ∣ l k' then 𝒥           (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) *
             ∏ k ∈ ((𝒞          1 N).erase kstar).erase k',
               if k ∣ l k then 𝒥           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0) := by
          simp only [termN, mstar, m']
          rw [← 𝓲                     _ _ hkstar, ← 𝓲                     _ _ hk'er]
        rw [hprod_split, ← mul_assoc]
        have htwo := mul_dvd_mul hfac_star hfac_k'
        rw [← pow_add] at htwo
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) htwo) _
    · push Not at hall_div
      rcases hall_div with ⟨k, hk, hnd⟩
      have : termN l = 0 := 𝔍                   hk (if_neg hnd)
      rw [this]; exact dvd_zero _

-- ============================================================
-- Step 6: Integer coefficients of F and Lagrange inversion
-- ============================================================

private lemma coeff_pow_int_of_lt {P : PowerSeries ℚ} {n : ℕ}
    (hP : ∀ j < n, ∃ z : ℤ, coeff j P = (z : ℚ)) :
    ∀ d k : ℕ, k < n → ∃ z : ℤ, coeff k (P ^ d) = (z : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro k _
    by_cases hk : k = 0
    · subst hk; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hk]⟩
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∀ x ∈ 𝒱                                   k, ∃ z : ℤ, coeff x.1 (P ^ d) * coeff x.2 P = (z : ℚ) := by
      intro x hx
      rw [𝒯                                      ] at hx
      obtain ⟨z1, hz1⟩ := ih x.1 (by omega)
      obtain ⟨z2, hz2⟩ := hP x.2 (by omega)
      exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
    choose f hf using hterm
    refine ⟨∑ x ∈ (𝒱                                   k).attach, f x.1 x.2, ?_⟩
    rw [𝓔           ]
    conv_lhs => rw [← 𝓸                 (𝒱                                   k)]
    exact 𝒬                rfl fun x _ => hf x.1 x.2

private lemma F_and_inv_coeff_int {A F : PowerSeries ℚ}
    (hAint : ∀ k : ℕ, ∃ z : ℤ, coeff k A = (z : ℚ))
    (hcF : constantCoeff F = 1) (hF : F = PowerSeries.subst (X * F⁻¹) A) :
    ∀ n : ℕ, (∃ z : ℤ, coeff n F = (z : ℚ)) ∧ (∃ z : ℤ, coeff n F⁻¹ = (z : ℚ)) := by
  intro n
  induction n using 𝔈                       with
  | h n ih =>
    have hneF : constantCoeff F ≠ 0 := by rw [hcF]; exact one_ne_zero
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨⟨1, by simpa using hcF⟩, ⟨1, ?_⟩⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hcF, inv_one]
      norm_num
    have hFn : ∃ z : ℤ, coeff n F = (z : ℚ) := by
      have hR0 : constantCoeff (X * F⁻¹) = 0 := by simp
      have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hR0
      rw [hF, PowerSeries.coeff_subst' hsub]
      have hfin : (∑ᶠ d : ℕ, coeff d A • coeff n ((X * F⁻¹) ^ d)) =
          ∑ d ∈ 𝒞          1 n, coeff d A * coeff n ((X * F⁻¹) ^ d) := by
        rw [finsum_eq_sum_of_support_subset (s := 𝒞          1 n)]
        · refine 𝒬                rfl fun d _ => by simp [smul_eq_mul]
        · intro d hd
          rw [𝓱                   ] at hd
          rw [𝔁             , 𝒩             ]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0] at hd
            exact hd (by simp [hn0])
          · by_contra hgt
            apply hd
            rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega : ¬ d ≤ n), smul_zero]
      rw [hfin]
      have hterm : ∀ d ∈ 𝒞          1 n, ∃ z : ℤ, coeff d A * coeff n ((X * F⁻¹) ^ d) = (z : ℚ) := by
        intro d hd
        rw [𝒩             ] at hd
        obtain ⟨z1, hz1⟩ := hAint d
        rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_pos (by omega : d ≤ n)]
        obtain ⟨z2, hz2⟩ := coeff_pow_int_of_lt (fun j hj => (ih j hj).2) d (n - d) (by omega)
        exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
      choose g hg using hterm
      refine ⟨∑ d ∈ (𝒞          1 n).attach, g d.1 d.2, ?_⟩
      rw [𝓔           ]
      conv_lhs => rw [← 𝓸                 (𝒞          1 n)]
      exact 𝒬                rfl fun d _ => hg d.1 d.2
    refine ⟨hFn, ?_⟩
    have hmul0 : coeff n (F * F⁻¹) = 0 := by
      rw [PowerSeries.mul_inv_cancel F hneF, PowerSeries.coeff_one, if_neg hn0]
    rw [PowerSeries.coeff_mul] at hmul0
    have h0mem : (0, n) ∈ 𝒱                                   n := 𝒯.mpr                                       (zero_add n)
    rw [← 𝔉                    _ _ h0mem] at hmul0
    have h0term : coeff 0 F * coeff n F⁻¹ = coeff n F⁻¹ := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hcF, one_mul]
    rw [h0term] at hmul0
    have hFinv_eq : coeff n F⁻¹ = -∑ x ∈ (𝒱                                   n).erase (0, n), coeff x.1 F * coeff x.2 F⁻¹ := by
      linarith
    rw [hFinv_eq]
    have hterm2 : ∀ x ∈ (𝒱                                   n).erase (0, n),
        ∃ z : ℤ, coeff x.1 F * coeff x.2 F⁻¹ = (z : ℚ) := by
      intro x hx
      rw [𝔲               , 𝒯                                      ] at hx
      have hx1 : x.1 ≠ 0 := fun h0 => hx.1 (Prod.ext h0 (by omega))
      have hx2lt : x.2 < n := by omega
      obtain ⟨z1, hz1⟩ : ∃ z : ℤ, coeff x.1 F = (z : ℚ) := by
        by_cases hlt : x.1 < n
        · exact (ih x.1 hlt).1
        · have heq : x.1 = n := by omega
          exact heq ▸ hFn
      obtain ⟨z2, hz2⟩ := (ih x.2 hx2lt).2
      exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
    choose g2 hg2 using hterm2
    refine ⟨-∑ x ∈ ((𝒱                                   n).erase (0, n)).attach, g2 x.1 x.2, ?_⟩
    rw [Int.cast_neg, 𝓔           ]
    congr 1
    conv_lhs => rw [← 𝓸                 ((𝒱                                   n).erase (0, n))]
    exact 𝒬                rfl fun x _ => hg2 x.1 x.2

private lemma zpowS_F_coeff_int {A F : PowerSeries ℚ}
    (hAint : ∀ k : ℕ, ∃ z : ℤ, coeff k A = (z : ℚ))
    (hcF : constantCoeff F = 1) (hF : F = PowerSeries.subst (X * F⁻¹) A)
    (e : ℤ) (N : ℕ) :
    ∃ z : ℤ, coeff N (OMA.S_oeis_a267220.zpowS F e) = (z : ℚ) := by
  have hall := F_and_inv_coeff_int hAint hcF hF
  simp only [OMA.S_oeis_a267220.zpowS]
  split_ifs
  · exact coeff_pow_int_of_lt (fun j _ => (hall j).1) e.toNat N (𝔜                N)
  · exact coeff_pow_int_of_lt (fun j _ => (hall j).2) (-e).toNat N (𝔜                N)

private lemma coeff_pow_eq_of_eq_lt {P Q : PowerSeries ℚ} {n d : ℕ}
    (hP0 : constantCoeff P = 0) (hQ0 : constantCoeff Q = 0)
    (heq : ∀ j < n, coeff j P = coeff j Q) (hd : 2 ≤ d) :
    coeff n (P ^ d) = coeff n (Q ^ d) := by
  have hgen : ∀ (k m : ℕ), (m < n ∨ 2 ≤ k) →
      (k = 0 ∨ m ≤ n) → coeff m (P ^ k) = coeff m (Q ^ k) := by
    intro k
    induction k with
    | zero => intro m _ _; simp
    | succ k ih =>
      intro m hcond hle
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine 𝒬                rfl fun x hx => ?_
      rw [𝒯                                      ] at hx
      by_cases hx2 : x.2 = 0
      · have hP0' : coeff 0 P = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hP0
        have hQ0' : coeff 0 Q = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hQ0
        rw [hx2, hP0', hQ0', mul_zero, mul_zero]
      · by_cases hk0 : k = 0
        · subst hk0
          have hm : m < n := by rcases hcond with h | h; exact h; omega
          have hx2lt : x.2 < n := by omega
          rw [pow_zero, pow_zero, heq x.2 hx2lt]
        · have hx1lt : x.1 < n := by omega
          by_cases hx10 : x.1 = 0
          · have hPk0 : coeff 0 (P ^ k) = 0 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hP0, zero_pow hk0]
            have hQk0 : coeff 0 (Q ^ k) = 0 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hQ0, zero_pow hk0]
            rw [hx10, hPk0, hQk0, zero_mul, zero_mul]
          · have hx2lt' : x.2 < n := by omega
            rw [ih x.1 (Or.inl hx1lt) (Or.inr (by omega)), heq x.2 hx2lt']
  exact hgen d n (Or.inr hd) (Or.inr (le_refl n))

private lemma subst_G_R_eq_X {A F : PowerSeries ℚ}
    (hcA : constantCoeff A = 1) (hcF : constantCoeff F = 1)
    (hF : F = PowerSeries.subst (X * F⁻¹) A) :
    PowerSeries.subst (X * A) (X * F⁻¹) = X := by
  let R : PowerSeries ℚ := X * F⁻¹
  let G : PowerSeries ℚ := X * A
  have hR0 : constantCoeff R = 0 := by simp [R]
  have hG0 : constantCoeff G = 0 := by simp [G]
  have hsubR : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero' hR0
  have hsubG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  have hneF : constantCoeff F ≠ 0 := by rw [hcF]; exact one_ne_zero
  have hRG : PowerSeries.subst R G = X := by
    simp only [G]
    rw [PowerSeries.subst_mul hsubR, PowerSeries.subst_X hsubR, ← hF]
    simp only [R]
    rw [mul_assoc, PowerSeries.inv_mul_cancel F hneF, mul_one]
  let H1 : PowerSeries ℚ := PowerSeries.subst G R
  have hH10 : constantCoeff H1 = 0 := by
    simp only [H1, R]
    rw [PowerSeries.subst_mul hsubG, PowerSeries.subst_X hsubG, map_mul, hG0, zero_mul]
  have hsubH1 : PowerSeries.HasSubst H1 := PowerSeries.HasSubst.of_constantCoeff_zero' hH10
  have hGH1 : PowerSeries.subst H1 G = G := by
    have hcomp := congrFun (PowerSeries.subst_comp_subst (R := ℚ) hsubR hsubG) G
    dsimp only [𝔅                  ] at hcomp
    rw [hRG, PowerSeries.subst_X hsubG] at hcomp
    exact hcomp.symm
  ext n
  induction n using 𝔈                       with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_X]
      exact hH10
    have h1 := congrArg (coeff n) hGH1
    rw [PowerSeries.coeff_subst' hsubH1] at h1
    have h2 : coeff n G = coeff n (PowerSeries.subst X G) := by rw [PowerSeries.X_subst]
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp : constantCoeff (X : PowerSeries ℚ) = 0))] at h2
    have hfin1 : (∑ᶠ d : ℕ, coeff d G • coeff n (H1 ^ d)) =
        coeff 1 G * coeff n H1 + ∑ d ∈ 𝒞          2 n, coeff d G * coeff n (H1 ^ d) := by
      have hsupp : (∑ᶠ d : ℕ, coeff d G • coeff n (H1 ^ d)) =
          ∑ d ∈ 𝒞          1 n, coeff d G * coeff n (H1 ^ d) := by
        rw [finsum_eq_sum_of_support_subset (s := 𝒞          1 n)]
        · refine 𝒬                rfl fun d _ => by simp [smul_eq_mul]
        · intro d hd
          rw [𝓱                   ] at hd
          rw [𝔁             , 𝒩             ]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0] at hd
            exact hd (by simp [hn0])
          · by_contra hgt
            apply hd
            have hpow0 : coeff n (H1 ^ d) = 0 := by
              have hXdiv : ∃ Q : PowerSeries ℚ, H1 = X * Q := by
                refine ⟨PowerSeries.mk fun k => coeff (k + 1) H1, ?_⟩
                ext k
                cases k with
                | zero => simp [hH10]
                | succ k => simp
              rcases hXdiv with ⟨Q, hQ⟩
              rw [hQ, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega : ¬ d ≤ n)]
            rw [hpow0, smul_zero]
      rw [hsupp]
      have hsplit : 𝒞          1 n = insert 1 (𝒞          2 n) := by
        ext d; simp only [𝒩             , 𝓹                ]; omega
      rw [hsplit, 𝓀                 (by simp), pow_one]
    have hfin2 : (∑ᶠ d : ℕ, coeff d G • coeff n ((X : PowerSeries ℚ) ^ d)) =
        coeff 1 G * coeff n (X : PowerSeries ℚ) +
          ∑ d ∈ 𝒞          2 n, coeff d G * coeff n ((X : PowerSeries ℚ) ^ d) := by
      have hsupp : (∑ᶠ d : ℕ, coeff d G • coeff n ((X : PowerSeries ℚ) ^ d)) =
          ∑ d ∈ 𝒞          1 n, coeff d G * coeff n ((X : PowerSeries ℚ) ^ d) := by
        rw [finsum_eq_sum_of_support_subset (s := 𝒞          1 n)]
        · refine 𝒬                rfl fun d _ => by simp [smul_eq_mul]
        · intro d hd
          rw [𝓱                   ] at hd
          rw [𝔁             , 𝒩             ]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0] at hd
            exact hd (by simp [hn0])
          · by_contra hgt
            apply hd
            rw [PowerSeries.coeff_X_pow, if_neg (by omega), smul_zero]
      rw [hsupp]
      have hsplit : 𝒞          1 n = insert 1 (𝒞          2 n) := by
        ext d; simp only [𝒩             , 𝓹                ]; omega
      rw [hsplit, 𝓀                 (by simp), pow_one]
    rw [hfin1] at h1
    rw [hfin2] at h2
    have htail : (∑ d ∈ 𝒞          2 n, coeff d G * coeff n (H1 ^ d)) =
        ∑ d ∈ 𝒞          2 n, coeff d G * coeff n ((X : PowerSeries ℚ) ^ d) := by
      refine 𝒬                rfl fun d hd => ?_
      rw [𝒩             ] at hd
      rw [coeff_pow_eq_of_eq_lt hH10 (by simp) ih hd.1]
    have hG1 : coeff 1 G = 1 := by simp [G, hcA]
    rw [htail, hG1, one_mul] at h1
    rw [hG1, one_mul] at h2
    linarith

private lemma lagrange_coeff {A F : PowerSeries ℚ}
    (hcA : constantCoeff A = 1) (hcF : constantCoeff F = 1)
    (hF : F = PowerSeries.subst (X * F⁻¹) A)
    (H : PowerSeries ℚ) (N : ℕ) (hN : 1 ≤ N) :
    coeff (N - 1) (derivative ℚ H * A⁻¹ ^ N) =
      (N : ℚ) * coeff N (PowerSeries.subst (X * F⁻¹) H) := by
  let R : PowerSeries ℚ := X * F⁻¹
  let G : PowerSeries ℚ := X * A
  have hR0 : constantCoeff R = 0 := by simp [R]
  have hG0 : constantCoeff G = 0 := by simp [G]
  have hsubR : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero' hR0
  have hsubG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
  have hGR : PowerSeries.subst G R = X := subst_G_R_eq_X hcA hcF hF
  have hneA : constantCoeff A ≠ 0 := by rw [hcA]; exact one_ne_zero
  let c : ℕ → ℚ := fun j => coeff j (PowerSeries.subst R H)
  let S : PowerSeries ℚ := ∑ j ∈ 𝒜            (N + 1), C (c j) * X ^ j
  let D : PowerSeries ℚ := PowerSeries.subst R H - S
  have hD_zero : ∀ k ≤ N, coeff k D = 0 := by
    intro k hk
    simp only [D, S, map_sub, map_sum, coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [𝔫                 (𝒜            (N + 1)) k]
    rw [if_pos (𝒦.mpr                (by omega)), sub_self]
  have hDG_zero : ∀ k ≤ N, coeff k (PowerSeries.subst G D) = 0 := by
    intro k hk
    rw [PowerSeries.coeff_subst' hsubG]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hdk : d ≤ k
    · rw [hD_zero d (le_trans hdk hk), zero_smul]
    · have hpow0 : coeff k (G ^ d) = 0 := by
        simp only [G, mul_pow]
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      rw [hpow0, smul_zero]
  have hsub_D : PowerSeries.subst G D = H - ∑ j ∈ 𝒜            (N + 1), C (c j) * G ^ j := by
    have hcomp := congrFun (PowerSeries.subst_comp_subst (R := ℚ) hsubR hsubG) H
    dsimp only [𝔅                  ] at hcomp
    rw [hGR, PowerSeries.X_subst] at hcomp
    simp only [D, S]
    have hsub_sub : ∀ f g : PowerSeries ℚ,
        PowerSeries.subst G (f - g) = PowerSeries.subst G f - PowerSeries.subst G g := by
      intro f g
      have hrew : f - g = f + C (-1 : ℚ) * g := by simp [sub_eq_add_neg]
      rw [hrew, PowerSeries.subst_add hsubG, PowerSeries.subst_mul hsubG, PowerSeries.subst_C]
      change PowerSeries.subst G f + C (-1 : ℚ) * PowerSeries.subst G g = _
      simp [sub_eq_add_neg]
    have hsub_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries ℚ),
        PowerSeries.subst G (∑ j ∈ s, f j) = ∑ j ∈ s, PowerSeries.subst G (f j) := by
      intro s f
      induction s using 𝓜                   with
      | empty =>
        simp only [𝔬               ]
        rw [← map_zero (C : ℚ →+* PowerSeries ℚ), PowerSeries.subst_C]; simp
      | insert a s ha ih =>
        rw [𝓀                 ha, 𝓀                 ha, PowerSeries.subst_add hsubG, ih]
    rw [hsub_sub, hcomp, hsub_sum]
    congr 1
    refine 𝒬                rfl fun j _ => ?_
    rw [PowerSeries.subst_mul hsubG, PowerSeries.subst_pow hsubG, PowerSeries.subst_X hsubG,
        PowerSeries.subst_C]
    rfl
  have hH_eq_upto : ∀ k ≤ N, coeff k H = coeff k (∑ j ∈ 𝒜            (N + 1), C (c j) * G ^ j) := by
    intro k hk
    have h0 := hDG_zero k hk
    rw [hsub_D, map_sub] at h0
    exact sub_eq_zero.mp h0
  have hH'_eq : ∀ k < N, coeff k (derivative ℚ H) =
      coeff k (derivative ℚ (∑ j ∈ 𝒜            (N + 1), C (c j) * G ^ j)) := by
    intro k hk
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hH_eq_upto (k + 1) (by omega)]
  have hprod_eq : coeff (N - 1) (derivative ℚ H * A⁻¹ ^ N) =
      coeff (N - 1) (derivative ℚ (∑ j ∈ 𝒜            (N + 1), C (c j) * G ^ j) * A⁻¹ ^ N) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine 𝒬                rfl fun x hx => ?_
    rw [𝒯                                      ] at hx
    rw [hH'_eq x.1 (by omega)]
  rw [hprod_eq, map_sum, 𝔪             , map_sum]
  have hrange : 𝒜            (N + 1) = insert N (insert 0 (𝔞          1 N)) := by
    ext j; simp only [𝒦               , 𝓹                , 𝔖             ]; omega
  rw [hrange, 𝓀                 (by simp; omega), 𝓀                 (by simp)]
  have h0_term : coeff (N - 1) (derivative ℚ (C (c 0) * G ^ 0) * A⁻¹ ^ N) = 0 := by
    simp
  have hderiv_pow : ∀ j : ℕ, 1 ≤ j →
      derivative ℚ (C (c j) * G ^ j) = C ((j : ℚ) * c j) * G ^ (j - 1) * derivative ℚ G := by
    intro j hj
    have hpow : ∀ k : ℕ, derivative ℚ (G ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * G ^ k * derivative ℚ G := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Derivation.leibniz, ih]
        simp only [smul_eq_mul, 𝓚           , 𝒿           , map_add, map_one]
        ring
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    have hj1 : j = (j - 1) + 1 := by omega
    have hpow_j : derivative ℚ (G ^ j) = C (j : ℚ) * G ^ (j - 1) * derivative ℚ G := by
      conv_lhs => rw [hj1]
      rw [hpow (j - 1), ← hj1]
    rw [hpow_j, map_mul (C : ℚ →+* PowerSeries ℚ)]
    ring
  have htop_term : coeff (N - 1) (derivative ℚ (C (c N) * G ^ N) * A⁻¹ ^ N) = (N : ℚ) * c N := by
    rw [hderiv_pow N hN]
    have hsimp : C ((N : ℚ) * c N) * G ^ (N - 1) * derivative ℚ G * A⁻¹ ^ N =
        C ((N : ℚ) * c N) * (X ^ (N - 1) * (A⁻¹ * derivative ℚ G)) := by
      simp only [G, mul_pow]
      have hAN : A ^ (N - 1) * A⁻¹ ^ N = A⁻¹ := by
        conv_lhs => arg 2; rw [show N = (N - 1) + 1 by omega, pow_succ]
        rw [← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel A hneA, one_pow, one_mul]
      calc C ((N : ℚ) * c N) * (X ^ (N - 1) * A ^ (N - 1)) * derivative ℚ (X * A) * A⁻¹ ^ N
          = C ((N : ℚ) * c N) * (X ^ (N - 1) * ((A ^ (N - 1) * A⁻¹ ^ N) * derivative ℚ (X * A))) := by ring
        _ = C ((N : ℚ) * c N) * (X ^ (N - 1) * (A⁻¹ * derivative ℚ (X * A))) := by rw [hAN]
    rw [hsimp, coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (le_refl _)]
    simp only [Nat.sub_self]
    have hconst : coeff 0 (A⁻¹ * derivative ℚ G) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [G]
      rw [Derivation.leibniz, PowerSeries.derivative_X]
      simp only [smul_eq_mul, map_mul, map_add, PowerSeries.constantCoeff_inv, hcA, inv_one,
        PowerSeries.constantCoeff_X, zero_mul, mul_one]
      norm_num
    rw [hconst, mul_one]
  have hmid_zero : (∑ j ∈ 𝔞          1 N, coeff (N - 1) (derivative ℚ (C (c j) * G ^ j) * A⁻¹ ^ N)) = 0 := by
    refine 𝔏                  fun j hj => ?_
    rw [𝔖             ] at hj
    rw [hderiv_pow j hj.1]
    set k := N - j
    have hk1 : 1 ≤ k := by omega
    have hk0 : (k : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
    let P : PowerSeries ℚ := A⁻¹ ^ k
    have hP_deriv : derivative ℚ P = -(C (k : ℚ) * (A⁻¹ ^ (k + 1) * derivative ℚ A)) := by
      have hpow : ∀ m : ℕ, derivative ℚ (A⁻¹ ^ m) = C (m : ℚ) * A⁻¹ ^ (m - 1) * derivative ℚ (A⁻¹) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Derivation.leibniz]
          simp only [smul_eq_mul]
          cases m with
          | zero => simp
          | succ m =>
            rw [ihm]
            simp only [𝓒                 , 𝓚           , 𝒿           , map_add, map_one]
            ring
      simp only [P]
      rw [hpow k, deriv_inv_eq hcA]
      have hpow_eq : A⁻¹ ^ (k - 1) * A⁻¹ ^ 2 = A⁻¹ ^ (k + 1) := by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      calc C (k : ℚ) * A⁻¹ ^ (k - 1) * -(A⁻¹ ^ 2 * derivative ℚ A)
          = -(C (k : ℚ) * ((A⁻¹ ^ (k - 1) * A⁻¹ ^ 2) * derivative ℚ A)) := by ring
        _ = -(C (k : ℚ) * (A⁻¹ ^ (k + 1) * derivative ℚ A)) := by rw [hpow_eq]
    have hident : G ^ (j - 1) * derivative ℚ G * A⁻¹ ^ N =
        X ^ (j - 1) * (P - C ((k : ℚ)⁻¹) * (X * derivative ℚ P)) := by
      simp only [G, mul_pow]
      rw [Derivation.leibniz, PowerSeries.derivative_X, hP_deriv]
      simp only [smul_eq_mul, mul_one]
      have hAN1 : A ^ (j - 1) * A⁻¹ ^ N = A⁻¹ ^ (k + 1) := by
        have hNsplit : N = (j - 1) + (k + 1) := by omega
        conv_lhs => rw [hNsplit, pow_add]
        rw [← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel A hneA, one_pow, one_mul]
      have hAN2 : A⁻¹ ^ (k + 1) * A = P := by
        simp only [P, pow_succ, mul_assoc, PowerSeries.inv_mul_cancel A hneA, mul_one]
      have hkk : C ((k : ℚ)⁻¹) * C (k : ℚ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hk0, map_one]
      calc (X ^ (j - 1) * A ^ (j - 1)) * (X * derivative ℚ A + A) * A⁻¹ ^ N
          = X ^ (j - 1) * ((A ^ (j - 1) * A⁻¹ ^ N) * A + X * ((A ^ (j - 1) * A⁻¹ ^ N) * derivative ℚ A)) := by ring
        _ = X ^ (j - 1) * (A⁻¹ ^ (k + 1) * A + X * (A⁻¹ ^ (k + 1) * derivative ℚ A)) := by rw [hAN1]
        _ = X ^ (j - 1) * (P + (C ((k : ℚ)⁻¹) * C (k : ℚ)) * (X * (A⁻¹ ^ (k + 1) * derivative ℚ A))) := by
            rw [hAN2, hkk, one_mul]
        _ = X ^ (j - 1) * (P - C (k : ℚ)⁻¹ * (X * -(C (k : ℚ) * (A⁻¹ ^ (k + 1) * derivative ℚ A)))) := by ring
    rw [show C ((j : ℚ) * c j) * G ^ (j - 1) * derivative ℚ G * A⁻¹ ^ N =
          C ((j : ℚ) * c j) * (G ^ (j - 1) * derivative ℚ G * A⁻¹ ^ N) by ring,
        hident, coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega : j - 1 ≤ N - 1)]
    have hsub : N - 1 - (j - 1) = k := by omega
    rw [hsub, map_sub, coeff_C_mul]
    have hXdP : coeff k (X * derivative ℚ P) = (k : ℚ) * coeff k P := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hk_cast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast 𝒢                  hk1
      conv_lhs => rw [hk_eq]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ← hk_eq]
      linear_combination (coeff k P) * hk_cast
    rw [hXdP, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul, sub_self, mul_zero]
  rw [htop_term, h0_term, hmid_zero, add_zero, add_zero]

private lemma subst_zpowS {A F : PowerSeries ℚ}
    (hcA : constantCoeff A = 1) (hcF : constantCoeff F = 1)
    (hF : F = PowerSeries.subst (X * F⁻¹) A) (e : ℤ) :
    PowerSeries.subst (X * F⁻¹) (OMA.S_oeis_a267220.zpowS A e) = OMA.S_oeis_a267220.zpowS F e := by
  let R : PowerSeries ℚ := X * F⁻¹
  have hsubR : PowerSeries.HasSubst R := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [R])
  have hinv : PowerSeries.subst R A⁻¹ = F⁻¹ := by
    have hneA : constantCoeff A ≠ 0 := by rw [hcA]; exact one_ne_zero
    have hneF : constantCoeff F ≠ 0 := by rw [hcF]; exact one_ne_zero
    have h1 : F * PowerSeries.subst R A⁻¹ = 1 := by
      rw [hF, ← PowerSeries.subst_mul hsubR, PowerSeries.mul_inv_cancel A hneA]
      change PowerSeries.subst R (C 1) = 1
      rw [PowerSeries.subst_C]; rfl
    have h2 := congrArg (fun x => F⁻¹ * x) h1
    rw [← mul_assoc, PowerSeries.inv_mul_cancel F hneF, one_mul, mul_one] at h2
    exact h2
  simp only [OMA.S_oeis_a267220.zpowS]
  split_ifs
  · rw [PowerSeries.subst_pow hsubR, ← hF]
  · rw [PowerSeries.subst_pow hsubR, hinv]

private lemma zpowS_mul_inv_pow {A : PowerSeries ℚ} (hcA : constantCoeff A = 1) (e : ℤ) (N : ℕ) :
    OMA.S_oeis_a267220.zpowS A e * A⁻¹ ^ N = OMA.S_oeis_a267220.zpowS A (e - (N : ℤ)) := by
  have hneA : constantCoeff A ≠ 0 := by rw [hcA]; exact one_ne_zero
  have hcancel : ∀ a b : ℕ, A ^ a * A⁻¹ ^ b =
      if b ≤ a then A ^ (a - b) else A⁻¹ ^ (b - a) := by
    intro a b
    split_ifs with hba
    · conv_lhs => rw [show a = (a - b) + b by omega, pow_add]
      rw [mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel A hneA, one_pow, mul_one]
    · conv_lhs => rw [show b = a + (b - a) by omega, pow_add]
      rw [← mul_assoc, ← mul_pow, PowerSeries.mul_inv_cancel A hneA, one_pow, one_mul]
  simp only [OMA.S_oeis_a267220.zpowS]
  split_ifs with h1 h2 h2
  · rw [hcancel, if_pos (by omega)]
    congr 1; omega
  · rw [hcancel, if_neg (by omega)]
    congr 1; omega
  · omega
  · rw [← pow_add]; congr 1; omega

private lemma F_zpow_coeff_rel {A F : PowerSeries ℚ}
    (hcA : constantCoeff A = 1)
    (hDA : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ))
    (hcF : constantCoeff F = 1) (hF : F = PowerSeries.subst (X * F⁻¹) A)
    (m : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ((m - 1 : ℤ) : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS F (m * (N : ℤ))) =
      (m : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ))) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ)
  have hlag := lagrange_coeff hcA hcF hF (OMA.S_oeis_a267220.zpowS A (m * (N : ℤ))) N hN
  rw [subst_zpowS hcA hcF hF] at hlag
  have h1 := zpowS_logDeriv hcA hDA (m * (N : ℤ))
  have h2 := zpowS_logDeriv hcA hDA ((m - 1) * (N : ℤ))
  have hX_ident : X * (C ((m - 1 : ℤ) : ℚ) * (derivative ℚ (OMA.S_oeis_a267220.zpowS A (m * (N : ℤ))) * A⁻¹ ^ N)) =
      X * (C (m : ℚ) * derivative ℚ (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ)))) := by
    calc X * (C ((m - 1 : ℤ) : ℚ) * (derivative ℚ (OMA.S_oeis_a267220.zpowS A (m * (N : ℤ))) * A⁻¹ ^ N))
        = C ((m - 1 : ℤ) : ℚ) * ((X * derivative ℚ (OMA.S_oeis_a267220.zpowS A (m * (N : ℤ)))) * A⁻¹ ^ N) := by ring
      _ = C ((m - 1 : ℤ) : ℚ) * ((OMA.S_oeis_a267220.zpowS A (m * (N : ℤ)) * (C ((m * (N : ℤ) : ℤ) : ℚ) * L)) * A⁻¹ ^ N) := by rw [h1]
      _ = C (m : ℚ) * ((OMA.S_oeis_a267220.zpowS A (m * (N : ℤ)) * A⁻¹ ^ N) * (C (((m - 1) * (N : ℤ) : ℤ) : ℚ) * L)) := by
          simp only [𝓳           , 𝓑           , Int.cast_one, map_mul, map_sub, map_one]; ring
      _ = C (m : ℚ) * (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ)) * (C (((m - 1) * (N : ℤ) : ℤ) : ℚ) * L)) := by
          rw [zpowS_mul_inv_pow hcA, show m * (N : ℤ) - (N : ℤ) = (m - 1) * (N : ℤ) by ring]
      _ = C (m : ℚ) * (X * derivative ℚ (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ)))) := by rw [← h2]
      _ = X * (C (m : ℚ) * derivative ℚ (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ)))) := by ring
  have hcoeff := congrArg (coeff N) hX_ident
  have hN_eq : N = (N - 1) + 1 := by omega
  have hL : coeff N (X * (C ((m - 1 : ℤ) : ℚ) *
        (derivative ℚ (OMA.S_oeis_a267220.zpowS A (m * (N : ℤ))) * A⁻¹ ^ N))) =
      ((m - 1 : ℤ) : ℚ) * ((N : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS F (m * (N : ℤ)))) := by
    conv_lhs => rw [hN_eq]; rw [PowerSeries.coeff_succ_X_mul]
    rw [← hN_eq, coeff_C_mul, hlag]
  have hR : coeff N (X * (C (m : ℚ) * derivative ℚ (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ))))) =
      (m : ℚ) * ((N : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ)))) := by
    have hN_cast : ((N - 1 : ℕ) : ℚ) + 1 = (N : ℚ) := by exact_mod_cast 𝒢                  hN
    conv_lhs => rw [hN_eq]; rw [PowerSeries.coeff_succ_X_mul]
    rw [← hN_eq, coeff_C_mul, PowerSeries.coeff_derivative, ← hN_eq]
    linear_combination (m : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS A ((m - 1) * (N : ℤ))) * hN_cast
  rw [hL, hR] at hcoeff
  have hN0 : (N : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
  apply mul_left_cancel₀ hN0
  linarith

private lemma F_zpow_coeff_one {A F : PowerSeries ℚ}
    (hcA : constantCoeff A = 1)
    (hDA : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ))
    (hcF : constantCoeff F = 1) (hF : F = PowerSeries.subst (X * F⁻¹) A)
    (N : ℕ) (hN : 1 ≤ N) :
    coeff N (OMA.S_oeis_a267220.zpowS F (1 * (N : ℤ))) = (A5259 N : ℚ) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (A5259 k : ℚ)
  have hlag := lagrange_coeff hcA hcF hF (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ))) N hN
  rw [subst_zpowS hcA hcF hF] at hlag
  have h1 := zpowS_logDeriv hcA hDA (1 * (N : ℤ))
  have hX_ident : X * (derivative ℚ (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ))) * A⁻¹ ^ N) =
      C (N : ℚ) * L := by
    calc X * (derivative ℚ (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ))) * A⁻¹ ^ N)
        = (X * derivative ℚ (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ)))) * A⁻¹ ^ N := by ring
      _ = (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ)) * (C ((1 * (N : ℤ) : ℤ) : ℚ) * L)) * A⁻¹ ^ N := by rw [h1]
      _ = (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ)) * A⁻¹ ^ N) * (C (N : ℚ) * L) := by
          simp only [one_mul, 𝓃               ]; ring
      _ = OMA.S_oeis_a267220.zpowS A 0 * (C (N : ℚ) * L) := by
          rw [zpowS_mul_inv_pow hcA, one_mul, sub_self]
      _ = C (N : ℚ) * L := by simp [OMA.S_oeis_a267220.zpowS]
  have hcoeff := congrArg (coeff N) hX_ident
  have hN_eq : N = (N - 1) + 1 := by omega
  have hL : coeff N (X * (derivative ℚ (OMA.S_oeis_a267220.zpowS A (1 * (N : ℤ))) * A⁻¹ ^ N)) =
      (N : ℚ) * coeff N (OMA.S_oeis_a267220.zpowS F (1 * (N : ℤ))) := by
    conv_lhs => rw [hN_eq]; rw [PowerSeries.coeff_succ_X_mul]
    rw [← hN_eq, hlag]
  rw [hL, coeff_C_mul] at hcoeff
  simp only [L, PowerSeries.coeff_mk, if_neg (by omega : N ≠ 0)] at hcoeff
  have hN0 : (N : ℚ) ≠ 0 := 𝒰.mpr                (by omega)
  exact mul_left_cancel₀ hN0 hcoeff

end OMA_A267220

theorem OMA.solution : type_of% @OMA.S_oeis_a267220.main := by
  intro A F hcA hDA hcF hF m p hp hp5 n r hn hr
  have hp2 : p ≠ 2 := by omega
  have hDA' : PowerSeries.X * PowerSeries.derivative ℚ A =
      A * PowerSeries.mk fun k => if k = 0 then 0 else (OMA_A267220.A5259 k : ℚ) := by
    simpa only [OMA_A267220.A5259_cast_eq] using hDA
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hN1 : 1 ≤ N := 𝓇           hn (pow_pos hp.pos r)
  have hM1 : 1 ≤ M := 𝓇           hn (pow_pos hp.pos (r - 1))
  constructor
  · have h1 := OMA_A267220.zpowS_eq_partition_sum hcA hDA' m N
    have h0 := OMA_A267220.zpowS_eq_partition_sum hcA hDA' m M
    obtain ⟨z, hz⟩ := OMA_A267220.partition_sum_supercong m hp hp2 hn hr (v := 0) (by simp)
    refine ⟨z, ?_⟩
    rw [h1, h0, ← 𝓑           , hz]
    push_cast; simp
  · by_cases hm1 : m = 1
    · subst hm1
      rw [OMA_A267220.F_zpow_coeff_one hcA hDA' hcF hF N hN1,
          OMA_A267220.F_zpow_coeff_one hcA hDA' hcF hF M hM1]
      obtain ⟨z, hz⟩ := OMA_A267220.A5259_supercong_odd (m := n) hp hp2 hr
      refine ⟨z, ?_⟩
      have hq := congrArg (fun t : ℤ => (t : ℚ)) hz
      simpa [N, M, 𝓽           ] using hq
    · have : Fact p.Prime := ⟨hp⟩
      have hm1_ne : (m - 1).natAbs ≠ 0 := 𝓻.mpr                  (sub_ne_zero.mpr hm1)
      set v := padicValNat p (m - 1).natAbs
      have hv_nat : p ^ v ∣ (m - 1).natAbs := pow_padicValNat_dvd
      have hcv : ((p : ℤ) ^ v) ∣ (m - 1) := by
        have := 𝓢.mpr               hv_nat
        rwa [𝓠              ] at this
      have hA_super := OMA_A267220.partition_sum_supercong (m - 1) hp hp2 hn hr hcv
      have hrelN := OMA_A267220.F_zpow_coeff_rel hcA hDA' hcF hF m N hN1
      have hrelM := OMA_A267220.F_zpow_coeff_rel hcA hDA' hcF hF m M hM1
      rw [OMA_A267220.zpowS_eq_partition_sum hcA hDA' (m - 1) N] at hrelN
      rw [OMA_A267220.zpowS_eq_partition_sum hcA hDA' (m - 1) M] at hrelM
      obtain ⟨zN, hzN⟩ := OMA_A267220.zpowS_F_coeff_int (OMA_A267220.A_coeff_int hcA hDA') hcF hF (m * (N : ℤ)) N
      obtain ⟨zM, hzM⟩ := OMA_A267220.zpowS_F_coeff_int (OMA_A267220.A_coeff_int hcA hDA') hcF hF (m * (M : ℤ)) M
      have hrel_q : ((m - 1 : ℤ) : ℚ) * ((zN - zM : ℤ) : ℚ) =
          (m : ℚ) * ((OMA_A267220.partSum (m - 1) N - OMA_A267220.partSum (m - 1) M : ℤ) : ℚ) := by
        rw [𝓑            zN zM, 𝓑            (OMA_A267220.partSum (m - 1) N), ← hzN, ← hzM]
        linarith
      have hrel_z : (m - 1) * (zN - zM) =
          m * (OMA_A267220.partSum (m - 1) N - OMA_A267220.partSum (m - 1) M) := by
        exact_mod_cast hrel_q
      have hdvd_prod : ((p : ℤ) ^ (2 * r + v)) ∣ (m - 1) * (zN - zM) := by
        rw [hrel_z]
        exact dvd_mul_of_dvd_right hA_super m
      rcases hcv with ⟨q, hq⟩
      have hdvd2 : ((p : ℤ) ^ (2 * r)) ∣ q * (zN - zM) := by
        rw [pow_add, mul_comm ((p : ℤ) ^ (2 * r)), hq, mul_assoc] at hdvd_prod
        exact (mul_dvd_mul_iff_left (pow_ne_zero v (𝒰.mpr                hp.ne_zero))).mp hdvd_prod
      have hq_ndvd : ¬ (p : ℤ) ∣ q := by
        intro hqp
        have hd1 : ((p : ℤ) ^ (v + 1)) ∣ (m - 1) := by
          rcases hqp with ⟨c, hc⟩
          exact ⟨c, by rw [hq, hc, pow_succ]; ring⟩
        have hd1_nat : p ^ (v + 1) ∣ (m - 1).natAbs := by
          rwa [← 𝓢              , 𝓠              ]
        have := (padicValNat_dvd_iff_le hm1_ne).mp hd1_nat
        omega
      have hcop_nat : 𝒹           (p ^ (2 * r)) q.natAbs := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left (2 * r)
        intro hd
        exact hq_ndvd (Int.dvd_natAbs.mp (𝓢.mpr               hd))
      have hcop_z : IsCoprime ((p : ℤ) ^ (2 * r)) q := by
        have h1 : IsCoprime ((p : ℤ) ^ (2 * r)) (q.natAbs : ℤ) := by exact_mod_cast hcop_nat.isCoprime
        rcases Int.natAbs_eq q with hqpos | hqneg
        · exact hqpos ▸ h1
        · rw [hqneg]; exact h1.neg_right
      obtain ⟨z, hz⟩ := hcop_z.dvd_of_dvd_mul_left hdvd2
      refine ⟨z, ?_⟩
      rw [hzN, hzM, ← 𝓑           , hz]
      push_cast; ring
