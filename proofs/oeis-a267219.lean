import OMAStatements.S_oeis_a267219
open ArithmeticFunction renaming sum_eq_iff_sum_mul_moebius_eq → 𝔔,moebius_eq_zero_of_not_squarefree → 𝔖,moebius_apply_prime → 𝔗,isMultiplicative_moebius → 𝔘
open Finset renaming range → 𝒜,Icc → 𝒞,mem_range → 𝒦,mem_filter → 𝒩,mem_Icc → 𝒪,sum_congr → 𝒰,prod_range_succ → 𝒸,prod_congr → 𝒹,mem_finsuppAntidiag → 𝒽,mul_sum → 𝒿,dvd_sum → 𝓀,Icc_subset_Icc_right → 𝓃,prod_range_succ' → 𝓑,prod_mul_distrib → 𝓒,sum_bij → 𝓓,sum_range_succ → 𝓔,mem_insert_of_mem → 𝓗,sum_union → 𝓘,mem_union → 𝓙,sum_sub_distrib → 𝓜,mem_insert_self → 𝓠,finsuppAntidiag → 𝓢,disjoint_filter → 𝓣,mul_prod_erase → 𝓧,induction_on → 𝓪,sum_subset → 𝓫,sum_insert → 𝓬,sum_filter → 𝓭,decidableDforallFinset → 𝓴,prod_bij → 𝓵,prod_ne_zero_iff → 𝓹,sum_range_succ' → 𝓻,sum_add_distrib → 𝓼,prod_range_add → 𝓿,prod_product → 𝔇,prod_eq_zero → 𝔈,sum_product → 𝔊,prod_insert → 𝔍,mem_product → 𝔎,sum_image → 𝔐,mem_image → 𝔑,sum_eq_zero → 𝔤,single_le_sum → 𝔥,prod_subset → 𝔦,prod_singleton → 𝔧,prod_eq_one → 𝔨,prod_const → 𝔩,mem_of_mem_erase → 𝔪,disjoint_left → 𝔫,card_range → 𝔬,add_sum_erase → 𝔭
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝒱,antidiagonal → 𝓋
open Int renaming toNat_of_nonneg → 𝓊,cast_natCast → 𝓌,cast_prod → 𝓚,cast_sub → 𝓨,cast_mul → 𝓱,natCast_pow → 𝓷,cast_sum → 𝔅,natAbs_ne_zero → 𝔓,natCast_dvd → 𝔙,cast_add → 𝔚,cast → 𝔣
open Nat renaming sub_add_cancel → 𝒥,cast_ne_zero → 𝒬,choose_mul_factorial_mul_factorial → 𝒯,factorial_succ → 𝒲,eq_of_mul_eq_mul_right → 𝒳,Coprime → 𝒴,mul_div_cancel' → 𝒵,mul_div_cancel_left → 𝒶,coprime_one_left → 𝒷,mul_pos → 𝒻,prime_two → 𝒾,cast_one → 𝓁,factorial_pos → 𝓂,cast_sub → 𝓅,add_one_mul_choose_eq → 𝓆,cast_mul → 𝓇,mul_dvd_mul_left → 𝓈,factorial_ne_zero → 𝓍,coprime_comm → 𝓎,le_of_dvd → 𝓏,mul_dvd_mul_iff_left → 𝓐,mem_divisorsAntidiagonal → 𝓖,choose_eq_zero_of_lt → 𝓛,dvd_add_left → 𝓥,dvd_of_mem_divisors → 𝓦,choose_zero_right → 𝓩,pos_of_ne_zero → 𝓮,sub_self → 𝓰,dvd_add_right → 𝓲,add_sub_of_le → 𝓳,choose_self → 𝓶,cast_ofNat → 𝓸,eq_of_mul_eq_mul_left → 𝓺,cast_zero → 𝓽,exists_eq_add_of_le' → 𝓾,pos_of_mem_divisors → 𝔀,sub_zero → 𝔁,cast_sum → 𝔂,cast_pow → 𝔃,cast_add → 𝔄,factorization_def → 𝔉,dvd_sub_iff_left → 𝔏,add_sub_cancel → 𝔒
open Polynomial renaming smeval_sub → 𝔜,smeval_natCast → 𝔞,smeval_mul → 𝔟,smeval_X → 𝔡
open Ring renaming choose → 𝒢,choose_natCast → 𝓉,descPochhammer_eq_factorial_smul_choose → 𝔮,choose_succ_succ → 𝔯
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → 𝓯


/-!
# Proof of Peter Bala's supercongruence conjecture for A267219

Credit: Daniel Whorlow (@draonbioetl)

We prove that for `A(x) = exp(sum_{n >= 1} domb(n) x^n / n)` (where `domb(n)` is OEIS A002895)
and `B = A^(1/4)` with `B(0) = 1`, the coefficients `u_m(N) = [x^N] B(x)^(m*N)` satisfy
`u_m(n*p^r) ≡ u_m(n*p^(r-1)) (mod p^(2*r))` for all integers `m`, primes `p >= 5`, and `n, r >= 1`.

Proof overview:
1. Show `4 ∣ dombNat n` for all `n >= 1` using `2 ∣ (2k).choose k` for `k >= 1`, and set `d4 n = dombNat n / 4`.
2. Deduce `X * deriv B = B * L_d4` from `B^4 = A` and `X * deriv A = A * L_domb`.
3. Prove the supercongruences `p^(2*s) ∣ d4(m*p^s) - d4(m*p^(s-1))` for all odd primes `p` and
   `2^s ∣ d4(m*2^s) - d4(m*2^(s-1))` for `p = 2` via a `p`-adic product expansion of binomial ratios.
4. Apply Möbius inversion to write `B(x) = ∏_{k >= 1} (1 - x^k)^(-b(k))` with integer exponents `b(k)`
   satisfying `p^(2*v_p(k) - v_p(k)) = p^(v_p(k)) ∣ b(k)` for odd primes `p`.
5. Expand `[x^N] B(x)^(m*N)` as an explicit partition sum `partSum m N` and prove
   `p^(2*r) ∣ partSum m (n*p^r) - partSum m (n*p^(r-1))` for all odd primes `p`.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open PowerSeries ArithmeticFunction

namespace OMA_A267219

-- Step 1: p-divisibility in ℚ and elementary product-pairing congruence
-- ============================================================

private def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 𝒴           b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

private lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, 𝒷                    p, by simp⟩

private lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, 𝒷                    p, by simp⟩

private lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, 𝒷                    p, by simp⟩

private lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, 𝒷                    p, by push_cast; ring⟩

private lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, 𝒥                  hle]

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
  induction s using 𝓪                   with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [𝓬                 ha]
    exact (h a (𝓠                      a s)).add hp
      (ih fun i hi => h i (𝓗                        hi))

private lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : 𝒴           d p) :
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
    have : 𝒴           (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using 𝓪                   with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [𝔍                  ha, 𝓬                 ha]
    have hfa : PDiv p k (f a) := hf a (𝓠                      a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (𝓗                        hi)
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
    (n.factorial : ℤ) * 𝒢           r n = ∏ i ∈ 𝒜            n, (r - (i : ℤ)) := by
  have h1 := 𝔮                                            r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, 𝒸                     , ← ih]
    simp only [𝔟                    , 𝔜                    , 𝔡                  ,
      𝔞                        , pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * 𝒢           (X + (l : ℤ) - 1) l = ∏ t ∈ 𝒜            l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine 𝓵               (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [𝒦               ] at hi ⊢; omega
  · intro a ha b hb hab; rw [𝒦               ] at ha hb; omega
  · intro t ht; rw [𝒦               ] at ht; exact ⟨l - 1 - t, 𝒦.mpr                (by omega), by omega⟩
  · intro i hi; rw [𝒦               ] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [𝓅            (by omega), 𝓅            (by omega), 𝓁           ]
    rw [hcast]; ring

private lemma prod_range_mul_split {R : Type*} [CommSemiring R] (p l : ℕ) (hp : 1 ≤ p) (f : ℕ → R) :
    (∏ t ∈ 𝒜            (p * l), f t) =
      (∏ u ∈ 𝒜            l, f (u * p)) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), f (u * p + j)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show p * (l + 1) = p * l + p by ring, 𝓿                    , ih,
      𝒸                     , 𝒸                     ]
    have hblock : (∏ t ∈ 𝒜            p, f (p * l + t)) =
        f (l * p) * ∏ j ∈ 𝒞          1 (p - 1), f (l * p + j) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hp1]
      rw [𝓑                      ]
      simp only [add_zero]
      rw [mul_comm, mul_comm p l]
      congr 1
      refine 𝓵               (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [𝒦               ] at ht; rw [𝒪             ]; omega
      · intro a _ b _ hab; omega
      · intro j hj; rw [𝒪             ] at hj; exact ⟨j - 1, 𝒦.mpr                (by omega), by omega⟩
      · intro t _; rfl
    rw [hblock]; ring

private lemma ring_choose_mul_p_eq_prod {p : ℕ} (hp : p.Prime) (X : ℤ) (l : ℕ) :
    ((𝒢           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) *
      ∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  have h1 := congrArg (𝔣        (R := ℚ)) (ring_choose_add_sub_one_eq_prod ((p : ℤ) * X) (p * l))
  have h2 := congrArg (𝔣        (R := ℚ)) (ring_choose_add_sub_one_eq_prod X l)
  have hpl_fac : ((p * l).factorial : ℚ) =
      (p : ℚ) ^ l * (l.factorial : ℚ) *
      ∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ) := by
    have hrec : ∀ k : ℕ, k.factorial = ∏ t ∈ 𝒜            k, (t + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [𝒲                 , 𝒸                     , ih, mul_comm]
    have hnat2 : ∀ m : ℕ, (p * m).factorial =
        (∏ u ∈ 𝒜            m, ((u + 1) * p)) *
        (∏ u ∈ 𝒜            m, ∏ j ∈ 𝒞          1 (p - 1), (u * p + j)) := by
      have hshift : ∀ u : ℕ, (∏ t ∈ 𝒜            p, (u * p + t + 1)) =
          ((u + 1) * p) * ∏ j ∈ 𝒞          1 (p - 1), (u * p + j) := by
        intro u
        have hp1 : p = (p - 1) + 1 := (𝒥                  hp.one_le).symm
        conv_lhs => arg 1; rw [hp1]
        rw [𝒸                     ]
        rw [show u * p + (p - 1) + 1 = (u + 1) * p by
          rw [add_assoc, ← hp1]; ring]
        rw [mul_comm]
        congr 1
        refine 𝓵               (fun t _ => t + 1) ?_ ?_ ?_ ?_
        · intro t ht; rw [𝒦               ] at ht; rw [𝒪             ]; omega
        · intro a _ b _ hab; omega
        · intro j hj; rw [𝒪             ] at hj; exact ⟨j - 1, 𝒦.mpr                (by omega), by omega⟩
        · intro t _; omega
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [hrec (p * (m + 1)), show p * (m + 1) = p * m + p by ring, 𝓿                    ,
          ← hrec (p * m), ihm]
        have hstep : (∏ t ∈ 𝒜            p, (p * m + t + 1)) =
            ((m + 1) * p) * ∏ j ∈ 𝒞          1 (p - 1), (m * p + j) := by
          simpa [mul_comm p m] using hshift m
        rw [hstep, 𝒸                     , 𝒸                     ]
        ring
    rw [hnat2 l]
    push_cast
    have hfac_l : (∏ u ∈ 𝒜            l, (((u : ℚ) + 1) * (p : ℚ))) = (p : ℚ) ^ l * (l.factorial : ℚ) := by
      rw [𝓒                      , 𝔩                , 𝔬                , mul_comm]
      congr 1
      clear h1 h2 hrec hnat2
      induction l with
      | zero => simp
      | succ l ih => rw [𝒸                     , ih, 𝒲                 ]; push_cast; ring
    rw [hfac_l]
  have hnum : (∏ t ∈ 𝒜            (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ))) =
      (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) := by
    rw [prod_range_mul_split p l hp.one_le (fun t => (p : ℚ) * (X : ℚ) + (t : ℚ))]
    have h0 : (∏ u ∈ 𝒜            l, ((p : ℚ) * (X : ℚ) + ((u * p : ℕ) : ℚ))) =
        (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) := by
      rw [show (p : ℚ) ^ l = ∏ _u ∈ 𝒜            l, (p : ℚ) by simp, ← 𝓒                      ]
      refine 𝒹                 rfl fun u _ => by push_cast; ring
    rw [h0]
  have h1' : ((p * l).factorial : ℚ) * ((𝒢           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) : ℤ) : ℚ) =
      ∏ t ∈ 𝒜            (p * l), ((p : ℚ) * (X : ℚ) + (t : ℚ)) := by
    simpa only [𝓱           , 𝓌               , 𝓚            , 𝔚           ] using h1
  have h2' : (l.factorial : ℚ) * ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ∏ t ∈ 𝒜            l, ((X : ℚ) + (t : ℚ)) := by
    simpa only [𝓱           , 𝓌               , 𝓚            , 𝔚           ] using h2
  have hpl0 : ((p * l).factorial : ℚ) ≠ 0 := 𝒬.mpr                (𝓍                     _)
  have hl0 : (l.factorial : ℚ) ≠ 0 := 𝒬.mpr                (𝓍                     _)
  have hp0 : (p : ℚ) ^ l ≠ 0 := pow_ne_zero l (𝒬.mpr                hp.ne_zero)
  have hden0 : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) ≠ 0 := by
    refine 𝓹.mpr                       fun u _ => 𝓹.mpr                       fun j hj => ?_
    rw [𝒪             ] at hj
    exact 𝒬.mpr                (by omega)
  have hrat : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((p : ℚ) * (X : ℚ) + ((u * p + j : ℕ) : ℚ))) =
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
      (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) := by
    rw [← 𝓒                      ]
    refine 𝒹                 rfl fun u _ => ?_
    rw [← 𝓒                      ]
    refine 𝒹                 rfl fun j hj => ?_
    rw [𝒪             ] at hj
    have h0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := 𝒬.mpr                (by omega)
    field_simp [h0]; ring
  apply mul_left_cancel₀ hpl0
  rw [h1', hnum, hrat, hpl_fac]
  calc (p : ℚ) ^ l * (∏ u ∈ 𝒜            l, ((X : ℚ) + (u : ℚ))) *
        ((∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))))
      = (p : ℚ) ^ l * ((l.factorial : ℚ) * ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ)) *
        ((∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), ((u * p + j : ℕ) : ℚ)) *
         (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1), (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)))) := by
          rw [← h2']
    _ = _ := by ring

private lemma sum_inv_block_pdiv {p : ℕ} (hp : p.Prime) (l : ℕ) :
    PDiv p (if p = 2 then 0 else 1)
      ((1 / (l : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
  by_cases hl : l = 0
  · subst hl; simp; exact PDiv.zero p _
  have hl0 : (l : ℚ) ≠ 0 := 𝒬.mpr                hl
  have hcop : ∀ u : ℕ, ∀ j ∈ 𝒞          1 (p - 1), 𝒴           (u * p + j) p := by
    intro u j hj
    rw [𝒪             ] at hj
    rw [𝓎               , hp.coprime_iff_not_dvd]
    intro hd
    have hdj : p ∣ j := (𝓲                 (dvd_mul_left p u)).mp hd
    have := 𝓏             (by omega) hdj
    omega
  set S : ℚ := ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)
  have hsym : S = ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
      (1 : ℚ) / (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) := by
    simp only [S]
    refine 𝓓              (fun u _ => l - 1 - u) ?_ ?_ ?_ ?_
    · intro u hu; rw [𝒦               ] at hu ⊢; omega
    · intro a ha b hb hab; rw [𝒦               ] at ha hb; omega
    · intro u hu; rw [𝒦               ] at hu; exact ⟨l - 1 - u, 𝒦.mpr                (by omega), by omega⟩
    · intro u hu
      rw [𝒦               ] at hu
      refine 𝓓              (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [𝒪             ] at hj ⊢; omega
      · intro a ha b hb hab; rw [𝒪             ] at ha hb; omega
      · intro j hj; rw [𝒪             ] at hj; exact ⟨p - j, 𝒪.mpr              (by omega), by omega⟩
      · intro j hj; rw [𝒪             ] at hj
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
            simp only [← 𝓼                     ]
      _ = _ := by
            rw [𝒿             ]
            refine 𝒰                rfl fun u hu => ?_
            rw [𝒿             ]
            refine 𝒰                rfl fun j hj => ?_
            rw [𝒦               ] at hu; rw [𝒪             ] at hj
            have hadd : (u * p + j) + ((l - 1 - u) * p + (p - j)) = l * p := by
              have h1 : (l - 1 - u) * p + u * p + p = l * p := by
                rw [← add_mul, show l - 1 - u + u = l - 1 by omega, ← add_one_mul,
                  𝒥                  (by omega)]
              omega
            have hadd_q : ((u * p + j : ℕ) : ℚ) + (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) = (l : ℚ) * (p : ℚ) := by
              exact_mod_cast hadd
            have ha0 : ((u * p + j : ℕ) : ℚ) ≠ 0 := 𝒬.mpr                (by omega)
            have hb0 : (((l - 1 - u) * p + (p - j) : ℕ) : ℚ) ≠ 0 := 𝒬.mpr                (by omega)
            rw [𝓇           ]
            field_simp [ha0, hb0]
            linarith
  have hsum_pdiv : PDiv p 0 (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
      (1 : ℚ) / (((u * p + j) * ((l - 1 - u) * p + (p - j)) : ℕ) : ℚ)) := by
    refine PDiv.sum hp _ _ fun u hu => PDiv.sum hp _ _ fun j hj => ?_
    rw [𝒦               ] at hu; rw [𝒪             ] at hj
    have hc1 := hcop u j (𝒪.mpr              hj)
    have hc2 := hcop (l - 1 - u) (p - j) (𝒪.mpr              (by omega))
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
  · have h2cop : 𝒴           2 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))).symm
    have hp1' : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒷                    p, by simp⟩
    have hp1 : PDiv p 1 ((p : ℚ) / 2) := by
      simpa using hp1'.div_nat_coprime h2cop
    simpa using hp1.mul hsum_pdiv

private lemma ring_choose_mul_p_sub_dvd {p v : ℕ} (hp : p.Prime)
    {X : ℤ} (hX : ((p : ℤ) ^ v) ∣ X) (l : ℕ) :
    ((p : ℤ) ^ ((if p = 2 then 1 else 2) + 2 * v)) ∣
      (𝒢           ((p : ℤ) * X + ((p * l : ℕ) : ℤ) - 1) (p * l) -
       𝒢           (X + (l : ℤ) - 1) l) := by
  by_cases hl : l = 0
  · subst hl; simp
  have hl1 : 1 ≤ l := by omega
  apply PDiv.int_dvd_of_pdiv hp
  rw [𝓨           ]
  rw [ring_choose_mul_p_eq_prod hp X l]
  set I : Finset (ℕ × ℕ) := 𝒜            l ×ˢ 𝒞          1 (p - 1)
  set f : ℕ × ℕ → ℚ := fun q => (p : ℚ) * (X : ℚ) / ((q.1 * p + q.2 : ℕ) : ℚ)
  have hprod_eq : (∏ u ∈ 𝒜            l, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
    rw [𝔇                  ]
  have hsum_eq : (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
        (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
    rw [𝔊                 ]
  have hf_pdiv : ∀ q ∈ I, PDiv p (v + 1) (f q) := by
    intro q hq
    simp only [I, 𝔎                 , 𝒦               , 𝒪             ] at hq
    have hcop : 𝒴           (q.1 * p + q.2) p := by
      rw [𝓎               , hp.coprime_iff_not_dvd]
      intro hd
      have hdj : p ∣ q.2 := (𝓲                 (dvd_mul_left p q.1)).mp hd
      have := 𝓏             (by omega) hdj
      omega
    have hpX : PDiv p (v + 1) ((p : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒷                    p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [add_comm] using hp1.mul hXv
    exact hpX.div_nat_coprime hcop
  have hquad : PDiv p (2 * (v + 1)) ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) :=
    prod_one_add_sub_linear hp I f hf_pdiv
  have hB : ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      (X : ℚ) / (l : ℚ) * ((𝒢           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by
    have hmul_z : (l : ℤ) * 𝒢           (X + (l : ℤ) - 1) l =
        X * 𝒢           (X + (l : ℤ) - 1) (l - 1) := by
      have hf0 : ((l - 1).factorial : ℤ) ≠ 0 := 𝒬.mpr                (𝓍                     _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod X l
      have hb := ring_choose_add_sub_one_eq_prod (X + 1) (l - 1)
      rw [show (X + 1) + ((l - 1 : ℕ) : ℤ) - 1 = X + (l : ℤ) - 1 by
        rw [𝓅            hl1, 𝓁           ]; ring] at hb
      have hfac : (l.factorial : ℤ) = ((l - 1).factorial : ℤ) * (l : ℤ) := by
        have : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [← 𝒥                  hl1, 𝒲                 ]
          rw [𝒥                  hl1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ 𝒜            l, (X + (t : ℤ))) =
          X * ∏ t ∈ 𝒜            (l - 1), ((X + 1) + (t : ℤ)) := by
        conv_lhs => rw [← 𝒥                  hl1, 𝓑                      ]
        simp only [𝓽            , add_zero, mul_comm X]
        congr 1
        refine 𝒹                 rfl fun t _ => by push_cast; ring
      calc ((l - 1).factorial : ℤ) * ((l : ℤ) * 𝒢           (X + (l : ℤ) - 1) l)
          = (l.factorial : ℤ) * 𝒢           (X + (l : ℤ) - 1) l := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ 𝒜            l, (X + (t : ℤ)) := ha
        _ = X * ∏ t ∈ 𝒜            (l - 1), ((X + 1) + (t : ℤ)) := hprod
        _ = X * (((l - 1).factorial : ℤ) * 𝒢           (X + (l : ℤ) - 1) (l - 1)) := by rw [← hb]
        _ = ((l - 1).factorial : ℤ) * (X * 𝒢           (X + (l : ℤ) - 1) (l - 1)) := by ring
    have hmul_q : (l : ℚ) * ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
        (X : ℚ) * ((𝒢           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    have hl0 : (l : ℚ) ≠ 0 := 𝒬.mpr                hl
    field_simp [hl0]
    linarith
  have hsplit : ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∏ q ∈ I, (1 + f q)) -
        ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) =
      ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * ((∏ q ∈ I, (1 + f q)) - 1 - ∑ q ∈ I, f q) +
      ((𝒢           (X + (l : ℤ) - 1) l : ℤ) : ℚ) * (∑ q ∈ I, f q) := by ring
  rw [hprod_eq, hsplit]
  refine PDiv.add hp ?_ ?_
  · have hq := (PDiv.intCast p (𝒢           (X + (l : ℤ) - 1) l)).mul hquad
    rw [zero_add] at hq
    exact hq.mono (by split_ifs <;> omega)
  · rw [← hsum_eq, hB]
    have hrew : (X : ℚ) / (l : ℚ) * ((𝒢           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) *
          (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
        ((𝒢           (X + (l : ℤ) - 1) (l - 1) : ℤ) : ℚ) * ((p : ℚ) * (X : ℚ) * (X : ℚ)) *
          ((1 / (l : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
      have hfactor : (∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) =
          ((p : ℚ) * (X : ℚ)) * ∑ u ∈ 𝒜            l, ∑ j ∈ 𝒞          1 (p - 1),
            (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [𝒿             ]
        refine 𝒰                rfl fun u _ => ?_
        rw [𝒿             ]
        refine 𝒰                rfl fun j _ => by ring
      rw [hfactor]; ring
    rw [hrew]
    have hpXX : PDiv p (1 + 2 * v) ((p : ℚ) * (X : ℚ) * (X : ℚ)) := by
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒷                    p, by simp⟩
      have hXv : PDiv p v (X : ℚ) := PDiv.intCast_pow_dvd hX
      simpa [two_mul, add_assoc] using (hp1.mul hXv).mul hXv
    have hlin := ((PDiv.intCast p (𝒢           (X + (l : ℤ) - 1) (l - 1))).mul hpXX).mul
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
      have h := 𝓆                         (m * p ^ s - 1) (j - 1)
      have hmpos : 1 ≤ m * p ^ s := by omega
      rw [𝒥                  hmpos, 𝒥                  (by omega : 1 ≤ j)] at h
      exact h
    have hdvd : p ^ s ∣ j * (m * p ^ s).choose j := by
      rw [mul_comm, ← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hcop : 𝒴           (p ^ s) j := (hp.coprime_iff_not_dvd.mpr hnd).pow_left s
    exact hcop.dvd_of_dvd_mul_left hdvd
  · rw [𝓛                        (by omega)]; exact dvd_zero _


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
  apply PDiv.int_dvd_of_pdiv 𝒾            
  have hprod : ((2 * X + 2 * B).choose (2 * B) : ℚ) =
      ((X + B).choose B : ℚ) * ∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    have hXp : ((𝒢           ((2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1) (2 * B) : ℤ) : ℚ) =
        ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have : (2 : ℤ) * (X : ℤ) + ((2 * B : ℕ) : ℤ) - 1 = ((2 * X + 2 * B - 1 : ℕ) : ℤ) := by
        rw [𝓅            (by omega : 1 ≤ 2 * X + 2 * B), 𝔄           , 𝓇            2 X, 𝓁           ]
        simp
      rw [this, 𝓉                  ]; simp
    have hX0 : ((𝒢           ((X : ℤ) + (B : ℤ) - 1) B : ℤ) : ℚ) = ((X + B - 1).choose B : ℚ) := by
      have : (X : ℤ) + (B : ℤ) - 1 = ((X + B - 1 : ℕ) : ℤ) := by
        rw [𝓅            (by omega : 1 ≤ X + B), 𝔄           , 𝓁           ]
      rw [this, 𝓉                  ]; simp
    have hbase := ring_choose_mul_p_eq_prod 𝒾             (X : ℤ) B
    simp only [𝓸             ] at hbase
    rw [hXp, hX0] at hbase
    simp only [𝓌               ] at hbase
    have hIcc : 𝒞          1 (2 - 1) = {1} := by decide
    simp only [hIcc, 𝔧                    ] at hbase
    have hrel1 : (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
        ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
      have h1 : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
          (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) := by
        have ha := 𝒯                                      (show 2 * B ≤ 2 * X + 2 * B by omega)
        have hb := 𝒯                                      (show 2 * B ≤ 2 * X + 2 * B - 1 by omega)
        have hsub : 2 * X + 2 * B - 1 - 2 * B + 1 = 2 * X := by omega
        have hf1 : (2 * X).factorial = (2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial := by
          conv_lhs => rw [← hsub, 𝒲                 ]
          rw [hsub]
        have hf2 : (2 * X + 2 * B).factorial = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := by
          conv_lhs => rw [← 𝒥                  (by omega : 1 ≤ 2 * X + 2 * B), 𝒲                 ]
          rw [𝒥                  (by omega : 1 ≤ 2 * X + 2 * B)]
        apply 𝒳                          (𝒻           (𝓂                 (2 * B))
          (𝓂                 (2 * X + 2 * B - 1 - 2 * B)))
        calc 2 * X * (2 * X + 2 * B).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial)
            = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * ((2 * X) * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
          _ = (2 * X + 2 * B).choose (2 * B) * (2 * B).factorial * (2 * X).factorial := by rw [← hf1]
          _ = (2 * X + 2 * B).factorial := by simpa [𝔒                 ] using ha
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).factorial := hf2
          _ = (2 * X + 2 * B) * ((2 * X + 2 * B - 1).choose (2 * B) * (2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by rw [hb]
          _ = (2 * X + 2 * B) * (2 * X + 2 * B - 1).choose (2 * B) * ((2 * B).factorial * (2 * X + 2 * B - 1 - 2 * B).factorial) := by ring
      have hq : (2 : ℚ) * (X : ℚ) * ((2 * X + 2 * B).choose (2 * B) : ℚ) =
          (2 : ℚ) * ((X + B : ℕ) : ℚ) * ((2 * X + 2 * B - 1).choose (2 * B) : ℚ) := by
        have h1' : (2 * X) * (2 * X + 2 * B).choose (2 * B) =
            (2 * (X + B)) * (2 * X + 2 * B - 1).choose (2 * B) := by
          simpa [Nat.mul_add] using h1
        have hcast := congrArg (fun n : ℕ => (n : ℚ)) h1'
        simpa [𝓇           , mul_assoc] using hcast
      linarith
    have hrel2 : (X : ℚ) * ((X + B).choose B : ℚ) = ((X + B : ℕ) : ℚ) * ((X + B - 1).choose B : ℚ) := by
      have h1 : X * (X + B).choose B = (X + B) * (X + B - 1).choose B := by
        have ha := 𝒯                                      (show B ≤ X + B by omega)
        have hb := 𝒯                                      (show B ≤ X + B - 1 by omega)
        have hsub : X + B - 1 - B + 1 = X := by omega
        have hf1 : X.factorial = X * (X + B - 1 - B).factorial := by
          conv_lhs => rw [← hsub, 𝒲                 ]
          rw [hsub]
        have hf2 : (X + B).factorial = (X + B) * (X + B - 1).factorial := by
          conv_lhs => rw [← 𝒥                  (by omega : 1 ≤ X + B), 𝒲                 ]
          rw [𝒥                  (by omega : 1 ≤ X + B)]
        apply 𝒳                          (𝒻           (𝓂                 B)
          (𝓂                 (X + B - 1 - B)))
        calc X * (X + B).choose B * (B.factorial * (X + B - 1 - B).factorial)
            = (X + B).choose B * B.factorial * (X * (X + B - 1 - B).factorial) := by ring
          _ = (X + B).choose B * B.factorial * X.factorial := by rw [← hf1]
          _ = (X + B).factorial := by simpa [𝔒                 ] using ha
          _ = (X + B) * (X + B - 1).factorial := hf2
          _ = (X + B) * ((X + B - 1).choose B * B.factorial * (X + B - 1 - B).factorial) := by rw [hb]
          _ = (X + B) * (X + B - 1).choose B * (B.factorial * (X + B - 1 - B).factorial) := by ring
      exact_mod_cast h1
    have hX0' : (X : ℚ) ≠ 0 := 𝒬.mpr                (by omega)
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
    rw [𝓨           , 𝓌               , 𝓌               , hprod]; ring
  rw [hcast]
  have hf : ∀ u ∈ 𝒜            B, PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) := by
    intro u _
    have h2X_dvd : ((2 : ℤ) ^ (v + 1)) ∣ (2 * (X : ℤ)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (by exact_mod_cast hv)
    have hnum : PDiv 2 (v + 1) ((2 : ℚ) * (X : ℚ)) := by
      have := PDiv.intCast_pow_dvd h2X_dvd
      simpa using this
    have hcop : 𝒴           (u * 2 + 1) 2 := by
      rw [𝓎               , 𝒾.coprime_iff_not_dvd            ]; omega
    exact hnum.div_nat_coprime hcop
  have hlin := prod_one_add_sub_linear 𝒾             (𝒜            B)
    (fun u => (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) hf
  have hsub1 : PDiv 2 (v + 1) ((∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1) := by
    have hrew : (∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 =
        ((∏ u ∈ 𝒜            B, (1 + (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ))) - 1 -
          ∑ u ∈ 𝒜            B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ)) +
        ∑ u ∈ 𝒜            B, (2 : ℚ) * (X : ℚ) / ((u * 2 + 1 : ℕ) : ℚ) := by ring
    rw [hrew]
    exact (hlin.mono (by omega)).add 𝒾             (PDiv.sum 𝒾             _ _ hf)
  simpa using (PDiv.natCast 2 ((X + B).choose B)).mul hsub1


-- ============================================================
-- Step 2: Domb numbers A002895, divisibility by 4, and supercongruences for d4
-- ============================================================

private def dombNat (n : ℕ) : ℕ :=
  ∑ k ∈ 𝒜            (n + 1), (n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k)

private lemma dombNat_cast_eq (n : ℕ) : (dombNat n : ℚ) = OMA.S_oeis_a267219.domb n := by
  simp only [dombNat, OMA.S_oeis_a267219.domb, 𝔂           , 𝓇           , 𝔃           ]

private lemma two_mul_choose_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose k := by
  have h1 : (2 * k).choose k = (2 * k - 1).choose (k - 1) + (2 * k - 1).choose k := by
    conv_lhs =>
      rw [show 2 * k = (2 * k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, 𝒥                  hk]
  have hsymm : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    have h := Nat.choose_symm (show k - 1 ≤ 2 * k - 1 by omega)
    rw [show 2 * k - 1 - (k - 1) = k by omega] at h
    exact h.symm
  omega

private lemma two_dvd_central_binom {k : ℕ} (hk : 1 ≤ k) : 2 ∣ (2 * k).choose k :=
  ⟨(2 * k - 1).choose k, two_mul_choose_pred_eq hk⟩

private lemma four_dvd_dombNat (n : ℕ) (hn : 1 ≤ n) : 4 ∣ dombNat n := by
  obtain ⟨m, rfl⟩ := 𝓾                        hn
  unfold dombNat
  rw [𝓔                    , 𝓻                     ]
  simp only [𝓶              , 𝓩                    , one_pow, one_mul, mul_zero,
    𝓰           , 𝔁           , mul_one]
  have hrew :
      (∑ k ∈ 𝒜            m,
          ((m + 1).choose (k + 1)) ^ 2 * (2 * (k + 1)).choose (k + 1) *
            (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1))) +
        (2 * (m + 1)).choose (m + 1) + (2 * (m + 1)).choose (m + 1) =
      (∑ k ∈ 𝒜            m,
          ((m + 1).choose (k + 1)) ^ 2 * (2 * (k + 1)).choose (k + 1) *
            (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1))) +
        2 * (2 * (m + 1)).choose (m + 1) := by ring
  rw [hrew]
  refine dvd_add ?_ ?_
  · refine 𝓀              fun k hk => ?_
    rw [𝒦               ] at hk
    have hd1 : 2 ∣ (2 * (k + 1)).choose (k + 1) := two_dvd_central_binom (by omega)
    have hd2 : 2 ∣ (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1)) :=
      two_dvd_central_binom (by omega)
    have h4 : 4 ∣ (2 * (k + 1)).choose (k + 1) * (2 * (m + 1 - (k + 1))).choose (m + 1 - (k + 1)) :=
      mul_dvd_mul hd1 hd2
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h4 _
  · obtain ⟨c, hc⟩ := two_dvd_central_binom (show 1 ≤ m + 1 by omega)
    exact ⟨c, by rw [hc]; ring⟩

private def d4 (n : ℕ) : ℕ := dombNat n / 4

private lemma four_mul_d4 (n : ℕ) (hn : 1 ≤ n) : 4 * d4 n = dombNat n :=
  𝒵                   (four_dvd_dombNat n hn)

private lemma central_choose_mul_p_sub_dvd {p v k : ℕ} (hp : p.Prime)
    (hk : p ^ v ∣ k) :
    ((p : ℤ) ^ ((if p = 2 then 2 else 2) + 2 * v)) ∣
      (((2 * (p * k)).choose (p * k) : ℤ) - ((2 * k).choose k : ℤ)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk1 : 1 ≤ k := by omega
  have hpk1 : 1 ≤ p * k := 𝒻           hp.pos hk1
  have h1 : ((2 * (p * k)).choose (p * k) : ℤ) = 2 * ((2 * (p * k) - 1).choose (p * k) : ℤ) := by
    exact_mod_cast two_mul_choose_pred_eq hpk1
  have h2 : ((2 * k).choose k : ℤ) = 2 * ((2 * k - 1).choose k : ℤ) := by
    exact_mod_cast two_mul_choose_pred_eq hk1
  rw [h1, h2, ← mul_sub]
  have hbase := ring_choose_mul_p_sub_dvd hp (v := v) (X := (k : ℤ)) (by exact_mod_cast hk) k
  have hXp : 𝒢           ((p : ℤ) * (k : ℤ) + ((p * k : ℕ) : ℤ) - 1) (p * k) =
      ((2 * (p * k) - 1).choose (p * k) : ℤ) := by
    have : (p : ℤ) * (k : ℤ) + ((p * k : ℕ) : ℤ) - 1 = ((2 * (p * k) - 1 : ℕ) : ℤ) := by
      rw [𝓅            (by omega : 1 ≤ 2 * (p * k))]
      push_cast; ring
    rw [this, 𝓉                  ]
  have hX0 : 𝒢           ((k : ℤ) + (k : ℤ) - 1) k = ((2 * k - 1).choose k : ℤ) := by
    have : (k : ℤ) + (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by
      rw [𝓅            (by omega : 1 ≤ 2 * k)]
      push_cast; ring
    rw [this, 𝓉                  ]
  rw [hXp, hX0] at hbase
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte, 𝓸             ] at hbase ⊢
    have hmul := mul_dvd_mul (dvd_refl (2 : ℤ)) hbase
    rwa [show (2 : ℤ) * (2 : ℤ) ^ (1 + 2 * v) = (2 : ℤ) ^ (2 + 2 * v) by
      rw [show 2 + 2 * v = (1 + 2 * v) + 1 by omega, pow_succ']] at hmul
  · simp only [if_neg hp2] at hbase ⊢
    exact dvd_mul_of_dvd_right hbase 2

private lemma domb_term_mul_p_sub_dvd {p s m i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣
      ((((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (m * p ^ s - p * i)).choose (m * p ^ s - p * i) : ℤ)) -
       (((m * p ^ (s - 1)).choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
          ((2 * (m * p ^ (s - 1) - i)).choose (m * p ^ (s - 1) - i) : ℤ))) := by
  set M := m * p ^ (s - 1)
  have hMp : m * p ^ s = p * M := by
    simp only [M, mul_comm p, mul_assoc, ← pow_succ, 𝒥                  hs]
  rw [hMp]
  have hMdvd : p ^ (s - 1) ∣ M := dvd_mul_left _ _
  by_cases hi0 : i = 0
  · subst hi0
    simp only [mul_zero, 𝓩                    , 𝔁           , 𝓁           , one_pow, one_mul, mul_one]
    have hc := central_choose_mul_p_sub_dvd hp hMdvd
    simp only [if_neg hp2] at hc
    rwa [show 2 + 2 * (s - 1) = 2 * s by omega] at hc
  by_cases hiM : M < i
  · rw [𝓛                        (Nat.mul_lt_mul_of_pos_left hiM hp.pos),
      𝓛                        hiM]
    simp
  have hi_le : i ≤ M := by omega
  by_cases hiEq : i = M
  · subst hiEq
    simp only [𝓶              , 𝓰           , mul_zero,
      𝓁           , one_pow, one_mul, mul_one]
    have hc := central_choose_mul_p_sub_dvd hp hMdvd
    simp only [if_neg hp2] at hc
    rwa [show 2 + 2 * (s - 1) = 2 * s by omega] at hc
  have hM_pos : 1 ≤ M := by omega
  have hXpos : 1 ≤ M - i := by omega
  set X : ℕ := M - i
  have hM_eq : M = X + i := by omega
  have hpX_eq : p * M - p * i = p * X := by rw [hM_eq, mul_add]; omega
  rw [hpX_eq]
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p i
  set vX := min (s - 1) e
  have hi_dvd_vX : p ^ vX ∣ i := dvd_trans (pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
  have hX_dvd : p ^ vX ∣ X := by
    have hM_d : p ^ vX ∣ M := dvd_trans (pow_dvd_pow p (min_le_left _ _)) hMdvd
    exact (𝔏                    hi_le hi_dvd_vX).mpr hM_d
  have hB1_dvd : p ^ ((s - 1) - e) ∣ M.choose i := by
    have hmul : M * (M - 1).choose (i - 1) = M.choose i * i := by
      have h := 𝓆                         (M - 1) (i - 1)
      rw [𝒥                  hM_pos, 𝒥                  (by omega : 1 ≤ i)] at h
      exact h
    have hi_eq : i = p ^ e * (i / p ^ e) := (𝒵                   pow_padicValNat_dvd).symm
    have hcop : 𝒴           (p ^ ((s - 1) - e)) (i / p ^ e) := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
      intro hd
      have hd1 : p ^ (e + 1) ∣ i := by
        rw [pow_succ, hi_eq]; exact 𝓈                    (p ^ e) hd
      have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1
      omega
    by_cases hse : e ≤ s - 1
    · have hd1 : p ^ (s - 1) ∣ M.choose i * (p ^ e * (i / p ^ e)) := by
        rw [← hi_eq, ← hmul]; exact dvd_mul_of_dvd_left hMdvd _
      have hd2 : p ^ ((s - 1) - e) ∣ M.choose i * (i / p ^ e) := by
        have hsplit : p ^ (s - 1) = p ^ e * p ^ ((s - 1) - e) := by
          rw [← pow_add, 𝓳                 hse]
        rw [hsplit, mul_left_comm] at hd1
        exact (𝓐                        (pow_pos hp.pos e)).mp hd1
      exact hcop.dvd_of_dvd_mul_right hd2
    · rw [show (s - 1) - e = 0 by omega, pow_zero]; exact one_dvd _
  have hA1_prod : ((p * M).choose (p * i) : ℚ) =
      (M.choose i : ℚ) * ∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
        (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
    have hXp : ((𝒢           ((p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1) (p * i) : ℤ) : ℚ) =
        ((p * M - 1).choose (p * i) : ℚ) := by
      have : (p : ℤ) * (X : ℤ) + ((p * i : ℕ) : ℤ) - 1 = ((p * M - 1 : ℕ) : ℤ) := by
        have hle : 1 ≤ p * M := 𝒻           hp.pos hM_pos
        rw [𝓅            hle, 𝓇           , 𝓁           , hM_eq]; push_cast; ring
      rw [this, 𝓉                  ]; simp
    have hX0 : ((𝒢           ((X : ℤ) + (i : ℤ) - 1) i : ℤ) : ℚ) = ((M - 1).choose i : ℚ) := by
      have : (X : ℤ) + (i : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) := by
        rw [𝓅            hM_pos, 𝓁           , hM_eq]; push_cast; ring
      rw [this, 𝓉                  ]; simp
    have hbase := ring_choose_mul_p_eq_prod hp (X : ℤ) i
    rw [hXp, hX0] at hbase
    simp only [𝓌               ] at hbase
    have hrel1 : ((p * M).choose (p * i) : ℚ) * (X : ℚ) = (M : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by
      have h1 : (p * M - p * i) * (p * M).choose (p * i) = p * M * (p * M - 1).choose (p * i) := by
        have hpi_le : p * i + p ≤ p * M := by
          have : i + 1 ≤ M := by omega
          calc p * i + p = p * (i + 1) := by ring
            _ ≤ p * M := Nat.mul_le_mul_left p this
        have hp1 : 1 ≤ p := hp.one_le
        have ha := 𝒯                                      (show p * i ≤ p * M by omega)
        have hb := 𝒯                                      (show p * i ≤ p * M - 1 by omega)
        have hsub1 : p * M - 1 - p * i + 1 = p * M - p * i := by omega
        have hf1 : (p * M - p * i).factorial = (p * M - p * i) * (p * M - 1 - p * i).factorial := by
          conv_lhs => rw [← hsub1, 𝒲                 ]
          rw [hsub1]
        have hf2 : (p * M).factorial = (p * M) * (p * M - 1).factorial := by
          have hle : 1 ≤ p * M := 𝒻           hp.pos hM_pos
          conv_lhs => rw [← 𝒥                  hle, 𝒲                 ]
          rw [𝒥                  hle]
        apply 𝒳                          (𝒻           (𝓂                 (p * i))
          (𝓂                 (p * M - 1 - p * i)))
        calc (p * M - p * i) * (p * M).choose (p * i) * ((p * i).factorial * (p * M - 1 - p * i).factorial)
            = (p * M).choose (p * i) * (p * i).factorial * ((p * M - p * i) * (p * M - 1 - p * i).factorial) := by ring
          _ = (p * M).choose (p * i) * (p * i).factorial * (p * M - p * i).factorial := by rw [hf1]
          _ = (p * M).factorial := ha
          _ = p * M * (p * M - 1).factorial := hf2
          _ = p * M * ((p * M - 1).choose (p * i) * (p * i).factorial * (p * M - 1 - p * i).factorial) := by rw [hb]
          _ = _ := by ring
      have h1q : ((p * M - p * i : ℕ) : ℚ) * ((p * M).choose (p * i) : ℚ) =
          ((p * M : ℕ) : ℚ) * ((p * M - 1).choose (p * i) : ℚ) := by exact_mod_cast h1
      rw [hpX_eq] at h1q
      push_cast at h1q
      have hp0 : (p : ℚ) ≠ 0 := 𝒬.mpr                hp.ne_zero
      apply mul_left_cancel₀ hp0
      linarith
    have hrel2 : (M.choose i : ℚ) * (X : ℚ) = (M : ℚ) * ((M - 1).choose i : ℚ) := by
      have h1 : X * M.choose i = M * (M - 1).choose i := by
        have ha := 𝒯                                      hi_le
        have hb := 𝒯                                      (show i ≤ M - 1 by omega)
        have hf1 : X.factorial = X * (M - 1 - i).factorial := by
          have : M - 1 - i + 1 = X := by omega
          conv_lhs => rw [← this, 𝒲                 ]
          rw [this]
        have hf2 : M.factorial = M * (M - 1).factorial := by
          conv_lhs => rw [← 𝒥                  hM_pos, 𝒲                 ]
          rw [𝒥                  hM_pos]
        apply 𝒳                          (𝒻           (𝓂                 i) (𝓂                 (M - 1 - i)))
        calc X * M.choose i * (i.factorial * (M - 1 - i).factorial)
            = M.choose i * i.factorial * (X * (M - 1 - i).factorial) := by ring
          _ = M.choose i * i.factorial * (M - i).factorial := by rw [hf1]
          _ = M.factorial := ha
          _ = M * (M - 1).factorial := hf2
          _ = M * ((M - 1).choose i * i.factorial * (M - 1 - i).factorial) := by rw [hb]
          _ = _ := by ring
      exact_mod_cast (show M.choose i * X = M * (M - 1).choose i by linarith)
    have hX0' : (X : ℚ) ≠ 0 := 𝒬.mpr                (by omega)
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
    have hprod_eq : (∏ u ∈ 𝒜            i, ∏ j ∈ 𝒞          1 (p - 1),
          (1 + (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ))) = ∏ q ∈ I, (1 + f q) := by
      rw [𝔇                  ]
    have hsum_eq : (∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1),
          (p : ℚ) * (X : ℚ) / ((u * p + j : ℕ) : ℚ)) = ∑ q ∈ I, f q := by
      rw [𝔊                 ]
    have hf_pdiv : ∀ q ∈ I, PDiv p (vX + 1) (f q) := by
      intro q hq
      simp only [I, 𝔎                 , 𝒦               , 𝒪             ] at hq
      have hcop : 𝒴           (q.1 * p + q.2) p := by
        rw [𝓎               , hp.coprime_iff_not_dvd]
        intro hd
        have := 𝓏             (by omega) ((𝓲                 (dvd_mul_left p q.1)).mp hd)
        omega
      have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒷                    p, by simp⟩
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
        have h := 𝓆                         (M - 1) (i - 1)
        rw [𝒥                  hM_pos, 𝒥                  (by omega : 1 ≤ i)] at h
        have hq : (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) = (M.choose i : ℚ) * (i : ℚ) := by exact_mod_cast h
        linarith
      have hi0' : (i : ℚ) ≠ 0 := 𝒬.mpr                hi0
      have hfactor : ∑ q ∈ I, f q = ((p : ℚ) * (X : ℚ)) *
          ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ) := by
        rw [← hsum_eq, 𝒿             ]
        refine 𝒰                rfl fun u _ => ?_
        rw [𝒿             ]
        refine 𝒰                rfl fun j _ => by ring
      have hlin_rew : (M.choose i : ℚ) * (∑ q ∈ I, f q) =
          ((M - 1).choose (i - 1) : ℚ) * ((p : ℚ) * (M : ℚ) * (X : ℚ)) *
            ((1 / (i : ℚ)) * ∑ u ∈ 𝒜            i, ∑ j ∈ 𝒞          1 (p - 1), (1 : ℚ) / ((u * p + j : ℕ) : ℚ)) := by
        rw [hfactor]
        have hM_div : (M.choose i : ℚ) = (M : ℚ) * ((M - 1).choose (i - 1) : ℚ) / (i : ℚ) := by
          rw [eq_div_iff hi0', mul_comm, hmul]
        rw [hM_div]; ring
      rw [hlin_rew]
      have hpMX : PDiv p (1 + (s - 1) + vX) ((p : ℚ) * (M : ℚ) * (X : ℚ)) := by
        have hp1 : PDiv p 1 (p : ℚ) := ⟨1, 1, 𝒷                    p, by simp⟩
        have hM1 : PDiv p (s - 1) (M : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hMdvd)
        have hX1 : PDiv p vX (X : ℚ) := PDiv.intCast_pow_dvd (by exact_mod_cast hX_dvd)
        simpa [add_assoc] using (hp1.mul hM1).mul hX1
      have hS := sum_inv_block_pdiv hp i
      rw [if_neg hp2] at hS
      have hlin := ((PDiv.natCast p ((M - 1).choose (i - 1))).mul hpMX).mul hS
      exact hlin.mono (by split_ifs <;> (simp only [vX]; omega))
  have hD2_dvd : ((p : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (p * i)).choose (p * i) : ℤ) - ((2 * i).choose i : ℤ)) := by
    simpa [if_neg hp2] using central_choose_mul_p_sub_dvd hp hi_dvd_vX
  have hD3_dvd : ((p : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (p * X)).choose (p * X) : ℤ) - ((2 * X).choose X : ℤ)) := by
    simpa [if_neg hp2] using central_choose_mul_p_sub_dvd hp hX_dvd
  have htele :
      (((p * M).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (p * X)).choose (p * X) : ℤ)) -
      ((M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) * ((2 * X).choose X : ℤ)) =
      (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) *
        (((p * M).choose (p * i) : ℤ) + (M.choose i : ℤ)) *
        ((2 * (p * i)).choose (p * i) : ℤ) * ((2 * (p * X)).choose (p * X) : ℤ) +
      (M.choose i : ℤ) ^ 2 *
        (((2 * (p * i)).choose (p * i) : ℤ) - ((2 * i).choose i : ℤ)) *
        ((2 * (p * X)).choose (p * X) : ℤ) +
      (M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
        (((2 * (p * X)).choose (p * X) : ℤ) - ((2 * X).choose X : ℤ)) := by ring
  rw [htele]
  by_cases he : e ≥ s - 1
  · rw [if_pos he] at hD1_dvd
    have hvX_eq : 2 + 2 * vX = 2 * s := by simp only [vX]; omega
    rw [hvX_eq] at hD2_dvd hD3_dvd
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD1_dvd _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD2_dvd _) _
    · exact dvd_mul_of_dvd_right hD3_dvd _
  · rw [if_neg he] at hD1_dvd
    have hvX_eq : vX = e := by simp only [vX]; omega
    rw [hvX_eq] at hD2_dvd hD3_dvd
    have hB1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_dvd
    have hA1_z : ((p : ℤ) ^ ((s - 1) - e)) ∣ ((p * M).choose (p * i) : ℤ) := by
      have hsub : ((p : ℤ) ^ ((s - 1) - e)) ∣ (((p * M).choose (p * i) : ℤ) - (M.choose i : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hD1_dvd
      simpa using dvd_add hsub hB1_z
    have hB1_sq : ((p : ℤ) ^ (2 * ((s - 1) - e))) ∣ (M.choose i : ℤ) ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hB1_z hB1_z
    refine dvd_add (dvd_add ?_ ?_) ?_
    · have h1 := mul_dvd_mul hD1_dvd (dvd_add hA1_z hB1_z)
      rw [← pow_add] at h1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h1) _) _
    · have h2 := mul_dvd_mul hB1_sq hD2_dvd
      rw [← pow_add] at h2
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h2) _
    · have h3 := mul_dvd_mul (dvd_mul_of_dvd_left hB1_sq ((2 * i).choose i : ℤ)) hD3_dvd
      rw [← pow_add] at h3
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) h3

private lemma dombNat_supercong_odd {p s m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣ ((dombNat (m * p ^ s) : ℤ) - (dombNat (m * p ^ (s - 1)) : ℤ)) := by
  simp only [dombNat, 𝔂           , 𝓇           , 𝔃           ]
  have hsplit : 𝒜            (m * p ^ s + 1) =
      (𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j) ∪
      (𝒜            (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j) := by
    ext j; simp only [𝓙               , 𝒩                ]; tauto
  have hdisj : Disjoint ((𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j))
      ((𝒜            (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j)) :=
    𝓣.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplit, 𝓘                hdisj]
  have hdiv_sum : (∑ j ∈ (𝒜            (m * p ^ s + 1)).filter (fun j => p ∣ j),
        (((m * p ^ s).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) *
          ((2 * (m * p ^ s - j)).choose (m * p ^ s - j) : ℤ))) =
      ∑ i ∈ 𝒜            (m * p ^ (s - 1) + 1),
        (((m * p ^ s).choose (p * i) : ℤ) ^ 2 * ((2 * (p * i)).choose (p * i) : ℤ) *
          ((2 * (m * p ^ s - p * i)).choose (m * p ^ s - p * i) : ℤ)) := by
    have hMp : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_comm p, mul_assoc, ← pow_succ, 𝒥                  hs]
    refine 𝓓              (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝒩                , 𝒦               ] at hj
      rw [𝒦               ]
      rcases hj.2 with ⟨i, rfl⟩
      rw [𝒶                       i hp.pos]
      nlinarith [hp.pos]
    · intro a ha b hb hab; rw [𝒩                ] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩
      rw [𝒶                       _ hp.pos, 𝒶                       _ hp.pos] at hab
      rw [hab]
    · intro i hi; rw [𝒦               ] at hi
      refine ⟨p * i, 𝒩.mpr                 ⟨𝒦.mpr                ?_, dvd_mul_right p i⟩,
        𝒶                       i hp.pos⟩
      nlinarith [hp.pos]
    · intro j hj; rw [𝒩                ] at hj
      rcases hj.2 with ⟨i, rfl⟩
      rw [𝒶                       i hp.pos]
  rw [hdiv_sum, add_sub_right_comm, ← 𝓜                     ]
  refine dvd_add ?_ ?_
  · refine 𝓀              fun i _ => domb_term_mul_p_sub_dvd hp hp2 hs
  · refine 𝓀              fun j hj => ?_
    rw [𝒩                ] at hj
    have hd : ((p : ℤ) ^ s) ∣ ((m * p ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((p : ℤ) ^ (2 * s)) ∣ ((m * p ^ s).choose j : ℤ) ^ 2 := by
      rw [two_mul, pow_add, sq]; exact mul_dvd_mul hd hd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _

private lemma d4_supercong_odd {p s m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    ((p : ℤ) ^ (2 * s)) ∣ ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : 1 ≤ m * p ^ s := 𝒻           (by omega) (pow_pos hp.pos s)
  have h2 : 1 ≤ m * p ^ (s - 1) := 𝒻           (by omega) (pow_pos hp.pos (s - 1))
  have hd4 : ((p : ℤ) ^ (2 * s)) ∣ 4 * ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) := by
    have heq : 4 * ((d4 (m * p ^ s) : ℤ) - (d4 (m * p ^ (s - 1)) : ℤ)) =
        (dombNat (m * p ^ s) : ℤ) - (dombNat (m * p ^ (s - 1)) : ℤ) := by
      have ha : 4 * (d4 (m * p ^ s) : ℤ) = (dombNat (m * p ^ s) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h1
      have hb : 4 * (d4 (m * p ^ (s - 1)) : ℤ) = (dombNat (m * p ^ (s - 1)) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h2
      linarith
    rw [heq]
    exact dombNat_supercong_odd hp hp2 hs
  have hcop_nat : 𝒴           (p ^ (2 * s)) 4 := by
    have hcop2 : 𝒴           p 2 := hp.coprime_iff_not_dvd.mpr fun h => hp2 (by
      have := 𝓏             (by decide) h; have := hp.two_le; omega)
    exact (show 𝒴           p (2 ^ 2) from hcop2.pow_right 2).pow_left (2 * s)
  have hcop_z : IsCoprime ((p : ℤ) ^ (2 * s)) 4 := by exact_mod_cast hcop_nat.isCoprime
  exact hcop_z.dvd_of_dvd_mul_left hd4

private lemma dombNat_supercong_two {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ((2 : ℤ) ^ (s + 2)) ∣ ((dombNat (m * 2 ^ s) : ℤ) - (dombNat (m * 2 ^ (s - 1)) : ℤ)) := by
  simp only [dombNat, 𝔂           , 𝓇           , 𝔃           ]
  have hp := 𝒾            
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  set M := m * 2 ^ (s - 1)
  have hM_pos : 1 ≤ M := 𝒻           hm (pow_pos (by decide) (s - 1))
  have hMp : m * 2 ^ s = 2 * M := by
    simp only [M, mul_comm 2, mul_assoc, ← pow_succ, 𝒥                  hs]
  have hMdvd : 2 ^ (s - 1) ∣ M := dvd_mul_left _ _
  have hsplit : 𝒜            (m * 2 ^ s + 1) =
      (𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j) ∪
      (𝒜            (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j) := by
    ext j; simp only [𝓙               , 𝒩                ]; tauto
  have hdisj : Disjoint ((𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j))
      ((𝒜            (m * 2 ^ s + 1)).filter (fun j => ¬ 2 ∣ j)) :=
    𝓣.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplit, 𝓘                hdisj]
  have hdiv_sum : (∑ j ∈ (𝒜            (m * 2 ^ s + 1)).filter (fun j => 2 ∣ j),
        (((m * 2 ^ s).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) *
          ((2 * (m * 2 ^ s - j)).choose (m * 2 ^ s - j) : ℤ))) =
      ∑ i ∈ 𝒜            (M + 1),
        (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * (2 * i)).choose (2 * i) : ℤ) *
          ((2 * (2 * M - 2 * i)).choose (2 * M - 2 * i) : ℤ)) := by
    rw [hMp]
    refine 𝓓              (fun j _ => j / 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [𝒩                , 𝒦               ] at hj
      rw [𝒦               ]; rcases hj.2 with ⟨i, rfl⟩; omega
    · intro a ha b hb hab; rw [𝒩                ] at ha hb
      rcases ha.2 with ⟨ia, rfl⟩; rcases hb.2 with ⟨ib, rfl⟩; omega
    · intro i hi; rw [𝒦               ] at hi
      exact ⟨2 * i, 𝒩.mpr                 ⟨𝒦.mpr                (by omega), dvd_mul_right 2 i⟩, by omega⟩
    · intro j hj; rw [𝒩                ] at hj
      rcases hj.2 with ⟨i, rfl⟩; simp
  rw [hdiv_sum, add_sub_right_comm, ← 𝓜                     ]
  refine dvd_add ?_ ?_
  · -- Split off i = M and i = 0 endpoints (they pair to 2 * (C(4M, 2M) - C(2M, M)))
    obtain ⟨M', hM'⟩ := 𝓾                        hM_pos
    rw [hM', 𝓔                    , 𝓻                     ]
    simp only [𝓶              , 𝓩                    , 𝓰           , 𝔁           , mul_zero,
      𝓁           , one_pow, one_mul, mul_one]
    have hrew :
        (∑ i ∈ 𝒜            M',
            (((2 * (M' + 1)).choose (2 * (i + 1)) : ℤ) ^ 2 *
                ((2 * (2 * (i + 1))).choose (2 * (i + 1)) : ℤ) *
                ((2 * (2 * (M' + 1) - 2 * (i + 1))).choose (2 * (M' + 1) - 2 * (i + 1)) : ℤ) -
             (((M' + 1).choose (i + 1) : ℤ) ^ 2 *
                ((2 * (i + 1)).choose (i + 1) : ℤ) *
                ((2 * (M' + 1 - (i + 1))).choose (M' + 1 - (i + 1)) : ℤ)))) +
          (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) +
          (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) =
        (∑ i ∈ 𝒜            M',
            (((2 * (M' + 1)).choose (2 * (i + 1)) : ℤ) ^ 2 *
                ((2 * (2 * (i + 1))).choose (2 * (i + 1)) : ℤ) *
                ((2 * (2 * (M' + 1) - 2 * (i + 1))).choose (2 * (M' + 1) - 2 * (i + 1)) : ℤ) -
             (((M' + 1).choose (i + 1) : ℤ) ^ 2 *
                ((2 * (i + 1)).choose (i + 1) : ℤ) *
                ((2 * (M' + 1 - (i + 1))).choose (M' + 1 - (i + 1)) : ℤ)))) +
          2 * (((2 * (2 * (M' + 1))).choose (2 * (M' + 1)) : ℤ) - ((2 * (M' + 1)).choose (M' + 1) : ℤ)) := by
      ring
    rw [hrew]
    refine dvd_add ?_ ?_
    · refine 𝓀              fun idx hidx => ?_
      rw [𝒦               ] at hidx
      set i := idx + 1
      have hi1 : 1 ≤ i := by omega
      have hi_lt : i < M := by omega
      have hi_le : i ≤ M := by omega
      set X : ℕ := M - i
      have hX1 : 1 ≤ X := by omega
      have hM_eq : M = X + i := by omega
      have h2X : 2 * M - 2 * i = 2 * X := by omega
      rw [← hM', h2X]
      set e := padicValNat 2 i
      set vX := min (s - 1) e
      have hi_dvd_vX : 2 ^ vX ∣ i := dvd_trans (pow_dvd_pow 2 (min_le_right _ _)) pow_padicValNat_dvd
      have hX_dvd : 2 ^ vX ∣ X := by
        have hM_d : 2 ^ vX ∣ M := dvd_trans (pow_dvd_pow 2 (min_le_left _ _)) hMdvd
        exact (𝔏                    hi_le hi_dvd_vX).mpr hM_d
      have hD2 : ((2 : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (2 * i)).choose (2 * i) : ℤ) - ((2 * i).choose i : ℤ)) := by
        simpa using central_choose_mul_p_sub_dvd 𝒾             hi_dvd_vX
      have hD3 : ((2 : ℤ) ^ (2 + 2 * vX)) ∣ (((2 * (2 * X)).choose (2 * X) : ℤ) - ((2 * X).choose X : ℤ)) := by
        simpa using central_choose_mul_p_sub_dvd 𝒾             hX_dvd
      have h2_A2 : (2 : ℤ) ∣ ((2 * (2 * i)).choose (2 * i) : ℤ) := by
        exact_mod_cast two_dvd_central_binom (show 1 ≤ 2 * i by omega)
      have h2_B2 : (2 : ℤ) ∣ ((2 * i).choose i : ℤ) := by
        exact_mod_cast two_dvd_central_binom hi1
      have h2_A3 : (2 : ℤ) ∣ ((2 * (2 * X)).choose (2 * X) : ℤ) := by
        exact_mod_cast two_dvd_central_binom (show 1 ≤ 2 * X by omega)
      have htele :
          (((2 * M).choose (2 * i) : ℤ) ^ 2 * ((2 * (2 * i)).choose (2 * i) : ℤ) *
              ((2 * (2 * X)).choose (2 * X) : ℤ)) -
          ((M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) * ((2 * X).choose X : ℤ)) =
          (((2 * M).choose (2 * i) : ℤ) - (M.choose i : ℤ)) *
            (((2 * M).choose (2 * i) : ℤ) + (M.choose i : ℤ)) *
            ((2 * (2 * i)).choose (2 * i) : ℤ) * ((2 * (2 * X)).choose (2 * X) : ℤ) +
          (M.choose i : ℤ) ^ 2 *
            (((2 * (2 * i)).choose (2 * i) : ℤ) - ((2 * i).choose i : ℤ)) *
            ((2 * (2 * X)).choose (2 * X) : ℤ) +
          (M.choose i : ℤ) ^ 2 * ((2 * i).choose i : ℤ) *
            (((2 * (2 * X)).choose (2 * X) : ℤ) - ((2 * X).choose X : ℤ)) := by ring
      rw [htele]
      have hD1_base := choose_mul_two_sub_dvd_of_dvd (v := vX) (A := M) (B := i) hi_le hX_dvd
      by_cases he : s - 1 ≤ e
      · have hvX_eq : vX = s - 1 := by simp only [vX]; omega
        rw [hvX_eq] at hD1_base hD2 hD3
        rw [𝒥                  hs] at hD1_base
        refine dvd_add (dvd_add ?_ ?_) ?_
        · have h1 := mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left hD1_base (((2 * M).choose (2 * i) : ℤ) + (M.choose i : ℤ))) h2_A2) h2_A3
          have hpow : (2 : ℤ) ^ s * 2 * 2 = (2 : ℤ) ^ (s + 2) := by rw [pow_succ, pow_succ]
          rwa [hpow] at h1
        · have h2 := mul_dvd_mul (dvd_mul_of_dvd_right hD2 ((M.choose i : ℤ) ^ 2)) h2_A3
          have hpow : (2 : ℤ) ^ (2 + 2 * (s - 1)) * 2 = (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_succ]; congr 1; omega
          rw [hpow] at h2
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2
        · have h3 := mul_dvd_mul (dvd_mul_of_dvd_right h2_B2 ((M.choose i : ℤ) ^ 2)) hD3
          have hpow : (2 : ℤ) * (2 : ℤ) ^ (2 + 2 * (s - 1)) = (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hpow] at h3
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h3
      · have hvX_eq : vX = e := by simp only [vX]; omega
        rw [hvX_eq] at hD1_base hD2 hD3
        have hB1_nat : 2 ^ (s - 1 - e) ∣ M.choose i := by
          have hmul : i * M.choose i = M * (M - 1).choose (i - 1) := by
            have h := 𝓆                         (M - 1) (i - 1)
            rw [𝒥                  hM_pos, 𝒥                  hi1] at h
            linarith
          have h2i : 2 ^ (s - 1) ∣ i * M.choose i := by
            rw [hmul]; exact dvd_mul_of_dvd_left hMdvd _
          rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
          have hcop_q : 𝒴           (2 ^ (s - 1 - e)) q := by
            refine (𝒾.coprime_iff_not_dvd.mpr             ?_).pow_left _
            intro hd; rcases hd with ⟨c, hc⟩
            have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
            have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
          have h2i' : 2 ^ e * 2 ^ (s - 1 - e) ∣ 2 ^ e * (q * M.choose i) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega), ← mul_assoc, ← hq]; exact h2i
          have h2i'' := (𝓐                        (pow_pos (by norm_num) e)).mp h2i'
          exact hcop_q.dvd_of_dvd_mul_left h2i''
        have hB1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ (M.choose i : ℤ) := by exact_mod_cast hB1_nat
        have hA1_z : ((2 : ℤ) ^ (s - 1 - e)) ∣ ((2 * M).choose (2 * i) : ℤ) := by
          have hmul2 : (2 * i) * (2 * M).choose (2 * i) = (2 * M) * (2 * M - 1).choose (2 * i - 1) := by
            have h := 𝓆                         (2 * M - 1) (2 * i - 1)
            rw [𝒥                  (by omega : 1 ≤ 2 * M), 𝒥                  (by omega : 1 ≤ 2 * i)] at h
            linarith
          have h2i2 : 2 ^ s ∣ (2 * i) * (2 * M).choose (2 * i) := by
            rw [hmul2]
            have h2M : 2 ^ s ∣ 2 * M := by rw [← hMp]; exact dvd_mul_left _ _
            exact dvd_mul_of_dvd_left h2M _
          rcases (pow_padicValNat_dvd (p := 2) (n := i)) with ⟨q, hq⟩
          have hcop_q : 𝒴           (2 ^ (s - 1 - e)) q := by
            refine (𝒾.coprime_iff_not_dvd.mpr             ?_).pow_left _
            intro hd; rcases hd with ⟨c, hc⟩
            have hd1 : 2 ^ (e + 1) ∣ i := ⟨c, by rw [hq, hc, pow_succ]; ring⟩
            have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hd1; omega
          have h2i2' : 2 ^ (e + 1) * 2 ^ (s - 1 - e) ∣ 2 ^ (e + 1) * (q * (2 * M).choose (2 * i)) := by
            rw [← pow_add, show e + 1 + (s - 1 - e) = s by omega]
            have : 2 * i = 2 ^ (e + 1) * q := by rw [hq, pow_succ']; ring
            rwa [← mul_assoc, ← this]
          have h2i2'' := (𝓐                        (pow_pos (by norm_num) (e + 1))).mp h2i2'
          exact_mod_cast hcop_q.dvd_of_dvd_mul_left h2i2''
        have hB1_sq : ((2 : ℤ) ^ (2 * (s - 1 - e))) ∣ (M.choose i : ℤ) ^ 2 := by
          rw [two_mul, pow_add, sq]; exact mul_dvd_mul hB1_z hB1_z
        refine dvd_add (dvd_add ?_ ?_) ?_
        · have h1 := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hD1_base (dvd_add hA1_z hB1_z)) h2_A2) h2_A3
          have hpow : (2 : ℤ) ^ (e + 1) * (2 : ℤ) ^ (s - 1 - e) * 2 * 2 = (2 : ℤ) ^ (s + 2) := by
            rw [← pow_add, show (2 : ℤ) ^ (e + 1 + (s - 1 - e)) * 2 * 2 =
                (2 : ℤ) ^ (e + 1 + (s - 1 - e) + 2) by rw [pow_succ, pow_succ]]
            congr 1; omega
          rwa [hpow] at h1
        · have h2 := mul_dvd_mul (mul_dvd_mul hB1_sq hD2) h2_A3
          have hpow : (2 : ℤ) ^ (2 * (s - 1 - e)) * (2 : ℤ) ^ (2 + 2 * e) * 2 =
              (2 : ℤ) ^ (2 * s + 1) := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hpow] at h2
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2
        · have h3 := mul_dvd_mul (mul_dvd_mul hB1_sq h2_B2) hD3
          have hpow : (2 : ℤ) ^ (2 * (s - 1 - e)) * 2 * (2 : ℤ) ^ (2 + 2 * e) =
              (2 : ℤ) ^ (2 * s + 1) := by
            rw [mul_right_comm, ← pow_add, ← pow_succ]; congr 1; omega
          rw [hpow] at h3
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h3
    · rw [← hM']
      have hc := central_choose_mul_p_sub_dvd 𝒾             hMdvd
      simp only [↓reduceIte, 𝓸             ] at hc
      have hmul := mul_dvd_mul (dvd_refl (2 : ℤ)) hc
      have hpow : (2 : ℤ) * (2 : ℤ) ^ (2 + 2 * (s - 1)) = (2 : ℤ) ^ (2 * s + 1) := by
        rw [show 2 * s + 1 = (2 + 2 * (s - 1)) + 1 by omega, pow_succ']
      rw [hpow] at hmul
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmul
  · refine 𝓀              fun j hj => ?_
    rw [𝒩                , 𝒦               ] at hj
    have hj_pos : 1 ≤ j := by
      by_contra h
      have hj0 : j = 0 := by omega
      subst hj0
      exact hj.2 (dvd_zero 2)
    have hrem_pos : 1 ≤ m * 2 ^ s - j := by
      by_contra h
      have hjeq : j = m * 2 ^ s := by omega
      rw [hjeq, hMp] at hj
      exact hj.2 (dvd_mul_right 2 M)
    have hd : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) := by
      exact_mod_cast choose_dvd_of_not_dvd (s := s) (m := m) hp hj.2
    have hd2 : ((2 : ℤ) ^ s) ∣ ((m * 2 ^ s).choose j : ℤ) ^ 2 := by
      rw [sq]; exact dvd_mul_of_dvd_left hd _
    have hc1 : (2 : ℤ) ∣ ((2 * j).choose j : ℤ) := by
      exact_mod_cast two_dvd_central_binom hj_pos
    have hc2 : (2 : ℤ) ∣ ((2 * (m * 2 ^ s - j)).choose (m * 2 ^ s - j) : ℤ) := by
      exact_mod_cast two_dvd_central_binom hrem_pos
    have hall := mul_dvd_mul (mul_dvd_mul hd2 hc1) hc2
    have hpow : (2 : ℤ) ^ s * 2 * 2 = (2 : ℤ) ^ (s + 2) := by
      rw [pow_succ, pow_succ]
    rwa [hpow] at hall

private lemma d4_supercong_two {s m : ℕ} (hs : 1 ≤ s) :
    ((2 : ℤ) ^ s) ∣ ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : 1 ≤ m * 2 ^ s := 𝒻           (by omega) (pow_pos (by decide) s)
  have h2 : 1 ≤ m * 2 ^ (s - 1) := 𝒻           (by omega) (pow_pos (by decide) (s - 1))
  have hd4 : ((2 : ℤ) ^ (s + 2)) ∣ 4 * ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) := by
    have heq : 4 * ((d4 (m * 2 ^ s) : ℤ) - (d4 (m * 2 ^ (s - 1)) : ℤ)) =
        (dombNat (m * 2 ^ s) : ℤ) - (dombNat (m * 2 ^ (s - 1)) : ℤ) := by
      have ha : 4 * (d4 (m * 2 ^ s) : ℤ) = (dombNat (m * 2 ^ s) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h1
      have hb : 4 * (d4 (m * 2 ^ (s - 1)) : ℤ) = (dombNat (m * 2 ^ (s - 1)) : ℤ) := by
        exact_mod_cast four_mul_d4 _ h2
      linarith
    rw [heq]
    exact dombNat_supercong_two hs (by omega)
  have hpow : (2 : ℤ) ^ (s + 2) = 4 * (2 : ℤ) ^ s := by
    rw [pow_add]; ring
  rw [hpow] at hd4
  exact (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp hd4


-- Step 3: Möbius inversion & Euler exponents `b k`
-- ============================================================

private def S_mob (k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (d4 x.2 : ℤ)

private lemma S_mob_dvd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ (if p = 2 then padicValNat p k else 2 * padicValNat p k)) ∣ S_mob k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · split_ifs <;> simp [hs]
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (𝓏             (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  -- Split divisorsAntidiagonal of k = m0 * p^s: μ(x.1) = 0 unless p^2 ∤ x.1!
  have hsum_eq : S_mob k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((d4 (y.2 * p ^ s) : ℤ) -
        (d4 (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hcop_m0 : ∀ a ∈ m0.divisors, 𝒴           a p := fun a ha => by
      rw [𝓎               , hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd (𝓦                       ha))
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (d4 x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (d4 x.2 : ℤ) := by
      rw [𝓭                ]
      refine 𝒰                rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [𝔖                                                    hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [𝒩                , 𝓖                           , 𝓙               , 𝔑               ,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact 𝓈                    p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', 𝒥                  hs1], mul_assoc] at h1
            have h2 := (𝓐                        hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply 𝒳                          (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', 𝒥                  hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply 𝒳                          (pow_pos hp.pos s)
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
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', 𝒥                  hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [𝔫                   ]
      intro x hx1 hx2
      simp only [𝔑               , 𝓖                           , Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, 𝓘                hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (𝒳                          (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (𝒳                          hp.pos h1) (𝒳                          (pow_pos hp.pos _) h2)
    rw [𝔐                hinj1, 𝔐                hinj2, ← 𝓼                     ]
    refine 𝒰                rfl fun y hy => ?_
    rw [𝓖                           ] at hy
    have hcop_y : 𝒴           y.1 p := by
      rw [𝓎               , hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [𝔘.map_mul_of_coprime                                           hcop_y,
        𝔗                                      hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  split_ifs with hp2
  · subst hp2
    exact 𝓀              fun y _ => dvd_mul_of_dvd_right (d4_supercong_two hs1) _
  · exact 𝓀              fun y _ => dvd_mul_of_dvd_right (d4_supercong_odd hp hp2 hs1) _

private lemma S_mob_dvd_self (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob k := by
  by_cases h0 : S_mob k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (𝔓.mpr                  h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [𝔉                     _ hp, 𝔉                     _ hp]
      have hd := S_mob_dvd_prime_pow hp hk
      have hd1 : ((p : ℤ) ^ padicValNat p k) ∣ S_mob k := by
        split_ifs at hd
        · exact hd
        · exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : padicValNat p k ≤ 2 * padicValNat p k)) hd
      have hd_nat : p ^ padicValNat p k ∣ (S_mob k).natAbs := by
        rwa [← 𝔙              , 𝓷              ]
      exact (padicValNat_dvd_iff_le (𝔓.mpr                  h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact 𝔙.mpr               habs

private def b (k : ℕ) : ℤ := S_mob k / (k : ℤ)

private lemma mul_b_eq_S_mob (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) * b k = S_mob k :=
  Int.mul_ediv_cancel' (S_mob_dvd_self k hk)

private lemma sum_divisors_mul_b (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (d : ℤ) * b d = (d4 m : ℤ) := by
  have h1 : ∀ n > 0, ∑ d ∈ n.divisors, S_mob d = (d4 n : ℤ) :=
    (𝔔                                                (R := ℤ)).mpr (fun n _ => rfl)
  rw [← h1 m (by omega)]
  refine 𝒰                rfl fun d hd => ?_
  exact mul_b_eq_S_mob d (𝔀                       hd)

private lemma prime_pow_dvd_b {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    ((p : ℤ) ^ padicValNat p k) ∣ b k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  have hd := S_mob_dvd_prime_pow hp hk
  rw [if_neg hp2] at hd
  rw [← mul_b_eq_S_mob k hk] at hd
  have hk_eq : (k : ℤ) = (p : ℤ) ^ s * ((k / p ^ s : ℕ) : ℤ) := by
    exact_mod_cast (𝒵                   pow_padicValNat_dvd).symm
  rw [hk_eq, two_mul, pow_add, mul_assoc] at hd
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero s (𝒬.mpr                hp.ne_zero))).mp hd
  have hcop_nat : 𝒴           (p ^ s) (k / p ^ s) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left s
    intro hdiv
    have h1 : p ^ (s + 1) ∣ k := by
      have hk' : k = p ^ s * (k / p ^ s) := (𝒵                   pow_padicValNat_dvd).symm
      rw [pow_succ, hk']; exact 𝓈                    (p ^ s) hdiv
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp h1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ s) ((k / p ^ s : ℕ) : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  exact hcop.dvd_of_dvd_mul_left hd2

-- ============================================================
-- Step 4: Euler product representation of `E` and `a E N`
-- ============================================================

private noncomputable def negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((𝒢           (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ 𝒜            m, 𝒢           (c + (t : ℤ) - 1) t = 𝒢           (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [𝓔                    , ih (by omega)]
      have h1 := 𝔯                     (c + (m : ℤ) - 1) (m - 1)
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
    exact_mod_cast 𝒥                  (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [𝒶                       m (by omega : 0 < k)]
    have hsum : (∑ p ∈ 𝓋                                   (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((𝒢           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ 𝒜            m, ((𝒢           (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [𝒿             ]
      have hfilter : (∑ p ∈ 𝓋                                   (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((𝒢           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (𝓋                                   (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((𝒢           (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [𝓭                ]
        refine 𝒰                rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine 𝓓              (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [𝒩                , 𝒱                                      ] at hp
        rw [𝒦               ]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, 𝒶                       _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [𝒩                , 𝒱                                      ] at ha hb
        have hka : k ∣ a.1 := (𝓥                ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (𝓥                hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← 𝒵                   hka, ← 𝒵                   hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [𝒦               ] at ht
        refine ⟨(k * t, k * (m - t)), ?_, 𝒶                       t (by omega : 0 < k)⟩
        rw [𝒩                , 𝒱                                      ]
        exact ⟨by rw [← mul_add, 𝓳                 (by omega)],
          ⟨𝒻           (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [𝒩                , 𝒱                                      ] at hp
        have hkp1 : k ∣ p.1 := (𝓥                hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← 𝔅           , hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * 𝒢           (c + (m : ℤ) - 1) m =
        c * 𝒢           (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := 𝒬.mpr                (𝓍                     _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [𝓅            hm1, 𝓁           ]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← 𝒥                  hm1, 𝒲                 ]
          rw [𝒥                  hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ 𝒜            m, (c + (t : ℤ))) =
          c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← 𝒥                  hm1, 𝓑                      ]
        simp only [𝓽            , add_zero, mul_comm c]
        congr 1
        refine 𝒹                 rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * 𝒢           (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * 𝒢           (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ 𝒜            m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * 𝒢           (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * 𝒢           (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((𝒢           (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((𝒢           (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [𝓇           , 𝓱           , 𝓌               ]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine 𝔤                  fun p hp => ?_
    rw [𝒱                                      ] at hp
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
        exact_mod_cast 𝒥                  (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := 𝒬.mpr                hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine 𝒰                rfl fun q hq => ?_
      rw [𝒱                                      ] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using 𝓪                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝔍                  ha, 𝓬                 ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (𝓠                      a s)
    have h2 := ih (fun i hi => h i (𝓗                        hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring


-- ============================================================
-- Step 5: zpowS, integer coefficients, partition sum & supercongruence
-- ============================================================

private noncomputable def zpowS (G : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then G ^ e.toNat else (G⁻¹) ^ (-e).toNat

private lemma zpowS_constantCoeff {G : PowerSeries ℚ} (hc : constantCoeff G = 1) (e : ℤ) :
    constantCoeff (zpowS G e) = 1 := by
  simp only [zpowS]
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
    X * derivative ℚ (zpowS A e) =
      zpowS A e * (C (e : ℚ) * L) := by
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
            rw [𝔄           , 𝓁           , map_add, map_one, add_comm]
  simp only [zpowS]
  split_ifs with he
  · have hcast : ((e.toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : (e.toNat : ℤ) = e := 𝓊                   he
      exact_mod_cast this
    rw [hpow_D A L e.toNat hD, hcast]
  · have hcast : -(((-e).toNat : ℕ) : ℚ) = (e : ℚ) := by
      have : ((-e).toNat : ℤ) = -e := 𝓊                   (by omega)
      have hq : (((-e).toNat : ℕ) : ℚ) = -(e : ℚ) := by exact_mod_cast this
      linarith
    have hDinv : X * derivative ℚ (A⁻¹) = A⁻¹ * (-L) := by rw [hinv_D]; ring
    rw [hpow_D (A⁻¹) (-L) (-e).toNat hDinv]
    have hC : C (((-e).toNat : ℕ) : ℚ) * (-L) = C (e : ℚ) * L := by
      rw [← hcast, map_neg]; ring
    rw [hC]

private def partSum (c : ℤ) (N : ℕ) : ℤ :=
  ∑ l ∈ 𝓢                      (𝒞          1 N) N,
    ∏ k ∈ 𝒞          1 N,
      if k ∣ l k then 𝒢           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0

private lemma zpowS_eq_partition_sum {A : PowerSeries ℚ}
    (hc : constantCoeff A = 1)
    (hD : X * derivative ℚ A = A * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ))
    (c : ℤ) (N : ℕ) :
    coeff N (zpowS A (c * (N : ℤ))) = (partSum c N : ℚ) := by
  let L : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ)
  let Q : PowerSeries ℚ := ∏ k ∈ 𝒞          1 N, negBinomSeries (c * (N : ℤ) * b k) k
  have hQ_c : constantCoeff Q = 1 := by
    simp only [Q, map_prod]
    exact 𝔨                  fun k _ => negBinomSeries_constantCoeff _ _
  let GQ : PowerSeries ℚ :=
    ∑ k ∈ 𝒞          1 N,
      PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0)
  have hQ_D : X * derivative ℚ Q = Q * GQ :=
    derivative_finset_prod (𝒞          1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (c * (N : ℤ) * b k) k (𝒪.mp              hk).1
  have hG_match : ∀ m ≤ N, coeff m (C ((c * (N : ℤ) : ℤ) : ℚ) * L) = coeff m GQ := by
    intro m hm
    simp only [L, GQ, coeff_C_mul, map_sum, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hdiv_sub : m.divisors ⊆ 𝒞          1 N := fun d hd => by
        rw [𝒪             ]
        exact ⟨𝔀                       hd, le_trans (𝓏             (by omega) (𝓦                       hd)) hm⟩
      have hsum_eq : (∑ k ∈ 𝒞          1 N,
            if m > 0 ∧ k ∣ m then (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) else 0) =
          ∑ k ∈ m.divisors, (((k : ℤ) * (c * (N : ℤ) * b k) : ℤ) : ℚ) := by
        rw [← 𝓫                 hdiv_sub]
        · refine 𝒰                rfl fun k hk => by rw [if_pos ⟨by omega, 𝓦                       hk⟩]
        · intro k _ hk_not
          rw [if_neg]
          intro ⟨_, hdiv⟩
          exact hk_not (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩)
      rw [hsum_eq]
      have hsum_z := sum_divisors_mul_b m (by omega)
      have hsum_q : (∑ d ∈ m.divisors, ((d : ℚ) * (b d : ℚ))) = (d4 m : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hsum_z
        simpa [𝔅           , 𝓱           ] using this
      rw [← hsum_q, 𝒿             ]
      refine 𝒰                rfl fun d _ => by push_cast; ring
  have hcoeff_eq := logDeriv_unique_up_to N
    (zpowS_constantCoeff hc (c * (N : ℤ))) hQ_c
    (zpowS_logDeriv hc hD (c * (N : ℤ))) hQ_D
    (by simp) hG_match N (le_refl N)
  rw [hcoeff_eq]
  simp only [Q, partSum, PowerSeries.coeff_prod, 𝔅           , 𝓚            ]
  refine 𝒰                rfl fun l _ => ?_
  refine 𝒹                 rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma ring_choose_div_pdiv {p a : ℕ} {c : ℤ} (hp : p.Prime)
    (hc : ((p : ℤ) ^ a) ∣ c) (m : ℕ) (hm : 1 ≤ m) :
    ((p : ℤ) ^ (a - padicValNat p m)) ∣ 𝒢           (c + (m : ℤ) - 1) m := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p m
  by_cases hva : a ≤ v
  · rw [show a - v = 0 by omega, pow_zero]; exact one_dvd _
  have hmul_z : (m : ℤ) * 𝒢           (c + (m : ℤ) - 1) m =
      c * 𝒢           (c + (m : ℤ) - 1) (m - 1) := by
    have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := 𝒬.mpr                (𝓍                     _)
    apply mul_left_cancel₀ hf0
    have ha := ring_choose_add_sub_one_eq_prod c m
    have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
    rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
      rw [𝓅            hm, 𝓁           ]; ring] at hb
    have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
      have : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [← 𝒥                  hm, 𝒲                 ]
        rw [𝒥                  hm]
      exact_mod_cast this.trans (mul_comm _ _)
    have hprod : (∏ t ∈ 𝒜            m, (c + (t : ℤ))) =
        c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := by
      conv_lhs => rw [← 𝒥                  hm, 𝓑                      ]
      simp only [𝓽            , add_zero, mul_comm c]
      congr 1
      refine 𝒹                 rfl fun t _ => by push_cast; ring
    calc ((m - 1).factorial : ℤ) * ((m : ℤ) * 𝒢           (c + (m : ℤ) - 1) m)
        = (m.factorial : ℤ) * 𝒢           (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
      _ = ∏ t ∈ 𝒜            m, (c + (t : ℤ)) := ha
      _ = c * ∏ t ∈ 𝒜            (m - 1), ((c + 1) + (t : ℤ)) := hprod
      _ = c * (((m - 1).factorial : ℤ) * 𝒢           (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
      _ = ((m - 1).factorial : ℤ) * (c * 𝒢           (c + (m : ℤ) - 1) (m - 1)) := by ring
  have hd : ((p : ℤ) ^ a) ∣ (m : ℤ) * 𝒢           (c + (m : ℤ) - 1) m := by
    rw [hmul_z]; exact dvd_mul_of_dvd_left hc _
  have hm_eq : (m : ℤ) = (p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ) := by
    exact_mod_cast (𝒵                   pow_padicValNat_dvd).symm
  have hd' : ((p : ℤ) ^ v * (p : ℤ) ^ (a - v)) ∣
      ((p : ℤ) ^ v * ((m / p ^ v : ℕ) : ℤ)) * 𝒢           (c + (m : ℤ) - 1) m := by
    rw [← pow_add, 𝓳                 (by omega), ← hm_eq]; exact hd
  rw [mul_assoc] at hd'
  have hd2 := (mul_dvd_mul_iff_left (pow_ne_zero v (𝒬.mpr                hp.ne_zero))).mp hd'
  have hcop_nat : 𝒴           (p ^ (a - v)) (m / p ^ v) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
    intro hdiv
    have h1 : p ^ (v + 1) ∣ m := by
      have hm' : m = p ^ v * (m / p ^ v) := (𝒵                   pow_padicValNat_dvd).symm
      rw [pow_succ, hm']; exact 𝓈                    (p ^ v) hdiv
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
    rw [mul_comm p, mul_assoc, ← pow_succ, 𝒥                  hr]
  have hM_le : M ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_left M hp.pos
  let S_N := 𝓢                      (𝒞          1 N) N
  let S_M := 𝓢                      (𝒞          1 M) M
  let termN : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ 𝒞          1 N, if k ∣ l k then 𝒢           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  let termM : (ℕ →₀ ℕ) → ℤ := fun l =>
    ∏ k ∈ 𝒞          1 M, if k ∣ l k then 𝒢           (c * (M : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0
  change ((p : ℤ) ^ (2 * r + v)) ∣ ((∑ l ∈ S_N, termN l) - ∑ l ∈ S_M, termM l)
  let Q : (ℕ →₀ ℕ) → Prop := fun l => ∀ k ∈ 𝒞          1 N, (p * k) ∣ l k
  have : DecidablePred Q := fun _ => 𝓴                            
  have hsplitN : S_N = S_N.filter Q ∪ S_N.filter (fun l => ¬ Q l) := by
    ext l; simp only [𝓙               , 𝒩                ]; tauto
  have hdisjN : Disjoint (S_N.filter Q) (S_N.filter (fun l => ¬ Q l)) :=
    𝓣.mpr                      fun _ _ h1 h2 => h2 h1
  rw [hsplitN, 𝓘                hdisjN]
  let Q_M : (ℕ →₀ ℕ) → Prop := fun l' => ∀ k ∈ 𝒞          1 M, k ∣ l' k
  have : DecidablePred Q_M := fun _ => 𝓴                            
  let S_M_div := S_M.filter Q_M
  have hM_eq : (∑ l' ∈ S_M, termM l') = ∑ l' ∈ S_M_div, termM l' := by
    rw [𝓭                ]
    refine 𝒰                rfl fun l' _ => ?_
    split_ifs with h
    · rfl
    · simp only [not_forall] at h
      rcases h with ⟨k, hk, hnd⟩
      exact 𝔈                   hk (if_neg hnd)
  rw [hM_eq, add_sub_right_comm]
  refine dvd_add ?_ ?_
  · have hbij : (∑ l ∈ S_N.filter Q, termN l) = ∑ l' ∈ S_M_div, termN (p • l') := by
      refine (𝓓              (fun l' _ => p • l') ?_ ?_ ?_ ?_).symm
      · intro l' hl'
        rw [𝒩                , 𝒽                         ] at hl'
        rw [𝒩                , 𝒽                         ]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓃                           hM_le
          have hsupp : (p • l').support ⊆ 𝒞          1 M :=
            subset_trans Finsupp.support_smul hl'.1.2
          have hsum_smul : (𝒞          1 N).sum (⇑(p • l')) = (𝒞          1 M).sum (⇑(p • l')) := by
            refine (𝓫                 hsub ?_).symm
            intro k _ hkM
            by_contra hne
            exact hkM (hsupp (Finsupp.mem_support_iff.mpr hne))
          rw [hsum_smul]
          have hpull : (𝒞          1 M).sum (⇑(p • l')) = p * (𝒞          1 M).sum ⇑l' := by
            rw [𝒿             ]; rfl
          rw [hpull, hl'.1.1, ← hN_eq]
        · exact subset_trans Finsupp.support_smul (subset_trans hl'.1.2 (𝓃                           hM_le))
        · intro k hk
          by_cases hkM : k ∈ 𝒞          1 M
          · exact 𝓈                    p (hl'.2 k hkM)
          · have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hl'.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
      · intro a _ b _ hab
        ext k
        have hk : (p • a) k = (p • b) k := congrArg (fun f : ℕ →₀ ℕ => f k) hab
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
        exact 𝓺                         hp.pos hk
      · intro l hl
        rw [𝒩                , 𝒽                         ] at hl
        let l' : ℕ →₀ ℕ := l.mapRange (fun x => x / p) (Nat.zero_div p)
        have hpl : p • l' = l := by
          ext k
          simp only [l', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
          by_cases hk : k ∈ 𝒞          1 N
          · exact 𝒵                   (dvd_trans (dvd_mul_right p k) (hl.2 k hk))
          · have h0 : l k = 0 := by
              by_contra hne; exact hk (hl.1.2 (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
        refine ⟨l', ?_, hpl⟩
        rw [𝒩                , 𝒽                         ]
        have hsuppM : l'.support ⊆ 𝒞          1 M := by
          intro k hk
          have hk_ne : l' k ≠ 0 := Finsupp.mem_support_iff.mp hk
          have hlk_ne : l k ≠ 0 := by
            intro h0; apply hk_ne; simp [l', h0]
          have hkN : k ∈ 𝒞          1 N := hl.1.2 (Finsupp.mem_support_iff.mpr hlk_ne)
          have hk1 : 1 ≤ k := (𝒪.mp              hkN).1
          have hpk_le : p * k ≤ l k := 𝓏             (𝓮                  hlk_ne) (hl.2 k hkN)
          have hlk_le : l k ≤ N := by
            have := 𝔥                    (f := fun j => l j) (fun _ _ => Nat.zero_le _) hkN
            exact le_trans this (le_of_eq hl.1.1)
          have hkM : k ≤ M := by
            have : p * k ≤ p * M := by rw [← hN_eq]; exact le_trans hpk_le hlk_le
            exact Nat.le_of_mul_le_mul_left this hp.pos
          exact 𝒪.mpr              ⟨hk1, hkM⟩
        refine ⟨⟨?_, hsuppM⟩, ?_⟩
        · apply 𝓺                         hp.pos
          rw [← hN_eq, ← hl.1.1]
          have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓃                           hM_le
          have hsum_eq : (𝒞          1 N).sum ⇑l = (𝒞          1 M).sum (⇑(p • l')) := by
            rw [← hpl]
            refine (𝓫                 hsub ?_).symm
            intro k _ hkM
            have h0 : l' k = 0 := by
              by_contra hne; exact hkM (hsuppM (Finsupp.mem_support_iff.mpr hne))
            simp [h0]
          rw [hsum_eq, 𝒿             ]; rfl
        · intro k hk
          have hkN : k ∈ 𝒞          1 N := 𝓃                           hM_le hk
          rcases hl.2 k hkN with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          simp only [l', Finsupp.mapRange_apply, hq]
          rw [mul_assoc, 𝒶                       _ hp.pos]
      · intro _ _; rfl
    rw [hbij, ← 𝓜                     ]
    refine 𝓀              fun l' hl' => ?_
    rw [𝒩                , 𝒽                         ] at hl'
    have hprodN : termN (p • l') =
        ∏ k ∈ 𝒞          1 M,
          𝒢           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) := by
      simp only [termN]
      have hsub : 𝒞          1 M ⊆ 𝒞          1 N := 𝓃                           hM_le
      rw [← 𝔦                  hsub]
      · refine 𝒹                 rfl fun k hk => ?_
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
          𝒢           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) := by
      simp only [termM]
      refine 𝒹                 rfl fun k hk => by rw [if_pos (hl'.2 k hk)]
    rw [hprodN, hprodM]
    have hmod_all : ∀ k ∈ 𝒞          1 M,
        ((p : ℤ) ^ (2 * r + v)) ∣
          (𝒢           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
           𝒢           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) := by
      intro k hk
      rw [𝒪             ] at hk
      rw [show c * (N : ℤ) * b k = (p : ℤ) * (c * (M : ℤ) * b k) by rw [hN_eq]; push_cast; ring]
      have hX : ((p : ℤ) ^ (v + (r - 1))) ∣ (c * (M : ℤ) * b k) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_left (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ (r - 1)) n))) _
      have h1 := ring_choose_mul_p_sub_dvd hp hX (l' k / k)
      rw [if_neg hp2] at h1
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * r + v ≤ 2 + 2 * (v + (r - 1)))) h1
    rw [← 𝓷              , ← 𝓯                                , 𝓨           , 𝓚            , 𝓚            ]
    have hprod_eq : (∏ k ∈ 𝒞          1 M,
          ((𝒢           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v)))) =
        ∏ k ∈ 𝒞          1 M,
          ((𝒢           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k) : ℤ) : ZMod (p ^ (2 * r + v))) := by
      refine 𝒹                 rfl fun k hk => ?_
      have h0 : (((𝒢           (c * (N : ℤ) * b k + ((p * (l' k / k) : ℕ) : ℤ) - 1) (p * (l' k / k)) -
          𝒢           (c * (M : ℤ) * b k + ((l' k / k : ℕ) : ℤ) - 1) (l' k / k)) : ℤ) : ZMod (p ^ (2 * r + v))) = 0 :=
        (𝓯                                 _ (p ^ (2 * r + v))).mpr (by rw [𝓷              ]; exact hmod_all k hk)
      rw [𝓨           ] at h0
      exact sub_eq_zero.mp h0
    rw [hprod_eq, sub_self]
  · refine 𝓀              fun l hl => ?_
    rw [𝒩                , 𝒽                         ] at hl
    by_cases hall_div : ∀ k ∈ 𝒞          1 N, k ∣ l k
    · simp only [Q, not_forall] at hl
      rcases hl.2 with ⟨kstar, hkstar, hnpk⟩
      have hk_div : kstar ∣ l kstar := hall_div kstar hkstar
      set mstar := l kstar / kstar
      have hmstar_eq : l kstar = kstar * mstar := (𝒵                   hk_div).symm
      have hnp_mstar : ¬ p ∣ mstar := by
        intro hd; apply hnpk
        rw [hmstar_eq, mul_comm p kstar]
        exact 𝓈                    kstar hd
      have hmstar_pos : 1 ≤ mstar := by
        by_cases hm0 : mstar = 0
        · exact absurd (hm0 ▸ dvd_zero p) hnp_mstar
        · exact 𝓮                  hm0
      have hvmstar : padicValNat p mstar = 0 := padicValNat.eq_zero_of_not_dvd hnp_mstar
      have hNb : ∀ k ∈ 𝒞          1 N, ((p : ℤ) ^ (v + r + padicValNat p k)) ∣ (c * (N : ℤ) * b k) := by
        intro k hk
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul hcv (by exact_mod_cast (dvd_mul_left (p ^ r) n)))
          (prime_pow_dvd_b hp hp2 (𝒪.mp              hk).1)
      have hfac_star : ((p : ℤ) ^ (v + r + padicValNat p kstar)) ∣
          (if kstar ∣ l kstar then 𝒢           (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) := by
        rw [if_pos hk_div]
        simpa [hvmstar] using ring_choose_div_pdiv hp (hNb kstar hkstar) mstar hmstar_pos
      by_cases hvk : r ≤ padicValNat p kstar
      · have hd1 : ((p : ℤ) ^ (2 * r + v)) ∣
            (if kstar ∣ l kstar then 𝒢           (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hfac_star
        rw [show termN l = (if kstar ∣ l kstar then 𝒢           (c * (N : ℤ) * b kstar + ((l kstar / kstar : ℕ) : ℤ) - 1) (l kstar / kstar) else 0) *
            ∏ k ∈ (𝒞          1 N).erase kstar,
              if k ∣ l k then 𝒢           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0 from
          (𝓧                     _ _ hkstar).symm]
        exact dvd_mul_of_dvd_left hd1 _
      · set vk := padicValNat p kstar
        have hnot_star : ¬ p ^ (vk + 1) ∣ l kstar := by
          intro hd
          rw [hmstar_eq] at hd
          have hcop : 𝒴           (p ^ (vk + 1)) mstar := (hp.coprime_iff_not_dvd.mpr hnp_mstar).pow_left _
          have hdk := hcop.dvd_of_dvd_mul_right hd
          have hk0 : kstar ≠ 0 := by have := (𝒪.mp              hkstar).1; omega
          have := (padicValNat_dvd_iff_le hk0).mp hdk
          omega
        have hex_other : ∃ k' ∈ (𝒞          1 N).erase kstar, ¬ p ^ (vk + 1) ∣ l k' := by
          by_contra hall
          push Not at hall
          have hsum_eq : ∑ k ∈ 𝒞          1 N, l k = N := hl.1.1
          have hN_dvd : p ^ (vk + 1) ∣ N :=
            dvd_trans (pow_dvd_pow p (by omega : vk + 1 ≤ r)) (dvd_mul_left _ _)
          have hrest_dvd : p ^ (vk + 1) ∣ ∑ k ∈ (𝒞          1 N).erase kstar, l k :=
            𝓀              hall
          have hsum_split : l kstar + ∑ k ∈ (𝒞          1 N).erase kstar, l k = N := by
            rw [𝔭                    _ _ hkstar, hsum_eq]
          exact hnot_star ((𝓥                hrest_dvd).mp (hsum_split.symm ▸ hN_dvd))
        rcases hex_other with ⟨k', hk'er, hnot_k'⟩
        have hk' : k' ∈ 𝒞          1 N := 𝔪                       hk'er
        have hk'_ne : l k' ≠ 0 := fun h0 => hnot_k' (h0 ▸ dvd_zero _)
        have hk'_div : k' ∣ l k' := hall_div k' hk'
        set m' := l k' / k'
        have hm'_eq : l k' = k' * m' := (𝒵                   hk'_div).symm
        have hm'_pos : 1 ≤ m' := by
          by_cases hm0 : m' = 0
          · rw [hm0, mul_zero] at hm'_eq; exact absurd hm'_eq hk'_ne
          · exact 𝓮                  hm0
        have hvk'm' : padicValNat p k' + padicValNat p m' ≤ vk := by
          have hk'0 : k' ≠ 0 := by have := (𝒪.mp              hk').1; omega
          have hv_lt : padicValNat p (l k') < vk + 1 := by
            by_contra hge
            exact hnot_k' (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
          rw [hm'_eq, padicValNat.mul hk'0 (by omega : m' ≠ 0)] at hv_lt
          omega
        have hfac_k' : ((p : ℤ) ^ (v + r + padicValNat p k' - padicValNat p m')) ∣
            (if k' ∣ l k' then 𝒢           (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) := by
          rw [if_pos hk'_div]
          exact ring_choose_div_pdiv hp (hNb k' hk') m' hm'_pos
        have hprod_split : termN l =
            (if kstar ∣ l kstar then 𝒢           (c * (N : ℤ) * b kstar + ((mstar : ℕ) : ℤ) - 1) mstar else 0) *
            ((if k' ∣ l k' then 𝒢           (c * (N : ℤ) * b k' + ((m' : ℕ) : ℤ) - 1) m' else 0) *
             ∏ k ∈ ((𝒞          1 N).erase kstar).erase k',
               if k ∣ l k then 𝒢           (c * (N : ℤ) * b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0) := by
          simp only [termN, mstar, m']
          rw [← 𝓧                     _ _ hkstar, ← 𝓧                     _ _ hk'er]
        rw [hprod_split, ← mul_assoc]
        have htwo := mul_dvd_mul hfac_star hfac_k'
        rw [← pow_add] at htwo
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) htwo) _
    · push Not at hall_div
      rcases hall_div with ⟨k, hk, hnd⟩
      have : termN l = 0 := 𝔈                   hk (if_neg hnd)
      rw [this]; exact dvd_zero _

-- ============================================================
-- Step 6: Integer coefficients of F and Lagrange inversion
-- ============================================================


-- ============================================================
-- Step 6: Logarithmic derivative of B = A^(1/4) and final proof
-- ============================================================

private lemma A_logDeriv {A : PowerSeries ℚ}
    (hrec : ∀ N : ℕ, (N : ℚ) * coeff N A =
      ∑ k ∈ 𝒜            N, OMA.S_oeis_a267219.domb (N - k) * coeff k A) :
    X * derivative ℚ A =
      A * PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ) := by
  ext N
  cases N with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
      constantCoeff_mk, ↓reduceIte, mul_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i A * coeff j (PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ)))]
    rw [𝓔                    ]
    simp only [𝓰           , PowerSeries.coeff_mk, ↓reduceIte, mul_zero, add_zero]
    rw [mul_comm, ← Nat.cast_succ, hrec (n + 1)]
    refine 𝒰                rfl fun k hk => ?_
    rw [𝒦               ] at hk
    rw [if_neg (by omega), dombNat_cast_eq, mul_comm]

private lemma B_logDeriv {A B : PowerSeries ℚ}
    (hrec : ∀ N : ℕ, (N : ℚ) * coeff N A =
      ∑ k ∈ 𝒜            N, OMA.S_oeis_a267219.domb (N - k) * coeff k A)
    (hcB : constantCoeff B = 1) (hB4 : B ^ 4 = A) :
    X * derivative ℚ B =
      B * PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ) := by
  set L_domb : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (dombNat k : ℚ)
  set L_d4 : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else (d4 k : ℚ)
  have hL : L_domb = C (4 : ℚ) * L_d4 := by
    ext k
    cases k with
    | zero => simp [L_domb, L_d4]
    | succ m =>
      simp only [L_domb, L_d4, coeff_C_mul, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      have h := four_mul_d4 (m + 1) (by omega)
      have hq : (4 : ℚ) * (d4 (m + 1) : ℚ) = (dombNat (m + 1) : ℚ) := by exact_mod_cast h
      linarith
  have hDA : X * derivative ℚ A = A * L_domb := A_logDeriv hrec
  have hdB4 : derivative ℚ (B ^ 4) = C (4 : ℚ) * B ^ 3 * derivative ℚ B := by
    have hpow : B ^ 4 = B * (B * (B * B)) := by ring
    rw [hpow, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_ofNat]
    ring
  have hEq : (C (4 : ℚ) * B ^ 3) * (X * derivative ℚ B) = (C (4 : ℚ) * B ^ 3) * (B * L_d4) := by
    calc (C (4 : ℚ) * B ^ 3) * (X * derivative ℚ B)
        = X * (C (4 : ℚ) * B ^ 3 * derivative ℚ B) := by ring
      _ = X * derivative ℚ (B ^ 4) := by rw [← hdB4]
      _ = X * derivative ℚ A := by rw [hB4]
      _ = A * L_domb := hDA
      _ = B ^ 4 * (C (4 : ℚ) * L_d4) := by rw [← hB4, hL]
      _ = (C (4 : ℚ) * B ^ 3) * (B * L_d4) := by ring
  have hu : IsUnit (C (4 : ℚ) * B ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_C, map_pow, hcB, one_pow, mul_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact hu.mul_left_cancel hEq

private lemma u_eq_zpowS (B : PowerSeries ℚ) (m : ℤ) (N : ℕ) (hN : 0 < N) :
    OMA.S_oeis_a267219.u B m N = coeff N (zpowS B (m * (N : ℤ))) := by
  unfold OMA.S_oeis_a267219.u zpowS
  have hN0 : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  by_cases hm : 0 ≤ m
  · have hmN : 0 ≤ m * (N : ℤ) := mul_nonneg hm (le_of_lt hN0)
    rw [if_pos hm, if_pos hmN]
    congr 2
    have hcast : ((m.toNat * N : ℕ) : ℤ) = m * (N : ℤ) := by
      rw [𝓇           , 𝓊                   hm]
    exact_mod_cast hcast.trans (𝓊                   hmN).symm
  · have hmN : ¬ 0 ≤ m * (N : ℤ) := by nlinarith
    rw [if_neg hm, if_neg hmN]
    congr 2
    have hneg : -(m * (N : ℤ)) = (-m) * (N : ℤ) := by ring
    rw [hneg]
    have h1 : ((-m) * (N : ℤ)).toNat = (-m).toNat * N := by
      have hpos : 0 ≤ -m := by omega
      have hcast : (((-m).toNat * N : ℕ) : ℤ) = (-m) * (N : ℤ) := by
        rw [𝓇           , 𝓊                   hpos]
      exact_mod_cast (𝓊                   (mul_nonneg hpos (le_of_lt hN0))).trans hcast.symm
    exact h1.symm

end OMA_A267219

theorem OMA.solution : type_of% @OMA.S_oeis_a267219.main := by
  intro A B _hcA hrecA hcB hB4 m p hp hp5 n r hn hr
  have hp2 : p ≠ 2 := by omega
  have hDB := OMA_A267219.B_logDeriv hrecA hcB hB4
  set N := n * p ^ r
  set M := n * p ^ (r - 1)
  have hNpos : 0 < N := 𝒻           hn (pow_pos hp.pos r)
  have hMpos : 0 < M := 𝒻           hn (pow_pos hp.pos (r - 1))
  rw [OMA_A267219.u_eq_zpowS B m N hNpos, OMA_A267219.u_eq_zpowS B m M hMpos]
  rw [OMA_A267219.zpowS_eq_partition_sum hcB hDB m N,
      OMA_A267219.zpowS_eq_partition_sum hcB hDB m M]
  obtain ⟨z, hz⟩ := OMA_A267219.partition_sum_supercong m hp hp2 hn hr (v := 0) (by simp)
  refine ⟨z, ?_⟩
  rw [← 𝓨           , hz]
  push_cast
  simp
