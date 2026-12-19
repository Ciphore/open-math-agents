import OMAStatements.S_oeis_a131657
open Finset renaming range → 𝒜,mem_range → 𝒞,Ico → 𝒢,mem_Icc → 𝒩,Icc → 𝒪,mem_filter → 𝒬,sum_congr → 𝒯,mem_coe → 𝒱,mem_Ico → 𝒲,sum_insert → 𝒴,mem_insert → 𝒵,sum_eq_zero → 𝒸,mul_sum → 𝒻,sum_nbij → 𝒽,sum_le_sum_of_subset → 𝒾,Ico_subset_Ico_right → 𝒿,disjoint_left → 𝓀,sum_sub_distrib → 𝓅,mem_union → 𝓊,sum_range_succ → 𝓌,sum_le_sum → 𝓑,sum_add_distrib → 𝓔,sum_union → 𝓘,sum_empty → 𝓙,sum_subset → 𝓣,range_mono → 𝓥,mem_insert_of_mem → 𝓦,sum_range_succ' → 𝓨,sum_eq_single → 𝓯,induction_on → 𝓱,sum_filter_add_sum_filter_not → 𝓲,prod_insert → 𝓴,sum_filter → 𝓹,prod_congr → 𝓺,mem_sigma → 𝓽,sum_comm → 𝔂,mem_insert_self → 𝔉,sum_singleton → 𝔍,single_le_sum → 𝔎,mem_singleton → 𝔏,add_sum_erase → 𝔐,Ico_eq_empty → 𝔓,mem_product → 𝔖,sum_sigma' → 𝔙,prod_union → 𝔚,sum_image → 𝔟,mem_image → 𝔡,mem_erase → 𝔢,Ico_self → 𝔧,sum_div → 𝔩,sum_range_zero → 𝕀,sum_range_one → 𝕁,sum_product' → 𝕂,sum_neg_distrib → 𝕃,sum_mul → 𝕄,sum_Ico_succ_top → 𝕆,sum_Icc_succ_top → 𝕊,range_zero → 𝕌,range_one → 𝕍,prod_pos → 𝕎,prod_ne_zero_iff → 𝕏,prod_nbij → 𝕐
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝓠
open Int renaming natCast_dvd_natCast → 𝓓,natCast_nonneg → 𝓢,toNat_of_nonneg → 𝓷,prime_iff_natAbs_prime → 𝔈,toNat_natCast → 𝔨,cast_natCast → 𝔬,natCast_dvd → 𝔱,cast_sub → 𝔵
open Nat renaming mul_div_cancel_left → 𝒥,cast_ne_zero → 𝒦,prime_three → 𝒰,factorial_ne_zero → 𝒳,prime_two → 𝒶,le_div_iff_mul_le → 𝒷,mul_le_mul_left → 𝒹,mul_le_mul_right → 𝓂,choose_mul_factorial_mul_factorial → 𝓃,div_div_eq_div_mul → 𝓆,lt_succ_iff → 𝓇,log_lt_of_lt_pow → 𝓈,le_of_dvd → 𝓉,div_eq_of_lt → 𝓋,lt_two_pow_self → 𝓍,mul_sub_left_distrib → 𝓎,factorial_succ → 𝓏,le_succ → 𝓐,strong_induction_on → 𝓒,one_le_iff_ne_zero → 𝓗,succ_ne_zero → 𝓚,div_add_mod → 𝓛,pow_le_pow_left → 𝓜,dvd_add_right → 𝓧,sub_sub_self → 𝓩,add_sub_cancel_left → 𝓪,mod_lt → 𝓫,succ_pos → 𝓬,sub_zero → 𝓭,sub_self → 𝓮,factorial_mul_factorial_dvd_factorial → 𝓰,pow_le_pow_right → 𝓳,div_mul_le_self → 𝓵,add_le_add_left → 𝓶,cast_prod → 𝓸,sub_le → 𝓼,cast_mul → 𝓿,factorial_pos → 𝔀,add_sub_of_le → 𝔁,Prime → 𝔃,le_add_right → 𝔄,prime_dvd_prime_iff_eq → 𝔅,lt_of_mul_lt_mul_right → 𝔇,cast_zero → 𝔊,cast_one → 𝔑,cast_add → 𝔒,div_lt_iff_lt_mul → 𝔔,zero_le → 𝔗,mul_div_mul_left → 𝔘,succ_eq_add_one → 𝔞,mul_div_cancel → 𝔤,modEq_iff_dvd' → 𝔥,eq_zero_or_pos → 𝔦,mod_eq_of_lt → 𝔪,lt_succ_self → 𝔫,mul_add_div → 𝔮,dvd_mod_iff → 𝔯,div_lt_self → 𝔰,one_le_pow → 𝔲,choose_pos → 𝔳,cast_succ → 𝔴,mod_mod → 𝔶,dvd_gcd → 𝔷,add_mod → 𝔸
open Polynomial renaming coeff_C_mul_X_pow → 𝓻,finsetSum_coeff → 𝓾,X → 𝔛,C → 𝔜,coeff_one → 𝔹,coeff_mul → 𝔾
open ZMod renaming natCast_eq_zero_iff → 𝓁,intCast_zmod_eq_zero_iff_dvd → 𝓖,natCast_self → 𝔣,pow_card → 𝕒,natCast_mod → 𝕓


open scoped BigOperators
open PowerSeries

namespace OeisA131657Disproof

/-!
# Disproof of `OMA.S_oeis_a131657.main`

In `OMA.S_oeis_a131657`, `B n` is defined with `harmonic (n * j)` (without `- harmonic j`),
while `Xi 7 = 1 / 140` gives `7! * Xi 7 = 36`. We prove `Integral 7 54` (`54 = 2 * 3^3 > 36`)
using Dwork's Lemma and Dwork's theory of `p`-adic formal congruences (following Krattenthaler
and Rivoal, *Duke Math. J.* 2010 / *Séminaires et Congrès* 2011), contradicting
`IsGreatest {b | 0 < b ∧ Integral 7 b} 36`.
-/

/-! ## Section 1: `p`-adic integrality (`q0`) in `ℚ` -/

/-- `q0 p e q` means `q ∈ p^e · ℤ_{(p)}`. -/
def q0 (p : ℕ) (e : ℤ) (q : ℚ) : Prop :=
  ∃ (q56 : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ p ∣ b ∧ q = (q56 : ℚ) * (p : ℚ) ^ e / (b : ℚ)

lemma q1 (p : ℕ) (e : ℤ) (hp : p.Prime) : q0 p e 0 :=
  ⟨0, 1, one_ne_zero, by simpa using hp.not_dvd_one, by simp⟩

lemma q2 {p : ℕ} {e : ℤ} {q : ℚ} (h : q0 p e q) : q0 p e (-q) := by
  rcases h with ⟨q56, b, hb0, hpb, rfl⟩
  exact ⟨-q56, b, hb0, hpb, by push_cast; ring⟩

lemma q3 {p : ℕ} {e : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : q0 p e q₁) (h₂ : q0 p e q₂) : q0 p e (q₁ + q₂) := by
  rcases h₁ with ⟨q56₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨q56₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨q56₁ * b₂ + q56₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb₁ h
    · exact hpb₂ h
  · have hb₁' : (b₁ : ℚ) ≠ 0 := 𝒦.mpr                hb₁
    have hb₂' : (b₂ : ℚ) ≠ 0 := 𝒦.mpr                hb₂
    push_cast
    field_simp [hb₁', hb₂']

lemma q4 {p : ℕ} {e : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : q0 p e q₁) (h₂ : q0 p e q₂) : q0 p e (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact q3 hp h₁ (q2 h₂)

lemma q5 {p : ℕ} {e₁ e₂ : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : q0 p e₁ q₁) (h₂ : q0 p e₂ q₂) : q0 p (e₁ + e₂) (q₁ * q₂) := by
  rcases h₁ with ⟨q56₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨q56₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨q56₁ * q56₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb₁ h
    · exact hpb₂ h
  · have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
    push_cast
    rw [zpow_add₀ hp0]
    ring

lemma q6 {p : ℕ} {e₁ e₂ : ℤ} {q : ℚ} (hp : p.Prime) (hle : e₁ ≤ e₂)
    (h : q0 p e₂ q) : q0 p e₁ q := by
  rcases h with ⟨q56, b, hb0, hpb, rfl⟩
  obtain ⟨k, hk⟩ := Int.exists_add_of_le hle
  refine ⟨q56 * (p : ℤ) ^ k, b, hb0, hpb, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
  rw [hk, zpow_add₀ hp0, zpow_natCast]
  push_cast
  ring

lemma q7 {ι : Type*} {p : ℕ} {e : ℤ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, q0 p e (f i)) : q0 p e (∑ i ∈ s, f i) := by
  classical
  induction s using 𝓱                   with
  | empty => simpa using q1 p e hp
  | @insert i s hi ih =>
    rw [𝒴                 hi]
    exact q3 hp (hf i (𝔉                      i s))
      (ih fun j hj => hf j (𝓦                        hj))

lemma q8 (p : ℕ) (hp : p.Prime) (z : ℤ) : q0 p 0 (z : ℚ) :=
  ⟨z, 1, one_ne_zero, by simpa using hp.not_dvd_one, by simp⟩

lemma q9 (p : ℕ) (hp : p.Prime) (n : ℕ) : q0 p 0 (n : ℚ) := by
  simpa using q8 p hp (n : ℤ)

lemma q10 (p : ℕ) (hp : p.Prime) : q0 p 0 1 := by
  simpa using q9 p hp 1

lemma q11 {p : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) :
    q0 p (e + 1) ((p : ℚ) * q) ↔ q0 p e q := by
  have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
  constructor
  · rintro ⟨q56, b, hb0, hpb, hq⟩
    refine ⟨q56, b, hb0, hpb, ?_⟩
    rw [zpow_add₀ hp0, zpow_one] at hq
    have : (p : ℚ) * q = (p : ℚ) * ((q56 : ℚ) * (p : ℚ) ^ e / (b : ℚ)) := by
      rw [hq]; ring
    exact mul_left_cancel₀ hp0 this
  · rintro ⟨q56, b, hb0, hpb, rfl⟩
    refine ⟨q56, b, hb0, hpb, ?_⟩
    rw [zpow_add₀ hp0, zpow_one]
    ring

lemma q12 {p : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) :
    q0 p (e - 1) (q / (p : ℚ)) ↔ q0 p e q := by
  have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
  have h1 : e - 1 + 1 = e := sub_add_cancel e 1
  have h2 : (p : ℚ) * (q / (p : ℚ)) = q := mul_div_cancel₀ q hp0
  rw [← q11 (e := e - 1) hp, h1, h2]

lemma q13 {p : ℕ} {e : ℤ} {q : ℚ} {d : ℕ} (hp : p.Prime)
    (hq : q0 p e q) (hd0 : d ≠ 0) (hpd : ¬ p ∣ d) : q0 p e (q / (d : ℚ)) := by
  rcases hq with ⟨q56, b, hb0, hpb, rfl⟩
  refine ⟨q56, b * d, mul_ne_zero hb0 hd0, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb h
    · exact hpd h
  · push_cast; ring

lemma q14 {p n k : ℕ} (hp : p.Prime) (hdvd : p ^ k ∣ n) :
    q0 p (k : ℤ) (n : ℚ) := by
  rcases hdvd with ⟨m, rfl⟩
  refine ⟨m, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
  push_cast
  rw [zpow_natCast]
  ring

lemma q15 {p n : ℕ} (hp : p.Prime) :
    q0 p (padicValNat p n : ℤ) (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  exact q14 hp (pow_padicValNat_dvd)

lemma q16 {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    q0 p (-(padicValNat p n : ℤ)) ((n : ℚ)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro h; rw [h, mul_zero] at hm; exact hn hm
  have hpm : ¬ p ∣ m := by
    intro hpm
    have h1 : p ^ (v + 1) ∣ n := by
      rcases hpm with ⟨t, rfl⟩
      exact ⟨t, by rw [hm, pow_succ]; ring⟩
    have h2 : v + 1 ≤ v := (padicValNat_dvd_iff_le hn).mp h1
    omega
  refine ⟨1, m, hm0, hpm, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
  have hm' : (m : ℚ) ≠ 0 := 𝒦.mpr                hm0
  have hn' : (n : ℚ) = (p : ℚ) ^ v * (m : ℚ) := by exact_mod_cast hm
  rw [hn', zpow_neg, zpow_natCast]
  push_cast
  field_simp [hp0, hm']

lemma q17 {p n : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) (hn : n ≠ 0)
    (hq : q0 p e q) : q0 p (e - padicValNat p n) (q / (n : ℚ)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact q5 hp hq (q16 hp hn)

lemma q18 {p : ℕ} {q56 b : ℤ} {k : ℕ} (hp : p.Prime)
    (h : ((p : ℤ) ^ k) ∣ q56 - b) : q0 p (k : ℤ) ((q56 : ℚ) - (b : ℚ)) := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
  have ht' : (q56 : ℚ) - (b : ℚ) = (p : ℚ) ^ k * (t : ℚ) := by exact_mod_cast ht
  rw [ht', zpow_natCast]
  ring

lemma q19 {p : ℕ} {q56 : ℤ} {b : ℕ} (_hp : p.Prime)
    (hb0 : b ≠ 0) (hpb : ¬ p ∣ b) (h0 : (q56 : ZMod p) = 0) :
    q0 p 1 ((q56 : ℚ) / (b : ℚ)) := by
  have hpa : (p : ℤ) ∣ q56 := (𝓖                                 q56 p).mp h0
  rcases hpa with ⟨c, rfl⟩
  refine ⟨c, b, hb0, hpb, ?_⟩
  push_cast; rw [zpow_one]; ring

/-- Mapping q56 `p`-adically integral rational to `ZMod p`. -/
noncomputable def q20 (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

lemma q21 {q : ℚ} {q56 : ℤ} {b : ℕ} (hb0 : b ≠ 0)
    (hq : q = (q56 : ℚ) / (b : ℚ)) : q.num * (b : ℤ) = q56 * (q.den : ℤ) := by
  have hb' : (b : ℚ) ≠ 0 := 𝒦.mpr                hb0
  have hd' : (q.den : ℚ) ≠ 0 := 𝒦.mpr                q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (q56 : ℚ) / (b : ℚ) := by rw [Rat.num_div_den q, hq]
  have h2 : (q.num : ℚ) * (b : ℚ) = (q56 : ℚ) * (q.den : ℚ) := (div_eq_div_iff hd' hb').mp h1
  exact_mod_cast h2

lemma q22 {p : ℕ} {q : ℚ} {q56 : ℤ} {b : ℕ} (hp : p.Prime)
    (hb0 : b ≠ 0) (hpb : ¬ p ∣ b) (hq : q = (q56 : ℚ) / (b : ℚ)) :
    q20 p q = (q56 : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : q.num * (b : ℤ) = q56 * (q.den : ℤ) := q21 hb0 hq
  have hpd : ¬ p ∣ q.den := by
    intro hpd
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_right (𝓓.mpr                       hpd) q56
    rcases (𝔈.mpr                          (by simpa using hp)).dvd_or_dvd h1 with hnum | hb'
    · have hnum' : p ∣ q.num.natAbs := 𝔱.mp               hnum
      exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ 𝔷           hnum' hpd)
    · exact hpb (𝓓.mp                       hb')
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hpb ((𝓁                        b p).mp h)
  have hdZ : (q.den : ZMod p) ≠ 0 := fun h => hpd ((𝓁                        q.den p).mp h)
  have hZ : (q.num : ZMod p) * (b : ZMod p) = (q56 : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hmul
    simpa using this
  unfold q20
  rw [mul_inv_eq_iff_eq_mul₀ hdZ, mul_assoc, mul_comm ((b : ZMod p))⁻¹, ← mul_assoc,
      ← hZ, mul_assoc, mul_inv_cancel₀ hbZ, mul_one]

lemma q23 {p : ℕ} {q : ℚ} (hp : p.Prime) (hq : q0 p 0 q) :
    q0 p 1 q ↔ q20 p q = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hq with ⟨q56, b, hb0, hpb, rfl⟩
  rw [zpow_zero, mul_one]
  have htz : q20 p ((q56 : ℚ) / (b : ℚ)) = (q56 : ZMod p) * ((b : ZMod p))⁻¹ :=
    q22 hp hb0 hpb rfl
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hpb ((𝓁                        b p).mp h)
  rw [htz, mul_eq_zero, _root_.inv_eq_zero]
  constructor
  · rintro ⟨a', b', hb'0, hpb', heq⟩
    left
    have hmul : q56 * (b' : ℤ) = a' * (p : ℤ) * (b : ℤ) := by
      have hb1 : (b : ℚ) ≠ 0 := 𝒦.mpr                hb0
      have hb2 : (b' : ℚ) ≠ 0 := 𝒦.mpr                hb'0
      rw [zpow_one] at heq
      have h2 : (q56 : ℚ) * (b' : ℚ) = (a' : ℚ) * (p : ℚ) * (b : ℚ) := by
        have := (div_eq_div_iff hb1 hb2).mp heq; linarith
      exact_mod_cast h2
    have hZ : (q56 : ZMod p) * (b' : ZMod p) = 0 := by
      have := congrArg (fun x : ℤ => (x : ZMod p)) hmul
      push_cast at this
      simpa using this
    have hb'Z : (b' : ZMod p) ≠ 0 := fun h => hpb' ((𝓁                        b' p).mp h)
    exact (mul_eq_zero.mp hZ).resolve_right hb'Z
  · intro h
    exact q19 hp hb0 hpb (h.resolve_right hbZ)

lemma q24 {p : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : q0 p 0 q₁) (h₂ : q0 p 0 q₂) :
    q20 p (q₁ + q₂) = q20 p q₁ + q20 p q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h₁ with ⟨q56₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨q56₂, b₂, hb₂, hpb₂, rfl⟩
  simp only [zpow_zero, mul_one]
  rw [q22 hp hb₁ hpb₁ rfl, q22 hp hb₂ hpb₂ rfl]
  have hb₁' : (b₁ : ℚ) ≠ 0 := 𝒦.mpr                hb₁
  have hb₂' : (b₂ : ℚ) ≠ 0 := 𝒦.mpr                hb₂
  have hadd : (q56₁ : ℚ) / (b₁ : ℚ) + (q56₂ : ℚ) / (b₂ : ℚ) =
      ((q56₁ * b₂ + q56₂ * b₁ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    push_cast; field_simp [hb₁', hb₂']
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂
  rw [q22 hp (mul_ne_zero hb₁ hb₂) hpb12 hadd]
  have hb₁Z : (b₁ : ZMod p) ≠ 0 := fun h => hpb₁ ((𝓁                        b₁ p).mp h)
  have hb₂Z : (b₂ : ZMod p) ≠ 0 := fun h => hpb₂ ((𝓁                        b₂ p).mp h)
  push_cast
  field_simp [hb₁Z, hb₂Z]

lemma q25 {p : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : q0 p 0 q₁) (h₂ : q0 p 0 q₂) :
    q20 p (q₁ * q₂) = q20 p q₁ * q20 p q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h₁ with ⟨q56₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨q56₂, b₂, hb₂, hpb₂, rfl⟩
  simp only [zpow_zero, mul_one]
  rw [q22 hp hb₁ hpb₁ rfl, q22 hp hb₂ hpb₂ rfl]
  have hmul : (q56₁ : ℚ) / (b₁ : ℚ) * ((q56₂ : ℚ) / (b₂ : ℚ)) =
      ((q56₁ * q56₂ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    push_cast; ring
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂
  rw [q22 hp (mul_ne_zero hb₁ hb₂) hpb12 hmul]
  push_cast
  rw [mul_inv]
  ring

lemma q26 (p : ℕ) : q20 p 0 = 0 := by simp [q20]

lemma q27 (p : ℕ) : q20 p 1 = 1 := by simp [q20]

lemma q28 {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, q0 p 0 (f i)) :
    q20 p (∑ i ∈ s, f i) = ∑ i ∈ s, q20 p (f i) := by
  classical
  induction s using 𝓱                   with
  | empty => simp [q26]
  | @insert i s hi ih =>
    rw [𝒴                 hi, 𝒴                 hi,
        q24 hp (hf i (𝔉                      i s))
          (q7 hp s f fun j hj => hf j (𝓦                        hj)),
        ih fun j hj => hf j (𝓦                        hj)]

lemma q29 {q : ℚ} (h : ∀ p : ℕ, p.Prime → q0 p 0 q) :
    ∃ z : ℤ, q = (z : ℚ) := by
  by_cases hden : q.den = 1
  · refine ⟨q.num, ?_⟩
    rw [← Rat.num_div_den q, hden]
    simp
  · exfalso
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
    rcases h p hp with ⟨q56, b, hb0, hpb, hq⟩
    rw [zpow_zero, mul_one] at hq
    have hmul : q.num * (b : ℤ) = q56 * (q.den : ℤ) := q21 hb0 hq
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_right (𝓓.mpr                       hpd) q56
    rcases (𝔈.mpr                          (by simpa using hp)).dvd_or_dvd h1 with hnum | hb'
    · have hnum' : p ∣ q.num.natAbs := 𝔱.mp               hnum
      exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ 𝔷           hnum' hpd)
    · exact hpb (𝓓.mp                       hb')

/-! ## Section 2: Formal power series `q31`, `q38`, and Dieudonné–Dwork Lemma -/

lemma q30 (F G : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (F * G) =
      ∑ i ∈ 𝒜            (m + 1), PowerSeries.coeff i F * PowerSeries.coeff (m - i) G := by
  rw [PowerSeries.coeff_mul, 𝓠                                            
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]

/-- Frobenius substitution `F(z) ↦ F(z^p)`. -/
noncomputable def q31 (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if p ∣ m then PowerSeries.coeff (m / p) F else 0

lemma q32 (p : ℕ) (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (q31 p F) = if p ∣ m then PowerSeries.coeff (m / p) F else 0 := by
  simp [q31]

lemma q33 (p : ℕ) (F G : PowerSeries ℚ) : q31 p (F + G) = q31 p F + q31 p G := by
  ext m
  simp only [q32, map_add]
  split_ifs <;> simp

lemma q34 (p : ℕ) (F G : PowerSeries ℚ) : q31 p (F - G) = q31 p F - q31 p G := by
  ext m
  simp only [q32, map_sub]
  split_ifs <;> simp

lemma q35 (p : ℕ) (hp : 0 < p) (c : ℚ) : q31 p (PowerSeries.C c) = PowerSeries.C c := by
  ext m
  cases m with
  | zero => simp [q32]
  | succ m =>
    simp only [q32, PowerSeries.coeff_C, 𝓚               , ↓reduceIte]
    split_ifs with h hdiv
    · rcases h with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
      rw [hk, 𝒥                       k hp] at hdiv
      exact absurd hdiv hk0
    · rfl
    · rfl

lemma q36 (p : ℕ) (hp : 0 < p) (F G : PowerSeries ℚ) :
    q31 p (F * G) = q31 p F * q31 p G := by
  ext m
  rw [q32, q30 (q31 p F) (q31 p G)]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [if_pos ⟨k, rfl⟩, 𝒥                       k hp, q30]
    symm
    have hsplit : ∑ i ∈ 𝒜            (p * k + 1),
        PowerSeries.coeff i (q31 p F) * PowerSeries.coeff (p * k - i) (q31 p G) =
        ∑ i ∈ (𝒜            (p * k + 1)).filter (fun i => p ∣ i),
        PowerSeries.coeff i (q31 p F) * PowerSeries.coeff (p * k - i) (q31 p G) := by
      rw [𝓹                ]
      refine 𝒯                rfl fun i _ => ?_
      by_cases hi : p ∣ i
      · rw [if_pos hi]
      · rw [if_neg hi, q32, if_neg hi, zero_mul]
    rw [hsplit]
    refine 𝒽               (fun i => i / p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [𝒬                , 𝒞               ] at hi
      simp only [𝒞               ]
      rcases hi.2 with ⟨j, rfl⟩
      rw [𝒥                       j hp]
      have : j ≤ k := by nlinarith
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [𝒱             , 𝒬                ] at hi₁ hi₂
      rcases hi₁.2 with ⟨j₁, rfl⟩
      rcases hi₂.2 with ⟨j₂, rfl⟩
      dsimp only at heq
      rw [𝒥                       j₁ hp, 𝒥                       j₂ hp] at heq
      rw [heq]
    · intro j hj
      simp only [𝒱             , 𝒞               ] at hj
      refine ⟨p * j, ?_, 𝒥                       j hp⟩
      simp only [𝒱             , 𝒬                , 𝒞               ]
      exact ⟨by nlinarith, ⟨j, rfl⟩⟩
    · intro i hi
      simp only [𝒬                , 𝒞               ] at hi
      rcases hi.2 with ⟨j, rfl⟩
      have hsub : p * k - p * j = p * (k - j) := (𝓎                        p k j).symm
      rw [q32, q32, if_pos ⟨j, rfl⟩, hsub, if_pos ⟨k - j, rfl⟩,
          𝒥                       j hp, 𝒥                       (k - j) hp]
  · rw [if_neg hpm]
    symm
    apply 𝒸                 
    intro i hi
    have him : i ≤ m := 𝓇.mp               (𝒞.mp                hi)
    rw [q32, q32]
    by_cases hpi : p ∣ i
    · have hpmi : ¬ p ∣ m - i := by
        intro h
        have := dvd_add hpi h
        rw [𝔁                 him] at this
        exact hpm this
      rw [if_pos hpi, if_neg hpmi, mul_zero]
    · rw [if_neg hpi, zero_mul]

lemma q37 (p : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) (n : ℕ) :
    q31 p (F ^ n) = (q31 p F) ^ n := by
  induction n with
  | zero => simpa using q35 p hp 1
  | succ n ih => rw [pow_succ, pow_succ, q36 p hp, ih]

/-- Formal exponential `exp(Q)` for q56 power series `Q` with `coeff 0 Q = 0`. -/
noncomputable def q38 (Q : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    ∑ k ∈ 𝒜            (m + 1), PowerSeries.coeff m (Q ^ k) / (k.factorial : ℚ)

lemma q39 {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0)
    {m k : ℕ} (hmk : m < k) : PowerSeries.coeff m (Q ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, q30]
    apply 𝒸                 
    intro i hi
    have him : i ≤ m := 𝓇.mp               (𝒞.mp                hi)
    by_cases hj : m - i = 0
    · rw [hj, hQ, mul_zero]
    · have hik : i < k := by omega
      rw [ih hik, zero_mul]

lemma q40 {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0)
    {m N : ℕ} (hN : m ≤ N) :
    PowerSeries.coeff m (q38 Q) =
      ∑ k ∈ 𝒜            (N + 1), PowerSeries.coeff m (Q ^ k) / (k.factorial : ℚ) := by
  simp only [q38, PowerSeries.coeff_mk]
  refine 𝓣                 (𝓥                 (Nat.succ_le_succ hN)) fun k hk hkm => ?_
  simp only [𝒞               ] at hk hkm
  rw [q39 hQ (by omega), zero_div]

lemma q41 (Q : PowerSeries ℚ) : PowerSeries.coeff 0 (q38 Q) = 1 := by
  simp [q38]

lemma q42 (n : ℕ) (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * F) = (n : ℚ) * PowerSeries.coeff m F := by
  have : (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) := by simp
  rw [this, PowerSeries.coeff_C_mul]

lemma q43 {Q₁ Q₂ : PowerSeries ℚ}
    (h₁ : PowerSeries.coeff 0 Q₁ = 0) (h₂ : PowerSeries.coeff 0 Q₂ = 0) :
    q38 (Q₁ + Q₂) = q38 Q₁ * q38 Q₂ := by
  ext m
  rw [q30]
  conv_lhs => simp only [q38, PowerSeries.coeff_mk]
  have hLHS : ∑ k ∈ 𝒜            (m + 1), PowerSeries.coeff m ((Q₁ + Q₂) ^ k) / (k.factorial : ℚ) =
      ∑ k ∈ 𝒜            (m + 1), ∑ q56 ∈ 𝒜            (k + 1),
        PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ (k - q56)) / ((q56.factorial : ℚ) * ((k - q56).factorial : ℚ)) := by
    refine 𝒯                rfl fun k _ => ?_
    rw [add_pow, map_sum, 𝔩             ]
    refine 𝒯                rfl fun q56 ha => ?_
    have hak : q56 ≤ k := 𝓇.mp               (𝒞.mp                ha)
    have hch : (k.choose q56 : ℚ) * (q56.factorial : ℚ) * ((k - q56).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast 𝓃                                      hak
    have hk0 : (k.factorial : ℚ) ≠ 0 := 𝒦.mpr                (𝒳                     k)
    have ha0 : (q56.factorial : ℚ) ≠ 0 := 𝒦.mpr                (𝒳                     q56)
    have hka0 : ((k - q56).factorial : ℚ) ≠ 0 := 𝒦.mpr                (𝒳                     (k - q56))
    rw [mul_comm (Q₁ ^ q56 * Q₂ ^ (k - q56)) (k.choose q56 : PowerSeries ℚ), q42]
    field_simp [hk0, ha0, hka0]
    rw [← hch]; ring
  rw [hLHS]
  have hRHS : ∑ i ∈ 𝒜            (m + 1),
      PowerSeries.coeff i (q38 Q₁) * PowerSeries.coeff (m - i) (q38 Q₂) =
      ∑ i ∈ 𝒜            (m + 1),
        ∑ q56 ∈ 𝒜            (m + 1), ∑ b ∈ 𝒜            (m + 1),
          (PowerSeries.coeff i (Q₁ ^ q56) / (q56.factorial : ℚ)) *
          (PowerSeries.coeff (m - i) (Q₂ ^ b) / (b.factorial : ℚ)) := by
    refine 𝒯                rfl fun i hi => ?_
    have him : i ≤ m := 𝓇.mp               (𝒞.mp                hi)
    rw [q40 h₁ him, q40 h₂ (𝓼          m i)]
    rw [𝕄             ]
    refine 𝒯                rfl fun q56 _ => 𝒻              _ _ _
  rw [hRHS, 𝔂              ]
  have hswap : ∀ q56 ∈ 𝒜            (m + 1),
      ∑ i ∈ 𝒜            (m + 1), ∑ b ∈ 𝒜            (m + 1),
        (PowerSeries.coeff i (Q₁ ^ q56) / (q56.factorial : ℚ)) *
        (PowerSeries.coeff (m - i) (Q₂ ^ b) / (b.factorial : ℚ)) =
      ∑ b ∈ 𝒜            (m + 1),
        PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ b) / ((q56.factorial : ℚ) * (b.factorial : ℚ)) := by
    intro q56 _
    rw [𝔂              ]
    refine 𝒯                rfl fun b _ => ?_
    rw [q30, 𝔩             ]
    refine 𝒯                rfl fun i _ => by ring
  rw [𝒯                rfl hswap]
  have hzero : ∀ q56 b : ℕ, m < q56 + b → PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ b) = 0 := by
    intro q56 b hab
    rw [q30]
    apply 𝒸                 
    intro i hi
    have him : i ≤ m := 𝓇.mp               (𝒞.mp                hi)
    by_cases hia : i < q56
    · rw [q39 h₁ hia, zero_mul]
    · have hjb : m - i < b := by omega
      rw [q39 h₂ hjb, mul_zero]
  symm
  calc ∑ q56 ∈ 𝒜            (m + 1), ∑ b ∈ 𝒜            (m + 1),
        PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ b) / ((q56.factorial : ℚ) * (b.factorial : ℚ))
      = ∑ q56 ∈ 𝒜            (m + 1), ∑ b ∈ 𝒜            (m + 1 - q56),
        PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ b) / ((q56.factorial : ℚ) * (b.factorial : ℚ)) := by
        refine 𝒯                rfl fun q56 ha => ?_
        refine (𝓣                 (𝓥                 (by omega)) fun b hb hba => ?_).symm
        simp only [𝒞               ] at ha hb hba
        rw [hzero q56 b (by omega), zero_div]
    _ = ∑ k ∈ 𝒜            (m + 1), ∑ q56 ∈ 𝒜            (k + 1),
        PowerSeries.coeff m (Q₁ ^ q56 * Q₂ ^ (k - q56)) / ((q56.factorial : ℚ) * ((k - q56).factorial : ℚ)) := by
        rw [𝔙                , 𝔙                ]
        refine 𝒽               (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨q56, b⟩ h
          simp only [𝓽               , 𝒞               ] at h ⊢; omega
        · rintro ⟨q56₁, b₁⟩ _ ⟨q56₂, b₂⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨h1, rfl⟩
          congr 1; omega
        · rintro ⟨k, q56⟩ h
          simp only [𝒱             , 𝓽               , 𝒞               ] at h
          refine ⟨⟨q56, k - q56⟩, ?_, ?_⟩
          · simp only [𝒱             , 𝓽               , 𝒞               ]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
        · rintro ⟨q56, b⟩ _; dsimp only; rw [𝓪                      ]

lemma q44 {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0) (n : ℕ) :
    q38 ((n : PowerSeries ℚ) * Q) = (q38 Q) ^ n := by
  induction n with
  | zero =>
    ext m
    cases m with
    | zero => simp [q38]
    | succ m =>
      simp only [𝔊            , zero_mul, pow_zero, q38, PowerSeries.coeff_mk,
                 PowerSeries.coeff_one]
      rw [if_neg (𝓚                m)]
      apply 𝒸                 
      intro k _
      cases k with
      | zero => simp [PowerSeries.coeff_one]
      | succ k => simp [zero_pow (𝓚                k)]
  | succ n ih =>
    have hnQ : PowerSeries.coeff 0 ((n : PowerSeries ℚ) * Q) = 0 := by
      rw [q42, hQ, mul_zero]
    rw [𝔴            , add_mul, one_mul, pow_succ, q43 hnQ hQ, ih]

lemma q45 (p : ℕ) (hp : 0 < p) {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0) :
    q31 p (q38 Q) = q38 (q31 p Q) := by
  ext m
  rw [q32]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [if_pos ⟨k, rfl⟩, 𝒥                       k hp]
    rw [q40 hQ (le_mul_of_one_le_left (𝔗           k) hp)]
    simp only [q38, PowerSeries.coeff_mk]
    refine 𝒯                rfl fun j _ => ?_
    rw [← q37 p hp Q j, q32, if_pos ⟨k, rfl⟩, 𝒥                       k hp]
  · rw [if_neg hpm]
    simp only [q38, PowerSeries.coeff_mk]
    symm
    apply 𝒸                 
    intro j _
    rw [← q37 p hp Q j, q32, if_neg hpm, zero_div]

lemma q46 {p n : ℕ} (hp : p.Prime) : n < p ^ (n + 1) := by
  have h1 : n < 2 ^ n := 𝓍                  
  have h2 : 2 ^ n ≤ 2 ^ (n + 1) := 𝓳                    (by omega) (𝓐           n)
  have h3 : 2 ^ (n + 1) ≤ p ^ (n + 1) := 𝓜                   hp.two_le (n + 1)
  omega

/-- `v_p(k!) < k` for every prime `p` and `k ≥ 1`. -/
lemma q47 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p k.factorial < k := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv : ∀ b : ℕ,
      (∑ i ∈ 𝒢          1 (b + 1), k / p ^ i) * (p - 1) +
        (if k < p ^ b then 1 else k / p ^ b) ≤ k := by
    intro b
    induction b with
    | zero =>
      simp only [pow_zero, 𝔧              , 𝓙               , zero_mul, zero_add, Nat.div_one]
      rw [if_neg (by omega)]
    | succ b ih =>
      rw [𝕆                       (𝓬            b), add_mul]
      simp only [𝔞                  , zero_add] at *
      by_cases hb1 : k < p ^ b
      · have hb2 : k < p ^ (b + 1) := lt_of_lt_of_le hb1 (𝓳                    hp.pos (𝓐           b))
        rw [if_pos hb1] at ih
        rw [if_pos hb2, 𝓋                hb2, zero_mul, add_zero]
        exact ih
      · rw [if_neg hb1] at ih
        by_cases hb2 : k < p ^ (b + 1)
        · rw [if_pos hb2, 𝓋                hb2, zero_mul, add_zero]
          have hge1 : 1 ≤ k / p ^ b := Nat.div_pos (not_lt.mp hb1) (pow_pos hp.pos b)
          omega
        · rw [if_neg hb2]
          have hdiv : k / p ^ (b + 1) * (p - 1) + k / p ^ (b + 1) ≤ k / p ^ b := by
            have hp1 : 1 ≤ p := hp.pos
            have hmul : k / p ^ (b + 1) * (p - 1) + k / p ^ (b + 1) = k / p ^ (b + 1) * p := by
              zify [hp1]; ring
            rw [hmul, pow_succ, ← 𝓆                     ]
            exact 𝓵                   (k / p ^ b) p
          omega
  have hlt_pow : k < p ^ (k + 1) := q46 hp
  have hlog : Nat.log p k < k + 1 := 𝓈                    (by omega) hlt_pow
  have hfac := padicValNat_factorial (p := p) (n := k) (b := k + 1) hlog
  have hbound := hinv (k + 1)
  rw [if_pos hlt_pow] at hbound
  have hle_sum : ∑ i ∈ 𝒢          1 (k + 1), k / p ^ i ≤ ∑ i ∈ 𝒢          1 (k + 2), k / p ^ i :=
    𝒾                           (𝒿                           (𝓐           _))
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hmul_le : (∑ i ∈ 𝒢          1 (k + 1), k / p ^ i) * (p - 1) + 1 ≤ k := by
    nlinarith
  rw [hfac]
  nlinarith

lemma q48 {p : ℕ} (hp : p.Prime) {q83 : PowerSeries ℚ}
    (hH1 : ∀ m, q0 p 1 (PowerSeries.coeff m q83)) :
    ∀ m, 1 ≤ m → q0 p 1 (PowerSeries.coeff m (q38 q83)) := by
  have hpow : ∀ (k m : ℕ), q0 p (k : ℤ) (PowerSeries.coeff m (q83 ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      · exact q10 p hp
      · exact q1 p 0 hp
    | succ k ih =>
      intro m
      rw [pow_succ, q30]
      refine q7 hp _ _ fun i _ => ?_
      have h := q5 hp (ih i) (hH1 (m - i))
      simpa [𝔴            ] using h
  intro m hm
  simp only [q38, PowerSeries.coeff_mk]
  refine q7 hp _ _ fun k _ => ?_
  cases k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), zero_div]
    exact q1 p 1 hp
  | succ k =>
    have hlt := q47 hp (𝓬            k)
    have h1 : q0 p (((k + 1 : ℕ) : ℤ) - (padicValNat p (k + 1).factorial : ℤ))
        (PowerSeries.coeff m (q83 ^ (k + 1)) / ((k + 1).factorial : ℚ)) :=
      q17 hp (𝒳                     (k + 1)) (hpow (k + 1) m)
    exact q6 hp (by simp only [𝔞                  ] at hlt; omega) h1

/-- Polynomial truncation of q56 power series at `< m`. -/
noncomputable def q49 (S : PowerSeries ℚ) (m : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ 𝒜            m, PowerSeries.C (PowerSeries.coeff j S) * PowerSeries.X ^ j

lemma q50 (S : PowerSeries ℚ) (m k : ℕ) :
    PowerSeries.coeff k (q49 S m) = if k < m then PowerSeries.coeff k S else 0 := by
  simp only [q49, map_sum, PowerSeries.coeff_C_mul_X_pow]
  by_cases hkm : k < m
  · rw [if_pos hkm, 𝓯                    k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (𝒞.mpr                hkm) hk
  · rw [if_neg hkm]
    apply 𝒸                 
    intro j hj
    have hjm : j < m := 𝒞.mp                hj
    rw [if_neg (by omega)]

lemma q51 {F G : PowerSeries ℚ} {m : ℕ}
    (h : ∀ k ≤ m, PowerSeries.coeff k F = PowerSeries.coeff k G) (n : ℕ) :
    ∀ k ≤ m, PowerSeries.coeff k (F ^ n) = PowerSeries.coeff k (G ^ n) := by
  induction n with
  | zero => intro k _; simp
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, q30, q30]
    refine 𝒯                rfl fun i hi => ?_
    have hik : i ≤ k := 𝓇.mp               (𝒞.mp                hi)
    rw [ih i (le_trans hik hk), h (k - i) (le_trans (𝓼          k i) hk)]

/-- Dieudonné–Dwork Lemma (1-variable): if `S(0) = 1`, `R ∈ 1 + p z ℤ_{(p)}[[z]]`,
    and `S(z^p) = S(z)^p * R(z)`, then `S ∈ ℤ_{(p)}[[z]]`. -/
lemma q52 {p : ℕ} (hp : p.Prime) {S R : PowerSeries ℚ}
    (hS0 : PowerSeries.coeff 0 S = 1)
    (hR0 : PowerSeries.coeff 0 R = 1)
    (hR1 : ∀ m, 1 ≤ m → q0 p 1 (PowerSeries.coeff m R))
    (hEq : q31 p S = S ^ p * R) :
    ∀ m : ℕ, q0 p 0 (PowerSeries.coeff m S) := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using 𝓒                       with
  | h m ih =>
    cases m with
    | zero => rw [hS0]; exact q10 p hp
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := 𝓬            m'
      set T := q49 S m
      have hT_int : ∀ k, q0 p 0 (PowerSeries.coeff k T) := by
        intro k
        rw [q50]
        split_ifs with hk
        · exact ih k hk
        · exact q1 p 0 hp
      have hT_pow_int : ∀ n k, q0 p 0 (PowerSeries.coeff k (T ^ n)) := by
        intro n
        induction n with
        | zero =>
          intro k; rw [pow_zero, PowerSeries.coeff_one]
          split_ifs
          · exact q10 p hp
          · exact q1 p 0 hp
        | succ n ihn =>
          intro k
          rw [pow_succ, q30]
          refine q7 hp _ _ fun i _ => ?_
          simpa using q5 hp (ihn i) (hT_int (k - i))
      set q82 := T + PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m
      have hSU : ∀ k ≤ m, PowerSeries.coeff k S = PowerSeries.coeff k q82 := by
        intro k hk
        simp only [q82, map_add, PowerSeries.coeff_C_mul_X_pow]
        rw [q50]
        by_cases hkm : k < m
        · rw [if_pos hkm, if_neg (by omega), add_zero]
        · have hkeq : k = m := by omega
          rw [if_neg hkm, if_pos hkeq, zero_add, hkeq]
      have hST_lt : ∀ k < m, PowerSeries.coeff k S = PowerSeries.coeff k T := by
        intro k hk; rw [q50, if_pos hk]
      have hSp_eq : PowerSeries.coeff m (S ^ p) =
          PowerSeries.coeff m (T ^ p) + (p : ℚ) * PowerSeries.coeff m S := by
        rw [q51 hSU p m le_rfl]
        simp only [q82]
        rw [add_pow, map_sum]
        have hsurv : ∑ k ∈ 𝒜            (p + 1),
            PowerSeries.coeff m (T ^ k * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) *
              (p.choose k : PowerSeries ℚ)) =
            PowerSeries.coeff m (T ^ p * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 0 *
              (p.choose p : PowerSeries ℚ)) +
            PowerSeries.coeff m (T ^ (p - 1) * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 1 *
              (p.choose (p - 1) : PowerSeries ℚ)) := by
          have hp_mem : p ∈ 𝒜            (p + 1) := 𝒞.mpr                (𝔫                p)
          have hp1_mem : p - 1 ∈ 𝒜            (p + 1) := 𝒞.mpr                (by have := hp.two_le; omega)
          have hne : p ≠ p - 1 := by have := hp.two_le; omega
          rw [← 𝔐                    _ _ hp_mem]
          have hp1_mem' : p - 1 ∈ (𝒜            (p + 1)).erase p := 𝔢.mpr                ⟨hne.symm, hp1_mem⟩
          rw [← 𝔐                    _ _ hp1_mem', ← add_assoc]
          have hzero : ∑ k ∈ ((𝒜            (p + 1)).erase p).erase (p - 1),
              PowerSeries.coeff m (T ^ k * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) *
                (p.choose k : PowerSeries ℚ)) = 0 := by
            apply 𝒸                 
            intro k hk
            simp only [𝔢               , 𝒞               ] at hk
            have hpk : 2 ≤ p - k := by omega
            have hpow : (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) =
                PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) * PowerSeries.X ^ (m * (p - k)) := by
              rw [mul_pow, ← map_pow, ← pow_mul]
            have hre : T ^ k * (PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) * PowerSeries.X ^ (m * (p - k))) *
                (p.choose k : PowerSeries ℚ) =
                PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) *
                  (PowerSeries.X ^ (m * (p - k)) * (T ^ k * (p.choose k : PowerSeries ℚ))) := by ring
            rw [hpow, hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            have hlt : m < m * (p - k) := by nlinarith
            rw [if_neg (not_le.mpr hlt), mul_zero]
          rw [hzero, add_zero]
          have hp0 : p - p = 0 := 𝓮            p
          have hp1 : p - (p - 1) = 1 := by have := hp.two_le; omega
          rw [hp0, hp1]
        rw [hsurv]
        congr 1
        · simp
        · have hch : p.choose (p - 1) = p := by
            have := hp.two_le
            rw [← Nat.choose_symm (by omega : p - 1 ≤ p), 𝓩                (by omega : 1 ≤ p),
                Nat.choose_one_right]
          have hre : T ^ (p - 1) * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 1 *
              (p.choose (p - 1) : PowerSeries ℚ) =
              PowerSeries.C (PowerSeries.coeff m S) *
                (PowerSeries.X ^ m * ((p : PowerSeries ℚ) * T ^ (p - 1))) := by
            rw [pow_one, hch]; ring
          rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
              𝓮           , q42]
          have hT0 : PowerSeries.coeff 0 (T ^ (p - 1)) = 1 := by
            have : PowerSeries.coeff 0 T = 1 := by rw [q50, if_pos (by omega : 0 < m), hS0]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
                ← PowerSeries.coeff_zero_eq_constantCoeff, this, one_pow]
          rw [hT0]; ring
      have hTp_mod : q0 p 1 (PowerSeries.coeff m (T ^ p) - PowerSeries.coeff m (q31 p S)) := by
        have hfrob_int : q0 p 0 (PowerSeries.coeff m (q31 p S)) := by
          rw [q32]
          split_ifs with hpm
          · exact ih (m / p) (𝔰               hm1 hp.one_lt)
          · exact q1 p 0 hp
        rw [q23 hp (q4 hp (hT_pow_int p m) hfrob_int)]
        let Tmod : Polynomial (ZMod p) :=
          ∑ j ∈ 𝒜            m, 𝔜            (q20 p (PowerSeries.coeff j S)) * 𝔛            ^ j
        have hTmod_coeff : ∀ k, Tmod.coeff k = q20 p (PowerSeries.coeff k T) := by
          intro k
          simp only [Tmod, 𝓾                         , 𝓻                           ]
          rw [q50]
          by_cases hkm : k < m
          · rw [if_pos hkm, 𝓯                    k]
            · simp
            · intro j _ hjk; simp [hjk.symm]
            · intro hk; exact absurd (𝒞.mpr                hkm) hk
          · rw [if_neg hkm, q26]
            apply 𝒸                 
            intro j hj
            have hjm : j < m := 𝒞.mp                hj
            rw [if_neg (by omega)]
        have hTmod_pow : ∀ n k, (Tmod ^ n).coeff k = q20 p (PowerSeries.coeff k (T ^ n)) := by
          intro n
          induction n with
          | zero =>
            intro k; rw [pow_zero, pow_zero, 𝔹                   , PowerSeries.coeff_one]
            split_ifs <;> simp [q27, q26]
          | succ n ihn =>
            intro k
            rw [pow_succ, pow_succ, 𝔾                   , q30,
                𝓠                                            
                  (fun i j => (Tmod ^ n).coeff i * Tmod.coeff j),
                q28 hp]
            · refine 𝒯                rfl fun i _ => ?_
              rw [q25 hp (hT_pow_int n i) (hT_int (k - i)), ihn i, hTmod_coeff (k - i)]
            · intro i _; simpa using q5 hp (hT_pow_int n i) (hT_int (k - i))
        have hTmod_p : (Tmod ^ p).coeff m = q20 p (PowerSeries.coeff m (q31 p S)) := by
          have hfp : Tmod ^ p =
              ∑ j ∈ 𝒜            m,
                𝔜            (q20 p (PowerSeries.coeff j S)) * 𝔛            ^ (p * j) := by
            simp only [Tmod]
            have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
                (∑ j ∈ s, f j) ^ p = ∑ j ∈ s, (f j) ^ p := by
              intro s f
              induction s using 𝓱                   with
              | empty => simp [hp.ne_zero]
              | @insert j s hj ih =>
                rw [𝒴                 hj, 𝒴                 hj, add_pow_char, ih]
            rw [hsum_pow]
            refine 𝒯                rfl fun j _ => ?_
            rw [mul_pow, ← map_pow, 𝕒            , ← pow_mul, mul_comm j p]
          rw [hfp, 𝓾                         , q32]
          simp only [𝓻                           ]
          by_cases hpm : p ∣ m
          · rw [if_pos hpm]
            have hdiv_lt : m / p < m := 𝔰               hm1 hp.one_lt
            rw [𝓯                    (m / p)]
            · rw [if_pos (Nat.mul_div_cancel' hpm).symm]
            · intro j _ hjne
              rw [if_neg]
              intro heq
              apply hjne
              have : m / p = j := by rw [heq, 𝒥                       j hp.pos]
              exact this.symm
            · intro hmem; exact absurd (𝒞.mpr                hdiv_lt) hmem
          · rw [if_neg hpm, q26]
            apply 𝒸                 
            intro j _
            rw [if_neg]
            intro heq
            exact hpm ⟨j, heq⟩
        rw [sub_eq_add_neg, q24 hp (hT_pow_int p m) (q2 hfrob_int)]
        have hneg : q20 p (-PowerSeries.coeff m (q31 p S)) = -q20 p (PowerSeries.coeff m (q31 p S)) := by
          have := q24 hp hfrob_int (q2 hfrob_int)
          rw [add_neg_cancel, q26] at this
          exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg, ← hTmod_pow p m, hTmod_p, add_neg_cancel]
      have hEq_m : PowerSeries.coeff m (q31 p S) - PowerSeries.coeff m (S ^ p) =
          ∑ k ∈ 𝒜            m, PowerSeries.coeff k (S ^ p) * PowerSeries.coeff (m - k) R := by
        have h1 := congrArg (PowerSeries.coeff m) hEq
        rw [q30, 𝓌                    , 𝓮           , hR0, mul_one] at h1
        linarith
      have htail : q0 p 1 (PowerSeries.coeff m (q31 p S) - PowerSeries.coeff m (S ^ p)) := by
        rw [hEq_m]
        refine q7 hp _ _ fun k hk => ?_
        have hkm : k < m := 𝒞.mp                hk
        have hSp_k : PowerSeries.coeff k (S ^ p) = PowerSeries.coeff k (T ^ p) :=
          q51 (fun j hj => hST_lt j (lt_of_le_of_lt hj hkm)) p k le_rfl
        rw [hSp_k]
        simpa using q5 hp (hT_pow_int p k) (hR1 (m - k) (by omega))
      have hcomb : (p : ℚ) * PowerSeries.coeff m S =
          -(PowerSeries.coeff m (q31 p S) - PowerSeries.coeff m (S ^ p)) -
          (PowerSeries.coeff m (T ^ p) - PowerSeries.coeff m (q31 p S)) := by
        rw [hSp_eq]; ring
      have hpm : q0 p 1 ((p : ℚ) * PowerSeries.coeff m S) := by
        rw [hcomb]
        exact q4 hp (q2 htail) hTp_mod
      exact (q11 (e := 0) hp).mp (by simpa using hpm)

lemma q53 {p : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hF0 : PowerSeries.coeff 0 F = 1)
    (hF_int : ∀ m, q0 p 0 (PowerSeries.coeff m F)) :
    ∀ m, q0 p 0 (PowerSeries.coeff m (PowerSeries.invOfUnit F 1)) := by
  have hmul : F * PowerSeries.invOfUnit F 1 = 1 := by
    have hunit : PowerSeries.constantCoeff F = (1 : ℚˣ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hF0]; rfl
    exact PowerSeries.mul_invOfUnit F 1 hunit
  intro m
  induction m using 𝓒                       with
  | h m ih =>
    cases m with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hmul
      rw [q30] at h0
      simp only [𝓌                    , 𝕀                    , zero_add, 𝓭           ,
                 hF0, one_mul, PowerSeries.coeff_one] at h0
      rw [h0]; exact q10 p hp
    | succ m' =>
      set m := m' + 1
      have hm := congrArg (PowerSeries.coeff m) hmul
      rw [q30, 𝓨                     , 𝓭           , hF0, one_mul, PowerSeries.coeff_one,
          if_neg (𝓚                m')] at hm
      have hsolve : PowerSeries.coeff m (PowerSeries.invOfUnit F 1) =
          -(∑ k ∈ 𝒜            m,
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - (k + 1)) (PowerSeries.invOfUnit F 1)) := by
        linarith
      rw [hsolve]
      apply q2
      refine q7 hp _ _ fun k hk => ?_
      have hkm : k < m := 𝒞.mp                hk
      simpa using q5 hp (hF_int (k + 1)) (ih (m - (k + 1)) (by omega))

lemma q54 {p : ℕ} {e₁ e₂ : ℤ} (hp : p.Prime) {F G : PowerSeries ℚ}
    (hF : ∀ m, q0 p e₁ (PowerSeries.coeff m F))
    (hG : ∀ m, q0 p e₂ (PowerSeries.coeff m G)) :
    ∀ m, q0 p (e₁ + e₂) (PowerSeries.coeff m (F * G)) := by
  intro m
  rw [q30]
  exact q7 hp _ _ fun i _ => q5 hp (hF i) (hG (m - i))

/-- Reduction of `Integral n b` to the `p`-adic congruence on `A n * q31 p (B n) - p * q31 p (A n) * B n`. -/
lemma q55 {n b : ℕ} (hb : b ≠ 0)
    (hA0 : PowerSeries.coeff 0 (OMA.S_oeis_a131657.A n) = 1)
    (hB0 : PowerSeries.coeff 0 (OMA.S_oeis_a131657.B n) = 0)
    (hA_int : ∀ p, p.Prime → ∀ m, q0 p 0 (PowerSeries.coeff m (OMA.S_oeis_a131657.A n)))
    (hW : ∀ p, p.Prime → ∀ m,
      q0 p (1 + (padicValNat p b : ℤ))
        (PowerSeries.coeff m
          (OMA.S_oeis_a131657.A n * q31 p (OMA.S_oeis_a131657.B n) -
           PowerSeries.C (p : ℚ) * q31 p (OMA.S_oeis_a131657.A n) * OMA.S_oeis_a131657.B n))) :
    OMA.S_oeis_a131657.Integral n b := by
  intro m
  apply q29
  intro p hp
  set F := OMA.S_oeis_a131657.A n
  set G := OMA.S_oeis_a131657.B n
  set Q := OMA.S_oeis_a131657.q n b
  have hQ0 : PowerSeries.coeff 0 Q = 0 := by
    simp only [Q, OMA.S_oeis_a131657.q, PowerSeries.coeff_C_mul]
    rw [q30, 𝕁                   , 𝓭           ]
    change (b : ℚ)⁻¹ * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 (PowerSeries.invOfUnit F 1)) = 0
    rw [hB0, zero_mul, mul_zero]
  have hInvF : F * PowerSeries.invOfUnit F 1 = 1 := by
    have hunit : PowerSeries.constantCoeff F = (1 : ℚˣ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; rfl
    exact PowerSeries.mul_invOfUnit F 1 hunit
  have hInvF_frob : q31 p F * q31 p (PowerSeries.invOfUnit F 1) = 1 := by
    rw [← q36 p hp.pos, hInvF, ← map_one PowerSeries.C, q35 p hp.pos, map_one]
  set q83 := q31 p Q - PowerSeries.C (p : ℚ) * Q
  have hH0 : PowerSeries.coeff 0 q83 = 0 := by
    simp only [q83, map_sub, q32, PowerSeries.coeff_C_mul, hQ0, dvd_zero, if_pos,
               Nat.zero_div, mul_zero, sub_self]
  have hH_eq : q83 = PowerSeries.C ((b : ℚ)⁻¹) *
      (PowerSeries.invOfUnit F 1 * q31 p (PowerSeries.invOfUnit F 1) *
        (F * q31 p G - PowerSeries.C (p : ℚ) * q31 p F * G)) := by
    have hQdef : Q = PowerSeries.C ((b : ℚ)⁻¹) * (G * PowerSeries.invOfUnit F 1) := rfl
    have hfQ : q31 p Q = PowerSeries.C ((b : ℚ)⁻¹) * (q31 p G * q31 p (PowerSeries.invOfUnit F 1)) := by
      rw [hQdef, q36 p hp.pos, q35 p hp.pos, q36 p hp.pos]
    rw [show q83 = q31 p Q - PowerSeries.C (p : ℚ) * Q from rfl, hfQ, hQdef]
    calc PowerSeries.C ((b : ℚ)⁻¹) * (q31 p G * q31 p (PowerSeries.invOfUnit F 1)) -
          PowerSeries.C (p : ℚ) * (PowerSeries.C ((b : ℚ)⁻¹) * (G * PowerSeries.invOfUnit F 1))
        = PowerSeries.C ((b : ℚ)⁻¹) *
            ((F * PowerSeries.invOfUnit F 1) * (q31 p G * q31 p (PowerSeries.invOfUnit F 1)) -
             PowerSeries.C (p : ℚ) * ((q31 p F * q31 p (PowerSeries.invOfUnit F 1)) * (G * PowerSeries.invOfUnit F 1))) := by
          rw [hInvF, hInvF_frob, one_mul, one_mul]; ring
      _ = PowerSeries.C ((b : ℚ)⁻¹) *
            (PowerSeries.invOfUnit F 1 * q31 p (PowerSeries.invOfUnit F 1) *
              (F * q31 p G - PowerSeries.C (p : ℚ) * q31 p F * G)) := by ring
  have hInv_int : ∀ k, q0 p 0 (PowerSeries.coeff k (PowerSeries.invOfUnit F 1)) :=
    q53 hp hA0 (hA_int p hp)
  have hfInv_int : ∀ k, q0 p 0 (PowerSeries.coeff k (q31 p (PowerSeries.invOfUnit F 1))) := by
    intro k; rw [q32]; split_ifs
    · exact hInv_int (k / p)
    · exact q1 p 0 hp
  have hH1 : ∀ k, q0 p 1 (PowerSeries.coeff k q83) := by
    intro k
    rw [hH_eq, PowerSeries.coeff_C_mul]
    have h1 := q54 hp (q54 hp hInv_int hfInv_int) (hW p hp) k
    have h2 := q5 hp (q16 hp hb) h1
    refine q6 hp ?_ h2
    omega
  have hS_eq : q31 p (q38 Q) = (q38 Q) ^ p * q38 q83 := by
    rw [q45 p hp.pos hQ0, ← q44 hQ0 p,
        ← q43 (by rw [q42, hQ0, mul_zero]) hH0]
    congr 1
    have hCp : (p : PowerSeries ℚ) = PowerSeries.C (p : ℚ) := by simp
    rw [hCp]; simp [q83]
  have hS_int := q52 hp (q41 Q) (q41 q83)
    (q48 hp hH1) hS_eq m
  simpa [q38, OMA.S_oeis_a131657.expCoeff, Q] using hS_int

/-! ## Section 3: Basic properties of `q56 m = (7m)! / (m!)^7` -/

/-- `q56 m = (7m)! / (m!)^7` as q56 natural number. -/
def q56 (m : ℕ) : ℕ := (7 * m).factorial / (m.factorial ^ 7)

lemma q57 (m : ℕ) : m.factorial ^ 7 ∣ (7 * m).factorial := by
  have h : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hch : (k * m).factorial * m.factorial ∣ ((k + 1) * m).factorial := by
        have := 𝓰                                         (show k * m ≤ (k + 1) * m by nlinarith)
        have hsub : (k + 1) * m - k * m = m := by rw [add_mul, one_mul]; omega
        rwa [hsub] at this
      rw [pow_succ]
      exact dvd_trans (mul_dvd_mul_right ih m.factorial) hch
  exact h 7

lemma q58 (m : ℕ) : q56 m * m.factorial ^ 7 = (7 * m).factorial :=
  Nat.div_mul_cancel (q57 m)

lemma q59 (m : ℕ) : 0 < q56 m := by
  have h := q58 m
  have h1 : 0 < (7 * m).factorial := 𝔀                 _
  rcases 𝔦                  (q56 m) with h0 | hpos
  · rw [h0, zero_mul] at h; omega
  · exact hpos

lemma q60 (m : ℕ) : q56 m ≠ 0 := (q59 m).ne'

lemma q61 : q56 0 = 1 := by simp [q56]

lemma q62 (m : ℕ) :
    (q56 m : ℚ) = ((7 * m).factorial : ℚ) / ((m.factorial : ℚ) ^ 7) := by
  have h : (q56 m : ℚ) * ((m.factorial : ℚ) ^ 7) = ((7 * m).factorial : ℚ) := by
    exact_mod_cast q58 m
  have hne : (m.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                (𝒳                     m))
  exact eq_div_of_mul_eq hne h

/-- Legendre's formula for `q56 m`: `v_p(q56 m) = ∑_{e ∈ Ico 1 b} (⌊7m/p^e⌋ - 7⌊m/p^e⌋)`. -/
lemma q63 {p m b : ℕ} (hp : p.Prime) (hb : 7 * m < p ^ b) (hb1 : 1 ≤ b) :
    padicValNat p (q56 m) = ∑ e ∈ 𝒢          1 b, (7 * m / p ^ e - 7 * (m / p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : padicValNat p (q56 m) + 7 * padicValNat p m.factorial = padicValNat p (7 * m).factorial := by
    have h := congrArg (padicValNat p) (q58 m)
    rw [padicValNat.mul (q60 m) (pow_ne_zero 7 (𝒳                     m)),
        padicValNat.pow (a := m.factorial) 7] at h
    exact h
  have hlog7 : Nat.log p (7 * m) < b := by
    by_cases hm : m = 0
    · subst hm; simp; omega
    · exact 𝓈                    (by omega) hb
  have hlog1 : Nat.log p m < b := by
    by_cases hm : m = 0
    · subst hm; simp; omega
    · exact 𝓈                    hm (by omega)
  have hfac7 := padicValNat_factorial (p := p) (n := 7 * m) (b := b) hlog7
  have hfac1 := padicValNat_factorial (p := p) (n := m) (b := b) hlog1
  have hle : ∀ e ∈ 𝒢          1 b, 7 * (m / p ^ e) ≤ 7 * m / p ^ e := by
    intro e _
    exact (𝒷                     (pow_pos hp.pos e)).mpr (by
      calc 7 * (m / p ^ e) * p ^ e = 7 * (m / p ^ e * p ^ e) := by ring
        _ ≤ 7 * m := 𝒹                   7 (𝓵                   m (p ^ e)))
  have hsum : ∑ e ∈ 𝒢          1 b, (7 * m / p ^ e - 7 * (m / p ^ e)) +
      7 * ∑ e ∈ 𝒢          1 b, (m / p ^ e) =
      ∑ e ∈ 𝒢          1 b, (7 * m / p ^ e) := by
    rw [𝒻             , ← 𝓔                     ]
    refine 𝒯                rfl fun e he => Nat.sub_add_cancel (hle e he)
  omega

/-- `v_p(q56 (p * m)) = v_p(q56 m)`. -/
lemma q64 {p m : ℕ} (hp : p.Prime) :
    padicValNat p (q56 (p * m)) = padicValNat p (q56 m) := by
  set b := 7 * m + 1
  have hb : 7 * m < p ^ b := q46 hp
  have hb' : 7 * (p * m) < p ^ (b + 1) := by
    rw [pow_succ]
    calc 7 * (p * m) = 7 * m * p := by ring
      _ < p ^ b * p := Nat.mul_lt_mul_of_pos_right hb hp.pos
  rw [q63 hp hb' (by omega), q63 hp hb (by omega)]
  have hshift : 𝒢          1 (b + 1) = insert 1 ((𝒢          1 b).image (· + 1)) := by
    ext e
    simp only [𝒲             , 𝒵                , 𝔡               ]
    constructor
    · intro ⟨h1, h2⟩
      by_cases he : e = 1
      · left; exact he
      · right; refine ⟨e - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨x, ⟨hx1, hx2⟩, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
  rw [hshift, 𝒴                 (by simp), 𝔟                (by intro x _ y _ h; dsimp only at h; omega)]
  have h0 : 7 * (p * m) / p ^ 1 - 7 * (p * m / p ^ 1) = 0 := by
    rw [pow_one, mul_left_comm, 𝒥                       (7 * m) hp.pos,
        𝒥                       m hp.pos, 𝓮           ]
  rw [h0, zero_add]
  refine 𝒯                rfl fun e _ => ?_
  rw [pow_succ', mul_left_comm 7 p m, 𝔘                    (7 * m) (p ^ e) hp.pos,
      𝔘                    m (p ^ e) hp.pos]

lemma q65 {p m s : ℕ} (hp : p.Prime) :
    padicValNat p (q56 (m * p ^ s)) = padicValNat p (q56 m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (m * p ^ s) p, q64 hp, ih]

/-- `7! = 5040 ∣ q56 m` for all `m ≥ 1` (Krattenthaler–Rivoal Lemma 4). -/
lemma q66 {m : ℕ} (hm : 1 ≤ m) : 5040 ∣ q56 m := by
  have h : ∀ N : ℕ, N.factorial * m.factorial ^ N ∣ (N * m).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : (N * m).factorial * (m - 1).factorial ∣ (N * m + (m - 1)).factorial := by
        have := 𝓰                                         (show N * m ≤ N * m + (m - 1) by omega)
        have hsub : N * m + (m - 1) - N * m = m - 1 := by omega
        rwa [hsub] at this
      have h2 : (N + 1) * m * ((N * m).factorial * (m - 1).factorial) ∣
          (N + 1) * m * (N * m + (m - 1)).factorial :=
        mul_dvd_mul_left ((N + 1) * m) h1
      have hLHS : (N + 1) * m * ((N * m).factorial * (m - 1).factorial) =
          (N + 1) * (N * m).factorial * m.factorial := by
        have hmfac : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
        calc (N + 1) * m * ((N * m).factorial * (m - 1).factorial)
            = (N + 1) * (N * m).factorial * (m * (m - 1).factorial) := by ring
          _ = (N + 1) * (N * m).factorial * m.factorial := by rw [hmfac]
      have hRHS : (N + 1) * m * (N * m + (m - 1)).factorial = ((N + 1) * m).factorial := by
        have heq : N * m + (m - 1) + 1 = (N + 1) * m := by
          rw [add_mul, one_mul]; omega
        rw [← heq, 𝓏                 ]
      rw [hLHS, hRHS] at h2
      have h3 : (N + 1).factorial * m.factorial ^ (N + 1) ∣ (N + 1) * (N * m).factorial * m.factorial := by
        rw [𝓏                 , pow_succ]
        have := mul_dvd_mul_left (N + 1) (mul_dvd_mul_right ih m.factorial)
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      exact dvd_trans h3 h2
  have h7 := h 7
  have h5040 : (7 : ℕ).factorial = 5040 := by decide
  rw [h5040, ← q58 m] at h7
  exact (mul_dvd_mul_iff_right (pow_ne_zero 7 (𝒳                     m))).mp h7

lemma q67 {m : ℕ} (hm : 1 ≤ m) : 4 ≤ padicValNat 2 (q56 m) := by
  have : Fact (𝔃         2) := ⟨𝒶            ⟩
  exact (padicValNat_dvd_iff_le (q60 m)).mp (dvd_trans (by decide : 2 ^ 4 ∣ 5040) (q66 hm))

lemma q68 {m : ℕ} (hm : 1 ≤ m) : 2 ≤ padicValNat 3 (q56 m) := by
  have : Fact (𝔃         3) := ⟨𝒰              ⟩
  exact (padicValNat_dvd_iff_le (q60 m)).mp (dvd_trans (by decide : 3 ^ 2 ∣ 5040) (q66 hm))

/-! ## Section 4: `q69` and Dwork's congruence conditions for `q56 m` -/

/-- Product of all integers in `{1, ..., n}` not divisible by `p`. -/
def q69 (p n : ℕ) : ℕ :=
  ∏ k ∈ (𝒪          1 n).filter (fun k => ¬ p ∣ k), k

lemma q70 {p n : ℕ} (hp : p.Prime) : ¬ p ∣ q69 p n := by
  unfold q69
  intro hdvd
  have h1 : ∃ k ∈ (𝒪          1 n).filter (fun k => ¬ p ∣ k), p ∣ k :=
    hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
  rcases h1 with ⟨k, hk, hpk⟩
  exact (𝒬.mp                 hk).2 hpk

lemma q71 (p n : ℕ) : 0 < q69 p n := by
  unfold q69
  apply 𝕎              
  intro k hk
  exact (𝒩.mp              (𝒬.mp                 hk).1).1

lemma q72 (p n : ℕ) : q69 p n ≠ 0 := (q71 p n).ne'

lemma q73 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p * n).factorial = p ^ n * n.factorial * q69 p (p * n) := by
  induction n with
  | zero => simp [q69]
  | succ n ih =>
    have hsplit : (p * (n + 1)).factorial =
        (p * n).factorial * ∏ k ∈ 𝒪          (p * n + 1) (p * (n + 1)), k := by
      have h : ∀ m : ℕ, (p * n + m).factorial =
          (p * n).factorial * ∏ k ∈ 𝒪          (p * n + 1) (p * n + m), k := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : p * n + (m + 1) = (p * n + m) + 1 := by omega
          rw [h1, 𝓏                 , ihm]
          have hIcc : 𝒪          (p * n + 1) (p * n + m + 1) =
              insert (p * n + m + 1) (𝒪          (p * n + 1) (p * n + m)) := by
            ext x; simp only [𝒩             , 𝒵                ]; omega
          rw [hIcc, 𝓴                  (by simp only [𝒩             ]; omega)]
          ring
      simpa [mul_add] using h p
    have hmul_p : p * (n + 1) = p * n + p := by ring
    have hlast : 𝒪          (p * n + 1) (p * (n + 1)) =
        insert (p * (n + 1)) (𝒪          (p * n + 1) (p * n + (p - 1))) := by
      ext x; simp only [𝒩             , 𝒵                ]; have := hp.pos; omega
    have hnotmem : p * (n + 1) ∉ 𝒪          (p * n + 1) (p * n + (p - 1)) := by
      simp only [𝒩             ]; have := hp.pos; omega
    have hprod_pfree : q69 p (p * (n + 1)) =
        q69 p (p * n) * ∏ k ∈ 𝒪          (p * n + 1) (p * n + (p - 1)), k := by
      unfold q69
      have hunion : (𝒪          1 (p * (n + 1))).filter (fun k => ¬ p ∣ k) =
          (𝒪          1 (p * n)).filter (fun k => ¬ p ∣ k) ∪
          𝒪          (p * n + 1) (p * n + (p - 1)) := by
        ext x
        simp only [𝒬                , 𝒩             , 𝓊               ]
        constructor
        · intro ⟨⟨h1, h2⟩, hpx⟩
          by_cases hx : x ≤ p * n
          · left; exact ⟨⟨h1, hx⟩, hpx⟩
          · right
            have hne : x ≠ p * (n + 1) := by intro heq; exact hpx ⟨n + 1, heq⟩
            have := hp.pos; omega
        · rintro (⟨⟨h1, h2⟩, hpx⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, by omega⟩, hpx⟩
          · refine ⟨⟨by omega, by have := hp.pos; omega⟩, ?_⟩
            intro ⟨q, hq⟩
            have hq1 : n < q := by
              by_contra hle; push Not at hle
              have : p * q ≤ p * n := 𝒹                   p hle
              omega
            have hq2 : q < n + 1 := by
              by_contra hge; push Not at hge
              have : p * (n + 1) ≤ p * q := 𝒹                   p hge
              have := hp.pos; omega
            omega
      have hdisj : Disjoint ((𝒪          1 (p * n)).filter (fun k => ¬ p ∣ k))
          (𝒪          (p * n + 1) (p * n + (p - 1))) := by
        rw [𝓀                   ]
        intro x hx1 hx2
        have := (𝒩.mp              (𝒬.mp                 hx1).1).2
        have := (𝒩.mp              hx2).1
        omega
      rw [hunion, 𝔚                 hdisj]
    rw [hsplit, hlast, 𝓴                  hnotmem, ih, hprod_pfree, pow_succ, 𝓏                 ]
    ring

/-- Ratio `q56(p*k) / q56(k)` in terms of `q69`. -/
lemma q74 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (q56 (p * k) : ℚ) / (q56 k : ℚ) =
      (q69 p (7 * (p * k)) : ℚ) / ((q69 p (p * k) : ℚ) ^ 7) := by
  have h1 : (q56 (p * k) : ℚ) * ((p * k).factorial : ℚ) ^ 7 = ((7 * (p * k)).factorial : ℚ) := by
    exact_mod_cast q58 (p * k)
  have h2 : (q56 k : ℚ) * (k.factorial : ℚ) ^ 7 = ((7 * k).factorial : ℚ) := by
    exact_mod_cast q58 k
  have hf1 : ((p * k).factorial : ℚ) = (p : ℚ) ^ k * (k.factorial : ℚ) * (q69 p (p * k) : ℚ) := by
    exact_mod_cast q73 hp k
  have hf7 : ((7 * (p * k)).factorial : ℚ) =
      (p : ℚ) ^ (7 * k) * ((7 * k).factorial : ℚ) * (q69 p (7 * (p * k)) : ℚ) := by
    have hmul : 7 * (p * k) = p * (7 * k) := by ring
    rw [hmul]
    exact_mod_cast q73 hp (7 * k)
  have ha_ne : (q56 k : ℚ) ≠ 0 := 𝒦.mpr                (q60 k)
  have hpf_ne : (q69 p (p * k) : ℚ) ^ 7 ≠ 0 :=
    pow_ne_zero 7 (𝒦.mpr                (q72 p (p * k)))
  have hpk_ne : ((p * k).factorial : ℚ) ^ 7 ≠ 0 :=
    pow_ne_zero 7 (𝒦.mpr                (𝒳                     (p * k)))
  have h7k_ne : ((7 * k).factorial : ℚ) ≠ 0 := 𝒦.mpr                (𝒳                     (7 * k))
  have hk_ne : (k.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                (𝒳                     k))
  have hp_ne : (p : ℚ) ^ (7 * k) ≠ 0 := pow_ne_zero _ (𝒦.mpr                hp.ne_zero)
  rw [div_eq_div_iff ha_ne hpf_ne]
  have hcalc : (q56 (p * k) : ℚ) * (q69 p (p * k) : ℚ) ^ 7 * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) =
      (q69 p (7 * (p * k)) : ℚ) * (q56 k : ℚ) * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) := by
    calc (q56 (p * k) : ℚ) * (q69 p (p * k) : ℚ) ^ 7 * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7)
        = (q56 (p * k) : ℚ) * ((p : ℚ) ^ k * (k.factorial : ℚ) * (q69 p (p * k) : ℚ)) ^ 7 := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = (q56 (p * k) : ℚ) * ((p * k).factorial : ℚ) ^ 7 := by rw [← hf1]
      _ = ((7 * (p * k)).factorial : ℚ) := h1
      _ = (p : ℚ) ^ (7 * k) * ((7 * k).factorial : ℚ) * (q69 p (7 * (p * k)) : ℚ) := hf7
      _ = (p : ℚ) ^ (7 * k) * ((q56 k : ℚ) * (k.factorial : ℚ) ^ 7) * (q69 p (7 * (p * k)) : ℚ) := by
          rw [← h2]
      _ = (q69 p (7 * (p * k)) : ℚ) * (q56 k : ℚ) * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hp_ne hk_ne) hcalc

/-- Product of units in q56 full block of length `p^e` mod `p^e` is invariant under shifts. -/
lemma q75 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (N m : ℕ) :
    (q69 p (N + m * p ^ e) : ZMod (p ^ e)) =
      (q69 p N : ZMod (p ^ e)) * (q69 p (p ^ e) : ZMod (p ^ e)) ^ m := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : N + (m + 1) * p ^ e = (N + m * p ^ e) + p ^ e := by ring
    set M := N + m * p ^ e
    have hsplit : q69 p (M + p ^ e) =
        q69 p M * ∏ k ∈ (𝒪          (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k), k := by
      unfold q69
      have hunion : (𝒪          1 (M + p ^ e)).filter (fun k => ¬ p ∣ k) =
          (𝒪          1 M).filter (fun k => ¬ p ∣ k) ∪
          (𝒪          (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k) := by
        ext x; simp only [𝒬                , 𝒩             , 𝓊               ]; omega
      have hdisj : Disjoint ((𝒪          1 M).filter (fun k => ¬ p ∣ k))
          ((𝒪          (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k)) := by
        rw [𝓀                   ]
        intro x hx1 hx2
        have := (𝒩.mp              (𝒬.mp                 hx1).1).2
        have := (𝒩.mp              (𝒬.mp                 hx2).1).1
        omega
      rw [hunion, 𝔚                 hdisj]
    have hblock : ((∏ k ∈ (𝒪          (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k), k : ℕ) : ZMod (p ^ e)) =
        (q69 p (p ^ e) : ZMod (p ^ e)) := by
      unfold q69
      rw [𝓸            , 𝓸            ]
      refine 𝕐                (fun k : ℕ => k % p ^ e) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [𝒬                , 𝒩             ] at hk ⊢
        have hndvd : ¬ p ∣ k % p ^ e := fun h => hk.2 ((𝔯               hp_dvd_pe).mp h)
        have hpos : 0 < k % p ^ e := by
          rcases 𝔦                  (k % p ^ e) with h0 | hpos
          · rw [h0] at hndvd; exact absurd (dvd_zero p) hndvd
          · exact hpos
        exact ⟨⟨hpos, (𝓫          k hpe_pos).le⟩, hndvd⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [𝒱             , 𝒬                , 𝒩             ] at hk₁ hk₂
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiff : p ^ e ∣ k₂ - k₁ := (𝔥                  hlt.le).mp heq
          have := 𝓉             (by omega) hdiff; omega
        · have hdiff : p ^ e ∣ k₁ - k₂ := (𝔥                  hgt.le).mp heq.symm
          have := 𝓉             (by omega) hdiff; omega
      · intro q56 ha
        simp only [𝒱             , 𝒬                , 𝒩             ] at ha
        have ha_lt : q56 < p ^ e := by
          rcases lt_or_eq_of_le ha.1.2 with hlt | rfl
          · exact hlt
          · exact absurd hp_dvd_pe ha.2
        set r := (q56 + p ^ e - (M + 1) % p ^ e) % p ^ e
        have hr : r < p ^ e := 𝓫          _ hpe_pos
        have hmod_eq : (M + 1 + r) % p ^ e = q56 := by
          have h2 : (M + 1) % p ^ e < p ^ e := 𝓫          _ hpe_pos
          have h3 : (M + 1) % p ^ e + (q56 + p ^ e - (M + 1) % p ^ e) = q56 + p ^ e := by omega
          calc (M + 1 + r) % p ^ e
              = ((M + 1) % p ^ e + r % p ^ e) % p ^ e := 𝔸           _ _ _
            _ = ((M + 1) % p ^ e + (q56 + p ^ e - (M + 1) % p ^ e) % p ^ e) % p ^ e := by
                simp only [r, 𝔶          ]
            _ = (((M + 1) % p ^ e) % p ^ e + (q56 + p ^ e - (M + 1) % p ^ e) % p ^ e) % p ^ e := by
                rw [𝔶          ]
            _ = ((M + 1) % p ^ e + (q56 + p ^ e - (M + 1) % p ^ e)) % p ^ e := (𝔸           _ _ _).symm
            _ = (q56 + p ^ e) % p ^ e := by rw [h3]
            _ = q56 := by rw [Nat.add_mod_right, 𝔪                ha_lt]
        refine ⟨M + 1 + r, ?_, hmod_eq⟩
        simp only [𝒱             , 𝒬                , 𝒩             ]
        refine ⟨⟨𝔄                _ _, by omega⟩, ?_⟩
        intro hpk
        have : p ∣ (M + 1 + r) % p ^ e := (𝔯               hp_dvd_pe).mpr hpk
        rw [hmod_eq] at this
        exact ha.2 this
      · intro k _
        exact (𝕓                k (p ^ e)).symm
    rw [hadd, hsplit, 𝓿           , ih, hblock, pow_succ]
    ring

/-- Krattenthaler–Rivoal Lemma 9 (for `N = 7`):
    `q56(p*u + n*p^{s+1}) / q56(u + n*p^s) ≡ q56(p*u) / q56(u) (mod p^{s+1})`. -/
lemma q76 {p : ℕ} (hp : p.Prime) (u n s : ℕ) :
    q0 p (s + 1 : ℤ)
      ((q56 (p * u + n * p ^ (s + 1)) : ℚ) / (q56 (u + n * p ^ s) : ℚ) -
       (q56 (p * u) : ℚ) / (q56 u : ℚ)) := by
  have heq : p * u + n * p ^ (s + 1) = p * (u + n * p ^ s) := by rw [pow_succ']; ring
  rw [heq, q74 hp (u + n * p ^ s), q74 hp u]
  set N1 := q69 p (7 * (p * (u + n * p ^ s)))
  set D1 := q69 p (p * (u + n * p ^ s))
  set N2 := q69 p (7 * (p * u))
  set D2 := q69 p (p * u)
  have hD1_ne : D1 ≠ 0 := q72 _ _
  have hD2_ne : D2 ≠ 0 := q72 _ _
  have hD1_ndvd : ¬ p ∣ D1 := q70 hp
  have hD2_ndvd : ¬ p ∣ D2 := q70 hp
  have hdiff : (N1 : ℚ) / (D1 : ℚ) ^ 7 - (N2 : ℚ) / (D2 : ℚ) ^ 7 =
      (((N1 * D2 ^ 7 : ℕ) : ℚ) - ((N2 * D1 ^ 7 : ℕ) : ℚ)) / ((D1 ^ 7 * D2 ^ 7 : ℕ) : ℚ) := by
    have hd1 : (D1 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                hD1_ne)
    have hd2 : (D2 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                hD2_ne)
    push_cast
    field_simp [hd1, hd2]
  rw [hdiff]
  apply q13 hp
  · -- Show p^(s+1) ∣ (N1 * D2^7 : ℤ) - (N2 * D1^7 : ℤ)
    have hmod : ((N1 * D2 ^ 7 : ℕ) : ZMod (p ^ (s + 1))) = ((N2 * D1 ^ 7 : ℕ) : ZMod (p ^ (s + 1))) := by
      have hN1 : (N1 : ZMod (p ^ (s + 1))) =
          (N2 : ZMod (p ^ (s + 1))) * (q69 p (p ^ (s + 1)) : ZMod (p ^ (s + 1))) ^ (7 * n) := by
        have h1 : 7 * (p * (u + n * p ^ s)) = 7 * (p * u) + (7 * n) * p ^ (s + 1) := by
          rw [pow_succ']; ring
        simp only [N1, N2, h1]
        exact q75 hp (𝓬            s) (7 * (p * u)) (7 * n)
      have hD1 : (D1 : ZMod (p ^ (s + 1))) =
          (D2 : ZMod (p ^ (s + 1))) * (q69 p (p ^ (s + 1)) : ZMod (p ^ (s + 1))) ^ n := by
        have h1 : p * (u + n * p ^ s) = p * u + n * p ^ (s + 1) := by rw [pow_succ']; ring
        simp only [D1, D2, h1]
        exact q75 hp (𝓬            s) (p * u) n
      push_cast
      rw [hN1, hD1, mul_pow, ← pow_mul, mul_comm n 7]
      ring
    set z : ℤ := ((N1 * D2 ^ 7 : ℕ) : ℤ) - ((N2 * D1 ^ 7 : ℕ) : ℤ)
    have hsub0 : (z : ZMod (p ^ (s + 1))) = 0 := by
      simp only [z, 𝔵           , 𝔬               , hmod, sub_self]
    have hdvd : ((p : ℤ) ^ (s + 1)) ∣ z := by
      have := (𝓖                                 z (p ^ (s + 1))).mp hsub0
      simpa using this
    simpa [𝔒           , 𝔑           ] using q18 hp hdvd
  · exact mul_ne_zero (pow_ne_zero 7 hD1_ne) (pow_ne_zero 7 hD2_ne)
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hD1_ndvd (hp.dvd_of_dvd_pow h)
    · exact hD2_ndvd (hp.dvd_of_dvd_pow h)

/-- Helper: `(q56 (v + N) : ℚ) / (q56 N : ℚ)` as q56 ratio of falling factorials. -/
lemma q77 (v N : ℕ) :
    (q56 (v + N) : ℚ) / (q56 N : ℚ) =
      (∏ i ∈ 𝒪          1 (7 * v), ((7 * N + i : ℕ) : ℚ)) /
      (∏ i ∈ 𝒪          1 v, ((N + i : ℕ) : ℚ)) ^ 7 := by
  have hfac_shift : ∀ (A B : ℕ), ((A + B).factorial : ℚ) =
      (A.factorial : ℚ) * ∏ i ∈ 𝒪          1 B, ((A + i : ℕ) : ℚ) := by
    intro A B
    induction B with
    | zero => simp
    | succ B ih =>
      have hIcc : 𝒪          1 (B + 1) = insert (B + 1) (𝒪          1 B) := by
        ext x; simp only [𝒩             , 𝒵                ]; omega
      rw [← add_assoc, 𝓏                 , 𝓿           , ih, hIcc,
          𝓴                  (by simp only [𝒩             ]; omega)]
      push_cast; ring
  have hnum : ((7 * (v + N)).factorial : ℚ) =
      ((7 * N).factorial : ℚ) * ∏ i ∈ 𝒪          1 (7 * v), ((7 * N + i : ℕ) : ℚ) := by
    have : 7 * (v + N) = 7 * N + 7 * v := by ring
    rw [this]; exact hfac_shift (7 * N) (7 * v)
  have hden : ((v + N).factorial : ℚ) =
      (N.factorial : ℚ) * ∏ i ∈ 𝒪          1 v, ((N + i : ℕ) : ℚ) := by
    rw [add_comm]; exact hfac_shift N v
  rw [q62 (v + N), q62 N, hnum, hden, mul_pow]
  have h7N : ((7 * N).factorial : ℚ) ≠ 0 := 𝒦.mpr                (𝒳                     _)
  have hN : (N.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                (𝒳                     _))
  have hpv : (∏ i ∈ 𝒪          1 v, ((N + i : ℕ) : ℚ)) ^ 7 ≠ 0 := by
    apply pow_ne_zero 7
    rw [𝕏                      ]
    intro i hi
    have := (𝒩.mp              hi).1
    exact 𝒦.mpr                (by omega)
  field_simp [h7N, hN, hpv]

/-- Krattenthaler–Rivoal Lemma 7 (for `N = 7`):
    for `v < p`, `q56(v + p*u + n*p^{s+1}) / q56(p*u + n*p^{s+1}) ≡ q56(v + p*u) / q56(p*u) (mod p^{s+1})`. -/
lemma q78 {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : v < p) (u n s : ℕ) :
    q0 p (s + 1 : ℤ)
      ((q56 (v + p * u + n * p ^ (s + 1)) : ℚ) / (q56 (p * u + n * p ^ (s + 1)) : ℚ) -
       (q56 (v + p * u) : ℚ) / (q56 (p * u) : ℚ)) := by
  have heq : v + p * u + n * p ^ (s + 1) = v + (p * u + n * p ^ (s + 1)) := by ring
  rw [heq, q77 v (p * u + n * p ^ (s + 1)), q77 v (p * u)]
  set N1 := ∏ i ∈ 𝒪          1 (7 * v), (7 * (p * u + n * p ^ (s + 1)) + i)
  set D1 := ∏ i ∈ 𝒪          1 v, (p * u + n * p ^ (s + 1) + i)
  set N2 := ∏ i ∈ 𝒪          1 (7 * v), (7 * (p * u) + i)
  set D2 := ∏ i ∈ 𝒪          1 v, (p * u + i)
  have hD_ndvd : ∀ (M : ℕ), ¬ p ∣ ∏ i ∈ 𝒪          1 v, (p * M + i) := by
    intro M hdvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨i, hi, hpi⟩
    have hi1 : 1 ≤ i := (𝒩.mp              hi).1
    have hi2 : i ≤ v := (𝒩.mp              hi).2
    have hpi' : p ∣ i := (𝓧                 ⟨M, rfl⟩).mp hpi
    have := 𝓉             (by omega) hpi'
    omega
  have hD1_ndvd : ¬ p ∣ D1 := by
    have : D1 = ∏ i ∈ 𝒪          1 v, (p * (u + n * p ^ s) + i) := by
      refine 𝓺                 rfl fun i _ => by rw [pow_succ']; ring
    rw [this]; exact hD_ndvd _
  have hD2_ndvd : ¬ p ∣ D2 := hD_ndvd u
  have hD1_ne : D1 ≠ 0 := by intro h; rw [h] at hD1_ndvd; exact hD1_ndvd (dvd_zero p)
  have hD2_ne : D2 ≠ 0 := by intro h; rw [h] at hD2_ndvd; exact hD2_ndvd (dvd_zero p)
  have hcast : (∏ i ∈ 𝒪          1 (7 * v), ((7 * (p * u + n * p ^ (s + 1)) + i : ℕ) : ℚ)) /
        (∏ i ∈ 𝒪          1 v, ((p * u + n * p ^ (s + 1) + i : ℕ) : ℚ)) ^ 7 -
      (∏ i ∈ 𝒪          1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ)) /
        (∏ i ∈ 𝒪          1 v, ((p * u + i : ℕ) : ℚ)) ^ 7 =
      (((N1 * D2 ^ 7 : ℕ) : ℚ) - ((N2 * D1 ^ 7 : ℕ) : ℚ)) / ((D1 ^ 7 * D2 ^ 7 : ℕ) : ℚ) := by
    have h1 : (N1 : ℚ) = ∏ i ∈ 𝒪          1 (7 * v), ((7 * (p * u + n * p ^ (s + 1)) + i : ℕ) : ℚ) := by
      simp [N1]
    have h2 : (D1 : ℚ) = ∏ i ∈ 𝒪          1 v, ((p * u + n * p ^ (s + 1) + i : ℕ) : ℚ) := by
      simp [D1]
    have h3 : (N2 : ℚ) = ∏ i ∈ 𝒪          1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ) := by
      simp [N2]
    have h4 : (D2 : ℚ) = ∏ i ∈ 𝒪          1 v, ((p * u + i : ℕ) : ℚ) := by
      simp [D2]
    rw [← h1, ← h2, ← h3, ← h4]
    have hd1 : (D1 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                hD1_ne)
    have hd2 : (D2 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (𝒦.mpr                hD2_ne)
    push_cast; field_simp [hd1, hd2]
  rw [hcast]
  apply q13 hp
  · have hN_mod : (N1 : ZMod (p ^ (s + 1))) = (N2 : ZMod (p ^ (s + 1))) := by
      simp only [N1, N2, 𝓸            ]
      refine 𝓺                 rfl fun i _ => ?_
      have h1 : 7 * (p * u + n * p ^ (s + 1)) + i = (7 * (p * u) + i) + 7 * n * p ^ (s + 1) := by ring
      rw [h1]; push_cast
      have hz : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (s + 1))) = 0 := 𝔣                 _
      push_cast at hz; rw [hz]; ring
    have hD_mod : (D1 : ZMod (p ^ (s + 1))) = (D2 : ZMod (p ^ (s + 1))) := by
      simp only [D1, D2, 𝓸            ]
      refine 𝓺                 rfl fun i _ => ?_
      have h1 : p * u + n * p ^ (s + 1) + i = (p * u + i) + n * p ^ (s + 1) := by ring
      rw [h1]; push_cast
      have hz : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (s + 1))) = 0 := 𝔣                 _
      push_cast at hz; rw [hz]; ring
    set z : ℤ := ((N1 * D2 ^ 7 : ℕ) : ℤ) - ((N2 * D1 ^ 7 : ℕ) : ℤ)
    have hsub0 : (z : ZMod (p ^ (s + 1))) = 0 := by
      simp only [z, 𝔵           , 𝔬               ]
      push_cast
      rw [hN_mod, hD_mod, sub_self]
    have hdvd : ((p : ℤ) ^ (s + 1)) ∣ z := by
      have := (𝓖                                 z (p ^ (s + 1))).mp hsub0
      simpa using this
    simpa [𝔒           , 𝔑           ] using q18 hp hdvd
  · exact mul_ne_zero (pow_ne_zero 7 hD1_ne) (pow_ne_zero 7 hD2_ne)
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hD1_ndvd (hp.dvd_of_dvd_pow h)
    · exact hD2_ndvd (hp.dvd_of_dvd_pow h)

/-- Also `q56(v + p*u) / q56(p*u) ∈ ℤ_{(p)}` for `v < p`. -/
lemma q79 {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : v < p) (u : ℕ) :
    q0 p 0 ((q56 (v + p * u) : ℚ) / (q56 (p * u) : ℚ)) := by
  rw [q77 v (p * u)]
  set N := ∏ i ∈ 𝒪          1 (7 * v), (7 * (p * u) + i)
  set D := ∏ i ∈ 𝒪          1 v, (p * u + i)
  have hD_ndvd : ¬ p ∣ D := by
    intro hdvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨i, hi, hpi⟩
    have hi1 : 1 ≤ i := (𝒩.mp              hi).1
    have hi2 : i ≤ v := (𝒩.mp              hi).2
    have hpi' : p ∣ i := (𝓧                 ⟨u, rfl⟩).mp hpi
    have := 𝓉             (by omega) hpi'
    omega
  have hD_ne : D ≠ 0 := by intro h; rw [h] at hD_ndvd; exact hD_ndvd (dvd_zero p)
  have h1 : (∏ i ∈ 𝒪          1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ)) /
      (∏ i ∈ 𝒪          1 v, ((p * u + i : ℕ) : ℚ)) ^ 7 = (N : ℚ) / ((D ^ 7 : ℕ) : ℚ) := by
    simp [N, D]
  rw [h1]
  exact q13 hp (q9 p hp N) (pow_ne_zero 7 hD_ne)
    (fun h => hD_ndvd (hp.dvd_of_dvd_pow h))

/-- Krattenthaler–Rivoal Lemma 10: for `u < p^s`, `v_p(q56(u)) + v_p(q56(n)) ≤ v_p(q56(u + n*p^s))`. -/
lemma q80 {p s u n : ℕ} (hp : p.Prime) (hu : u < p ^ s) :
    padicValNat p (q56 u) + padicValNat p (q56 n) ≤ padicValNat p (q56 (u + n * p ^ s)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Identity: q56(u + n*p^s) * C(u + n*p^s, u)^7 = C(7*(u + n*p^s), 7*u) * q56(u) * q56(n*p^s)
  have hchoose_pos : 0 < (u + n * p ^ s).choose u := 𝔳              (by omega)
  have hchoose7_pos : 0 < (7 * (u + n * p ^ s)).choose (7 * u) := 𝔳              (by omega)
  have hid : q56 (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 =
      (7 * (u + n * p ^ s)).choose (7 * u) * q56 u * q56 (n * p ^ s) := by
    have hmul : q56 (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 *
        (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) =
        (7 * (u + n * p ^ s)).choose (7 * u) * q56 u * q56 (n * p ^ s) *
        (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) := by
      have hc1 : (u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial =
          (u + n * p ^ s).factorial := by
        simpa [𝓪                      ] using 𝓃                                      (show u ≤ u + n * p ^ s by omega)
      have hc7 : (7 * (u + n * p ^ s)).choose (7 * u) * (7 * u).factorial * (7 * (n * p ^ s)).factorial =
          (7 * (u + n * p ^ s)).factorial := by
        have hsub : 7 * (u + n * p ^ s) - 7 * u = 7 * (n * p ^ s) := by omega
        simpa [hsub] using 𝓃                                      (show 7 * u ≤ 7 * (u + n * p ^ s) by omega)
      calc q56 (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 * (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7)
          = q56 (u + n * p ^ s) * ((u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial) ^ 7 := by ring
        _ = q56 (u + n * p ^ s) * (u + n * p ^ s).factorial ^ 7 := by rw [hc1]
        _ = (7 * (u + n * p ^ s)).factorial := q58 _
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * (7 * u).factorial * (7 * (n * p ^ s)).factorial := hc7.symm
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * (q56 u * u.factorial ^ 7) *
            (q56 (n * p ^ s) * (n * p ^ s).factorial ^ 7) := by rw [← q58 u, ← q58 (n * p ^ s)]
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * q56 u * q56 (n * p ^ s) *
            (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (mul_pos (pow_pos (𝔀                 u) 7) (pow_pos (𝔀                 (n * p ^ s)) 7)) hmul
  -- Show padicValNat p ((u + n * p^s).choose u) = 0
  have hval_c : padicValNat p ((u + n * p ^ s).choose u) = 0 := by
    have hc1 : (u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial =
        (u + n * p ^ s).factorial := by
      simpa [𝓪                      ] using 𝓃                                      (show u ≤ u + n * p ^ s by omega)
    have h1 := congrArg (padicValNat p) hc1
    rw [padicValNat.mul (mul_ne_zero hchoose_pos.ne' (𝒳                     u)) (𝒳                     _),
        padicValNat.mul hchoose_pos.ne' (𝒳                     u)] at h1
    set b := u + n * p ^ s + 1
    have hlt : u + n * p ^ s < p ^ b := q46 hp
    have hlog1 : Nat.log p (u + n * p ^ s) < b := by
      by_cases h0 : u + n * p ^ s = 0
      · rw [h0]; simp; omega
      · exact 𝓈                    h0 hlt
    have hlog2 : Nat.log p u < b := by
      by_cases h0 : u = 0
      · rw [h0]; simp; omega
      · exact 𝓈                    h0 (by omega)
    have hlog3 : Nat.log p (n * p ^ s) < b := by
      by_cases h0 : n * p ^ s = 0
      · rw [h0]; simp; omega
      · exact 𝓈                    h0 (by omega)
    rw [padicValNat_factorial hlog1, padicValNat_factorial hlog2, padicValNat_factorial hlog3] at h1
    have hsum_eq : ∑ i ∈ 𝒢          1 b, (u + n * p ^ s) / p ^ i =
        ∑ i ∈ 𝒢          1 b, u / p ^ i + ∑ i ∈ 𝒢          1 b, (n * p ^ s) / p ^ i := by
      rw [← 𝓔                     ]
      refine 𝒯                rfl fun i _ => ?_
      by_cases his : i ≤ s
      · have hdvd : p ^ i ∣ n * p ^ s := dvd_mul_of_dvd_right (pow_dvd_pow p his) n
        exact Nat.add_div_of_dvd_left hdvd
      · have hsi : s < i := by omega
        have hlt_u : u < p ^ i := lt_of_lt_of_le hu (𝓳                    hp.pos hsi.le)
        rw [𝓋                hlt_u, zero_add]
        have hpe : p ^ i = p ^ s * p ^ (i - s) := by rw [← pow_add, 𝔁                 hsi.le]
        rw [hpe, ← 𝓆                     , ← 𝓆                     ,
            Nat.add_mul_div_right _ _ (pow_pos hp.pos s), 𝓋                hu, zero_add,
            𝔤                  _ (pow_pos hp.pos s)]
    omega
  have hval := congrArg (padicValNat p) hid
  rw [padicValNat.mul (q60 _) (pow_ne_zero 7 hchoose_pos.ne'),
      padicValNat.pow (a := (u + n * p ^ s).choose u) 7, hval_c, mul_zero, add_zero,
      padicValNat.mul (mul_ne_zero hchoose7_pos.ne' (q60 u)) (q60 _),
      padicValNat.mul hchoose7_pos.ne' (q60 u), q65 hp] at hval
  omega

/-- Dwork's Condition (iii) for `q56 m` (Krattenthaler–Rivoal Section 8, p. 24–25):
    `q56(v + p*u + n*p^{s+1}) / q56(v + p*u) - q56(u + n*p^s) / q56(u) ∈ p^{s+1} * (q56(n) / q56(v + p*u)) * ℤ_{(p)}`. -/
lemma q81 {p : ℕ} (hp : p.Prime) {v u s : ℕ} (hv : v < p) (hu : u < p ^ s) (n : ℕ) :
    q0 p ((s + 1 : ℤ) + (padicValNat p (q56 n) : ℤ) - (padicValNat p (q56 (v + p * u)) : ℤ))
      ((q56 (v + p * u + n * p ^ (s + 1)) : ℚ) / (q56 (v + p * u) : ℚ) -
       (q56 (u + n * p ^ s) : ℚ) / (q56 u : ℚ)) := by
  set a1 := (q56 (v + p * u + n * p ^ (s + 1)) : ℚ)
  set a2 := (q56 (p * u + n * p ^ (s + 1)) : ℚ)
  set a3 := (q56 (u + n * p ^ s) : ℚ)
  set b1 := (q56 (v + p * u) : ℚ)
  set b2 := (q56 (p * u) : ℚ)
  set b3 := (q56 u : ℚ)
  have ha2 : a2 ≠ 0 := 𝒦.mpr                (q60 _)
  have ha3 : a3 ≠ 0 := 𝒦.mpr                (q60 _)
  have hb1 : b1 ≠ 0 := 𝒦.mpr                (q60 _)
  have hb2 : b2 ≠ 0 := 𝒦.mpr                (q60 _)
  have hb3 : b3 ≠ 0 := 𝒦.mpr                (q60 _)
  -- Exact algebraic identity:
  -- a1/b1 - a3/b3 = (a3/b1) * [ (a1/a2 - b1/b2) * (a2/a3) + (b1/b2) * (a2/a3 - b2/b3) ]
  have hid : a1 / b1 - a3 / b3 =
      (a3 / b1) * ((a1 / a2 - b1 / b2) * (a2 / a3) + (b1 / b2) * (a2 / a3 - b2 / b3)) := by
    field_simp [ha2, ha3, hb1, hb2, hb3]; ring
  rw [hid]
  have hE1 : q0 p (s + 1 : ℤ) (a1 / a2 - b1 / b2) := q78 hp hv u n s
  have hE2 : q0 p (s + 1 : ℤ) (a2 / a3 - b2 / b3) := q76 hp u n s
  have hb1b2 : q0 p 0 (b1 / b2) := q79 hp hv u
  have ha2a3 : q0 p 0 (a2 / a3) := by
    have h1 : p * u + n * p ^ (s + 1) = p * (u + n * p ^ s) := by rw [pow_succ']; ring
    have hv_eq : padicValNat p (q56 (p * u + n * p ^ (s + 1))) = padicValNat p (q56 (u + n * p ^ s)) := by
      rw [h1, q64 hp]
    have h2 := q17 hp (q60 (u + n * p ^ s))
      (q15 hp (n := q56 (p * u + n * p ^ (s + 1))))
    exact q6 hp (by omega) h2
  have hbracket : q0 p (s + 1 : ℤ)
      ((a1 / a2 - b1 / b2) * (a2 / a3) + (b1 / b2) * (a2 / a3 - b2 / b3)) := by
    apply q3 hp
    · simpa using q5 hp hE1 ha2a3
    · simpa using q5 hp hb1b2 hE2
  have ha3b1 : q0 p ((padicValNat p (q56 n) : ℤ) - (padicValNat p (q56 (v + p * u)) : ℤ)) (a3 / b1) := by
    have hv_le : padicValNat p (q56 n) ≤ padicValNat p (q56 (u + n * p ^ s)) := by
      have := q80 hp hu (n := n); omega
    have h2 := q17 hp (q60 (v + p * u))
      (q15 hp (n := q56 (u + n * p ^ s)))
    exact q6 hp (by omega) h2
  have hprod := q5 hp ha3b1 hbracket
  exact q6 hp (by omega) hprod

/-! ## Section 5: Dwork's Formal Congruences Theorem (1-variable) -/

/-- `q82 p v k K = q56(v + p*(K - k)) * q56(k) - q56(v + p*k) * q56(K - k)` for `0 ≤ K` and `k ≤ K`, else `0`. -/
def q82 (p v : ℕ) (k : ℕ) (K : ℤ) : ℚ :=
  if _h : 0 ≤ K ∧ (k : ℤ) ≤ K then
    (q56 (v + p * (K.toNat - k)) : ℚ) * (q56 k : ℚ) -
    (q56 (v + p * k) : ℚ) * (q56 (K.toNat - k) : ℚ)
  else 0

/-- Block sum `q83 p v m K s = ∑_{k ∈ [m*p^s, (m+1)*p^s)} q82 p v k K`. -/
def q83 (p v : ℕ) (m : ℕ) (K : ℤ) (s : ℕ) : ℚ :=
  ∑ k ∈ 𝒢          (m * p ^ s) ((m + 1) * p ^ s), q82 p v k K

lemma q84 (p v k : ℕ) {K : ℤ} (hK : K < 0) : q82 p v k K = 0 := by
  unfold q82; rw [dif_neg (by omega)]

lemma q85 (p v k : ℕ) {K : ℤ} (hK : K < k) : q82 p v k K = 0 := by
  unfold q82; rw [dif_neg (by omega)]

lemma q86 (p v : ℕ) {K : ℕ} {k : ℕ} (hk : k ≤ K) :
    q82 p v (K - k) (K : ℤ) = -q82 p v k (K : ℤ) := by
  unfold q82
  rw [dif_pos ⟨𝓢                  K, by omega⟩, dif_pos ⟨𝓢                  K, by omega⟩]
  simp only [𝔨                , 𝓩                hk]
  ring

lemma q87 (p v m : ℕ) {K : ℤ} (hK : K < 0) (s : ℕ) : q83 p v m K s = 0 := by
  unfold q83
  apply 𝒸                 
  intro k _; exact q84 p v k hK

lemma q88 (p v m : ℕ) (K : ℤ) : q83 p v m K 0 = q82 p v m K := by
  unfold q83
  simp only [pow_zero, mul_one]
  have : 𝒢          m (m + 1) = {m} := by ext x; simp only [𝒲             , 𝔏                   ]; omega
  rw [this, 𝔍                   ]

lemma q89 (p v s : ℕ) (_hp : 0 < p) {K : ℕ} {M : ℕ} (hM : K < M * p ^ s) :
    ∑ m ∈ 𝒜            M, q83 p v m (K : ℤ) s = 0 := by
  unfold q83
  have hpart : ∑ m ∈ 𝒜            M, ∑ k ∈ 𝒢          (m * p ^ s) ((m + 1) * p ^ s), q82 p v k (K : ℤ) =
      ∑ k ∈ 𝒜            (M * p ^ s), q82 p v k (K : ℤ) := by
    clear hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [𝓌                    , ih]
      have hunion : 𝒜            ((M + 1) * p ^ s) =
          𝒜            (M * p ^ s) ∪ 𝒢          (M * p ^ s) ((M + 1) * p ^ s) := by
        have hle : M * p ^ s ≤ (M + 1) * p ^ s := 𝓂                    _ (𝓐           M)
        ext x; simp only [𝒞               , 𝓊               , 𝒲             ]; omega
      have hdisj : Disjoint (𝒜            (M * p ^ s)) (𝒢          (M * p ^ s) ((M + 1) * p ^ s)) := by
        rw [𝓀                   ]; intro x hx1 hx2
        rw [𝒞               ] at hx1; rw [𝒲             ] at hx2; omega
      rw [hunion, 𝓘                hdisj]
  rw [hpart]
  have hcut : ∑ k ∈ 𝒜            (M * p ^ s), q82 p v k (K : ℤ) =
      ∑ k ∈ 𝒜            (K + 1), q82 p v k (K : ℤ) := by
    symm
    refine 𝓣                 (𝓥                 (by omega)) fun k hk hkn => ?_
    simp only [𝒞               ] at hk hkn
    exact q85 p v k (by omega)
  rw [hcut]
  have hrev : ∑ k ∈ 𝒜            (K + 1), q82 p v k (K : ℤ) =
      ∑ k ∈ 𝒜            (K + 1), q82 p v (K - k) (K : ℤ) := by
    refine 𝒽               (fun k => K - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [𝒞               ] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [𝒱             , 𝒞               ] at hk₁ hk₂
      dsimp only at heq; omega
    · intro k hk
      simp only [𝒱             , 𝒞               ] at hk
      refine ⟨K - k, by simp only [𝒱             , 𝒞               ]; omega, by dsimp only; omega⟩
    · intro k hk
      simp only [𝒞               ] at hk
      congr 1; omega
  have hneg : ∑ k ∈ 𝒜            (K + 1), q82 p v (K - k) (K : ℤ) =
      -(∑ k ∈ 𝒜            (K + 1), q82 p v k (K : ℤ)) := by
    rw [← 𝕃                     ]
    refine 𝒯                rfl fun k hk => ?_
    exact q86 p v (𝓇.mp               (𝒞.mp                hk))
  linarith

lemma q90 (p v u : ℕ) (K : ℤ) (t : ℕ) :
    q83 p v u K (t + 1) = ∑ i ∈ 𝒜            p, q83 p v (i + p * u) K t := by
  unfold q83
  have hgen : ∀ r : ℕ,
      ∑ i ∈ 𝒜            r, ∑ k ∈ 𝒢          ((i + p * u) * p ^ t) ((i + p * u + 1) * p ^ t), q82 p v k K =
      ∑ k ∈ 𝒢          (u * p ^ (t + 1)) ((u * p + r) * p ^ t), q82 p v k K := by
    intro r
    induction r with
    | zero =>
      simp only [𝕌                , 𝓙               , add_zero]
      have : u * p ^ (t + 1) = u * p * p ^ t := by rw [pow_succ']; ring
      rw [this, 𝔧              , 𝓙               ]
    | succ r ih =>
      rw [𝓌                    , ih]
      have heq1 : (r + p * u) * p ^ t = (u * p + r) * p ^ t := by ring
      have heq2 : (r + p * u + 1) * p ^ t = (u * p + (r + 1)) * p ^ t := by ring
      rw [heq1, heq2]
      have hunion : 𝒢          (u * p ^ (t + 1)) ((u * p + (r + 1)) * p ^ t) =
          𝒢          (u * p ^ (t + 1)) ((u * p + r) * p ^ t) ∪
          𝒢          ((u * p + r) * p ^ t) ((u * p + (r + 1)) * p ^ t) := by
        ext x; simp only [𝒲             , 𝓊               ]
        have h1 : u * p ^ (t + 1) ≤ (u * p + r) * p ^ t := by
          have : u * p ^ (t + 1) = (u * p) * p ^ t := by rw [pow_succ']; ring
          rw [this]; exact 𝓂                    _ (𝔄                _ _)
        have h2 : (u * p + r) * p ^ t ≤ (u * p + (r + 1)) * p ^ t :=
          𝓂                    _ (𝓐           _)
        omega
      have hdisj : Disjoint (𝒢          (u * p ^ (t + 1)) ((u * p + r) * p ^ t))
          (𝒢          ((u * p + r) * p ^ t) ((u * p + (r + 1)) * p ^ t)) := by
        rw [𝓀                   ]; intro x hx1 hx2
        rw [𝒲             ] at hx1 hx2; omega
      rw [hunion, 𝓘                hdisj]
  rw [hgen p]
  congr 1
  have : (u * p + p) * p ^ t = (u + 1) * p ^ (t + 1) := by rw [pow_succ']; ring
  rw [this]

/-- Assertion A1 (Section 7 of Krattenthaler–Rivoal): `q82 p v k K ∈ p * q56(k) * ℤ_{(p)}`. -/
lemma q91 {p v : ℕ} (hp : p.Prime) (hv : v < p) (k : ℕ) (K : ℤ) :
    q0 p (1 + (padicValNat p (q56 k) : ℤ)) (q82 p v k K) := by
  unfold q82
  split_ifs with h
  · set j := K.toNat - k
    have h1 := q81 hp hv (show 0 < p ^ 0 by simp) k
    have h2 := q81 hp hv (show 0 < p ^ 0 by simp) j
    simp only [pow_zero, mul_zero, add_zero, pow_one, mul_one, q61, 𝔑           , div_one,
               zero_add] at h1 h2
    have hav : (q56 v : ℚ) ≠ 0 := 𝒦.mpr                (q60 v)
    have hid : (q56 (v + p * j) : ℚ) * (q56 k : ℚ) - (q56 (v + p * k) : ℚ) * (q56 j : ℚ) =
        (q56 k : ℚ) * (q56 v : ℚ) * ((q56 (v + p * j) : ℚ) / (q56 v : ℚ) - (q56 j : ℚ)) -
        (q56 j : ℚ) * (q56 v : ℚ) * ((q56 (v + p * k) : ℚ) / (q56 v : ℚ) - (q56 k : ℚ)) := by
      field_simp [hav]; ring
    rw [hid]
    apply q4 hp
    · rw [mul_comm j p] at h2
      have ht := q5 hp (q5 hp (q15 hp (n := q56 k)) (q15 hp (n := q56 v))) h2
      have hle : (1 : ℤ) + (padicValNat p (q56 k) : ℤ) ≤
          (padicValNat p (q56 k) : ℤ) + (padicValNat p (q56 v) : ℤ) +
          ((0 : ℕ) + 1 + (padicValNat p (q56 j) : ℤ) - (padicValNat p (q56 v) : ℤ)) := by omega
      exact q6 hp hle ht
    · rw [mul_comm k p] at h1
      have ht := q5 hp (q5 hp (q15 hp (n := q56 j)) (q15 hp (n := q56 v))) h1
      have hle : (1 : ℤ) + (padicValNat p (q56 k) : ℤ) ≤
          (padicValNat p (q56 j) : ℤ) + (padicValNat p (q56 v) : ℤ) +
          ((0 : ℕ) + 1 + (padicValNat p (q56 k) : ℤ) - (padicValNat p (q56 v) : ℤ)) := by omega
      exact q6 hp hle ht
  · exact q1 p _ hp

/-- Assertion A2 (Section 7 of Krattenthaler–Rivoal):
    `q82(k + m*p^s, K + m*p^s) - (q56(k + m*p^s)/q56(k)) * q82(k, K) ∈ p^{s+1} * q56(m) * ℤ_{(p)}`. -/
lemma q92 {p v s : ℕ} (hp : p.Prime) (hv : v < p) {k : ℕ} (hk : k < p ^ s) (m : ℕ) (K : ℤ) :
    q0 p ((s + 1 : ℤ) + (padicValNat p (q56 m) : ℤ))
      (q82 p v (k + m * p ^ s) (K + (m * p ^ s : ℕ)) -
       (q56 (k + m * p ^ s) : ℚ) / (q56 k : ℚ) * q82 p v k K) := by
  by_cases hK : 0 ≤ K ∧ (k : ℤ) ≤ K
  · have hK' : 0 ≤ K + (m * p ^ s : ℕ) ∧ ((k + m * p ^ s : ℕ) : ℤ) ≤ K + (m * p ^ s : ℕ) := by
      have hmps : (0 : ℤ) ≤ ((m * p ^ s : ℕ) : ℤ) := 𝓢                  _
      rw [𝔒           ]; omega
    unfold q82
    rw [dif_pos hK', dif_pos hK]
    have hsub : (K + (m * p ^ s : ℕ)).toNat - (k + m * p ^ s) = K.toNat - k := by
      have hK0 : K = (K.toNat : ℤ) := (𝓷                   hK.1).symm
      have hsum : (K + (m * p ^ s : ℕ)).toNat = K.toNat + m * p ^ s := by omega
      omega
    rw [hsub]
    set j := K.toNat - k
    have hak : (q56 k : ℚ) ≠ 0 := 𝒦.mpr                (q60 k)
    have hav : (q56 (v + p * k) : ℚ) ≠ 0 := 𝒦.mpr                (q60 (v + p * k))
    have hidx : v + p * (k + m * p ^ s) = v + p * k + m * p ^ (s + 1) := by rw [pow_succ']; ring
    rw [hidx]
    have hid : (q56 (v + p * j) : ℚ) * (q56 (k + m * p ^ s) : ℚ) -
          (q56 (v + p * k + m * p ^ (s + 1)) : ℚ) * (q56 j : ℚ) -
          (q56 (k + m * p ^ s) : ℚ) / (q56 k : ℚ) *
            ((q56 (v + p * j) : ℚ) * (q56 k : ℚ) - (q56 (v + p * k) : ℚ) * (q56 j : ℚ)) =
        -(q56 j : ℚ) * (q56 (v + p * k) : ℚ) *
          ((q56 (v + p * k + m * p ^ (s + 1)) : ℚ) / (q56 (v + p * k) : ℚ) -
           (q56 (k + m * p ^ s) : ℚ) / (q56 k : ℚ)) := by
      field_simp [hak, hav]; ring
    rw [hid]
    have h3 := q81 hp hv hk m
    have ht := q5 hp (q2 (q5 hp (q9 p hp (q56 j))
      (q15 hp (n := q56 (v + p * k))))) h3
    rw [← neg_mul] at ht
    exact q6 hp (by linarith) ht
  · have hK' : ¬ (0 ≤ K + (m * p ^ s : ℕ) ∧ ((k + m * p ^ s : ℕ) : ℤ) ≤ K + (m * p ^ s : ℕ)) := by
      push_cast; omega
    unfold q82
    rw [dif_neg hK', dif_neg hK, mul_zero, sub_zero]
    exact q1 p _ hp

/-- Dwork's Formal Congruences Theorem (Theorem 1 of Krattenthaler–Rivoal):
    `q83 p v m K s ∈ p^{s+1} * q56(m) * ℤ_{(p)}` for all `s, m : ℕ` and `K : ℤ`. -/
theorem q93 {p v : ℕ} (hp : p.Prime) (hv : v < p) :
    ∀ (s : ℕ) (m : ℕ) (K : ℤ),
      q0 p ((s + 1 : ℤ) + (padicValNat p (q56 m) : ℤ)) (q83 p v m K s) := by
  intro s
  induction s using 𝓒                       with
  | h s ih_s =>
    cases s with
    | zero =>
      intro m K
      rw [q88]
      simpa using q91 hp hv m K
    | succ s' =>
      set s := s' + 1
      -- First prove β_{t, s} by induction on t ≤ s
      have hbeta : ∀ t ≤ s, ∀ (m : ℕ) (K : ℤ),
          q0 p ((s + 1 : ℤ) + (padicValNat p (q56 m) : ℤ))
            (q83 p v m (K + (m * p ^ s : ℕ)) s -
              ∑ k ∈ 𝒜            (p ^ (s - t)),
                (q56 (k + m * p ^ (s - t)) : ℚ) / (q56 k : ℚ) * q83 p v k K t) := by
        intro t ht
        induction t with
        | zero =>
          intro m K
          simp only [𝓭           ]
          have hH : q83 p v m (K + (m * p ^ s : ℕ)) s =
              ∑ k ∈ 𝒜            (p ^ s), q82 p v (k + m * p ^ s) (K + (m * p ^ s : ℕ)) := by
            unfold q83
            refine 𝒽               (fun k => k - m * p ^ s) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [𝒲             ] at hk
              simp only [𝒞               ]
              have : (m + 1) * p ^ s = m * p ^ s + p ^ s := by ring
              omega
            · intro k₁ hk₁ k₂ hk₂ heq
              simp only [𝒱             , 𝒲             ] at hk₁ hk₂
              dsimp only at heq; omega
            · intro k hk
              simp only [𝒱             , 𝒞               ] at hk
              have hmp : (m + 1) * p ^ s = m * p ^ s + p ^ s := by ring
              refine ⟨k + m * p ^ s, by simp only [𝒱             , 𝒲             ]; omega,
                      by dsimp only; omega⟩
            · intro k hk
              simp only [𝒲             ] at hk
              congr 1; omega
          rw [hH, ← 𝓅                     ]
          refine q7 hp _ _ fun k hk => ?_
          rw [q88]
          exact q92 hp hv (𝒞.mp                hk) m K
        | succ t ih_t =>
          intro m K
          have hts : t < s := by omega
          have hbt := ih_t hts.le m K
          -- Split range (p^(s - t)) into i < p and u < p^(s - (t + 1))
          have hpow_eq : p ^ (s - t) = p * p ^ (s - (t + 1)) := by
            have : s - t = (s - (t + 1)) + 1 := by omega
            rw [this, pow_succ']
          have hsplit : ∑ k ∈ 𝒜            (p ^ (s - t)),
              (q56 (k + m * p ^ (s - t)) : ℚ) / (q56 k : ℚ) * q83 p v k K t =
              ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                ∑ i ∈ 𝒜            p,
                  (q56 (i + p * u + m * p ^ (s - t)) : ℚ) / (q56 (i + p * u) : ℚ) *
                    q83 p v (i + p * u) K t := by
            rw [𝔂              , ← 𝕂                  ]
            refine 𝒽               (fun k => (k % p, k / p)) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [𝒞               ] at hk
              simp only [𝔖                 , 𝒞               ]
              exact ⟨𝓫          k hp.pos, (𝔔                     hp.pos).mpr (by rw [mul_comm, ← hpow_eq]; exact hk)⟩
            · intro k₁ _ k₂ _ heq
              dsimp only at heq
              simp only [Prod.mk.injEq] at heq
              have h1 := 𝓛               k₁ p
              have h2 := 𝓛               k₂ p
              rw [heq.1, heq.2] at h1
              omega
            · rintro ⟨i, u⟩ hiu
              simp only [𝒱             , 𝔖                 , 𝒞               ] at hiu
              refine ⟨i + p * u, ?_, ?_⟩
              · simp only [𝒱             , 𝒞               ]
                rw [hpow_eq]; nlinarith
              · simp only [Prod.mk.injEq]
                exact ⟨by rw [Nat.add_mul_mod_self_left, 𝔪                hiu.1],
                       by rw [Nat.add_mul_div_left _ _ hp.pos, 𝓋                hiu.1, zero_add]⟩
            · intro k _
              have hk : k % p + p * (k / p) = k := by rw [add_comm, 𝓛              ]
              rw [hk]
          -- Define X := q83(m, K + m*p^s, s) - ∑ u, (q56(u + m*p^(s-t-1))/q56(u)) * q83(u, K, t+1)
          have hX : q83 p v m (K + (m * p ^ s : ℕ)) s -
              ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ) * q83 p v u K (t + 1) =
              (q83 p v m (K + (m * p ^ s : ℕ)) s -
                ∑ k ∈ 𝒜            (p ^ (s - t)),
                  (q56 (k + m * p ^ (s - t)) : ℚ) / (q56 k : ℚ) * q83 p v k K t) +
              ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                ∑ i ∈ 𝒜            p,
                  ((q56 (i + p * u + m * p ^ (s - t)) : ℚ) / (q56 (i + p * u) : ℚ) -
                   (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ)) * q83 p v (i + p * u) K t := by
            rw [hsplit]
            have hstep : ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ) * q83 p v u K (t + 1) =
                ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                  ∑ i ∈ 𝒜            p,
                    (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ) * q83 p v (i + p * u) K t := by
              refine 𝒯                rfl fun u _ => ?_
              rw [q90 p v u K t, 𝒻             ]
            rw [hstep]
            have hdiff : ∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                ∑ i ∈ 𝒜            p,
                  ((q56 (i + p * u + m * p ^ (s - t)) : ℚ) / (q56 (i + p * u) : ℚ) -
                   (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ)) * q83 p v (i + p * u) K t =
                (∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                  ∑ i ∈ 𝒜            p,
                    (q56 (i + p * u + m * p ^ (s - t)) : ℚ) / (q56 (i + p * u) : ℚ) * q83 p v (i + p * u) K t) -
                (∑ u ∈ 𝒜            (p ^ (s - (t + 1))),
                  ∑ i ∈ 𝒜            p,
                    (q56 (u + m * p ^ (s - (t + 1))) : ℚ) / (q56 u : ℚ) * q83 p v (i + p * u) K t) := by
              rw [← 𝓅                     ]
              refine 𝒯                rfl fun u _ => ?_
              rw [← 𝓅                     ]
              refine 𝒯                rfl fun i _ => by ring
            rw [hdiff]; ring
          rw [hX]
          apply q3 hp hbt
          refine q7 hp _ _ fun u hu => q7 hp _ _ fun i hi => ?_
          have hu' : u < p ^ (s - (t + 1)) := 𝒞.mp                hu
          have hi' : i < p := 𝒞.mp                hi
          have hst : s - t = (s - (t + 1)) + 1 := by omega
          have hcond := q81 hp hi' hu' m
          rw [← hst] at hcond
          have hIH := ih_s t hts (i + p * u) K
          have hprod := q5 hp hcond hIH
          exact q6 hp (by omega) hprod
      -- Specialize β_{s, s}: q83(m, K + m*p^s, s) - q56(m) * q83(0, K, s) ∈ p^{s+1} * q56(m) * ℤ_{(p)}
      have hbeta_ss : ∀ (m : ℕ) (K : ℤ),
          q0 p ((s + 1 : ℤ) + (padicValNat p (q56 m) : ℤ))
            (q83 p v m (K + (m * p ^ s : ℕ)) s - (q56 m : ℚ) * q83 p v 0 K s) := by
        intro m K
        have h := hbeta s le_rfl m K
        simpa [𝓮           , pow_zero, 𝕍               , q61] using h
      -- Prove γ_K: ∀ K : ℤ, q0 p (s + 1) (q83 p v 0 K s)
      have hgamma_nat : ∀ (N : ℕ), q0 p (s + 1 : ℤ) (q83 p v 0 (N : ℤ) s) := by
        intro N
        induction N using 𝓒                       with
        | h N ihN =>
          have hM : N < (N + 1) * p ^ s := by
            have h1 : 1 ≤ p ^ s := 𝔲              s p hp.pos
            calc N < N + 1 := 𝔫                N
              _ = (N + 1) * 1 := (mul_one _).symm
              _ ≤ (N + 1) * p ^ s := 𝒹                   _ h1
          have hsum0 := q89 p v s hp.pos hM
          rw [𝓨                     ] at hsum0
          have hsolve : q83 p v 0 (N : ℤ) s =
              -(∑ m ∈ 𝒜            N, q83 p v (m + 1) (N : ℤ) s) := by linarith
          rw [hsolve]
          apply q2
          refine q7 hp _ _ fun m _ => ?_
          set m1 := m + 1
          set K' : ℤ := (N : ℤ) - (m1 * p ^ s : ℕ)
          have h1 := hbeta_ss m1 K'
          have hK'add : K' + (m1 * p ^ s : ℕ) = (N : ℤ) := by simp [K']
          rw [hK'add] at h1
          have hgamma_K' : q0 p (s + 1 : ℤ) (q83 p v 0 K' s) := by
            by_cases hneg : K' < 0
            · rw [q87 p v 0 hneg s]; exact q1 p _ hp
            · have hpos : 1 ≤ m1 * p ^ s :=
                𝓗.mpr                      (mul_ne_zero (𝓚                m) (pow_ne_zero s hp.ne_zero))
              have hlt : K'.toNat < N := by omega
              have hcast : K' = (K'.toNat : ℤ) := (𝓷                   (not_lt.mp hneg)).symm
              rw [hcast]
              exact ihN K'.toNat hlt
          have h2 := q5 hp (q9 p hp (q56 m1)) hgamma_K'
          have h3 := q3 hp (q6 (e₁ := (s + 1 : ℤ)) hp (by linarith) h1)
            (q6 (e₁ := (s + 1 : ℤ)) hp (by linarith) h2)
          simpa using h3
      have hgamma : ∀ (K : ℤ), q0 p (s + 1 : ℤ) (q83 p v 0 K s) := by
        intro K
        by_cases hK0 : K < 0
        · rw [q87 p v 0 hK0 s]; exact q1 p _ hp
        · rw [← 𝓷                   (not_lt.mp hK0)]
          exact hgamma_nat K.toNat
      -- Finally deduce α_s for all m, K!
      intro m K
      set K' : ℤ := K - (m * p ^ s : ℕ)
      have h1 := hbeta_ss m K'
      have hK'add : K' + (m * p ^ s : ℕ) = K := by simp [K']
      rw [hK'add] at h1
      have h2 := q5 hp (q15 hp (n := q56 m)) (hgamma K')
      have h3 := q3 hp h1 (q6 hp (by omega) h2)
      simpa using h3

/-! ## Section 6: Combinatorial Lemma & Harmonic Valuation Lemmas -/

/-- Dwork's combinatorial summation identity (Lemma 5 of Krattenthaler–Rivoal, 1-variable). -/
lemma q94 {p : ℕ} (hp : 0 < p) (Z W : ℕ → ℚ) (r : ℕ) :
    ∑ k ∈ 𝒜            (p ^ r), Z k * W k =
      Z 0 * (∑ k ∈ 𝒜            (p ^ r), W k) +
      ∑ s ∈ 𝒜            r, ∑ m ∈ 𝒜            (p ^ (r - s)),
        (Z (m * p ^ s) - Z ((m / p) * p ^ (s + 1))) *
          (∑ k ∈ 𝒢          (m * p ^ s) ((m + 1) * p ^ s), W k) := by
  induction r generalizing Z W with
  | zero =>
    simp
  | succ r ih =>
    -- Split ∑_{k < p^{r+1}} Z k * W k = ∑_{k < p^{r+1}} (Z k - Z((k/p)*p)) * W k + ∑_{k < p^{r+1}} Z((k/p)*p) * W k
    have hsplit : ∑ k ∈ 𝒜            (p ^ (r + 1)), Z k * W k =
        (∑ k ∈ 𝒜            (p ^ (r + 1)), (Z k - Z ((k / p) * p)) * W k) +
        (∑ k ∈ 𝒜            (p ^ (r + 1)), Z ((k / p) * p) * W k) := by
      rw [← 𝓔                     ]
      refine 𝒯                rfl fun k _ => by ring
    -- Group second sum by q = k / p < p^r
    let Z' : ℕ → ℚ := fun q => Z (q * p)
    let W' : ℕ → ℚ := fun q => ∑ k ∈ 𝒢          (q * p) ((q + 1) * p), W k
    have hgroup : ∑ k ∈ 𝒜            (p ^ (r + 1)), Z ((k / p) * p) * W k =
        ∑ q ∈ 𝒜            (p ^ r), Z' q * W' q := by
      have h1 : ∑ q ∈ 𝒜            (p ^ r), Z' q * W' q =
          ∑ q ∈ 𝒜            (p ^ r), ∑ k ∈ 𝒢          (q * p) ((q + 1) * p), Z ((k / p) * p) * W k := by
        refine 𝒯                rfl fun q _ => ?_
        rw [𝒻             ]
        refine 𝒯                rfl fun k hk => ?_
        simp only [𝒲             ] at hk
        have hq : k / p = q := by
          have hlo : q ≤ k / p := (𝒷                     hp).mpr hk.1
          have hhi : k / p < q + 1 := (𝔔                     hp).mpr hk.2
          omega
        simp only [Z', hq]
      rw [h1]
      symm
      have hpart : ∀ M : ℕ,
          ∑ q ∈ 𝒜            M, ∑ k ∈ 𝒢          (q * p) ((q + 1) * p), Z ((k / p) * p) * W k =
          ∑ k ∈ 𝒜            (M * p), Z ((k / p) * p) * W k := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [𝓌                    , ihM]
          have hunion : 𝒜            ((M + 1) * p) =
              𝒜            (M * p) ∪ 𝒢          (M * p) ((M + 1) * p) := by
            have hle : M * p ≤ (M + 1) * p := 𝓂                    p (𝓐           M)
            ext x; simp only [𝒞               , 𝓊               , 𝒲             ]; omega
          have hdisj : Disjoint (𝒜            (M * p)) (𝒢          (M * p) ((M + 1) * p)) := by
            rw [𝓀                   ]; intro x hx1 hx2
            rw [𝒞               ] at hx1; rw [𝒲             ] at hx2; omega
          rw [hunion, 𝓘                hdisj]
      simpa [pow_succ] using hpart (p ^ r)
    have hW'_sum : ∀ (q56 b : ℕ),
        ∑ q ∈ 𝒢          q56 b, W' q = ∑ k ∈ 𝒢          (q56 * p) (b * p), W k := by
      intro q56 b
      by_cases hab : q56 ≤ b
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => simp
        | succ d ihd =>
          have hIco : 𝒢          q56 (q56 + (d + 1)) = insert (q56 + d) (𝒢          q56 (q56 + d)) := by
            ext x; simp only [𝒲             , 𝒵                ]; omega
          rw [hIco, 𝒴                 (by simp only [𝒲             ]; omega), ihd]
          have hunion : 𝒢          (q56 * p) ((q56 + (d + 1)) * p) =
              𝒢          (q56 * p) ((q56 + d) * p) ∪ 𝒢          ((q56 + d) * p) ((q56 + d + 1) * p) := by
            have h1 : q56 * p ≤ (q56 + d) * p := 𝓂                    p (𝔄                q56 d)
            have h2 : (q56 + d) * p ≤ (q56 + d + 1) * p := 𝓂                    p (𝓐           _)
            have h3 : q56 + (d + 1) = q56 + d + 1 := by omega
            rw [h3]; ext x; simp only [𝒲             , 𝓊               ]; omega
          have hdisj : Disjoint (𝒢          (q56 * p) ((q56 + d) * p))
              (𝒢          ((q56 + d) * p) ((q56 + d + 1) * p)) := by
            rw [𝓀                   ]; intro x hx1 hx2
            rw [𝒲             ] at hx1 hx2; omega
          rw [hunion, 𝓘                hdisj, add_comm]
      · have h1 : 𝒢          q56 b = ∅ := 𝔓                   (by omega)
        have h2 : 𝒢          (q56 * p) (b * p) = ∅ := by
          apply 𝔓                  
          intro hlt
          have := 𝔇                          hlt
          omega
        rw [h1, h2, 𝓙               , 𝓙               ]
    have hW'_range : ∑ q ∈ 𝒜            (p ^ r), W' q = ∑ k ∈ 𝒜            (p ^ (r + 1)), W k := by
      have hr1 : 𝒜            (p ^ r) = 𝒢          0 (p ^ r) := by ext x; simp
      have hr2 : 𝒜            (p ^ (r + 1)) = 𝒢          0 (p ^ (r + 1)) := by ext x; simp
      rw [hr1, hr2, hW'_sum, zero_mul, ← pow_succ]
    rw [hsplit, hgroup, ih Z' W', hW'_range]
    rw [𝓨                     ]
    have h0 : ∑ m ∈ 𝒜            (p ^ (r + 1 - 0)),
        (Z (m * p ^ 0) - Z ((m / p) * p ^ (0 + 1))) *
          (∑ k ∈ 𝒢          (m * p ^ 0) ((m + 1) * p ^ 0), W k) =
        ∑ k ∈ 𝒜            (p ^ (r + 1)), (Z k - Z ((k / p) * p)) * W k := by
      simp only [𝓭           , pow_zero, mul_one, zero_add, pow_one]
      refine 𝒯                rfl fun m _ => ?_
      have : 𝒢          m (m + 1) = {m} := by ext x; simp only [𝒲             , 𝔏                   ]; omega
      rw [this, 𝔍                   ]
    have hrest : ∑ s ∈ 𝒜            r, ∑ m ∈ 𝒜            (p ^ (r - s)),
        (Z' (m * p ^ s) - Z' ((m / p) * p ^ (s + 1))) *
          (∑ q ∈ 𝒢          (m * p ^ s) ((m + 1) * p ^ s), W' q) =
        ∑ s ∈ 𝒜            r, ∑ m ∈ 𝒜            (p ^ (r + 1 - (s + 1))),
          (Z (m * p ^ (s + 1)) - Z ((m / p) * p ^ (s + 1 + 1))) *
            (∑ k ∈ 𝒢          (m * p ^ (s + 1)) ((m + 1) * p ^ (s + 1)), W k) := by
      refine 𝒯                rfl fun s _ => ?_
      have hsub : r + 1 - (s + 1) = r - s := by omega
      rw [hsub]
      refine 𝒯                rfl fun m _ => ?_
      rw [hW'_sum]
      simp only [Z', mul_assoc, ← pow_succ]
    rw [h0, hrest]
    simp only [Z', zero_mul]
    ring

/-- Target exponent `q95 p = v_p(54)` (`q95 2 = 1`, `q95 3 = 3`, `q95 p = 0` for `p ≥ 5`). -/
def q95 (p : ℕ) : ℕ := if p = 2 then 1 else if p = 3 then 3 else 0

lemma q96 {p : ℕ} (hp : p.Prime) : padicValNat p 54 = q95 p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold q95
  split_ifs with h2 h3
  · subst h2
    have h1 : 54 = 2 ^ 1 * 27 := by norm_num
    rw [h1, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 27)]
  · subst h3
    have h1 : 54 = 3 ^ 3 * 2 := by norm_num
    rw [h1, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  · apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have h54 : 54 = 2 * 3 ^ 3 := by norm_num
    rw [h54] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h2 ((𝔅                          hp 𝒶            ).mp h)
    · exact h3 ((𝔅                          hp 𝒰              ).mp (hp.dvd_of_dvd_pow h))

/-- Core Legendre inequality: for `r < p`, `7*k*p < u ≤ 7*(k*p + r)`, and `1 ≤ e ≤ v_p(u)`,
    the `e`-th Legendre term of `q56(k*p + r)` is at least `1`. -/
lemma q97 {p k r u e : ℕ} (hp : p.Prime) (hr : r < p)
    (hu1 : 7 * k * p < u) (hu2 : u ≤ 7 * (k * p + r)) (he1 : 1 ≤ e) (he2 : p ^ e ∣ u) :
    1 ≤ 7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e) := by
  rcases he2 with ⟨w, hw⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_split : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hdiv_kp : (k * p + r) / p ^ e = k / p ^ (e - 1) := by
    rw [hpe_split, ← 𝓆                     , mul_comm k p, 𝔮               hp.pos,
        𝓋                hr, add_zero]
  have hlt : 7 * ((k * p + r) / p ^ e) < w := by
    rw [hdiv_kp]
    have h1 : 7 * (k / p ^ (e - 1)) * p ^ e ≤ 7 * k * p := by
      calc 7 * (k / p ^ (e - 1)) * p ^ e
          = 7 * (k / p ^ (e - 1) * p ^ (e - 1)) * p := by rw [hpe_split]; ring
        _ ≤ 7 * k * p := by
          have := 𝓵                   k (p ^ (e - 1))
          exact 𝓂                    p (𝒹                   7 this)
    have h2 : 7 * (k / p ^ (e - 1)) * p ^ e < w * p ^ e := by
      rw [mul_comm w (p ^ e), ← hw]; omega
    exact 𝔇                          h2
  have hle : w ≤ 7 * (k * p + r) / p ^ e :=
    (𝒷                     hpe_pos).mpr (by rw [mul_comm w (p ^ e), ← hw]; exact hu2)
  omega

/-- General valuation bound: `v_p(u) ≤ v_p(q56(k*p + r))` for `r < p` and `7*k*p < u ≤ 7*(k*p + r)`. -/
lemma q98 {p k r u : ℕ} (hp : p.Prime) (hr : r < p)
    (hu1 : 7 * k * p < u) (hu2 : u ≤ 7 * (k * p + r)) :
    padicValNat p u ≤ padicValNat p (q56 (k * p + r)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p u
  set b := 7 * (k * p + r) + 1
  have hb : 7 * (k * p + r) < p ^ b := q46 hp
  rw [q63 hp hb (by omega)]
  have hv_lt : v < b := by
    have h1 : p ^ v ≤ u := 𝓉             (by omega) pow_padicValNat_dvd
    have h2 : v < p ^ v := lt_of_lt_of_le (𝓍                  ) (𝓜                   hp.two_le v)
    omega
  have hsub : 𝒢          1 (v + 1) ⊆ 𝒢          1 b := 𝒿                           (by omega)
  calc v = ∑ _e ∈ 𝒢          1 (v + 1), 1 := by simp
    _ ≤ ∑ e ∈ 𝒢          1 (v + 1), (7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e)) := by
      refine 𝓑                 fun e he => ?_
      simp only [𝒲             ] at he
      exact q97 hp hr hu1 hu2 he.1 (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    _ ≤ ∑ e ∈ 𝒢          1 b, (7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e)) :=
      𝒾                           hsub

/-- Extra `2`-adic valuation for `r = 1`: `v_2(14k + u) + 2 ≤ v_2(q56(2k + 1))` for `1 ≤ u ≤ 7`. -/
lemma q99 {k u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 7) :
    padicValNat 2 (14 * k + u) + 2 ≤ padicValNat 2 (q56 (k * 2 + 1)) := by
  have : Fact (𝔃         2) := ⟨𝒶            ⟩
  set v := padicValNat 2 (14 * k + u)
  set b := 7 * (k * 2 + 1) + 1
  have hb : 7 * (k * 2 + 1) < 2 ^ b := q46 𝒶            
  rw [q63 𝒶             hb (by omega)]
  have he1_val : 7 * (k * 2 + 1) / 2 ^ 1 - 7 * ((k * 2 + 1) / 2 ^ 1) = 3 := by omega
  by_cases hv0 : v = 0
  · rw [hv0, zero_add]
    have hmem : 1 ∈ 𝒢          1 b := by simp only [𝒲             ]; omega
    have hle := 𝔎                    (f := fun e => 7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e))
      (fun _ _ => 𝔗           _) hmem
    omega
  · have hv_lt : v < b := by
      have h1 : 2 ^ v ≤ 14 * k + u := 𝓉             (by omega) pow_padicValNat_dvd
      have h2 : v < 2 ^ v := 𝓍                  
      omega
    have hsub : 𝒢          1 (v + 1) ⊆ 𝒢          1 b := 𝒿                           (by omega)
    have hsplit : 𝒢          1 (v + 1) = insert 1 (𝒢          2 (v + 1)) := by
      ext x; simp only [𝒲             , 𝒵                ]; omega
    have hsum1 : v + 2 = 3 + ∑ _e ∈ 𝒢          2 (v + 1), 1 := by simp; omega
    calc v + 2 = 3 + ∑ _e ∈ 𝒢          2 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 2 + 1) / 2 ^ 1 - 7 * ((k * 2 + 1) / 2 ^ 1)) +
          ∑ e ∈ 𝒢          2 (v + 1), (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) := by
        rw [he1_val]
        refine 𝓶                   (𝓑                 fun e he => ?_) 3
        simp only [𝒲             ] at he
        exact q97 (k := k) (r := 1) (u := 14 * k + u) 𝒶             (by omega)
          (by omega) (by omega) (by omega)
          (dvd_trans (pow_dvd_pow 2 (by omega)) pow_padicValNat_dvd)
      _ = ∑ e ∈ 𝒢          1 (v + 1), (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) := by
        rw [hsplit, 𝒴                 (by simp)]
      _ ≤ ∑ e ∈ 𝒢          1 b, (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) :=
        𝒾                           hsub

/-- Extra `3`-adic valuation for `r = 2`: `v_3(21k + u) + 3 ≤ v_3(q56(3k + 2))` for `1 ≤ u ≤ 14`. -/
lemma q100 {k u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 14) :
    padicValNat 3 (21 * k + u) + 3 ≤ padicValNat 3 (q56 (k * 3 + 2)) := by
  have : Fact (𝔃         3) := ⟨𝒰              ⟩
  set v := padicValNat 3 (21 * k + u)
  set b := 7 * (k * 3 + 2) + 1
  have hb : 7 * (k * 3 + 2) < 3 ^ b := q46 𝒰              
  rw [q63 𝒰               hb (by omega)]
  have he1_val : 7 * (k * 3 + 2) / 3 ^ 1 - 7 * ((k * 3 + 2) / 3 ^ 1) = 4 := by omega
  by_cases hv0 : v = 0
  · rw [hv0, zero_add]
    have hmem : 1 ∈ 𝒢          1 b := by simp only [𝒲             ]; omega
    have hle := 𝔎                    (f := fun e => 7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e))
      (fun _ _ => 𝔗           _) hmem
    omega
  · have hv_lt : v < b := by
      have h1 : 3 ^ v ≤ 21 * k + u := 𝓉             (by omega) pow_padicValNat_dvd
      have h2 : v < 3 ^ v := lt_of_lt_of_le 𝓍                   (𝓜                   (by omega) v)
      omega
    have hsub : 𝒢          1 (v + 1) ⊆ 𝒢          1 b := 𝒿                           (by omega)
    have hsplit : 𝒢          1 (v + 1) = insert 1 (𝒢          2 (v + 1)) := by
      ext x; simp only [𝒲             , 𝒵                ]; omega
    have hsum1 : v + 3 = 4 + ∑ _e ∈ 𝒢          2 (v + 1), 1 := by simp; omega
    calc v + 3 = 4 + ∑ _e ∈ 𝒢          2 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 3 + 2) / 3 ^ 1 - 7 * ((k * 3 + 2) / 3 ^ 1)) +
          ∑ e ∈ 𝒢          2 (v + 1), (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) := by
        rw [he1_val]
        refine 𝓶                   (𝓑                 fun e he => ?_) 4
        simp only [𝒲             ] at he
        exact q97 (k := k) (r := 2) (u := 21 * k + u) 𝒰               (by omega)
          (by omega) (by omega) (by omega)
          (dvd_trans (pow_dvd_pow 3 (by omega)) pow_padicValNat_dvd)
      _ = ∑ e ∈ 𝒢          1 (v + 1), (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) := by
        rw [hsplit, 𝒴                 (by simp)]
      _ ≤ ∑ e ∈ 𝒢          1 b, (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) :=
        𝒾                           hsub

/-- Extra `3`-adic valuation for `r = 1, k ≥ 1`: `v_3(21k + u) + 3 ≤ v_3(q56(3k + 1))` for `1 ≤ u ≤ 7`. -/
lemma q101 {k u : ℕ} (hk : 1 ≤ k) (hu1 : 1 ≤ u) (hu2 : u ≤ 7) :
    padicValNat 3 (21 * k + u) + 3 ≤ padicValNat 3 (q56 (k * 3 + 1)) := by
  have : Fact (𝔃         3) := ⟨𝒰              ⟩
  set v := padicValNat 3 (21 * k + u)
  -- First show 4 ≤ v_3(q56(3k + 1)) via 2 + v_3(q56 k) ≤ v_3(q56(3k + 1))
  have hge4 : 4 ≤ padicValNat 3 (q56 (k * 3 + 1)) := by
    set b := 7 * k + 1
    have hb : 7 * k < 3 ^ b := q46 𝒰              
    have hb' : 7 * (k * 3 + 1) < 3 ^ (b + 2) := by
      have h1 : 3 ^ (b + 2) = 3 ^ b * 9 := by rw [pow_add]; norm_num
      omega
    rw [q63 𝒰               hb' (by omega)]
    have hshift : 𝒢          1 (b + 1) ⊆ 𝒢          1 (b + 2) := 𝒿                           (by omega)
    have hpart : 𝒢          1 (b + 1) = insert 1 ((𝒢          1 b).image (· + 1)) := by
      ext e; simp only [𝒲             , 𝒵                , 𝔡               ]
      constructor
      · intro ⟨h1, h2⟩
        by_cases he : e = 1
        · left; exact he
        · right; exact ⟨e - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨x, ⟨hx1, hx2⟩, rfl⟩) <;> omega
    have hge_k : 2 + padicValNat 3 (q56 k) ≤
        ∑ e ∈ 𝒢          1 (b + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
      rw [hpart, 𝒴                 (by simp), 𝔟                (by intro x _ y _ h; dsimp only at h; omega),
          q63 𝒰               hb (by omega)]
      have he1 : 7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1) = 2 := by omega
      rw [he1]
      refine 𝓶                   (𝓑                 fun e he => ?_) 2
      have hdiv1 : (k * 3 + 1) / 3 ^ (e + 1) = k / 3 ^ e := by
        rw [pow_succ', ← 𝓆                     , mul_comm k 3, 𝔮               (by omega : 0 < 3),
            𝓋                (by omega : 1 < 3), add_zero]
      have hdiv7 : 7 * k / 3 ^ e ≤ 7 * (k * 3 + 1) / 3 ^ (e + 1) := by
        rw [pow_succ', ← 𝓆                     ]
        have : 7 * k ≤ 7 * (k * 3 + 1) / 3 := by omega
        exact Nat.div_le_div_right this
      rw [hdiv1]; omega
    have hk2 : 2 ≤ padicValNat 3 (q56 k) := q68 hk
    have hsub := 𝒾                           (f := fun e => 7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) hshift
    omega
  by_cases hv1 : v ≤ 1
  · omega
  · -- v ≥ 2, so 9 ∣ 21*k + u, which forces k % 3 ≠ 0!
    have hdvd9 : 9 ∣ 21 * k + u := dvd_trans (by have := pow_dvd_pow 3 (show 2 ≤ v by omega); simpa using this) pow_padicValNat_dvd
    have hk3 : k % 3 ≠ 0 := by
      intro h0
      have h9k : 9 ∣ 21 * k := by
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
        exact ⟨7 * t, by ring⟩
      have h9u : 9 ∣ u := (𝓧                 h9k).mp hdvd9
      have := 𝓉             (by omega) h9u
      omega
    set b := 7 * (k * 3 + 1) + 1
    have hb : 7 * (k * 3 + 1) < 3 ^ b := q46 𝒰              
    rw [q63 𝒰               hb (by omega)]
    have hv_lt : v < b := by
      have h1 : 3 ^ v ≤ 21 * k + u := 𝓉             (by omega) pow_padicValNat_dvd
      have h2 : v < 3 ^ v := lt_of_lt_of_le 𝓍                   (𝓜                   (by omega) v)
      omega
    have he1 : 7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1) = 2 := by omega
    have he2 : 3 ≤ 7 * (k * 3 + 1) / 3 ^ 2 - 7 * ((k * 3 + 1) / 3 ^ 2) := by
      have : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h <;> omega
    have hsub : 𝒢          1 (v + 1) ⊆ 𝒢          1 b := 𝒿                           (by omega)
    have hsplit1 : 𝒢          1 (v + 1) = insert 1 (insert 2 (𝒢          3 (v + 1))) := by
      ext x; simp only [𝒲             , 𝒵                ]; omega
    have hsum1 : v + 3 = 2 + 3 + ∑ _e ∈ 𝒢          3 (v + 1), 1 := by simp; omega
    calc v + 3 = 2 + 3 + ∑ _e ∈ 𝒢          3 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1)) +
          ((7 * (k * 3 + 1) / 3 ^ 2 - 7 * ((k * 3 + 1) / 3 ^ 2)) +
           ∑ e ∈ 𝒢          3 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e))) := by
        rw [he1]
        have htail : ∑ _e ∈ 𝒢          3 (v + 1), 1 ≤
            ∑ e ∈ 𝒢          3 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
          refine 𝓑                 fun e he => ?_
          simp only [𝒲             ] at he
          exact q97 (k := k) (r := 1) (u := 21 * k + u) 𝒰               (by omega)
            (by omega) (by omega) (by omega)
            (dvd_trans (pow_dvd_pow 3 (by omega)) pow_padicValNat_dvd)
        omega
      _ = ∑ e ∈ 𝒢          1 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
        rw [hsplit1, 𝒴                 (by simp), 𝒴                 (by simp)]
      _ ≤ ∑ e ∈ 𝒢          1 b, (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) :=
        𝒾                           hsub

/-- Unified Tail Lemma: for every prime `p`, `k : ℕ`, and `1 ≤ r < p`,
    `q56(k*p + r) * ∑_{u=1}^{7r} 1/(7*k*p + u) ∈ p^{q95 p} ℤ_{(p)}`. -/
lemma q102 {p k r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r < p) :
    q0 p (q95 p : ℤ)
      ((q56 (k * p + r) : ℚ) * ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hr : r = 1 := by omega
    subst hr
    rw [𝒻             ]
    refine q7 𝒶             _ _ fun u hu => ?_
    simp only [𝒩             ] at hu
    have h1 := q5 𝒶             (q15 𝒶             (n := q56 (k * 2 + 1)))
      (q16 𝒶             (n := 7 * k * 2 + u) (by omega))
    have h2 : padicValNat 2 (14 * k + u) + 2 ≤ padicValNat 2 (q56 (k * 2 + 1)) :=
      q99 hu.1 hu.2
    have heq : 7 * k * 2 + u = 14 * k + u := by ring
    rw [← heq] at h2
    exact q6 𝒶             (by simp [q95]; omega) h1
  · by_cases hp3 : p = 3
    · subst hp3
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl
      · by_cases hk0 : k = 0
        · subst hk0
          have hval : (q56 (0 * 3 + 1) : ℚ) * ∑ u ∈ 𝒪          1 (7 * 1), ((7 * 0 * 3 + u : ℕ) : ℚ)⁻¹ =
              (13068 : ℕ) := by
            norm_num [q56, 𝕊                      ]
          rw [hval]
          exact q6 𝒰               (by simp [q95])
            (q14 𝒰               (by decide : 3 ^ 3 ∣ 13068))
        · rw [𝒻             ]
          refine q7 𝒰               _ _ fun u hu => ?_
          simp only [𝒩             ] at hu
          have h1 := q5 𝒰               (q15 𝒰               (n := q56 (k * 3 + 1)))
            (q16 𝒰               (n := 7 * k * 3 + u) (by omega))
          have h2 := q101 (by omega : 1 ≤ k) hu.1 hu.2
          have heq : 7 * k * 3 + u = 21 * k + u := by ring
          rw [← heq] at h2
          exact q6 𝒰               (by simp [q95]; omega) h1
      · rw [𝒻             ]
        refine q7 𝒰               _ _ fun u hu => ?_
        simp only [𝒩             ] at hu
        have h1 := q5 𝒰               (q15 𝒰               (n := q56 (k * 3 + 2)))
          (q16 𝒰               (n := 7 * k * 3 + u) (by omega))
        have h2 := q100 (k := k) hu.1 hu.2
        have heq : 7 * k * 3 + u = 21 * k + u := by ring
        rw [← heq] at h2
        exact q6 𝒰               (by simp [q95]; omega) h1
    · have hev : q95 p = 0 := by simp [q95, hp2, hp3]
      rw [hev, 𝔊            , 𝒻             ]
      refine q7 hp _ _ fun u hu => ?_
      simp only [𝒩             ] at hu
      have h1 := q5 hp (q15 hp (n := q56 (k * p + r)))
        (q16 hp (n := 7 * k * p + u) (by omega))
      have h2 := q98 (k := k) (r := r) (u := 7 * k * p + u) hp hr2 (by omega) (by nlinarith)
      exact q6 hp (by omega) h1

/-- Helper: difference of harmonic numbers as an `Icc` sum. -/
lemma q103 {M N : ℕ} (hMN : M ≤ N) :
    harmonic N - harmonic M = ∑ u ∈ 𝒪          1 (N - M), ((M + u : ℕ) : ℚ)⁻¹ := by
  have hharm : ∀ K : ℕ, harmonic K = ∑ u ∈ 𝒪          1 K, (u : ℚ)⁻¹ := by
    intro K
    induction K with
    | zero => simp [harmonic]
    | succ K ih =>
      rw [harmonic_succ, ih]
      have hIcc : 𝒪          1 (K + 1) = insert (K + 1) (𝒪          1 K) := by
        ext x; simp only [𝒩             , 𝒵                ]; omega
      rw [hIcc, 𝒴                 (by simp only [𝒩             ]; omega), add_comm]
  rw [hharm N, hharm M]
  have hunion : 𝒪          1 N = 𝒪          1 M ∪ 𝒪          (M + 1) N := by
    ext x; simp only [𝒩             , 𝓊               ]; omega
  have hdisj : Disjoint (𝒪          1 M) (𝒪          (M + 1) N) := by
    rw [𝓀                   ]; intro x hx1 hx2
    rw [𝒩             ] at hx1 hx2; omega
  rw [hunion, 𝓘                hdisj, add_sub_cancel_left]
  refine 𝒽               (fun x => x - M) ?_ ?_ ?_ ?_
  · intro x hx; simp only [𝒩             ] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [𝒱             , 𝒩             ] at hx₁ hx₂
    dsimp only at heq; omega
  · intro u hu
    simp only [𝒱             , 𝒩             ] at hu
    refine ⟨M + u, by simp only [𝒱             , 𝒩             ]; omega, by dsimp only; omega⟩
  · intro x hx
    simp only [𝒩             ] at hx
    congr 1; exact_mod_cast (𝔁                 (by omega : M ≤ x)).symm

/-- Harmonic Lemma B: for every prime `p`, `s, m : ℕ`,
    `q56(m) * (H_{7*m*p^s} - H_{7*(m/p)*p^{s+1}}) ∈ p^{q95 p - s} ℤ_{(p)}`. -/
lemma q104 {p : ℕ} (hp : p.Prime) (s m : ℕ) :
    q0 p ((q95 p : ℤ) - (s : ℤ))
      ((q56 m : ℚ) * (harmonic (7 * m * p ^ s) - harmonic (7 * (m / p) * p ^ (s + 1)))) := by
  set k := m / p
  set r := m % p
  have hm_eq : m = k * p + r := by rw [mul_comm, 𝓛              ]
  have hr_lt : r < p := 𝓫          m hp.pos
  by_cases hr0 : r = 0
  · have h1 : 7 * m * p ^ s = 7 * k * p ^ (s + 1) := by rw [hm_eq, hr0, add_zero, pow_succ']; ring
    rw [h1, sub_self, mul_zero]
    exact q1 p _ hp
  · have hr1 : 1 ≤ r := 𝓗.mpr                      hr0
    have hle : 7 * k * p ^ (s + 1) ≤ 7 * m * p ^ s := by
      rw [hm_eq, pow_succ']; nlinarith [pow_pos hp.pos s]
    have hsub_eq : 7 * m * p ^ s - 7 * k * p ^ (s + 1) = 7 * r * p ^ s := by
      have : 7 * m * p ^ s = 7 * k * p ^ (s + 1) + 7 * r * p ^ s := by rw [hm_eq, pow_succ']; ring
      omega
    rw [q103 hle, hsub_eq]
    -- Split sum into p^s ∣ ε and ¬ p^s ∣ ε
    rw [← 𝓲                                    _ (fun ε => p ^ s ∣ ε), mul_add]
    apply q3 hp
    · -- Part 1: p^s ∣ ε, write ε = u * p^s
      have hpart1 : ∑ ε ∈ (𝒪          1 (7 * r * p ^ s)).filter (fun ε => p ^ s ∣ ε),
          ((7 * k * p ^ (s + 1) + ε : ℕ) : ℚ)⁻¹ =
          ((p : ℚ) ^ s)⁻¹ * ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹ := by
        rw [𝒻             ]
        refine 𝒽               (fun ε => ε / p ^ s) ?_ ?_ ?_ ?_
        · intro ε hε
          simp only [𝒬                , 𝒩             ] at hε ⊢
          rcases hε.2 with ⟨u, rfl⟩
          rw [𝒥                       u (pow_pos hp.pos s)]
          have hu1 : 1 ≤ u := by
            by_contra h0; have : u = 0 := by omega
            rw [this, mul_zero] at hε; omega
          have hu2 : u ≤ 7 * r := by
            have := hε.1.2
            have : p ^ s * u ≤ p ^ s * (7 * r) := by linarith
            exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos s)
          exact ⟨hu1, hu2⟩
        · intro ε₁ hε₁ ε₂ hε₂ heq
          simp only [𝒱             , 𝒬                ] at hε₁ hε₂
          rcases hε₁.2 with ⟨u₁, rfl⟩
          rcases hε₂.2 with ⟨u₂, rfl⟩
          dsimp only at heq
          rw [𝒥                       u₁ (pow_pos hp.pos s),
              𝒥                       u₂ (pow_pos hp.pos s)] at heq
          rw [heq]
        · intro u hu
          simp only [𝒱             , 𝒩             ] at hu
          refine ⟨p ^ s * u, ?_, by dsimp only; exact 𝒥                       u (pow_pos hp.pos s)⟩
          simp only [𝒱             , 𝒬                , 𝒩             ]
          have hps : 1 ≤ p ^ s := 𝔲              s p hp.pos
          exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨u, rfl⟩⟩
        · intro ε hε
          simp only [𝒬                , 𝒩             ] at hε
          rcases hε.2 with ⟨u, rfl⟩
          rw [𝒥                       u (pow_pos hp.pos s)]
          have hfactor : 7 * k * p ^ (s + 1) + p ^ s * u = p ^ s * (7 * k * p + u) := by
            rw [pow_succ']; ring
          rw [hfactor, 𝓿           , Nat.cast_pow, mul_inv]
      rw [hpart1, ← mul_assoc, mul_comm (q56 m : ℚ), mul_assoc, hm_eq]
      have hps_inv : q0 p (-(s : ℤ)) (((p : ℚ) ^ s)⁻¹) := by
        refine ⟨1, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
        rw [zpow_neg, zpow_natCast]; simp
      have ht := q5 hp hps_inv (q102 (k := k) hp hr1 hr_lt)
      exact q6 hp (by omega) ht
    · -- Part 2: ¬ p^s ∣ ε, so v_p(7*k*p^(s+1) + ε) < s
      rw [𝒻             ]
      refine q7 hp _ _ fun ε hε => ?_
      simp only [𝒬                , 𝒩             ] at hε
      have : Fact p.Prime := ⟨hp⟩
      have hv_lt : padicValNat p (7 * k * p ^ (s + 1) + ε) < s := by
        by_contra hge
        push Not at hge
        have hdvd1 : p ^ s ∣ 7 * k * p ^ (s + 1) + ε :=
          dvd_trans (pow_dvd_pow p hge) pow_padicValNat_dvd
        have hdvd2 : p ^ s ∣ 7 * k * p ^ (s + 1) :=
          dvd_mul_of_dvd_right (pow_dvd_pow p (𝓐           s)) _
        exact hε.2 ((𝓧                 hdvd2).mp hdvd1)
      have hm1 : 1 ≤ m := by rw [hm_eq]; omega
      have hva : q95 p ≤ padicValNat p (q56 m) + 1 := by
        unfold q95
        split_ifs with h2 h3
        · subst h2; have := q67 hm1; omega
        · subst h3; have := q68 hm1; omega
        · omega
      have h1 := q5 hp (q15 hp (n := q56 m))
        (q16 hp (n := 7 * k * p ^ (s + 1) + ε) (by omega))
      exact q6 hp (by omega) h1

/-- `p`-free harmonic sum `H_{N}^{(p)}`. -/
def q105 (p N : ℕ) : ℚ :=
  ∑ u ∈ (𝒪          1 N).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹

lemma q106 (p N : ℕ) (hp : 0 < p) :
    harmonic N = q105 p N + (p : ℚ)⁻¹ * harmonic (N / p) := by
  have hharm : ∀ K : ℕ, harmonic K = ∑ u ∈ 𝒪          1 K, (u : ℚ)⁻¹ := by
    intro K
    induction K with
    | zero => simp [harmonic]
    | succ K ih =>
      rw [harmonic_succ, ih]
      have hIcc : 𝒪          1 (K + 1) = insert (K + 1) (𝒪          1 K) := by
        ext x; simp only [𝒩             , 𝒵                ]; omega
      rw [hIcc, 𝒴                 (by simp only [𝒩             ]; omega), add_comm]
  rw [hharm N, hharm (N / p), q105,
      ← 𝓲                                    (𝒪          1 N) (fun u => ¬ p ∣ u)]
  congr 1
  simp only [not_not, 𝒻             ]
  refine 𝒽               (fun u => u / p) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [𝒬                , 𝒩             ] at hu ⊢
    rcases hu.2 with ⟨v, rfl⟩
    rw [𝒥                       v hp]
    have hv1 : 1 ≤ v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, mul_zero] at hu; omega
    have hv2 : v ≤ N / p := (𝒷                     hp).mpr (by linarith [hu.1.2])
    exact ⟨hv1, hv2⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [𝒱             , 𝒬                ] at hu₁ hu₂
    rcases hu₁.2 with ⟨v₁, rfl⟩
    rcases hu₂.2 with ⟨v₂, rfl⟩
    dsimp only at heq
    rw [𝒥                       v₁ hp, 𝒥                       v₂ hp] at heq
    rw [heq]
  · intro v hv
    simp only [𝒱             , 𝒩             ] at hv
    refine ⟨p * v, ?_, by dsimp only; exact 𝒥                       v hp⟩
    simp only [𝒱             , 𝒬                , 𝒩             ]
    have hv2 : p * v ≤ N := by
      have := (𝒷                     hp).mp hv.2
      linarith
    exact ⟨⟨by nlinarith, hv2⟩, ⟨v, rfl⟩⟩
  · intro u hu
    simp only [𝒬                ] at hu
    rcases hu.2 with ⟨v, rfl⟩
    rw [𝒥                       v hp, 𝓿           , mul_inv]

lemma q107 {p N : ℕ} (hp : p.Prime) :
    q0 p 0 (q105 p N) := by
  unfold q105
  refine q7 hp _ _ fun u hu => ?_
  simp only [𝒬                , 𝒩             ] at hu
  have : ((u : ℚ)⁻¹) = (1 : ℚ) / (u : ℚ) := by ring
  rw [this]
  exact q13 hp (q10 p hp) (by omega) hu.2

/-- For `p = 3`, `H_{3*N}^{(3)} ∈ 3 ℤ_{(3)}` (by pairing `3t+1` and `3t+2`). -/
lemma q108 (N : ℕ) : q0 3 1 (q105 3 (3 * N)) := by
  induction N with
  | zero => simp [q105]; exact q1 3 1 𝒰              
  | succ N ih =>
    unfold q105 at ih ⊢
    have hset : (𝒪          1 (3 * (N + 1))).filter (fun u => ¬ 3 ∣ u) =
        insert (3 * N + 2) (insert (3 * N + 1) ((𝒪          1 (3 * N)).filter (fun u => ¬ 3 ∣ u))) := by
      ext u; simp only [𝒬                , 𝒩             , 𝒵                ]; omega
    rw [hset, 𝒴                 (by simp only [𝒵                , 𝒬                , 𝒩             ]; omega),
        𝒴                 (by simp only [𝒬                , 𝒩             ]; omega)]
    have hpair : ((3 * N + 2 : ℕ) : ℚ)⁻¹ + ((3 * N + 1 : ℕ) : ℚ)⁻¹ =
        ((3 * (2 * N + 1) : ℕ) : ℚ) / (((3 * N + 1) * (3 * N + 2) : ℕ) : ℚ) := by
      have h1 : ((3 * N + 1 : ℕ) : ℚ) ≠ 0 := 𝒦.mpr                (by omega)
      have h2 : ((3 * N + 2 : ℕ) : ℚ) ≠ 0 := 𝒦.mpr                (by omega)
      push_cast; field_simp [h1, h2]; ring
    rw [← add_assoc, hpair]
    apply q3 𝒰               _ ih
    refine q13 𝒰              
      (q14 (k := 1) 𝒰               ⟨2 * N + 1, by ring⟩)
      (mul_ne_zero (by omega) (by omega)) ?_
    intro h
    rcases 𝒰.dvd_mul.mp               h with ⟨t, ht⟩ | ⟨t, ht⟩ <;> omega

/-! ## Section 7: Wronskian congruence, `Integral 7 54`, and main disproof -/

lemma q109 (j : ℕ) : PowerSeries.coeff j (OMA.S_oeis_a131657.A 7) = (q56 j : ℚ) := by
  simp [OMA.S_oeis_a131657.A, q62]

lemma q110 (j : ℕ) :
    PowerSeries.coeff j (OMA.S_oeis_a131657.B 7) = (q56 j : ℚ) * harmonic (7 * j) := by
  simp [OMA.S_oeis_a131657.B, q62]

lemma q111 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    q0 p (1 + (padicValNat p 54 : ℤ))
      (PowerSeries.coeff n
        (OMA.S_oeis_a131657.A 7 * q31 p (OMA.S_oeis_a131657.B 7) -
         PowerSeries.C (p : ℚ) * q31 p (OMA.S_oeis_a131657.A 7) * OMA.S_oeis_a131657.B 7)) := by
  rw [q96 hp]
  set K := n / p
  set r := n % p
  have hn_eq : n = r + p * K := by rw [add_comm, 𝓛              ]
  have hr_lt : r < p := 𝓫          n hp.pos
  -- Compute coeff n explicitly as ∑ k ∈ range (K + 1), q56(r + p*k) * q56(K - k) * (H_{7*(K - k)} - p * H_{7*(r + p*k)})
  have hcoeff : PowerSeries.coeff n
      (OMA.S_oeis_a131657.A 7 * q31 p (OMA.S_oeis_a131657.B 7) -
       PowerSeries.C (p : ℚ) * q31 p (OMA.S_oeis_a131657.A 7) * OMA.S_oeis_a131657.B 7) =
      ∑ k ∈ 𝒜            (K + 1),
        (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) *
          (harmonic (7 * (K - k)) - (p : ℚ) * harmonic (7 * (r + p * k))) := by
    rw [map_sub, mul_assoc (PowerSeries.C (p : ℚ)), PowerSeries.coeff_C_mul,
        q30, q30]
    have hterm1 : ∑ i ∈ 𝒜            (n + 1),
        PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
          PowerSeries.coeff (n - i) (q31 p (OMA.S_oeis_a131657.B 7)) =
        ∑ k ∈ 𝒜            (K + 1),
          (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * harmonic (7 * (K - k)) := by
      have hfilt : ∑ i ∈ 𝒜            (n + 1),
          PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
            PowerSeries.coeff (n - i) (q31 p (OMA.S_oeis_a131657.B 7)) =
          ∑ i ∈ (𝒜            (n + 1)).filter (fun i => p ∣ n - i),
            PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
              PowerSeries.coeff (n - i) (q31 p (OMA.S_oeis_a131657.B 7)) := by
        rw [𝓹                ]
        refine 𝒯                rfl fun i _ => ?_
        by_cases h : p ∣ n - i
        · rw [if_pos h]
        · rw [if_neg h, q32, if_neg h, mul_zero]
      rw [hfilt]
      refine 𝒽               (fun i => K - (n - i) / p) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [𝒬                , 𝒞               ] at hi ⊢
        have : K - (n - i) / p ≤ K := 𝓼          _ _
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [𝒱             , 𝒬                , 𝒞               ] at hi₁ hi₂
        dsimp only at heq
        rcases hi₁.2 with ⟨j₁, hj₁⟩
        rcases hi₂.2 with ⟨j₂, hj₂⟩
        rw [hj₁, hj₂, 𝒥                       j₁ hp.pos, 𝒥                       j₂ hp.pos] at heq
        have hj1_le : j₁ ≤ K := by
          have : p * j₁ ≤ n := by omega
          exact (𝒷                     hp.pos).mpr (by linarith)
        have hj2_le : j₂ ≤ K := by
          have : p * j₂ ≤ n := by omega
          exact (𝒷                     hp.pos).mpr (by linarith)
        have hj_eq : j₁ = j₂ := by omega
        have hi1_le : i₁ ≤ n := by omega
        have hi2_le : i₂ ≤ n := by omega
        rw [hj_eq] at hj₁; omega
      · intro k hk
        simp only [𝒱             , 𝒞               ] at hk
        have hpk_le : p * k ≤ p * K := 𝒹                   p (by omega)
        have hsub : n - (r + p * k) = p * (K - k) := by
          have : p * (K - k) + (r + p * k) = n := by
            rw [hn_eq, 𝓎                       ]; omega
          omega
        refine ⟨r + p * k, ?_, ?_⟩
        · simp only [𝒱             , 𝒬                , 𝒞               ]
          exact ⟨by rw [hn_eq]; omega, ⟨K - k, hsub⟩⟩
        · dsimp only
          rw [hsub, 𝒥                       (K - k) hp.pos]
          omega
      · intro i hi
        simp only [𝒬                , 𝒞               ] at hi
        rcases hi.2 with ⟨j, hj⟩
        have hj_le : j ≤ K := by
          have : p * j ≤ n := by omega
          exact (𝒷                     hp.pos).mpr (by linarith)
        have hpj_le : p * j ≤ p * K := 𝒹                   p hj_le
        have hi_eq : i = r + p * (K - j) := by
          have : p * j + (r + p * (K - j)) = n := by
            rw [hn_eq, 𝓎                       ]; omega
          omega
        rw [hj, q32, if_pos ⟨j, rfl⟩, 𝒥                       j hp.pos,
            𝓩                hj_le, ← hi_eq, q109, q110]
        ring
    have hterm2 : ∑ i ∈ 𝒜            (n + 1),
        PowerSeries.coeff i (q31 p (OMA.S_oeis_a131657.A 7)) *
          PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) =
        ∑ k ∈ 𝒜            (K + 1),
          (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * harmonic (7 * (r + p * k)) := by
      have hfilt : ∑ i ∈ 𝒜            (n + 1),
          PowerSeries.coeff i (q31 p (OMA.S_oeis_a131657.A 7)) *
            PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) =
          ∑ i ∈ (𝒜            (n + 1)).filter (fun i => p ∣ i),
            PowerSeries.coeff i (q31 p (OMA.S_oeis_a131657.A 7)) *
              PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) := by
        rw [𝓹                ]
        refine 𝒯                rfl fun i _ => ?_
        by_cases h : p ∣ i
        · rw [if_pos h]
        · rw [if_neg h, q32, if_neg h, zero_mul]
      rw [hfilt]
      refine 𝒽               (fun i => K - i / p) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [𝒬                , 𝒞               ] at hi ⊢
        have : K - i / p ≤ K := 𝓼          _ _
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [𝒱             , 𝒬                , 𝒞               ] at hi₁ hi₂
        dsimp only at heq
        rcases hi₁.2 with ⟨j₁, rfl⟩
        rcases hi₂.2 with ⟨j₂, rfl⟩
        rw [𝒥                       j₁ hp.pos, 𝒥                       j₂ hp.pos] at heq
        have hj1_le : j₁ ≤ K := by nlinarith
        have hj2_le : j₂ ≤ K := by nlinarith
        have : j₁ = j₂ := by omega
        rw [this]
      · intro k hk
        simp only [𝒱             , 𝒞               ] at hk
        refine ⟨p * (K - k), ?_, ?_⟩
        · simp only [𝒱             , 𝒬                , 𝒞               ]
          have : p * (K - k) ≤ p * K := 𝒹                   p (𝓼          K k)
          exact ⟨by rw [hn_eq]; omega, ⟨K - k, rfl⟩⟩
        · dsimp only
          rw [𝒥                       (K - k) hp.pos]
          omega
      · intro i hi
        simp only [𝒬                , 𝒞               ] at hi
        rcases hi.2 with ⟨j, rfl⟩
        have hj_le : j ≤ K := by
          have : p * j ≤ n := by omega
          exact (𝒷                     hp.pos).mpr (by linarith)
        have hpj_le : p * j ≤ p * K := 𝒹                   p hj_le
        have hsub : n - p * j = r + p * (K - j) := by
          have : p * j + (r + p * (K - j)) = n := by
            rw [hn_eq, 𝓎                       ]; omega
          omega
        rw [q32, if_pos ⟨j, rfl⟩, 𝒥                       j hp.pos,
            𝓩                hj_le, hsub, q109, q110]
        ring
    rw [hterm1, hterm2, 𝒻             , ← 𝓅                     ]
    refine 𝒯                rfl fun k _ => by ring
  rw [hcoeff]
  -- Split into Part 1 (harmonic reduction) and Part 2 (Dwork block sum)
  have hsplit : ∑ k ∈ 𝒜            (K + 1),
      (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) *
        (harmonic (7 * (K - k)) - (p : ℚ) * harmonic (7 * (r + p * k))) =
      (∑ k ∈ 𝒜            (K + 1),
        (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) *
          (harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k)))) +
      (∑ k ∈ 𝒜            (K + 1),
        (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) *
          (harmonic (7 * (K - k)) - harmonic (7 * k))) := by
    rw [← 𝓔                     ]
    refine 𝒯                rfl fun k _ => by ring
  rw [hsplit]
  apply q3 hp
  · -- Part 1: term-by-term q0 p (1 + q95 p)
    refine q7 hp _ _ fun k _ => ?_
    have hhp : (p : ℚ) * harmonic (7 * (r + p * k)) - harmonic (7 * k) =
        (p : ℚ) * (q105 p (7 * k * p) +
          ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
      have hle : 7 * k * p ≤ 7 * (r + p * k) := by nlinarith
      have hsub : 7 * (r + p * k) - 7 * k * p = 7 * r := by
        have : 7 * (r + p * k) = 7 * k * p + 7 * r := by ring
        omega
      have h1 : harmonic (7 * (r + p * k)) =
          harmonic (7 * k * p) + ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹ := by
        have := q103 hle
        rw [hsub] at this; linarith
      have h2 := q106 p (7 * k * p) hp.pos
      rw [𝔤                  (7 * k) hp.pos] at h2
      have hp0 : (p : ℚ) ≠ 0 := 𝒦.mpr                hp.ne_zero
      rw [h1, h2]
      field_simp [hp0]; ring
    have hre : (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) *
        (harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k))) =
        -(p : ℚ) * ((q56 (K - k) : ℚ) *
          ((q56 (r + p * k) : ℚ) * q105 p (7 * k * p) +
           (q56 (r + p * k) : ℚ) * ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹)) := by
      have : harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k)) =
          -((p : ℚ) * harmonic (7 * (r + p * k)) - harmonic (7 * k)) := by ring
      rw [this, hhp]; ring
    rw [hre, neg_mul]
    apply q2
    rw [add_comm 1 (q95 p : ℤ), q11 hp]
    have hA : q0 p (q95 p : ℤ) ((q56 (r + p * k) : ℚ) * q105 p (7 * k * p)) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [q105]; exact q1 p _ hp
      · have hpos : 1 ≤ r + p * k := by
          have : 1 ≤ p * k := 𝓗.mpr                      (mul_ne_zero hp.ne_zero hk0)
          omega
        by_cases hp2 : p = 2
        · subst hp2
          have h1 := q5 𝒶             (q15 𝒶             (n := q56 (r + 2 * k)))
            (q107 𝒶             (N := 7 * k * 2))
          have h2 := q67 hpos
          exact q6 (e₁ := (q95 2 : ℤ)) 𝒶             (by simp [q95]; omega) h1
        · by_cases hp3 : p = 3
          · subst hp3
            have h1 := q5 𝒰               (q15 𝒰               (n := q56 (r + 3 * k)))
              (show q0 3 1 (q105 3 (7 * k * 3)) from by
                rw [mul_comm (7 * k) 3]; exact q108 (7 * k))
            have h2 := q68 hpos
            exact q6 (e₁ := (q95 3 : ℤ)) 𝒰               (by simp [q95]; omega) h1
          · have hev : q95 p = 0 := by simp [q95, hp2, hp3]
            rw [hev, 𝔊            ]
            simpa using q5 hp (q9 p hp (q56 (r + p * k)))
              (q107 hp (N := 7 * k * p))
    have hB : q0 p (q95 p : ℤ)
        ((q56 (r + p * k) : ℚ) * ∑ u ∈ 𝒪          1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp; exact q1 p _ hp
      · have hr1 : 1 ≤ r := 𝓗.mpr                      hr0
        have hcomm : r + p * k = k * p + r := by ring
        rw [hcomm]
        exact q102 hp hr1 hr_lt
    simpa using q5 hp (q9 p hp (q56 (K - k))) (q3 hp hA hB)
  · -- Part 2: rewrite as ∑ k < p^R, H_{7k} * q82 p r k K and apply q94 + q93 + q104
    have hU_sum : ∑ k ∈ 𝒜            (K + 1),
        (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * (harmonic (7 * (K - k)) - harmonic (7 * k)) =
        ∑ k ∈ 𝒜            (K + 1), harmonic (7 * k) * q82 p r k (K : ℤ) := by
      have h1 : ∑ k ∈ 𝒜            (K + 1),
          (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * harmonic (7 * (K - k)) =
          ∑ k ∈ 𝒜            (K + 1),
          (q56 (r + p * (K - k)) : ℚ) * (q56 k : ℚ) * harmonic (7 * k) := by
        refine 𝒽               (fun k => K - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒞               ] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [𝒱             , 𝒞               ] at hk₁ hk₂
          dsimp only at heq; omega
        · intro k hk
          simp only [𝒱             , 𝒞               ] at hk
          refine ⟨K - k, by simp only [𝒱             , 𝒞               ]; omega, by dsimp only; omega⟩
        · intro k hk
          simp only [𝒞               ] at hk
          have hkk : K - (K - k) = k := by omega
          rw [hkk]
      have h2 : ∑ k ∈ 𝒜            (K + 1),
          (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * (harmonic (7 * (K - k)) - harmonic (7 * k)) =
          (∑ k ∈ 𝒜            (K + 1), (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * harmonic (7 * (K - k))) -
          (∑ k ∈ 𝒜            (K + 1), (q56 (r + p * k) : ℚ) * (q56 (K - k) : ℚ) * harmonic (7 * k)) := by
        rw [← 𝓅                     ]
        refine 𝒯                rfl fun k _ => by ring
      rw [h2, h1, ← 𝓅                     ]
      refine 𝒯                rfl fun k hk => ?_
      have hk_le : k ≤ K := 𝓇.mp               (𝒞.mp                hk)
      unfold q82
      rw [dif_pos ⟨𝓢                  K, by omega⟩, 𝔨                ]
      ring
    rw [hU_sum]
    set R := K + 1
    have hKR : K < p ^ R := q46 hp
    have hext : ∑ k ∈ 𝒜            (K + 1), harmonic (7 * k) * q82 p r k (K : ℤ) =
        ∑ k ∈ 𝒜            (p ^ R), harmonic (7 * k) * q82 p r k (K : ℤ) := by
      refine 𝓣                 (𝓥                 (by omega)) fun k hk hkn => ?_
      simp only [𝒞               ] at hk hkn
      rw [q85 p r k (by omega), mul_zero]
    rw [hext, q94 hp.pos (fun k => harmonic (7 * k)) (fun k => q82 p r k (K : ℤ)) R]
    simp only [mul_zero, harmonic_zero, zero_mul, zero_add]
    refine q7 hp _ _ fun s _ => q7 hp _ _ fun m _ => ?_
    have hblock : q0 p ((s + 1 : ℤ) + (padicValNat p (q56 m) : ℤ))
        (∑ k ∈ 𝒢          (m * p ^ s) ((m + 1) * p ^ s), q82 p r k (K : ℤ)) :=
      q93 hp hr_lt s m (K : ℤ)
    have hharm := q104 hp s m
    have hharm_div : q0 p ((q95 p : ℤ) - (s : ℤ) - (padicValNat p (q56 m) : ℤ))
        (harmonic (7 * (m * p ^ s)) - harmonic (7 * ((m / p) * p ^ (s + 1)))) := by
      have ha_ne : (q56 m : ℚ) ≠ 0 := 𝒦.mpr                (q60 m)
      have h1 := q17 hp (q60 m) hharm
      have h2 : (q56 m : ℚ) * (harmonic (7 * m * p ^ s) - harmonic (7 * (m / p) * p ^ (s + 1))) / (q56 m : ℚ) =
          harmonic (7 * (m * p ^ s)) - harmonic (7 * ((m / p) * p ^ (s + 1))) := by
        rw [mul_div_cancel_left₀ _ ha_ne, mul_assoc, mul_assoc]
      rwa [h2] at h1
    have hprod := q5 hp hharm_div hblock
    exact q6 hp (by omega) hprod

theorem q112 : OMA.S_oeis_a131657.Integral 7 54 := by
  apply q55 (by norm_num : (54 : ℕ) ≠ 0)
  · simp [OMA.S_oeis_a131657.A]
  · simp [OMA.S_oeis_a131657.B]
  · intro p hp m
    rw [q109]
    exact q9 p hp (q56 m)
  · intro p hp m
    exact q111 hp m

end OeisA131657Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131657.main) := by
  intro h
  obtain ⟨k, hk_eq, hk_max⟩ := h 7 (by omega)
  have hxi : OMA.S_oeis_a131657.Xi 7 = 1 / 140 := by
    simp [OMA.S_oeis_a131657.Xi]
  rw [hxi] at hk_eq
  have hk36 : k = 36 := by
    have : (k : ℚ) = 36 := by
      rw [hk_eq]
      norm_num [Nat.factorial]
    exact_mod_cast this
  have h54 : 54 ≤ k := hk_max.2 ⟨by omega, OeisA131657Disproof.q112⟩
  omega

