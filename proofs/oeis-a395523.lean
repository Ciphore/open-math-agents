import OMAStatements.S_oeis_a395523
import Mathlib
open Finset renaming sup_le → 𝓒,prod_subset → 𝓩,not_nonempty_iff_eq_empty → 𝓮,le_sup → 𝓶,exists_mem_eq_sup → 𝓷,prod_singleton → 𝓺,sup_union → 𝔇,sup_empty → 𝔈,Ico → 𝔖,sup_singleton → 𝔤,sup_mono → 𝔥,sum_range_succ → 𝔦,sum_range_eq_add_Ico → 𝔧,sum_empty → 𝔨,sum_congr → 𝔩,range_zero → 𝔪,range → 𝔫,prod_pair → 𝔬,mem_union → 𝔭,mem_attach → 𝔮,mem_Ico → 𝔯,dvd_sum → 𝔰
open Function renaming iterate_succ_apply' → 𝒞,iterate_add_apply → 𝒥,iterate_mul → 𝓃,iterate_zero → 𝓸
open Int renaming modEq_iff_dvd → 𝒜,ofNat_dvd → 𝒢,fib_natCast → 𝒪,fib_add_two → 𝒲,modEq_zero_iff_dvd → 𝒽,emod_nonneg → 𝓁,natCast_modEq_iff → 𝓂,emod_emod_of_dvd → 𝓅,emod_lt_of_pos → 𝓈,natAbs_natCast → 𝓍,toNat_of_nonneg → 𝓚,fib_add → 𝓠,mul_ediv_cancel' → 𝓨,modEq_one → 𝓬,le_of_dvd → 𝓭,natCast_emod → 𝓱,emod_emod → 𝓹,emod_eq_zero_of_dvd → 𝓻,natAbs_dvd_natAbs → 𝓿,fib_neg → 𝔁,cast → 𝔒
open Int.ModEq renaming refl → 𝒦
open Matrix renaming smul_apply → 𝒬,add_apply → 𝒰,cons_val_zero → 𝒵,cons_val_one → 𝒷,of_apply → 𝒸,mul_apply → 𝒾,one_apply_ne → 𝓗,mul_add → 𝓥,one_apply_eq → 𝓧,det_one → 𝓴,det_fin_two → 𝓾,of → 𝔄,mul_assoc → 𝔅,det_pow → 𝔍,add_mul → 𝔎,sum_apply → 𝔜,one_apply → 𝔞,head_cons → 𝔟,det_smul → 𝔡,det_mul → 𝔢,det → 𝔣
open Nat renaming prime_of_mem_primeFactors → 𝒩,dvd_of_mem_primeFactors → 𝒯,cast_ofNat → 𝒱,le_of_dvd → 𝒳,exists_eq_add_of_le' → 𝒶,strong_induction_on → 𝒹,prime_dvd_prime_iff_eq → 𝒻,prime_five → 𝒿,prime_iff_prime_int → 𝓆,cast_pow → 𝓊,exists_prime_and_dvd → 𝓌,prod_factorization_pow_eq_self → 𝓎,mul_div_right → 𝓏,dvd_lcm_right → 𝓐,dvd_of_mod_eq_zero → 𝓑,mod_eq_of_lt → 𝓓,dvd_lcm_left → 𝓔,prime_two → 𝓖,prime_three → 𝓘,ordProj_dvd → 𝓙,mod_lt → 𝓛,support_factorization → 𝓜,cast_one → 𝓢,eq_zero_of_le_zero → 𝓣,factorization_pow → 𝓦,mul_div_cancel' → 𝓪,factorization_eq_zero_of_not_dvd → 𝓫,cast_add → 𝓯,dvd_antisymm → 𝓰,lcm_dvd → 𝓲,div_pos → 𝓳,div_add_mod → 𝓵,zero_max → 𝓼,mul_succ → 𝓽,sInf_le → 𝔀,mem_primeFactors → 𝔂,le_sub_one_of_lt → 𝔃,pos_of_ne_zero → 𝔉,gcd_dvd_right → 𝔊,gcd_dvd_left → 𝔏,lcm_ne_zero → 𝔐,even_or_odd → 𝔑,cast_zero → 𝔓,cast_succ → 𝔔,sInf_mem → 𝔗,gcd_comm → 𝔘,cast_mul → 𝔙
open Nat.Coprime renaming pow_left → 𝒴,pow_right → 𝓇
open Nat.Prime renaming factorization_pos_of_dvd → 𝓀,pow_dvd_iff_le_factorization → 𝓉,dvd_iff_one_le_factorization → 𝔚
open ZMod renaming natCast_eq_zero_iff → 𝓋,pow_card_sub_one_eq_one → 𝔲,pow_card → 𝔳,natCast_eq_natCast_iff' → 𝔴


-- Problem: A395523: a(n) is the period of {F^(m) mod n} (a sequence of functions Z -> Z/nZ), where F^(m) means the m-th iteration of the Fibonacci seq
-- Upstream: formal-conjectures statements/oeis-a395523.lean:0 (declaration OMA.S_oeis_a395523.main)
-- Credit: @walterreade (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A395523Proof

open OMA.S_oeis_a395523

/-! ### Part 1: Basic Fibonacci, Q-matrix, and Pisano Period Properties -/

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

def Q : Mat2 := !![1, 1; 1, 0]

def fibMat (k : ℤ) : Mat2 := !![Int.fib (k + 1), Int.fib k; Int.fib k, Int.fib (k - 1)]

lemma Q_pow_eq_fibMat (n : ℕ) : Q ^ n = fibMat (n : ℤ) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    rw [pow_succ, ih]
    have h1 := 𝒲               ((n : ℤ) - 1)
    have h2 := 𝒲               (n : ℤ)
    have e1 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by omega
    have e2 : (n : ℤ) - 1 + 1 = (n : ℤ) := by omega
    have e3 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
    have e4 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have e5 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e1, e2] at h1
    ext i j
    have e3' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by omega
    match i, j with
    | 0, 0 =>
      simp only [Q, fibMat, 𝒾               , Fin.sum_univ_two, 𝒸              ,
        𝒵                   , 𝒷                  , e4, e3']
      linarith
    | 0, 1 =>
      simp only [Q, fibMat, 𝒾               , Fin.sum_univ_two, 𝒸              ,
        𝒵                   , 𝒷                  , e4]
      linarith
    | 1, 0 =>
      simp only [Q, fibMat, 𝒾               , Fin.sum_univ_two, 𝒸              ,
        𝒵                   , 𝒷                  , e4]
      linarith
    | 1, 1 =>
      simp only [Q, fibMat, 𝒾               , Fin.sum_univ_two, 𝒸              ,
        𝒵                   , 𝒷                  , e5]
      linarith

lemma smul_mat_pow (c : ℤ) (X : Mat2) (n : ℕ) : (c • X) ^ n = (c ^ n) • (X ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]

lemma mul_natCast_mat (X : Mat2) (c : ℕ) : X * (c : Mat2) = (c : ℤ) • X := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [𝔔            , mul_add, mul_one, ih, 𝔔            , add_smul, one_smul]

lemma int_lcm_dvd {a b : ℕ} {z : ℤ} (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) :
    ((Nat.lcm a b : ℕ) : ℤ) ∣ z := by
  rw [← 𝓿                    ] at ha hb ⊢
  simp only [𝓍                 ] at ha hb ⊢
  exact 𝓲           ha hb

lemma fibMat_mul (a b : ℤ) : fibMat a * fibMat b = fibMat (a + b) := by
  ext i j
  have h00 : Int.fib (a + 1) * Int.fib (b + 1) + Int.fib a * Int.fib b = Int.fib (a + b + 1) := by
    have := 𝓠           (a + 1) b
    have h1 : a + 1 - 1 = a := by omega
    have h2 : a + 1 + b = a + b + 1 := by omega
    rw [h1, h2] at this
    linarith
  have h01 : Int.fib (a + 1) * Int.fib b + Int.fib a * Int.fib (b - 1) = Int.fib (a + b) := by
    have := 𝓠           (b : ℤ) (a : ℤ)
    rw [add_comm] at this
    linarith
  have h10 : Int.fib a * Int.fib (b + 1) + Int.fib (a - 1) * Int.fib b = Int.fib (a + b) := by
    have := 𝓠           a b
    linarith
  have h11 : Int.fib a * Int.fib b + Int.fib (a - 1) * Int.fib (b - 1) = Int.fib (a + b - 1) := by
    have := 𝓠           a (b - 1)
    have h1 : b - 1 + 1 = b := by omega
    have h2 : a + (b - 1) = a + b - 1 := by omega
    rw [h1, h2] at this
    linarith
  fin_cases i <;> fin_cases j <;>
    simp [fibMat, 𝒾               , Fin.sum_univ_two] <;> linarith

lemma fibMat_det (k : ℤ) : (fibMat k).det = (-1 : ℤ) ^ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [← Q_pow_eq_fibMat, 𝔍             ]
    have hQ : Q.det = -1 := by decide
    rw [hQ]; simp
  · have hneg : fibMat (-(n : ℤ)) * fibMat (n : ℤ) = 1 := by
      rw [fibMat_mul, neg_add_cancel]
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hdet := congrArg 𝔣          hneg
    rw [𝔢             , 𝓴             , ← Q_pow_eq_fibMat, 𝔍             ] at hdet
    have hQ : Q.det = -1 := by decide
    rw [hQ] at hdet
    have hpow : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
      rw [← mul_pow]; norm_num
    have heq : (fibMat (-(n : ℤ))).det = (-1 : ℤ) ^ n := by
      calc (fibMat (-(n : ℤ))).det = (fibMat (-(n : ℤ))).det * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) := by rw [hpow, mul_one]
        _ = ((fibMat (-(n : ℤ))).det * (-1 : ℤ) ^ n) * (-1 : ℤ) ^ n := by ring
        _ = 1 * (-1 : ℤ) ^ n := by rw [hdet]
        _ = (-1 : ℤ) ^ n := one_mul _
    simpa using heq

lemma fib_neg_even {x : ℤ} (hx : Even x) : Int.fib (-x) = -Int.fib x := by
  rw [𝔁          , if_pos hx]

lemma fib_neg_odd {x : ℤ} (hx : Odd x) : Int.fib (-x) = Int.fib x := by
  rw [𝔁          , if_neg (Int.not_even_iff_odd.mpr hx)]

/-- Lucas number `L_k = F_{k+1} + F_{k-1}`. -/
def lucas (k : ℤ) : ℤ := Int.fib (k + 1) + Int.fib (k - 1)

lemma fib_two_mul_eq_mul_lucas (k : ℤ) : Int.fib (2 * k) = Int.fib k * lucas k := by
  rw [Int.fib_two_mul, lucas]
  have h := 𝒲               (k - 1)
  have h1 : k - 1 + 2 = k + 1 := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at h
  rw [h]; ring

lemma fib_sub_add_identities (s d : ℤ) :
    (Even d → Int.fib (s + d) - Int.fib (s - d) = Int.fib d * lucas s ∧
              Int.fib (s + d) + Int.fib (s - d) = lucas d * Int.fib s) ∧
    (Odd d → Int.fib (s + d) + Int.fib (s - d) = Int.fib d * lucas s ∧
             Int.fib (s + d) - Int.fib (s - d) = lucas d * Int.fib s) := by
  have h1 : Int.fib (s + d) = Int.fib (s - 1) * Int.fib d + Int.fib s * Int.fib (d + 1) :=
    𝓠           s d
  have h2 : Int.fib (s - d) = Int.fib (s - 1) * Int.fib (-d) + Int.fib s * Int.fib (-d + 1) := by
    rw [sub_eq_add_neg]; exact 𝓠           s (-d)
  have hneg1 : Int.fib (-d + 1) = Int.fib (-(d - 1)) := by ring_nf
  have hstep_d : Int.fib (d + 1) = Int.fib d + Int.fib (d - 1) := by
    have := 𝒲               (d - 1); ring_nf at this ⊢; linarith
  have hstep_s : Int.fib (s + 1) = Int.fib s + Int.fib (s - 1) := by
    have := 𝒲               (s - 1); ring_nf at this ⊢; linarith
  constructor
  · intro hd
    have hdm1 : Odd (d - 1) := hd.sub_odd odd_one
    rw [fib_neg_even hd, hneg1, fib_neg_odd hdm1] at h2
    rw [lucas, lucas]
    constructor
    · rw [h1, h2, hstep_d, hstep_s]; ring
    · rw [h1, h2, hstep_d]; ring
  · intro hd
    have hdm1 : Even (d - 1) := hd.sub_odd odd_one
    rw [fib_neg_odd hd, hneg1, fib_neg_even hdm1] at h2
    rw [lucas, lucas]
    constructor
    · rw [h1, h2, hstep_d, hstep_s]; ring
    · rw [h1, h2, hstep_d]; ring

/-- Key consequence of the Fibonacci sum/difference identities:
if a prime `p` divides `F_v - F_u` or `F_v + F_u` for same-parity `u, v`,
then `p` divides `F_{v - u}` or `F_{v + u}`. -/
lemma prime_dvd_fib_sub_or_add {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (hpar : (u + v) % 2 = 0)
    (h : (p : ℤ) ∣ (Int.fib v - Int.fib u) ∨ (p : ℤ) ∣ (Int.fib v + Int.fib u)) :
    (p : ℤ) ∣ Int.fib (v - u) ∨ (p : ℤ) ∣ Int.fib (v + u) := by
  set s := (v + u) / 2
  set d := (v - u) / 2
  have hv : s + d = v := by omega
  have hu : s - d = u := by omega
  have h2d : 2 * d = v - u := by omega
  have h2s : 2 * s = v + u := by omega
  have hident := fib_sub_add_identities s d
  have hpZ : Prime (p : ℤ) := 𝓆.mp                       hp
  have hprod : (p : ℤ) ∣ Int.fib d * lucas s ∨ (p : ℤ) ∣ lucas d * Int.fib s := by
    rcases Int.even_or_odd d with hd | hd
    · obtain ⟨hsub, hadd⟩ := hident.1 hd
      rw [hv, hu] at hsub hadd
      rcases h with h1 | h2
      · left; rwa [← hsub]
      · right; rwa [← hadd]
    · obtain ⟨hadd, hsub⟩ := hident.2 hd
      rw [hv, hu] at hsub hadd
      rcases h with h1 | h2
      · right; rwa [← hsub]
      · left; rwa [← hadd]
  rcases hprod with h1 | h2
  · rcases hpZ.dvd_or_dvd h1 with hdvd | hdvd
    · left; rw [← h2d, fib_two_mul_eq_mul_lucas]; exact dvd_mul_of_dvd_left hdvd _
    · right; rw [← h2s, fib_two_mul_eq_mul_lucas]; exact dvd_mul_of_dvd_right hdvd _
  · rcases hpZ.dvd_or_dvd h2 with hdvd | hdvd
    · left; rw [← h2d, fib_two_mul_eq_mul_lucas]; exact dvd_mul_of_dvd_right hdvd _
    · right; rw [← h2s, fib_two_mul_eq_mul_lucas]; exact dvd_mul_of_dvd_left hdvd _

/-- Congruence of `Mat2` modulo `m : ℕ` (entrywise). -/
def MatModEq (m : ℕ) (A B : Mat2) : Prop :=
  ∀ i j : Fin 2, A i j ≡ B i j [ZMOD (m : ℤ)]

lemma matModEq_refl (m : ℕ) (A : Mat2) : MatModEq m A A := fun _ _ => 𝒦              _

lemma matModEq_symm {m : ℕ} {A B : Mat2} (h : MatModEq m A B) : MatModEq m B A :=
  fun i j => (h i j).symm

lemma matModEq_trans {m : ℕ} {A B C : Mat2} (h1 : MatModEq m A B) (h2 : MatModEq m B C) :
    MatModEq m A C :=
  fun i j => (h1 i j).trans (h2 i j)

lemma matModEq_mul {m : ℕ} {A1 A2 B1 B2 : Mat2}
    (hA : MatModEq m A1 A2) (hB : MatModEq m B1 B2) :
    MatModEq m (A1 * B1) (A2 * B2) := by
  intro i j
  simp only [𝒾               , Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

lemma matModEq_pow {m : ℕ} {A B : Mat2} (h : MatModEq m A B) (k : ℕ) :
    MatModEq m (A ^ k) (B ^ k) := by
  induction k with
  | zero => exact matModEq_refl m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact matModEq_mul ih h

lemma matModEq_of_dvd {m n : ℕ} (hmn : m ∣ n) {A B : Mat2} (h : MatModEq n A B) :
    MatModEq m A B :=
  fun i j => (h i j).of_dvd (𝒢.mpr             hmn)

lemma matModEq_one_iff_fib (n t : ℕ) :
    MatModEq n (Q ^ t) 1 ↔ Nat.fib t % n = 0 ∧ Nat.fib (t + 1) % n = 1 % n := by
  rw [Q_pow_eq_fibMat]
  have hstep : Int.fib ((t : ℤ) - 1) = Int.fib ((t : ℤ) + 1) - Int.fib (t : ℤ) := by
    have := 𝒲               ((t : ℤ) - 1); ring_nf at this ⊢; linarith
  constructor
  · intro h
    have h01 := h 0 1
    have h00 := h 0 0
    simp only [fibMat, 𝒸              , 𝒵                   , 𝒷                  ,
      𝓗                   (by decide : (0 : Fin 2) ≠ 1),
      𝓧                  ] at h01 h00
    have h01' : (Nat.fib t : ℤ) ≡ (0 : ℤ) [ZMOD (n : ℤ)] := by
      simpa [𝒪              ] using h01
    have h00' : (Nat.fib (t + 1) : ℤ) ≡ (1 : ℤ) [ZMOD (n : ℤ)] := by
      have : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, 𝒪              ] at h00
      exact h00
    constructor
    · exact_mod_cast 𝓂.mp                     h01'
    · exact_mod_cast 𝓂.mp                     h00'
  · rintro ⟨h0, h1⟩
    have h0Z : Int.fib (t : ℤ) ≡ 0 [ZMOD (n : ℤ)] := by
      rw [𝒪              ]; exact 𝓂.mpr                     h0
    have h1Z : Int.fib ((t : ℤ) + 1) ≡ 1 [ZMOD (n : ℤ)] := by
      have : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, 𝒪              ]; exact 𝓂.mpr                     h1
    have hm1Z : Int.fib ((t : ℤ) - 1) ≡ 1 [ZMOD (n : ℤ)] := by
      rw [hstep]; simpa using h1Z.sub h0Z
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fibMat, 𝒸              , 𝒵                   , 𝒷                  ]
    · exact h1Z
    · exact h0Z
    · exact h0Z
    · exact hm1Z

lemma pisano_exists (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t + 1) % n = 1 % n := by
  -- Pigeonhole on pairs (F_k % n, F_{k+1} % n) in Fin n × Fin n
  let g : ℕ → Fin n × Fin n := fun k => (⟨Nat.fib k % n, 𝓛          _ hn⟩, ⟨Nat.fib (k + 1) % n, 𝓛          _ hn⟩)
  obtain ⟨a, b, hab, hgab⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hgab.symm (by omega)
  refine ⟨b - a, by omega, ?_⟩
  have ha : MatModEq n (fibMat (a : ℤ)) (fibMat (b : ℤ)) := by
    have h0 : Nat.fib a % n = Nat.fib b % n := congrArg (fun p => p.1.val) hgab
    have h1 : Nat.fib (a + 1) % n = Nat.fib (b + 1) % n := congrArg (fun p => p.2.val) hgab
    have h0Z : Int.fib (a : ℤ) ≡ Int.fib (b : ℤ) [ZMOD (n : ℤ)] := by
      rw [𝒪              , 𝒪              ]; exact 𝓂.mpr                     h0
    have h1Z : Int.fib ((a : ℤ) + 1) ≡ Int.fib ((b : ℤ) + 1) [ZMOD (n : ℤ)] := by
      have ea : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
      have eb : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ea, eb, 𝒪              , 𝒪              ]; exact 𝓂.mpr                     h1
    have hm1Z : Int.fib ((a : ℤ) - 1) ≡ Int.fib ((b : ℤ) - 1) [ZMOD (n : ℤ)] := by
      have sa : Int.fib ((a : ℤ) - 1) = Int.fib ((a : ℤ) + 1) - Int.fib (a : ℤ) := by
        have := 𝒲               ((a : ℤ) - 1); ring_nf at this ⊢; linarith
      have sb : Int.fib ((b : ℤ) - 1) = Int.fib ((b : ℤ) + 1) - Int.fib (b : ℤ) := by
        have := 𝒲               ((b : ℤ) - 1); ring_nf at this ⊢; linarith
      rw [sa, sb]; exact h1Z.sub h0Z
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fibMat, 𝒸              , 𝒵                   , 𝒷                  ]
    · exact h1Z
    · exact h0Z
    · exact h0Z
    · exact hm1Z
  have hmul := matModEq_mul (matModEq_refl n (fibMat (-(a : ℤ)))) ha
  rw [fibMat_mul, fibMat_mul, neg_add_cancel] at hmul
  have hsub : -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) := by omega
  rw [hsub, ← Q_pow_eq_fibMat] at hmul
  have h1eq : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [h1eq] at hmul
  exact (matModEq_one_iff_fib n (b - a)).mp (matModEq_symm hmul)

lemma pisano_spec {n : ℕ} (hn : 0 < n) :
    0 < pisano n ∧ Nat.fib (pisano n) % n = 0 ∧ Nat.fib (pisano n + 1) % n = 1 % n :=
  𝔗            (pisano_exists n hn)

lemma pisano_pos {n : ℕ} (hn : 0 < n) : 0 < pisano n := (pisano_spec hn).1

lemma pisano_matModEq {n : ℕ} (hn : 0 < n) : MatModEq n (Q ^ pisano n) 1 :=
  (matModEq_one_iff_fib n (pisano n)).mpr (pisano_spec hn).2

lemma pisano_dvd_iff {n t : ℕ} (hn : 0 < n) :
    pisano n ∣ t ↔ MatModEq n (Q ^ t) 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    simpa using matModEq_pow (pisano_matModEq hn) k
  · intro ht
    set p := pisano n
    have hp_pos : 0 < p := pisano_pos hn
    set r := t % p
    have hr_lt : r < p := 𝓛          t hp_pos
    have hdiv : t = p * (t / p) + r := (𝓵               t p).symm
    have hpr : MatModEq n (Q ^ (p * (t / p))) 1 := by
      rw [pow_mul]; simpa using matModEq_pow (pisano_matModEq hn) (t / p)
    have hr_eq : MatModEq n (Q ^ r) 1 := by
      have h1 : Q ^ t = Q ^ (p * (t / p)) * Q ^ r := by rw [← pow_add, ← hdiv]
      rw [h1] at ht
      have h2 := matModEq_mul (matModEq_symm hpr) (matModEq_refl n (Q ^ r))
      rw [one_mul] at h2
      exact matModEq_trans h2 ht
    by_cases hr0 : r = 0
    · exact 𝓑                      hr0
    · have hmem : r ∈ {u : ℕ | 0 < u ∧ Nat.fib u % n = 0 ∧ Nat.fib (u + 1) % n = 1 % n} :=
        ⟨by omega, (matModEq_one_iff_fib n r).mp hr_eq⟩
      have hle : p ≤ r := 𝔀           hmem
      omega

lemma fib_modEq_of_modEq_pisano {n : ℕ} (hn : 0 < n) {x y : ℤ}
    (h : x ≡ y [ZMOD (pisano n : ℤ)]) : Int.fib x ≡ Int.fib y [ZMOD (n : ℤ)] := by
  obtain ⟨k, hk⟩ := 𝒜.mp                 h.symm
  have hxy : x = y + (pisano n : ℤ) * k := by linarith
  have hQk : MatModEq n (fibMat ((pisano n : ℤ) * k)) 1 := by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · have : (pisano n : ℤ) * (m : ℤ) = ((pisano n * m : ℕ) : ℤ) := by push_cast; ring
      rw [this, ← Q_pow_eq_fibMat, pow_mul]
      simpa using matModEq_pow (pisano_matModEq hn) m
    · have hpos : MatModEq n (fibMat ((pisano n : ℤ) * (m : ℤ))) 1 := by
        have : (pisano n : ℤ) * (m : ℤ) = ((pisano n * m : ℕ) : ℤ) := by push_cast; ring
        rw [this, ← Q_pow_eq_fibMat, pow_mul]
        simpa using matModEq_pow (pisano_matModEq hn) m
      have hmul := matModEq_mul (matModEq_refl n (fibMat ((pisano n : ℤ) * -(m : ℤ)))) hpos
      rw [fibMat_mul, mul_one] at hmul
      have hzero : (pisano n : ℤ) * -(m : ℤ) + (pisano n : ℤ) * (m : ℤ) = 0 := by ring
      rw [hzero] at hmul
      have h1eq : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [h1eq] at hmul
      exact matModEq_symm hmul
  have hmul := matModEq_mul (matModEq_refl n (fibMat y)) hQk
  rw [fibMat_mul, mul_one, ← hxy] at hmul
  exact hmul 0 1

lemma fib_modEq_of_modEq_dvd {n m : ℕ} (hn : 0 < n) (hdvd : pisano n ∣ m) {x y : ℤ}
    (h : x ≡ y [ZMOD (m : ℤ)]) : Int.fib x ≡ Int.fib y [ZMOD (n : ℤ)] :=
  fib_modEq_of_modEq_pisano hn (h.of_dvd (𝒢.mpr             hdvd))

lemma pisano_dvd_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ∣ b) :
    pisano a ∣ pisano b :=
  (pisano_dvd_iff ha).mpr (matModEq_of_dvd hab (pisano_matModEq hb))

lemma pisano_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    pisano (Nat.lcm a b) = Nat.lcm (pisano a) (pisano b) := by
  have hab : 0 < Nat.lcm a b := 𝔉                  (𝔐               (by omega) (by omega))
  apply 𝓰               
  · rw [pisano_dvd_iff hab]
    intro i j
    have ha' : (Q ^ Nat.lcm (pisano a) (pisano b)) i j ≡ (1 : Mat2) i j [ZMOD (a : ℤ)] :=
      ((pisano_dvd_iff ha).mp (𝓔                _ _)) i j
    have hb' : (Q ^ Nat.lcm (pisano a) (pisano b)) i j ≡ (1 : Mat2) i j [ZMOD (b : ℤ)] :=
      ((pisano_dvd_iff hb).mp (𝓐                 _ _)) i j
    rw [𝒜                ] at ha' hb' ⊢
    exact int_lcm_dvd ha' hb'
  · exact 𝓲           (pisano_dvd_of_dvd ha hab (𝓔                a b))
      (pisano_dvd_of_dvd hb hab (𝓐                 a b))

lemma pisano_one : pisano 1 = 1 := by
  have h1 := pisano_pos (by omega : 0 < 1)
  have h2 : pisano 1 ∣ 1 := (pisano_dvd_iff (by omega)).mpr (by intro i j; simp [Int.ModEq])
  exact 𝓰                h2 (one_dvd _)

lemma pisano_eq_of_check {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (h1 : Nat.fib t % n = 0 ∧ Nat.fib (t + 1) % n = 1 % n)
    (hmin : ∀ u : Fin t, 0 < u.val → ¬ (Nat.fib u.val % n = 0 ∧ Nat.fib (u.val + 1) % n = 1 % n)) :
    pisano n = t := by
  apply le_antisymm
  · exact 𝔀           ⟨ht, h1⟩
  · by_contra hlt
    push Not at hlt
    have hs := pisano_spec hn
    exact hmin ⟨pisano n, hlt⟩ hs.1 hs.2

lemma pisano_2 : pisano 2 = 3 := pisano_eq_of_check (by omega) (by omega) (by decide) (by decide)
lemma pisano_3 : pisano 3 = 8 := pisano_eq_of_check (by omega) (by omega) (by decide) (by decide)
lemma pisano_4 : pisano 4 = 6 := pisano_eq_of_check (by omega) (by omega) (by decide) (by decide)
lemma pisano_5 : pisano 5 = 20 := pisano_eq_of_check (by omega) (by omega) (by decide) (by decide)
lemma pisano_8 : pisano 8 = 12 := pisano_eq_of_check (by omega) (by omega) (by decide) (by decide)
lemma pisano_24 : pisano 24 = 24 := by
  have h : Nat.lcm 8 3 = 24 := by decide
  rw [← h, pisano_lcm (by omega) (by omega), pisano_8, pisano_3]
  decide

lemma two_dvd_pisano {n : ℕ} (hn : 3 ≤ n) : 2 ∣ pisano n := by
  have hmat := pisano_matModEq (by omega : 0 < n)
  have hdet : (Q ^ pisano n).det ≡ (1 : Mat2).det [ZMOD (n : ℤ)] := by
    simp only [𝓾                 ]
    exact ((hmat 0 0).mul (hmat 1 1)).sub ((hmat 0 1).mul (hmat 1 0))
  rw [Q_pow_eq_fibMat, fibMat_det, 𝓴             ] at hdet
  simp only [𝓍                 ] at hdet
  by_contra hodd
  have hneg : (-1 : ℤ) ^ pisano n = -1 := by
    have : Odd (pisano n) := Nat.odd_iff.mpr (by omega)
    exact this.neg_one_pow
  rw [hneg] at hdet
  have hdvd : (n : ℤ) ∣ 2 := by
    have := 𝒜.mp                 hdet
    ring_nf at this
    exact this
  have hle : n ≤ 2 := Int.ofNat_le.mp (𝓭             (by omega) hdvd)
  omega

/-- Matrix binomial lifting: if `A ≡ 1 (mod m)` and `p ∣ m`, then `A ^ p ≡ 1 (mod p * m)`. -/
lemma matModEq_pow_lift {p m : ℕ} (hpm : p ∣ m) {A : Mat2} (hA : MatModEq m A 1) :
    MatModEq (p * m) (A ^ p) 1 := by
  let B : Mat2 := 𝔄         fun i j => (A i j - (1 : Mat2) i j) / (m : ℤ)
  have hAB : A = 1 + (m : ℤ) • B := by
    ext i j
    simp only [𝒰               , 𝒬                , smul_eq_mul, B, 𝒸              ]
    have hdvd : (m : ℤ) ∣ A i j - (1 : Mat2) i j := 𝒜.mp                 (hA i j).symm
    have hmul := 𝓨                    hdvd
    omega
  rw [hAB, add_comm]
  have hcomm : Commute ((m : ℤ) • B) (1 : Mat2) := Commute.one_right _
  rw [hcomm.add_pow]
  intro i j
  have hsum : (∑ k ∈ 𝔫            (p + 1), ((m : ℤ) • B) ^ k * (1 : Mat2) ^ (p - k) * ↑(p.choose k)) i j =
      (1 : Mat2) i j + ∑ k ∈ 𝔖          1 (p + 1),
        (((m : ℤ) ^ k * (p.choose k : ℤ)) * (B ^ k) i j) := by
    rw [𝔧                           _ (by omega : 0 < p + 1)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, 𝓢           ,
      𝒰               , 𝔜               ]
    congr 1
    apply 𝔩                rfl
    intro k _
    rw [smul_mat_pow, mul_natCast_mat, smul_smul]
    simp only [𝒬                , smul_eq_mul]
    ring
  rw [hsum]
  have hzero : ∑ k ∈ 𝔖          1 (p + 1), ((m : ℤ) ^ k * (p.choose k : ℤ) * (B ^ k) i j) ≡ 0 [ZMOD ((p * m : ℕ) : ℤ)] := by
    rw [𝒽                     ]
    apply 𝔰             
    intro k hk
    rw [𝔯             ] at hk
    apply dvd_mul_of_dvd_left
    by_cases hk1 : k = 1
    · subst hk1
      simp only [pow_one, Nat.choose_one_right, 𝔙           ]
      rw [mul_comm]
    · have hk2 : 2 ≤ k := by omega
      have hm2 : (m : ℤ) ^ 2 ∣ (m : ℤ) ^ k := pow_dvd_pow (m : ℤ) hk2
      have hpmZ : ((p * m : ℕ) : ℤ) ∣ (m : ℤ) ^ 2 := by
        rw [𝔙           , sq]
        exact mul_dvd_mul_right (𝒢.mpr             hpm) (m : ℤ)
      exact dvd_mul_of_dvd_left (dvd_trans hpmZ hm2) _
  simpa using (𝒦              ((1 : Mat2) i j)).add hzero

lemma pisano_prime_pow_dvd {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → pisano (p ^ k) ∣ p ^ (k - 1) * pisano p := by
  intro k hk
  obtain ⟨m, rfl⟩ := 𝒶                        hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 0 < p ^ (m + 1) := pow_pos hp.pos _
    have hm2 : 0 < p ^ (m + 1 + 1) := pow_pos hp.pos _
    rw [pisano_dvd_iff hm2]
    have hprev : MatModEq (p ^ (m + 1)) (Q ^ (p ^ m * pisano p)) 1 :=
      (pisano_dvd_iff hm1).mp (by simpa using ih)
    have hpm : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
    have hlift := matModEq_pow_lift hpm hprev
    have hexp : p ^ (m + 1 + 1 - 1) * pisano p = (p ^ m * pisano p) * p := by
      have : m + 1 + 1 - 1 = m + 1 := by omega
      rw [this, pow_succ]; ring
    have hmod : p * p ^ (m + 1) = p ^ (m + 1 + 1) := by ring
    rw [hexp, pow_mul, ← hmod]
    exact hlift

/-! ### Part 2: `pisano p ∣ p - 1 ∨ pisano p ∣ 2 * (p + 1)` for Prime `p > 5` -/

/-- Ring `ZMod p [√5]` represented as pairs `(a, b) : ZMod p × ZMod p`. -/
structure Quad5 (p : ℕ) where
  re : ZMod p
  im : ZMod p

namespace Quad5

lemma ext {p : ℕ} {x y : Quad5 p} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

lemma ext_iff {p : ℕ} {x y : Quad5 p} : x = y ↔ x.re = y.re ∧ x.im = y.im :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ext h1 h2⟩

instance {p : ℕ} : Zero (Quad5 p) := ⟨⟨0, 0⟩⟩
instance {p : ℕ} : One (Quad5 p) := ⟨⟨1, 0⟩⟩
instance {p : ℕ} : Add (Quad5 p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance {p : ℕ} : Neg (Quad5 p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance {p : ℕ} : Sub (Quad5 p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance {p : ℕ} : Mul (Quad5 p) :=
  ⟨fun x y => ⟨x.re * y.re + 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re {p : ℕ} : (0 : Quad5 p).re = 0 := rfl
@[simp] lemma zero_im {p : ℕ} : (0 : Quad5 p).im = 0 := rfl
@[simp] lemma one_re {p : ℕ} : (1 : Quad5 p).re = 1 := rfl
@[simp] lemma one_im {p : ℕ} : (1 : Quad5 p).im = 0 := rfl
@[simp] lemma add_re {p : ℕ} (x y : Quad5 p) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im {p : ℕ} (x y : Quad5 p) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re {p : ℕ} (x : Quad5 p) : (-x).re = -x.re := rfl
@[simp] lemma neg_im {p : ℕ} (x : Quad5 p) : (-x).im = -x.im := rfl
@[simp] lemma sub_re {p : ℕ} (x y : Quad5 p) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im {p : ℕ} (x y : Quad5 p) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re {p : ℕ} (x y : Quad5 p) : (x * y).re = x.re * y.re + 5 * x.im * y.im := rfl
@[simp] lemma mul_im {p : ℕ} (x y : Quad5 p) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance {p : ℕ} : CommRing (Quad5 p) where
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by apply ext <;> simp
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring

lemma natCast_eq {p : ℕ} (n : ℕ) : (n : Quad5 p) = ⟨(n : ZMod p), 0⟩ := by
  induction n with
  | zero => apply ext <;> simp
  | succ n ih => apply ext <;> simp [ih]

instance {p : ℕ} [NeZero p] : CharP (Quad5 p) p where
  cast_eq_zero_iff n := by
    rw [natCast_eq, Quad5.ext_iff]
    simp [𝓋                       ]

lemma mk_re_pow {p : ℕ} (a : ZMod p) (n : ℕ) : (⟨a, 0⟩ : Quad5 p) ^ n = ⟨a ^ n, 0⟩ := by
  induction n with
  | zero => apply ext <;> simp
  | succ n ih => apply ext <;> simp [pow_succ, ih]

lemma mk_im_pow_odd {p : ℕ} (b : ZMod p) (k : ℕ) :
    (⟨0, b⟩ : Quad5 p) ^ (2 * k + 1) = ⟨0, b ^ (2 * k + 1) * 5 ^ k⟩ := by
  induction k with
  | zero => apply ext <;> simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, pow_add, ih]
    have h2 : (⟨0, b⟩ : Quad5 p) ^ 2 = ⟨5 * b ^ 2, 0⟩ := by
      apply ext
      · simp [sq]; ring
      · simp [sq]
    rw [h2]
    apply ext
    · simp
    · simp [pow_succ]; ring

end Quad5

lemma pisano_prime_dvd_pred_or_two_succ {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    pisano p ∣ p - 1 ∨ pisano p ∣ 2 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (𝓋                        2 p).mp h
    have := 𝒳             (by omega) hd
    omega
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (𝓋                        5 p).mp h
    have := 𝒳             (by omega) hd
    omega
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let α : Quad5 p := ⟨inv2, inv2⟩
  let β : Quad5 p := ⟨inv2, -inv2⟩
  have hαβ : α * β = ⟨-1, 0⟩ := by
    apply Quad5.ext
    · simp only [α, β, Quad5.mul_re]
      have : inv2 * inv2 + 5 * inv2 * -inv2 = -(2 * inv2) ^ 2 := by ring
      rw [this, h2inv]; ring
    · simp only [α, β, Quad5.mul_im]; ring
  have hα_pow : ∀ n : ℕ, α ^ n = ⟨(lucas (n : ℤ) : ZMod p) * inv2, (Int.fib (n : ℤ) : ZMod p) * inv2⟩ := by
    intro n
    induction n with
    | zero =>
      apply Quad5.ext
      · simp [lucas, h2inv]
      · simp
    | succ n ih =>
      rw [pow_succ, ih]
      have h2L : 2 * lucas ((n + 1 : ℕ) : ℤ) = lucas (n : ℤ) + 5 * Int.fib (n : ℤ) := by
        simp only [lucas, 𝓯           , 𝓢           ]
        have h1 := 𝒲               ((n : ℤ) - 1)
        have h2 := 𝒲               (n : ℤ)
        have e1 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by omega
        have e2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
        have e3 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by omega
        have e4 : (n : ℤ) - 1 + 1 = (n : ℤ) := by omega
        rw [e1, e2]; rw [e3, e4] at h1
        linarith
      have h2F : 2 * Int.fib ((n + 1 : ℕ) : ℤ) = lucas (n : ℤ) + Int.fib (n : ℤ) := by
        simp only [lucas, 𝓯           , 𝓢           ]
        have h1 := 𝒲               ((n : ℤ) - 1)
        have e3 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by omega
        have e4 : (n : ℤ) - 1 + 1 = (n : ℤ) := by omega
        rw [e3, e4] at h1
        linarith
      have h2Lz : (2 : ZMod p) * (lucas ((n + 1 : ℕ) : ℤ) : ZMod p) =
          (lucas (n : ℤ) : ZMod p) + 5 * (Int.fib (n : ℤ) : ZMod p) := by
        have h := congrArg (𝔒        : ℤ → ZMod p) h2L
        push_cast at h
        exact h
      have h2Fz : (2 : ZMod p) * (Int.fib ((n + 1 : ℕ) : ℤ) : ZMod p) =
          (lucas (n : ℤ) : ZMod p) + (Int.fib (n : ℤ) : ZMod p) := by
        have h := congrArg (𝔒        : ℤ → ZMod p) h2F
        push_cast at h
        exact h
      apply Quad5.ext
      · simp only [α, Quad5.mul_re]
        calc (lucas (n : ℤ) : ZMod p) * inv2 * inv2 + 5 * ((Int.fib (n : ℤ) : ZMod p) * inv2) * inv2
            = ((lucas (n : ℤ) : ZMod p) + 5 * (Int.fib (n : ℤ) : ZMod p)) * inv2 * inv2 := by ring
          _ = ((2 : ZMod p) * (lucas ((n + 1 : ℕ) : ℤ) : ZMod p)) * inv2 * inv2 := by rw [← h2Lz]
          _ = (lucas ((n + 1 : ℕ) : ℤ) : ZMod p) * ((2 : ZMod p) * inv2) * inv2 := by ring
          _ = (lucas ((n + 1 : ℕ) : ℤ) : ZMod p) * inv2 := by rw [h2inv, mul_one]
      · simp only [α, Quad5.mul_im]
        calc (lucas (n : ℤ) : ZMod p) * inv2 * inv2 + (Int.fib (n : ℤ) : ZMod p) * inv2 * inv2
            = ((lucas (n : ℤ) : ZMod p) + (Int.fib (n : ℤ) : ZMod p)) * inv2 * inv2 := by ring
          _ = ((2 : ZMod p) * (Int.fib ((n + 1 : ℕ) : ℤ) : ZMod p)) * inv2 * inv2 := by rw [← h2Fz]
          _ = (Int.fib ((n + 1 : ℕ) : ℤ) : ZMod p) * ((2 : ZMod p) * inv2) * inv2 := by ring
          _ = (Int.fib ((n + 1 : ℕ) : ℤ) : ZMod p) * inv2 := by rw [h2inv, mul_one]
  -- Compute α^p using add_pow_char
  have hp_odd : p = 2 * ((p - 1) / 2) + 1 := by
    have := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := this
    omega
  have hαp : α ^ p = ⟨inv2, inv2 * (5 : ZMod p) ^ ((p - 1) / 2)⟩ := by
    have hsplit : α = ⟨inv2, 0⟩ + ⟨0, inv2⟩ := by apply Quad5.ext <;> simp [α]
    have him_pow : (⟨0, inv2⟩ : Quad5 p) ^ p = ⟨0, inv2 ^ p * (5 : ZMod p) ^ ((p - 1) / 2)⟩ := by
      have h := Quad5.mk_im_pow_odd inv2 ((p - 1) / 2)
      rwa [← hp_odd] at h
    rw [hsplit, add_pow_char, Quad5.mk_re_pow, him_pow, 𝔳            ]
    apply Quad5.ext <;> simp
  have h5sq : ((5 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hmul : (p - 1) / 2 * 2 = p - 1 := by omega
    rw [hmul]
    exact 𝔲                            h5ne
  have h5pm : (5 : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (5 : ZMod p) ^ ((p - 1) / 2) = -1 :=
    sq_eq_one_iff.mp h5sq
  -- Helper: α^t = 1 → pisano p ∣ t
  have hdvd_of_pow_one : ∀ t : ℕ, α ^ t = 1 → pisano p ∣ t := by
    intro t ht
    rw [hα_pow] at ht
    have hre : (lucas (t : ℤ) : ZMod p) * inv2 = 1 := congrArg Quad5.re ht
    have him : (Int.fib (t : ℤ) : ZMod p) * inv2 = 0 := congrArg Quad5.im ht
    have hFt0 : (Int.fib (t : ℤ) : ZMod p) = 0 := by
      have := congrArg (fun z => (2 : ZMod p) * z) him
      simp only [mul_zero] at this
      calc (Int.fib (t : ℤ) : ZMod p) = (Int.fib (t : ℤ) : ZMod p) * ((2 : ZMod p) * inv2) := by rw [h2inv, mul_one]
        _ = (2 : ZMod p) * ((Int.fib (t : ℤ) : ZMod p) * inv2) := by ring
        _ = 0 := this
    have hLt2 : (lucas (t : ℤ) : ZMod p) = 2 := by
      have := congrArg (fun z => (2 : ZMod p) * z) hre
      simp only [mul_one] at this
      calc (lucas (t : ℤ) : ZMod p) = (lucas (t : ℤ) : ZMod p) * ((2 : ZMod p) * inv2) := by rw [h2inv, mul_one]
        _ = (2 : ZMod p) * ((lucas (t : ℤ) : ZMod p) * inv2) := by ring
        _ = 2 := this
    have hLrel : lucas (t : ℤ) = 2 * Int.fib ((t : ℤ) + 1) - Int.fib (t : ℤ) := by
      simp only [lucas]
      have := 𝒲               ((t : ℤ) - 1); ring_nf at this ⊢; linarith
    have hFt1 : (Int.fib ((t : ℤ) + 1) : ZMod p) = 1 := by
      have hLz : (lucas (t : ℤ) : ZMod p) = 2 * (Int.fib ((t : ℤ) + 1) : ZMod p) - (Int.fib (t : ℤ) : ZMod p) := by
        have h := congrArg (𝔒        : ℤ → ZMod p) hLrel
        push_cast at h
        exact h
      rw [hLt2, hFt0, sub_zero] at hLz
      have : (2 : ZMod p) * ((Int.fib ((t : ℤ) + 1) : ZMod p) - 1) = 0 := by
        rw [mul_sub, mul_one, ← hLz, sub_self]
      rcases mul_eq_zero.mp this with h20 | hsub
      · exact absurd h20 h2ne
      · exact sub_eq_zero.mp hsub
    rw [pisano_dvd_iff hp.pos, matModEq_one_iff_fib]
    constructor
    · have h0 : (Nat.fib t : ZMod p) = 0 := by simpa [𝒪              ] using hFt0
      exact Nat.mod_eq_zero_of_dvd ((𝓋                        _ _).mp h0)
    · have h1 : (Nat.fib (t + 1) : ZMod p) = (1 : ℕ) := by
        have : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, 𝒪              ] at hFt1
        simpa using hFt1
      exact (𝔴                            _ _ _).mp h1
  rcases h5pm with h1 | hm1
  · left
    apply hdvd_of_pow_one
    rw [h1, mul_one] at hαp
    have hmul : α ^ (p - 1) * (α * β) = α ^ p * β := by
      have hp1 : p - 1 + 1 = p := by omega
      rw [← mul_assoc, ← pow_succ, hp1]
    rw [hαp, hαβ] at hmul
    have hα_one : α ^ (p - 1) * ⟨-1, 0⟩ = ⟨-1, 0⟩ := hmul
    have hneg_one : (⟨-1, 0⟩ : Quad5 p) * ⟨-1, 0⟩ = 1 := by apply Quad5.ext <;> simp
    calc α ^ (p - 1) = α ^ (p - 1) * (⟨-1, 0⟩ * ⟨-1, 0⟩) := by rw [hneg_one, mul_one]
      _ = (α ^ (p - 1) * ⟨-1, 0⟩) * ⟨-1, 0⟩ := by ring
      _ = ⟨-1, 0⟩ * ⟨-1, 0⟩ := by rw [hα_one]
      _ = 1 := hneg_one
  · right
    apply hdvd_of_pow_one
    rw [hm1, mul_neg_one] at hαp
    have hαp1 : α ^ (p + 1) = ⟨-1, 0⟩ := by
      rw [pow_succ, hαp, mul_comm]; exact hαβ
    rw [mul_comm, pow_mul, hαp1, sq]
    apply Quad5.ext <;> simp

lemma prime_factor_pisano_lt {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hqp : q ∣ pisano p) : q < p := by
  rcases pisano_prime_dvd_pred_or_two_succ hp hp5 with h1 | h2
  · have hq1 : q ∣ p - 1 := dvd_trans hqp h1
    have hle : q ≤ p - 1 := 𝒳             (by omega) hq1
    omega
  · have hq2 : q ∣ 2 * (p + 1) := dvd_trans hqp h2
    have h2div : 2 ∣ p + 1 := by
      have := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := this; omega
    obtain ⟨m, hm⟩ := h2div
    have hq4 : q ∣ 4 * m := by
      have : 2 * (p + 1) = 4 * m := by omega
      rwa [← this]
    rcases hq.dvd_mul.mp hq4 with hq4' | hqm
    · have := 𝒳             (by omega) hq4'; omega
    · have := 𝒳             (by omega) hqm; omega

/-! ### Part 3: 5-adic Lifting and Proof of Conjecture 2 -/

def B5 : Mat2 := !![4, 3; 3, 1]

lemma Q_pow_20_mod_25 : MatModEq 25 (Q ^ 20) (1 + (5 : ℤ) • B5) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma Q_pow_four_mul_five_pow : ∀ k : ℕ, 1 ≤ k →
    MatModEq (5 ^ (k + 1)) (Q ^ (4 * 5 ^ k)) (1 + (5 ^ k : ℤ) • B5) := by
  intro k hk
  obtain ⟨m, rfl⟩ := 𝒶                        hk
  clear hk
  induction m with
  | zero => simpa using Q_pow_20_mod_25
  | succ m ih =>
    set k := m + 1
    have hk1 : 1 ≤ k := by omega
    set A := Q ^ (4 * 5 ^ k)
    let C : Mat2 := 𝔄         fun i j => (A i j - (1 + (5 ^ k : ℤ) • B5) i j) / ((5 ^ (k + 1) : ℕ) : ℤ)
    have hAC : A = 1 + (5 ^ k : ℤ) • (B5 + (5 : ℤ) • C) := by
      ext i j
      simp only [𝒰               , 𝒬                , smul_eq_mul, C, 𝒸              ]
      have hdvd : ((5 ^ (k + 1) : ℕ) : ℤ) ∣ A i j - (1 + (5 ^ k : ℤ) • B5) i j :=
        𝒜.mp                 (ih i j).symm
      have hmul := 𝓨                    hdvd
      simp only [𝒰               , 𝒬                , smul_eq_mul, 𝓊           , 𝒱             ] at hmul ⊢
      have hp5 : (5 : ℤ) ^ (k + 1) = (5 : ℤ) ^ k * 5 := pow_succ 5 k
      rw [hp5] at hmul ⊢
      linarith
    have hexp : 4 * 5 ^ (k + 1) = (4 * 5 ^ k) * 5 := by rw [pow_succ]; ring
    rw [show m + 1 + 1 = k + 1 by omega, hexp, pow_mul]
    change MatModEq (5 ^ (k + 1 + 1)) (A ^ 5) (1 + (5 ^ (k + 1) : ℤ) • B5)
    rw [hAC]
    set D : Mat2 := B5 + (5 : ℤ) • C
    have hcomm : Commute ((5 ^ k : ℤ) • D) (1 : Mat2) := Commute.one_right _
    have hpow5 : (1 + (5 ^ k : ℤ) • D) ^ 5 =
        1 + (5 * (5 ^ k : ℤ)) • D + (10 * (5 ^ k : ℤ) ^ 2) • (D ^ 2) +
        (10 * (5 ^ k : ℤ) ^ 3) • (D ^ 3) + (5 * (5 ^ k : ℤ) ^ 4) • (D ^ 4) +
        ((5 ^ k : ℤ) ^ 5) • (D ^ 5) := by
      rw [add_comm, hcomm.add_pow]
      simp only [𝔦                    , 𝔪                , 𝔨               , zero_add,
        one_pow, mul_one, smul_mat_pow, mul_natCast_mat, smul_smul]
      ext i j
      simp only [𝒰               , 𝒬                , smul_eq_mul, pow_zero,
        𝔞               , Nat.choose]
      norm_num
    rw [hpow5]
    intro i j
    simp only [𝒰               , 𝒬                , smul_eq_mul, D]
    rw [𝒜                ]
    have hM : ((5 ^ (k + 1 + 1) : ℕ) : ℤ) = (5 : ℤ) ^ (k + 2) := by push_cast; rfl
    rw [hM]
    have hdiff : (1 : Mat2) i j + 5 ^ (k + 1) * B5 i j -
        ((1 : Mat2) i j + 5 * 5 ^ k * (B5 i j + 5 * C i j) +
          10 * (5 ^ k) ^ 2 * (D ^ 2) i j + 10 * (5 ^ k) ^ 3 * (D ^ 3) i j +
          5 * (5 ^ k) ^ 4 * (D ^ 4) i j + (5 ^ k) ^ 5 * (D ^ 5) i j) =
        -((5 : ℤ) ^ (k + 2) * C i j) -
        (2 * (5 : ℤ) ^ (2 * k + 1) * (D ^ 2) i j) -
        (2 * (5 : ℤ) ^ (3 * k + 1) * (D ^ 3) i j) -
        ((5 : ℤ) ^ (4 * k + 1) * (D ^ 4) i j) -
        ((5 : ℤ) ^ (5 * k) * (D ^ 5) i j) := by
      have e1 : (5 : ℤ) ^ (k + 1) = 5 * (5 : ℤ) ^ k := by rw [pow_succ, mul_comm]
      have e2 : (5 : ℤ) ^ (k + 2) = 5 * 5 * (5 : ℤ) ^ k := by rw [pow_succ, pow_succ]; ring
      have e3 : 10 * ((5 : ℤ) ^ k) ^ 2 = 2 * (5 : ℤ) ^ (2 * k + 1) := by
        rw [← pow_mul, pow_succ]; ring
      have e4 : 10 * ((5 : ℤ) ^ k) ^ 3 = 2 * (5 : ℤ) ^ (3 * k + 1) := by
        rw [← pow_mul, pow_succ]; ring
      have e5 : 5 * ((5 : ℤ) ^ k) ^ 4 = (5 : ℤ) ^ (4 * k + 1) := by
        rw [← pow_mul, pow_succ]; ring
      have e6 : ((5 : ℤ) ^ k) ^ 5 = (5 : ℤ) ^ (5 * k) := by rw [← pow_mul]; ring
      rw [e1, e2, e3, e4, e5, e6]; ring
    rw [hdiff]
    have d1 : (5 : ℤ) ^ (k + 2) ∣ -((5 : ℤ) ^ (k + 2) * C i j) := dvd_neg.mpr (dvd_mul_right _ _)
    have d2 : (5 : ℤ) ^ (k + 2) ∣ 2 * (5 : ℤ) ^ (2 * k + 1) * (D ^ 2) i j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega)) _) _
    have d3 : (5 : ℤ) ^ (k + 2) ∣ 2 * (5 : ℤ) ^ (3 * k + 1) * (D ^ 3) i j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega)) _) _
    have d4 : (5 : ℤ) ^ (k + 2) ∣ (5 : ℤ) ^ (4 * k + 1) * (D ^ 4) i j :=
      dvd_mul_of_dvd_left (pow_dvd_pow 5 (by omega)) _
    have d5 : (5 : ℤ) ^ (k + 2) ∣ (5 : ℤ) ^ (5 * k) * (D ^ 5) i j :=
      dvd_mul_of_dvd_left (pow_dvd_pow 5 (by omega)) _
    exact dvd_sub (dvd_sub (dvd_sub (dvd_sub d1 d2) d3) d4) d5

lemma pisano_five_pow {e : ℕ} (he : 1 ≤ e) : pisano (5 ^ e) = 4 * 5 ^ e := by
  have h5pos : 0 < 5 ^ e := pow_pos (by omega) e
  have hdvd : pisano (5 ^ e) ∣ 4 * 5 ^ e := by
    rw [pisano_dvd_iff h5pos]
    have h := matModEq_of_dvd (pow_dvd_pow 5 (by omega : e ≤ e + 1)) (Q_pow_four_mul_five_pow e he)
    apply matModEq_trans h
    intro i j
    simp only [𝒰               , 𝒬                , smul_eq_mul]
    rw [𝒜                ]
    have : (1 : Mat2) i j - ((1 : Mat2) i j + (5 ^ e : ℤ) * B5 i j) = -((5 ^ e : ℤ) * B5 i j) := by ring
    rw [this, 𝓊           , 𝒱             ]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  -- Also pisano 5 = 20 | pisano (5^e), so 4 | pisano (5^e)
  have h20 : 20 ∣ pisano (5 ^ e) := by
    rw [← pisano_5]
    exact pisano_dvd_of_dvd (by omega) h5pos (dvd_pow_self 5 (by omega))
  -- And 5^e | pisano (5^e) since Q^(4 * 5^(e-1)) != 1 mod 5^e!
  have hnot : ¬ pisano (5 ^ e) ∣ 4 * 5 ^ (e - 1) := by
    intro hdiv
    have hmat := (pisano_dvd_iff h5pos).mp hdiv
    cases e with
    | zero => omega
    | succ e' =>
      cases e' with
      | zero =>
        -- e = 1: Q^4 != 1 mod 5
        have h01 := hmat 0 1
        simp [Q_pow_eq_fibMat, fibMat] at h01
        have : (3 : ℤ) ≡ 0 [ZMOD 5] := h01
        revert this; decide
      | succ e'' =>
        -- e = e'' + 2 >= 2: Q^(4 * 5^(e'' + 1)) == 1 + 5^(e''+1) * B5 mod 5^(e''+2)
        have hlift := Q_pow_four_mul_five_pow (e'' + 1) (by omega)
        have heq := matModEq_trans (matModEq_symm hmat) hlift
        have h01 := heq 0 1
        simp only [𝓗                   (by decide : (0 : Fin 2) ≠ 1),
          𝒰               , 𝒬                , smul_eq_mul, B5, 𝒸              ,
          𝒵                   , 𝒷                  , 𝔟               , zero_add] at h01
        rw [𝒜                ] at h01
        have : (5 : ℤ) ^ (e'' + 2) ∣ (5 : ℤ) ^ (e'' + 1) * 3 := by
          have := dvd_neg.mp (by simpa [𝓊           ] using h01 : (5 : ℤ) ^ (e'' + 2) ∣ -((5 : ℤ) ^ (e'' + 1) * 3))
          simpa using this
        rw [pow_succ] at this
        have h53 : (5 : ℤ) ∣ 3 := (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (e'' + 1) ≠ 0)).mp this
        revert h53; decide
  -- Since 4 | pisano (5^e), pisano (5^e) | 4 * 5^e, and ¬ pisano (5^e) | 4 * 5^(e-1), must equal 4 * 5^e!
  obtain ⟨u, hu⟩ := dvd_trans (by decide : 4 ∣ 20) h20
  have hu_dvd : u ∣ 5 ^ e := by
    rw [hu] at hdvd
    exact (mul_dvd_mul_iff_left (by omega : 4 ≠ 0)).mp hdvd
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow 𝒿             ).mp hu_dvd
  by_cases hje : j = e
  · rw [hu, hj_eq, hje]
  · exfalso; apply hnot
    rw [hu, hj_eq]
    exact mul_dvd_mul_left 4 (pow_dvd_pow 5 (by omega))

lemma pisano_24_mul_five_pow (e : ℕ) : pisano (24 * 5 ^ e) = 24 * 5 ^ e := by
  cases e with
  | zero => simpa using pisano_24
  | succ e' =>
    have hcop : Nat.Coprime 24 (5 ^ (e' + 1)) := 𝓇                     _ (by decide)
    conv_lhs => rw [← hcop.lcm_eq_mul]
    rw [pisano_lcm (by omega) (pow_pos (by omega) _), pisano_24, pisano_five_pow (by omega)]
    have h1 : 4 * 5 ^ (e' + 1) ∣ 24 * 5 ^ (e' + 1) := mul_dvd_mul_right (by decide) _
    have h2 : 24 ∣ 24 * 5 ^ (e' + 1) := dvd_mul_right _ _
    apply 𝓰                (𝓲           h2 h1)
    rw [← hcop.lcm_eq_mul]
    exact 𝓲           (𝓔                _ _)
      (dvd_trans (dvd_mul_left _ _) (𝓐                 _ _))

/-- Key eigenvector property: `3 * F_{y+1} + F_y (mod 5)` is periodic of period 4! -/
lemma fib_eigenvector_mod5 (y : ℤ) :
    3 * Int.fib (y + 5) + Int.fib (y + 4) ≡ 3 * Int.fib (y + 1) + Int.fib y [ZMOD 5] := by
  have h1 : Int.fib (y + 2) = Int.fib y + Int.fib (y + 1) := 𝒲               y
  have h2 : Int.fib (y + 3) = Int.fib (y + 1) + Int.fib (y + 2) := by
    have := 𝒲               (y + 1)
    have e1 : y + 1 + 2 = y + 3 := by omega
    have e2 : y + 1 + 1 = y + 2 := by omega
    rwa [e1, e2] at this
  have h3 : Int.fib (y + 4) = Int.fib (y + 2) + Int.fib (y + 3) := by
    have := 𝒲               (y + 2)
    have e1 : y + 2 + 2 = y + 4 := by omega
    have e2 : y + 2 + 1 = y + 3 := by omega
    rwa [e1, e2] at this
  have h4 : Int.fib (y + 5) = Int.fib (y + 3) + Int.fib (y + 4) := by
    have := 𝒲               (y + 3)
    have e1 : y + 3 + 2 = y + 5 := by omega
    have e2 : y + 3 + 1 = y + 4 := by omega
    rwa [e1, e2] at this
  have hcomb : (3 * Int.fib (y + 5) + Int.fib (y + 4)) - (3 * Int.fib (y + 1) + Int.fib y) =
      5 * (3 * Int.fib (y + 1) + 2 * Int.fib y) := by linarith
  rw [𝒜                ]
  exact ⟨-(3 * Int.fib (y + 1) + 2 * Int.fib y), by linarith⟩

lemma fib_eigenvector_zero_mod4 {y : ℤ} (hy : y % 4 = 0) :
    3 * Int.fib (y + 1) + Int.fib y ≡ 3 [ZMOD 5] := by
  have hstep : ∀ k : ℕ, 3 * Int.fib ((4 * (k : ℤ)) + 1) + Int.fib (4 * (k : ℤ)) ≡ 3 [ZMOD 5] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have e1 : 4 * ((k + 1 : ℕ) : ℤ) + 1 = 4 * (k : ℤ) + 5 := by push_cast; ring
      have e2 : 4 * ((k + 1 : ℕ) : ℤ) = 4 * (k : ℤ) + 4 := by push_cast; ring
      rw [e1, e2]
      exact (fib_eigenvector_mod5 (4 * (k : ℤ))).trans ih
  have hneg : ∀ k : ℕ, 3 * Int.fib (-(4 * (k : ℤ)) + 1) + Int.fib (-(4 * (k : ℤ))) ≡ 3 [ZMOD 5] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have := fib_eigenvector_mod5 (-(4 * ((k + 1 : ℕ) : ℤ)))
      have e1 : -(4 * ((k + 1 : ℕ) : ℤ)) + 5 = -(4 * (k : ℤ)) + 1 := by push_cast; ring
      have e2 : -(4 * ((k + 1 : ℕ) : ℤ)) + 4 = -(4 * (k : ℤ)) := by push_cast; ring
      rw [e1, e2] at this
      exact this.symm.trans ih
  obtain ⟨q, hq⟩ : ∃ q : ℤ, y = 4 * q := ⟨y / 4, by omega⟩
  rw [hq]
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact hstep k
  · simpa [mul_neg] using hneg k

lemma fib_eigenvector_one_mod4 {y : ℤ} (hy : y % 4 = 1) :
    3 * Int.fib (y + 1) + Int.fib y ≡ 4 [ZMOD 5] := by
  have hstep : ∀ k : ℕ, 3 * Int.fib ((4 * (k : ℤ) + 1) + 1) + Int.fib (4 * (k : ℤ) + 1) ≡ 4 [ZMOD 5] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have e1 : 4 * ((k + 1 : ℕ) : ℤ) + 1 + 1 = (4 * (k : ℤ) + 1) + 5 := by push_cast; ring
      have e2 : 4 * ((k + 1 : ℕ) : ℤ) + 1 = (4 * (k : ℤ) + 1) + 4 := by push_cast; ring
      rw [e1, e2]
      exact (fib_eigenvector_mod5 (4 * (k : ℤ) + 1)).trans ih
  have hneg : ∀ k : ℕ, 3 * Int.fib (-(4 * (k : ℤ)) + 1 + 1) + Int.fib (-(4 * (k : ℤ)) + 1) ≡ 4 [ZMOD 5] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have := fib_eigenvector_mod5 (-(4 * ((k + 1 : ℕ) : ℤ)) + 1)
      have e1 : -(4 * ((k + 1 : ℕ) : ℤ)) + 1 + 5 = -(4 * (k : ℤ)) + 1 + 1 := by push_cast; ring
      have e2 : -(4 * ((k + 1 : ℕ) : ℤ)) + 1 + 4 = -(4 * (k : ℤ)) + 1 := by push_cast; ring
      rw [e1, e2] at this
      exact this.symm.trans ih
  obtain ⟨q, hq⟩ : ∃ q : ℤ, y = 4 * q + 1 := ⟨y / 4, by omega⟩
  rw [hq]
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact hstep k
  · simpa [mul_neg] using hneg k

/-- 5-adic derivative of `Int.fib` on shifts by `24 * 5^k * t`:
`F(y + 24 * 5^k * t) ≡ F(y) + 24 * 5^k * t * D (mod 24 * 5^(k+1))`,
where `D = 2` if `y % 4 = 0`, and `D = 1` if `y % 4 = 1`. -/
lemma fib_shift_24_five_pow {k : ℕ} (hk : 1 ≤ k) (y t : ℤ) :
    Int.fib (y + 24 * (5 ^ k : ℤ) * t) ≡
      Int.fib y + (5 ^ k : ℤ) * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) [ZMOD ((5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hQ := Q_pow_four_mul_five_pow k hk
  have hlin_mul : ∀ a b : ℤ,
      MatModEq (5 ^ (k + 1)) ((1 + ((5 ^ k : ℤ) * a) • B5) * (1 + ((5 ^ k : ℤ) * b) • B5))
        (1 + ((5 ^ k : ℤ) * (a + b)) • B5) := by
    intro a b i j
    have hexp : (1 + ((5 ^ k : ℤ) * a) • B5) * (1 + ((5 ^ k : ℤ) * b) • B5) =
        (1 + ((5 ^ k : ℤ) * (a + b)) • B5) + (((5 ^ k : ℤ) * (5 ^ k : ℤ)) * (a * b)) • (B5 * B5) := by
      rw [𝔎             , 𝓥             , 𝓥             , one_mul, one_mul, mul_one, smul_mul_smul_comm]
      ext r c
      simp only [𝒰               , 𝒬                , smul_eq_mul]
      ring
    rw [hexp]
    simp only [𝒰               , 𝒬                , smul_eq_mul]
    rw [𝒜                ]
    have hM : ((5 ^ (k + 1) : ℕ) : ℤ) = (5 : ℤ) ^ (k + 1) := by push_cast; rfl
    rw [hM]
    have h2k : (5 : ℤ) ^ (k + 1) ∣ (5 : ℤ) ^ k * (5 : ℤ) ^ k := by
      rw [← pow_add]; exact pow_dvd_pow 5 (by omega)
    have hsub : ((1 : Mat2) i j + 5 ^ k * (a + b) * B5 i j) -
        ((1 : Mat2) i j + 5 ^ k * (a + b) * B5 i j + 5 ^ k * 5 ^ k * (a * b) * (B5 * B5) i j) =
        -((5 : ℤ) ^ k * (5 : ℤ) ^ k * ((a * b) * (B5 * B5) i j)) := by ring
    rw [hsub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left h2k _)
  have hmat_s : ∀ s : ℤ, MatModEq (5 ^ (k + 1)) (fibMat ((4 * 5 ^ k : ℕ) * s)) (1 + ((5 ^ k : ℤ) * s) • B5) := by
    intro s
    have hnat : ∀ n : ℕ, MatModEq (5 ^ (k + 1)) (fibMat ((4 * 5 ^ k : ℕ) * (n : ℤ))) (1 + ((5 ^ k : ℤ) * (n : ℤ)) • B5) := by
      intro n
      induction n with
      | zero =>
        simp only [𝔓            , mul_zero, zero_smul, add_zero]
        have : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
        rw [this]; exact matModEq_refl _ _
      | succ n ihn =>
        have hadd : (4 * 5 ^ k : ℕ) * ((n + 1 : ℕ) : ℤ) = (4 * 5 ^ k : ℕ) * (n : ℤ) + ((4 * 5 ^ k : ℕ) : ℤ) := by
          push_cast; ring
        rw [hadd, ← fibMat_mul, ← Q_pow_eq_fibMat]
        have hQ1 : MatModEq (5 ^ (k + 1)) (Q ^ (4 * 5 ^ k)) (1 + ((5 ^ k : ℤ) * 1) • B5) := by
          simpa using hQ
        have hm := matModEq_trans (matModEq_mul ihn hQ1) (hlin_mul (n : ℤ) 1)
        simpa [𝓯           , 𝓢           ] using hm
    obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
    · exact hnat n
    · have hpos := hnat n
      have hmul := matModEq_mul (matModEq_refl (5 ^ (k + 1)) (fibMat ((4 * 5 ^ k : ℕ) * -(n : ℤ)))) hpos
      rw [fibMat_mul] at hmul
      have hzero : (4 * 5 ^ k : ℕ) * -(n : ℤ) + (4 * 5 ^ k : ℕ) * (n : ℤ) = 0 := by ring
      rw [hzero] at hmul
      have h1eq : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [h1eq] at hmul
      have hinv : MatModEq (5 ^ (k + 1)) ((1 + ((5 ^ k : ℤ) * (n : ℤ)) • B5) * (1 + ((5 ^ k : ℤ) * -(n : ℤ)) • B5)) 1 := by
        simpa [add_neg_cancel] using hlin_mul (n : ℤ) (-(n : ℤ))
      have hmul2 := matModEq_mul hmul (matModEq_refl (5 ^ (k + 1)) (1 + ((5 ^ k : ℤ) * -(n : ℤ)) • B5))
      rw [one_mul, 𝔅               ] at hmul2
      have hmul3 := matModEq_trans hmul2 (matModEq_mul (matModEq_refl _ _) hinv)
      rw [mul_one] at hmul3
      exact matModEq_symm hmul3
  have hshift := hmat_s (6 * t)
  have hmul := matModEq_mul hshift (matModEq_refl (5 ^ (k + 1)) (fibMat y))
  rw [fibMat_mul] at hmul
  have harg : (4 * 5 ^ k : ℕ) * (6 * t) + y = y + 24 * (5 ^ k : ℤ) * t := by push_cast; ring
  rw [harg] at hmul
  have h10 := hmul 1 0
  simp only [fibMat, 𝒾               , Fin.sum_univ_two, 𝒰               , 𝒬                ,
    smul_eq_mul, B5, 𝒸              , 𝒵                   , 𝒷                  ,
    𝓗                   (by decide : (1 : Fin 2) ≠ 0), 𝓧                  , zero_add] at h10
  have heq : (5 : ℤ) ^ k * (6 * t) * 3 * Int.fib (y + 1) + (1 + (5 : ℤ) ^ k * (6 * t) * 1) * Int.fib y =
      Int.fib y + (5 : ℤ) ^ k * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) := by ring
  rw [heq] at h10
  exact h10

lemma fib_shift_24_deriv0 {k : ℕ} (hk : 1 ≤ k) {y : ℤ} (hy : y % 4 = 0) (t : ℤ) :
    Int.fib (y + 24 * (5 ^ k : ℤ) * t) ≡ Int.fib y + 24 * (5 ^ k : ℤ) * (2 * t) [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hcop : Nat.Coprime 24 (5 ^ (k + 1)) := 𝓇                     _ (by decide)
  rw [𝒜                ]
  have h24 : (24 : ℤ) ∣ Int.fib y + 24 * (5 ^ k : ℤ) * (2 * t) - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := by
    have hf : Int.fib (y + 24 * (5 ^ k : ℤ) * t) ≡ Int.fib y [ZMOD (24 : ℤ)] := by
      apply fib_modEq_of_modEq_pisano (by omega : 0 < 24)
      rw [pisano_24, 𝒜                ]
      exact ⟨-(5 ^ k * t), by ring⟩
    have hd : (24 : ℤ) ∣ Int.fib y - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := 𝒜.mp                 hf
    have : Int.fib y + 24 * (5 ^ k : ℤ) * (2 * t) - Int.fib (y + 24 * (5 ^ k : ℤ) * t) =
        (Int.fib y - Int.fib (y + 24 * (5 ^ k : ℤ) * t)) + 24 * ((5 ^ k : ℤ) * (2 * t)) := by ring
    rw [this]; exact dvd_add hd (dvd_mul_right _ _)
  have h5 : ((5 ^ (k + 1) : ℕ) : ℤ) ∣ Int.fib y + 24 * (5 ^ k : ℤ) * (2 * t) - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := by
    rw [← 𝒜                ]
    apply (fib_shift_24_five_pow hk y t).trans
    have heig := fib_eigenvector_zero_mod4 hy
    have hcoeff : (5 : ℤ) ^ k * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) ≡
        24 * (5 : ℤ) ^ k * (2 * t) [ZMOD ((5 ^ (k + 1) : ℕ) : ℤ)] := by
      rw [𝒜                ]
      have hM : ((5 ^ (k + 1) : ℕ) : ℤ) = (5 : ℤ) ^ k * 5 := by push_cast; rw [pow_succ]
      rw [hM]
      obtain ⟨c, hc⟩ := 𝒜.mp                 heig
      have hsub : 24 * (5 : ℤ) ^ k * (2 * t) - (5 : ℤ) ^ k * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) =
          (5 : ℤ) ^ k * 5 * (6 * t * (1 + c)) := by
        have h3 : 3 * Int.fib (y + 1) + Int.fib y = 3 - 5 * c := by linarith
        rw [h3]; ring
      rw [hsub]; exact dvd_mul_right _ _
    exact (𝒦              _).add hcoeff
  rw [← hcop.lcm_eq_mul]
  exact int_lcm_dvd h24 h5

lemma fib_shift_24_deriv1 {k : ℕ} (hk : 1 ≤ k) {y : ℤ} (hy : y % 4 = 1) (t : ℤ) :
    Int.fib (y + 24 * (5 ^ k : ℤ) * t) ≡ Int.fib y + 24 * (5 ^ k : ℤ) * t [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hcop : Nat.Coprime 24 (5 ^ (k + 1)) := 𝓇                     _ (by decide)
  rw [𝒜                ]
  have h24 : (24 : ℤ) ∣ Int.fib y + 24 * (5 ^ k : ℤ) * t - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := by
    have hf : Int.fib (y + 24 * (5 ^ k : ℤ) * t) ≡ Int.fib y [ZMOD (24 : ℤ)] := by
      apply fib_modEq_of_modEq_pisano (by omega : 0 < 24)
      rw [pisano_24, 𝒜                ]
      exact ⟨-(5 ^ k * t), by ring⟩
    have hd : (24 : ℤ) ∣ Int.fib y - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := 𝒜.mp                 hf
    have : Int.fib y + 24 * (5 ^ k : ℤ) * t - Int.fib (y + 24 * (5 ^ k : ℤ) * t) =
        (Int.fib y - Int.fib (y + 24 * (5 ^ k : ℤ) * t)) + 24 * ((5 ^ k : ℤ) * t) := by ring
    rw [this]; exact dvd_add hd (dvd_mul_right _ _)
  have h5 : ((5 ^ (k + 1) : ℕ) : ℤ) ∣ Int.fib y + 24 * (5 ^ k : ℤ) * t - Int.fib (y + 24 * (5 ^ k : ℤ) * t) := by
    rw [← 𝒜                ]
    apply (fib_shift_24_five_pow hk y t).trans
    have heig := fib_eigenvector_one_mod4 hy
    have hcoeff : (5 : ℤ) ^ k * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) ≡
        24 * (5 : ℤ) ^ k * t [ZMOD ((5 ^ (k + 1) : ℕ) : ℤ)] := by
      rw [𝒜                ]
      have hM : ((5 ^ (k + 1) : ℕ) : ℤ) = (5 : ℤ) ^ k * 5 := by push_cast; rw [pow_succ]
      rw [hM]
      obtain ⟨c, hc⟩ := 𝒜.mp                 heig
      have hsub : 24 * (5 : ℤ) ^ k * t - (5 : ℤ) ^ k * (6 * t) * (3 * Int.fib (y + 1) + Int.fib y) =
          (5 : ℤ) ^ k * 5 * (6 * t * c) := by
        have h4 : 3 * Int.fib (y + 1) + Int.fib y = 4 - 5 * c := by linarith
        rw [h4]; ring
      rw [hsub]; exact dvd_mul_right _ _
    exact (𝒦              _).add hcoeff
  rw [← hcop.lcm_eq_mul]
  exact int_lcm_dvd h24 h5

/-- The recurrent set modulo 24: `{0, 1, 5, 13, 17}`. -/
def InR0 (x : ℤ) : Prop :=
  x % 24 = 0 ∨ x % 24 = 1 ∨ x % 24 = 5 ∨ x % 24 = 13 ∨ x % 24 = 17

lemma fib_mod24_table (r : Fin 24) :
    Int.fib (r.val : ℤ) % 24 = ((Nat.fib r.val % 24 : ℕ) : ℤ) := by
  simp [𝒪              ]

lemma fib_iter_modEq {M : ℕ} (hM : 0 < M) (hpi : pisano M ∣ M) :
    ∀ k : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD (M : ℤ)] →
      (Int.fib^[k]) x ≡ (Int.fib^[k]) y [ZMOD (M : ℤ)] := by
  intro k
  induction k with
  | zero => intro x y h; exact h
  | succ k ih =>
    intro x y h
    simp only [𝒞                           ]
    exact fib_modEq_of_modEq_dvd hM hpi (ih x y h)

/-- Fast O(log n) Fibonacci modulo `M` via binary matrix exponentiation, for instant `decide` proofs. -/
def qMulMod (M : ℕ) (A B : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((A.1 * B.1 + A.2.1 * B.2.2.1) % M,
   (A.1 * B.2.1 + A.2.1 * B.2.2.2) % M,
   (A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1) % M,
   (A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2) % M)

def qPowModAux (M : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (1 % M, 0, 0, 1 % M)
  | fuel + 1, n =>
    if n = 0 then (1 % M, 0, 0, 1 % M)
    else
      let r := qPowModAux M fuel (n / 2)
      let sq := qMulMod M r r
      if n % 2 = 0 then sq else qMulMod M (1 % M, 1 % M, 1 % M, 0) sq

def fibMod (M n : ℕ) : ℕ := (qPowModAux M 16 n).2.1

lemma qPowModAux_spec (M : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel →
    ((qPowModAux M fuel n).1 : ℤ) ≡ (Q ^ n) 0 0 [ZMOD (M : ℤ)] ∧
    ((qPowModAux M fuel n).2.1 : ℤ) ≡ (Q ^ n) 0 1 [ZMOD (M : ℤ)] ∧
    ((qPowModAux M fuel n).2.2.1 : ℤ) ≡ (Q ^ n) 1 0 [ZMOD (M : ℤ)] ∧
    ((qPowModAux M fuel n).2.2.2 : ℤ) ≡ (Q ^ n) 1 1 [ZMOD (M : ℤ)] := by
  have hmul : ∀ (A B : ℕ × ℕ × ℕ × ℕ) (X Y : Mat2),
      ((A.1 : ℤ) ≡ X 0 0 [ZMOD (M : ℤ)] ∧ (A.2.1 : ℤ) ≡ X 0 1 [ZMOD (M : ℤ)] ∧
       (A.2.2.1 : ℤ) ≡ X 1 0 [ZMOD (M : ℤ)] ∧ (A.2.2.2 : ℤ) ≡ X 1 1 [ZMOD (M : ℤ)]) →
      ((B.1 : ℤ) ≡ Y 0 0 [ZMOD (M : ℤ)] ∧ (B.2.1 : ℤ) ≡ Y 0 1 [ZMOD (M : ℤ)] ∧
       (B.2.2.1 : ℤ) ≡ Y 1 0 [ZMOD (M : ℤ)] ∧ (B.2.2.2 : ℤ) ≡ Y 1 1 [ZMOD (M : ℤ)]) →
      (((qMulMod M A B).1 : ℤ) ≡ (X * Y) 0 0 [ZMOD (M : ℤ)] ∧
       ((qMulMod M A B).2.1 : ℤ) ≡ (X * Y) 0 1 [ZMOD (M : ℤ)] ∧
       ((qMulMod M A B).2.2.1 : ℤ) ≡ (X * Y) 1 0 [ZMOD (M : ℤ)] ∧
       ((qMulMod M A B).2.2.2 : ℤ) ≡ (X * Y) 1 1 [ZMOD (M : ℤ)]) := by
    intro A B X Y ⟨hA00, hA01, hA10, hA11⟩ ⟨hB00, hB01, hB10, hB11⟩
    have hmodZ : ∀ u : ℕ, ((u % M : ℕ) : ℤ) ≡ (u : ℤ) [ZMOD (M : ℤ)] := by
      intro u; rw [Int.ModEq, 𝓱               , 𝓹            ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [qMulMod, 𝒾               , Fin.sum_univ_two]
      exact (hmodZ _).trans (by push_cast; exact (hA00.mul hB00).add (hA01.mul hB10))
    · simp only [qMulMod, 𝒾               , Fin.sum_univ_two]
      exact (hmodZ _).trans (by push_cast; exact (hA00.mul hB01).add (hA01.mul hB11))
    · simp only [qMulMod, 𝒾               , Fin.sum_univ_two]
      exact (hmodZ _).trans (by push_cast; exact (hA10.mul hB00).add (hA11.mul hB10))
    · simp only [qMulMod, 𝒾               , Fin.sum_univ_two]
      exact (hmodZ _).trans (by push_cast; exact (hA10.mul hB01).add (hA11.mul hB11))
  have h1 : ((1 % M : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, 𝓱               , 𝓹            ]; rfl
  have hQ1 : (((1 % M, 1 % M, 1 % M, 0) : ℕ × ℕ × ℕ × ℕ).1 : ℤ) ≡ Q 0 0 [ZMOD (M : ℤ)] ∧
      (((1 % M, 1 % M, 1 % M, 0) : ℕ × ℕ × ℕ × ℕ).2.1 : ℤ) ≡ Q 0 1 [ZMOD (M : ℤ)] ∧
      (((1 % M, 1 % M, 1 % M, 0) : ℕ × ℕ × ℕ × ℕ).2.2.1 : ℤ) ≡ Q 1 0 [ZMOD (M : ℤ)] ∧
      (((1 % M, 1 % M, 1 % M, 0) : ℕ × ℕ × ℕ × ℕ).2.2.2 : ℤ) ≡ Q 1 1 [ZMOD (M : ℤ)] :=
    ⟨h1, h1, h1, 𝒦              0⟩
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    exact ⟨h1, 𝒦              0, 𝒦              0, h1⟩
  | succ fuel ih =>
    intro n hn
    simp only [qPowModAux]
    split_ifs with hn0 heven
    · subst hn0
      exact ⟨h1, 𝒦              0, 𝒦              0, h1⟩
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hr := ih (n / 2) hhalf
      have hsq := hmul _ _ _ _ hr hr
      rw [← pow_add] at hsq
      have hexp : n / 2 + n / 2 = n := by omega
      rwa [hexp] at hsq
    · have hhalf : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hr := ih (n / 2) hhalf
      have hsq := hmul _ _ _ _ hr hr
      rw [← pow_add] at hsq
      have hodd := hmul _ _ _ _ hQ1 hsq
      have hexp : Q * Q ^ (n / 2 + n / 2) = Q ^ n := by
        rw [← pow_succ']; congr 1; omega
      rwa [hexp] at hodd

lemma qPowModAux_lt {M : ℕ} (hM : 0 < M) : ∀ fuel n : ℕ, (qPowModAux M fuel n).2.1 < M := by
  intro fuel n
  cases fuel with
  | zero => exact hM
  | succ fuel =>
    simp only [qPowModAux]
    split_ifs
    · exact hM
    · exact 𝓛          _ hM
    · exact 𝓛          _ hM

lemma fibMod_lt {M : ℕ} (hM : 0 < M) (n : ℕ) : fibMod M n < M :=
  qPowModAux_lt hM 16 n

lemma fibMod_eq {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : n < 2 ^ 16) : fibMod M n = Nat.fib n % M := by
  have h := (qPowModAux_spec M 16 n hn).2.1
  rw [Q_pow_eq_fibMat] at h
  simp only [fibMat, 𝒸              , 𝒵                   , 𝒷                  , 𝒪              ] at h
  have hnat : fibMod M n ≡ Nat.fib n [MOD M] := 𝓂.mp                     h
  rw [Nat.ModEq] at hnat
  rw [← hnat, 𝓓                (fibMod_lt hM n)]

lemma fib_mod_eq_fibMod {M : ℕ} (hM : 0 < M) (hMle : M ≤ 2 ^ 16) (hpi : pisano M ∣ M) (x : ℤ) :
    Int.fib x % (M : ℤ) = ((fibMod M (x % (M : ℤ)).toNat : ℕ) : ℤ) := by
  have h0 : 0 ≤ x % (M : ℤ) := 𝓁               x (by omega)
  have hlt : (x % (M : ℤ)).toNat < M := by
    have h2 := 𝓈                  x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega
  have hxr : x ≡ (((x % (M : ℤ)).toNat : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    rw [Int.ModEq, 𝓚                   h0, 𝓹            ]
  have hf := fib_modEq_of_modEq_dvd hM hpi hxr
  rw [Int.ModEq, 𝒪              ] at hf
  rw [hf, fibMod_eq hM (by omega), 𝓱               ]

lemma fib_iter_mod_eq_fibMod {M : ℕ} (hM : 0 < M) (hMle : M ≤ 2 ^ 16) (hpi : pisano M ∣ M) (k : ℕ) (x : ℤ) :
    (Int.fib^[k]) x % (M : ℤ) =
      (((fibMod M)^[k] (x % (M : ℤ)).toNat % M : ℕ) : ℤ) := by
  have hlt_iter : ∀ j : ℕ, ((fibMod M)^[j] (x % (M : ℤ)).toNat) < M := by
    intro j
    cases j with
    | zero =>
      simp only [𝓸                    , id_eq]
      have h0 : 0 ≤ x % (M : ℤ) := 𝓁               x (by omega)
      have h2 := 𝓈                  x (by exact_mod_cast hM : (0 : ℤ) < M)
      omega
    | succ j =>
      rw [𝒞                           ]
      exact fibMod_lt hM _
  induction k with
  | zero =>
    simp only [𝓸                    , id_eq]
    have h0 : 0 ≤ x % (M : ℤ) := 𝓁               x (by omega)
    have hlt : (x % (M : ℤ)).toNat < M := by
      have h2 := 𝓈                  x (by exact_mod_cast hM : (0 : ℤ) < M)
      omega
    rw [𝓓                hlt, 𝓚                   h0]
  | succ k ih =>
    simp only [𝒞                           ]
    have hstep := fib_mod_eq_fibMod hM hMle hpi ((Int.fib^[k]) x)
    have htoNat : (((Int.fib^[k]) x) % (M : ℤ)).toNat = ((fibMod M)^[k] (x % (M : ℤ)).toNat) % M := by
      rw [ih, Int.toNat_natCast]
    rw [hstep, htoNat, 𝓓                (hlt_iter k), 𝓓                (fibMod_lt hM _)]

lemma fib_iter4_inR0 (x : ℤ) : InR0 ((Int.fib^[4]) x) := by
  have hcheck : ∀ r : Fin 24,
      let v := ((fibMod 24)^[4] r.val) % 24
      v = 0 ∨ v = 1 ∨ v = 5 ∨ v = 13 ∨ v = 17 := by decide
  have hpi : pisano 24 ∣ 24 := by rw [pisano_24]
  have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 24) (by omega) hpi 4 x
  have hrlt : (x % 24).toNat < 24 := by
    have h1 := 𝓁               x (by omega : (24 : ℤ) ≠ 0)
    have h2 := 𝓈                  x (by omega : (0 : ℤ) < 24)
    omega
  have hc := hcheck ⟨(x % 24).toNat, hrlt⟩
  simp only at hc
  simp only [𝒱             ] at hmod
  unfold InR0
  rw [hmod]
  rcases hc with h | h | h | h | h <;> rw [h] <;> simp

lemma inR0_fib_cases {x : ℤ} (hx : InR0 x) :
    (x % 24 = 0 ∧ Int.fib x % 24 = 0) ∨
    (x % 4 = 1 ∧ (Int.fib x % 24 = 1 ∨ Int.fib x % 24 = 5 ∨ Int.fib x % 24 = 13 ∨ Int.fib x % 24 = 17)) := by
  have hstep := fib_mod_eq_fibMod (by omega : 0 < 24) (by omega) (by rw [pisano_24]) x
  simp only [𝒱             ] at hstep
  rcases hx with h0 | h1 | h5 | h13 | h17
  · left; refine ⟨h0, ?_⟩
    rw [hstep, h0]; decide
  · right; refine ⟨by omega, ?_⟩
    rw [hstep, h1]; left; decide
  · right; refine ⟨by omega, ?_⟩
    rw [hstep, h5]; right; left; decide
  · right; refine ⟨by omega, ?_⟩
    rw [hstep, h13]; right; right; right; decide
  · right; refine ⟨by omega, ?_⟩
    rw [hstep, h17]; right; right; left; decide

lemma inR0_fib {x : ℤ} (hx : InR0 x) : InR0 (Int.fib x) := by
  rcases inR0_fib_cases hx with ⟨_, h⟩ | ⟨_, h⟩
  · left; exact h
  · right; exact h

lemma inR0_fib_iter (k : ℕ) {x : ℤ} (hx : InR0 x) : InR0 ((Int.fib^[k]) x) := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [𝒞                           ]; exact inR0_fib ih

/-- Derivative of `G = F^[4]` on `24 * 5^k` shifts is `+1 (mod 5)` for every `x ∈ R0`. -/
lemma G_shift_deriv {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : InR0 x) (t : ℤ) :
    (Int.fib^[4]) (x + 24 * (5 ^ k : ℤ) * t) ≡
      (Int.fib^[4]) x + 24 * (5 ^ k : ℤ) * t [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hpi : pisano (24 * 5 ^ (k + 1)) ∣ 24 * 5 ^ (k + 1) := by rw [pisano_24_mul_five_pow]
  have hMpos : 0 < 24 * 5 ^ (k + 1) := by positivity
  have hcong : ∀ a b : ℤ, a ≡ b [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] →
      Int.fib a ≡ Int.fib b [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] :=
    fun _ _ h => fib_modEq_of_modEq_dvd hMpos hpi h
  rcases inR0_fib_cases hx with ⟨hx0, hfx0⟩ | ⟨hx1, hfx1⟩
  · -- x % 24 = 0: every iterate has % 24 = 0, hence % 4 = 0
    have hf0 : ∀ y : ℤ, y % 24 = 0 → Int.fib y % 24 = 0 := fun y hy =>
      (inR0_fib_cases (Or.inl hy)).resolve_right (by omega) |>.2
    have h1 := fib_shift_24_deriv0 hk (by omega : x % 4 = 0) t
    have h2 := (hcong _ _ h1).trans (fib_shift_24_deriv0 hk (by omega : Int.fib x % 4 = 0) (2 * t))
    have hfx2 : (Int.fib^[2]) x % 24 = 0 := hf0 _ hfx0
    have h3 := (hcong _ _ h2).trans (fib_shift_24_deriv0 hk (by omega : (Int.fib^[2]) x % 4 = 0) (2 * (2 * t)))
    have hfx3 : (Int.fib^[3]) x % 24 = 0 := hf0 _ hfx2
    have h4 := (hcong _ _ h3).trans (fib_shift_24_deriv0 hk (by omega : (Int.fib^[3]) x % 4 = 0) (2 * (2 * (2 * t))))
    apply h4.trans
    rw [𝒜                ]
    have hM : ((24 * 5 ^ (k + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ k * 5 := by push_cast; rw [pow_succ]; ring
    rw [hM]
    have hf4eq : (Int.fib^[4]) x = Int.fib ((Int.fib^[3]) x) := 𝒞                            Int.fib 3 x
    rw [hf4eq]
    exact ⟨-(3 * t), by ring⟩
  · -- x % 4 = 1 and all iterates stay in {1, 5, 13, 17} mod 24, hence % 4 = 1
    have h1 := fib_shift_24_deriv1 hk hx1 t
    have hfx1_mod4 : Int.fib x % 4 = 1 := by omega
    have h2 := (hcong _ _ h1).trans (fib_shift_24_deriv1 hk hfx1_mod4 t)
    have hfx2_in : (Int.fib^[2]) x % 24 = 1 ∨ (Int.fib^[2]) x % 24 = 5 ∨
        (Int.fib^[2]) x % 24 = 13 ∨ (Int.fib^[2]) x % 24 = 17 :=
      (inR0_fib_cases (Or.inr hfx1)).resolve_left (by omega) |>.2
    have h3 := (hcong _ _ h2).trans (fib_shift_24_deriv1 hk (by omega : (Int.fib^[2]) x % 4 = 1) t)
    have hfx3_in : (Int.fib^[3]) x % 24 = 1 ∨ (Int.fib^[3]) x % 24 = 5 ∨
        (Int.fib^[3]) x % 24 = 13 ∨ (Int.fib^[3]) x % 24 = 17 :=
      (inR0_fib_cases (Or.inr hfx2_in)).resolve_left (by omega) |>.2
    exact (hcong _ _ h3).trans (fib_shift_24_deriv1 hk (by omega : (Int.fib^[3]) x % 4 = 1) t)

lemma G_iter_shift_deriv {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℤ} (hx : InR0 x) (t : ℤ) :
    ((Int.fib^[4])^[m]) (x + 24 * (5 ^ k : ℤ) * t) ≡
      ((Int.fib^[4])^[m]) x + 24 * (5 ^ k : ℤ) * t [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hpi : pisano (24 * 5 ^ (k + 1)) ∣ 24 * 5 ^ (k + 1) := by rw [pisano_24_mul_five_pow]
  have hMpos : 0 < 24 * 5 ^ (k + 1) := by positivity
  induction m with
  | zero => exact 𝒦              _
  | succ m ih =>
    simp only [𝒞                           ]
    have hstep := fib_iter_modEq hMpos hpi 4 _ _ ih
    have hR0 : InR0 (((Int.fib^[4])^[m]) x) := by
      rw [← 𝓃                   ]; exact inR0_fib_iter _ hx
    exact hstep.trans (G_shift_deriv hk hR0 t)

lemma G_fix_mod_120 {x : ℤ} (hx : InR0 x) :
    (Int.fib^[4]) x ≡ x [ZMOD (120 : ℤ)] := by
  have hcheck0 : ∀ k : Fin 5, ((fibMod 120)^[4] (24 * k.val + 0)) % 120 = 24 * k.val + 0 := by decide
  have hcheck1 : ∀ k : Fin 5, ((fibMod 120)^[4] (24 * k.val + 1)) % 120 = 24 * k.val + 1 := by decide
  have hcheck5 : ∀ k : Fin 5, ((fibMod 120)^[4] (24 * k.val + 5)) % 120 = 24 * k.val + 5 := by decide
  have hcheck13 : ∀ k : Fin 5, ((fibMod 120)^[4] (24 * k.val + 13)) % 120 = 24 * k.val + 13 := by decide
  have hcheck17 : ∀ k : Fin 5, ((fibMod 120)^[4] (24 * k.val + 17)) % 120 = 24 * k.val + 17 := by decide
  have hpi : pisano 120 ∣ 120 := by
    have : 120 = 24 * 5 ^ 1 := by decide
    rw [this, pisano_24_mul_five_pow]
  have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 120) (by omega) hpi 4 x
  set r := (x % 120).toNat
  have hrlt : r < 120 := by
    have h1 := 𝓁               x (by omega : (120 : ℤ) ≠ 0)
    have h2 := 𝓈                  x (by omega : (0 : ℤ) < 120)
    omega
  have hr24 : r % 24 = (x % 24).toNat := by
    have h1 := 𝓁               x (by omega : (120 : ℤ) ≠ 0)
    have h2 := 𝓁               x (by omega : (24 : ℤ) ≠ 0)
    have h3 : (x % 120) % 24 = x % 24 := 𝓅                    x (by decide : (24 : ℤ) ∣ 120)
    omega
  set k : Fin 5 := ⟨r / 24, by omega⟩
  have hc : ((fibMod 120)^[4] r) % 120 = r := by
    have hdiv : r = 24 * k.val + r % 24 := by dsimp [k]; omega
    rcases hx with h | h | h | h | h
    · have hm : r % 24 = 0 := by omega
      rw [hdiv, hm]; exact hcheck0 k
    · have hm : r % 24 = 1 := by omega
      rw [hdiv, hm]; exact hcheck1 k
    · have hm : r % 24 = 5 := by omega
      rw [hdiv, hm]; exact hcheck5 k
    · have hm : r % 24 = 13 := by omega
      rw [hdiv, hm]; exact hcheck13 k
    · have hm : r % 24 = 17 := by omega
      rw [hdiv, hm]; exact hcheck17 k
  simp only [𝒱             ] at hmod
  rw [Int.ModEq, hmod, hc]
  have h0 : 0 ≤ x % 120 := 𝓁               x (by omega)
  exact 𝓚                   h0

/-- Upper bound for Conjecture 2: on `R0`, `F^[4 * 5^(e-1)] x ≡ x (mod 24 * 5^e)`. -/
lemma G_iter_fix_mod_24_five_pow : ∀ e : ℕ, 1 ≤ e → ∀ x : ℤ, InR0 x →
    (Int.fib^[4 * 5 ^ (e - 1)]) x ≡ x [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
  intro e he
  obtain ⟨m, rfl⟩ := 𝒶                        he
  clear he
  induction m with
  | zero =>
    intro x hx
    simpa using G_fix_mod_120 hx
  | succ m ih =>
    intro x hx
    set e := m + 1
    have he1 : 1 ≤ e := by omega
    have hpi : pisano (24 * 5 ^ (e + 1)) ∣ 24 * 5 ^ (e + 1) := by rw [pisano_24_mul_five_pow]
    have hMpos : 0 < 24 * 5 ^ (e + 1) := by positivity
    -- Let H = (Int.fib^[4])^[5^(e-1)] = Int.fib^[4 * 5^(e-1)]
    let H : ℤ → ℤ := (Int.fib^[4])^[5 ^ (e - 1)]
    have hH_eq : ∀ y, H y = (Int.fib^[4 * 5 ^ (e - 1)]) y := by
      intro y; simp only [H, ← 𝓃                   ]
    have hH_fix : H x ≡ x [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
      rw [hH_eq]; exact ih x hx
    obtain ⟨w, hw⟩ := 𝒜.mp                 hH_fix.symm
    have hHx : H x = x + 24 * (5 ^ e : ℤ) * w := by
      push_cast at hw; linarith
    -- By induction on j, H^[j] x ≡ x + 24 * 5^e * (j * w) [ZMOD 24 * 5^(e+1)]
    have hHj : ∀ j : ℕ, (H^[j]) x ≡ x + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
      intro j
      induction j with
      | zero => simp [𝒦             ]
      | succ j ihj =>
        simp only [𝒞                           ]
        have hcong : H ((H^[j]) x) ≡ H (x + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w)) [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
          rw [hH_eq, hH_eq]; exact fib_iter_modEq hMpos hpi _ _ _ ihj
        have hderiv := G_iter_shift_deriv he1 (5 ^ (e - 1)) hx ((j : ℤ) * w)
        apply (hcong.trans hderiv).trans
        change H x + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) ≡ _ [ZMOD _]
        rw [hHx]
        have heq : x + 24 * (5 ^ e : ℤ) * w + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) =
            x + 24 * (5 ^ e : ℤ) * (((j + 1 : ℕ) : ℤ) * w) := by push_cast; ring
        rw [heq]
    have h5 := hHj 5
    have h5eq : (H^[5]) x = (Int.fib^[4 * 5 ^ (m + 1 + 1 - 1)]) x := by
      simp only [H, ← 𝓃                   ]
      have hidx : 4 * 5 ^ (e - 1) * 5 = 4 * 5 ^ (m + 1 + 1 - 1) := by
        have hsub : m + 1 + 1 - 1 = e := by omega
        have h5e : 5 ^ e = 5 ^ (e - 1) * 5 := by
          have : e = (e - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [hsub, h5e]; ring
      rw [hidx]
    rw [← h5eq]
    apply h5.trans
    rw [𝒜                ]
    have hM : ((24 * 5 ^ (e + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ e * 5 := by push_cast; rw [pow_succ]; ring
    change ((24 * 5 ^ (e + 1) : ℕ) : ℤ) ∣ x - (x + 24 * (5 : ℤ) ^ e * ((5 : ℕ) * w))
    rw [hM]
    exact ⟨-w, by push_cast; ring⟩

lemma eventualPeriod_of_dvd {m n t : ℕ} (hmn : m ∣ n) (h : eventualPeriod n t) :
    eventualPeriod m t := by
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun k hk x => (hN k hk x).of_dvd (𝒢.mpr             hmn)⟩

lemma eventualPeriod_24_five_pow {e : ℕ} (he : 1 ≤ e) :
    eventualPeriod (24 * 5 ^ e) (4 * 5 ^ (e - 1)) := by
  refine ⟨4, fun m hm x => ?_⟩
  obtain ⟨k, rfl⟩ := 𝒶                        hm
  have h1 : (Int.fib^[k + 4 + 4 * 5 ^ (e - 1)]) x =
      (Int.fib^[4 * 5 ^ (e - 1)]) ((Int.fib^[k + 4]) x) := by
    rw [← 𝒥                         , add_comm]
  rw [h1]
  have hR0 : InR0 ((Int.fib^[k + 4]) x) := by
    rw [𝒥                         ]
    exact inR0_fib_iter k (fib_iter4_inR0 x)
  exact G_iter_fix_mod_24_five_pow e he _ hR0

/-- `K x = -(F^[2] x)` satisfies `K^[5^(e-1)] 24 ≡ 24 (mod 24 * 5^e)`, giving `F^[2*5^(e-1)] 24 ≡ -24`. -/
def Kmap (x : ℤ) : ℤ := -((Int.fib^[2]) x)

lemma fib_dvd_24 {x : ℤ} (hx : (24 : ℤ) ∣ x) : (24 : ℤ) ∣ Int.fib x := by
  have hx0 : x % 24 = 0 := 𝓻                       hx
  exact Int.dvd_of_emod_eq_zero ((inR0_fib_cases (Or.inl hx0)).resolve_right (by omega)).2

lemma fib_iter_dvd_24 (m : ℕ) {x : ℤ} (hx : (24 : ℤ) ∣ x) : (24 : ℤ) ∣ (Int.fib^[m]) x := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [𝒞                           ]; exact fib_dvd_24 ih

lemma fib_iter_neg_of_dvd_24 (m : ℕ) {x : ℤ} (hx : (24 : ℤ) ∣ x) :
    (Int.fib^[m]) (-x) = -((Int.fib^[m]) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [𝒞                           , ih]
    have h24 : (24 : ℤ) ∣ (Int.fib^[m]) x := fib_iter_dvd_24 m hx
    have heven : Even ((Int.fib^[m]) x) := by
      rcases h24 with ⟨c, hc⟩; exact ⟨12 * c, by linarith⟩
    exact fib_neg_even heven

lemma Kmap_iter_dvd_24 (j : ℕ) {x : ℤ} (hx : (24 : ℤ) ∣ x) : (24 : ℤ) ∣ (Kmap^[j]) x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [𝒞                           , Kmap]
    exact dvd_neg.mpr (fib_iter_dvd_24 2 ih)

lemma Kmap_iter_eq_fib_iter (j : ℕ) {x : ℤ} (hx : (24 : ℤ) ∣ x) :
    (Kmap^[2 * j]) x = (Int.fib^[4 * j]) x ∧
    (Kmap^[2 * j + 1]) x = -((Int.fib^[4 * j + 2]) x) := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hstep1 : (Kmap^[2 * (j + 1)]) x = Kmap ((Kmap^[2 * j + 1]) x) := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, 𝒞                           ]
    have heven : (Kmap^[2 * (j + 1)]) x = (Int.fib^[4 * (j + 1)]) x := by
      rw [hstep1, ih.2, Kmap, fib_iter_neg_of_dvd_24 2 (fib_iter_dvd_24 _ hx), neg_neg,
        ← 𝒥                         ]
      congr 1; omega
    refine ⟨heven, ?_⟩
    rw [𝒞                           , heven, Kmap, ← 𝒥                         ]
    have hidx : 2 + 4 * (j + 1) = 4 * (j + 1) + 2 := by omega
    rw [hidx]

lemma Kmap_shift_deriv {k : ℕ} (hk : 1 ≤ k) {x : ℤ} (hx : (24 : ℤ) ∣ x) (t : ℤ) :
    Kmap (x + 24 * (5 ^ k : ℤ) * t) ≡ Kmap x + 24 * (5 ^ k : ℤ) * t [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hpi : pisano (24 * 5 ^ (k + 1)) ∣ 24 * 5 ^ (k + 1) := by rw [pisano_24_mul_five_pow]
  have hMpos : 0 < 24 * 5 ^ (k + 1) := by positivity
  have hx4 : x % 4 = 0 := by rcases hx with ⟨c, rfl⟩; omega
  have hfx4 : Int.fib x % 4 = 0 := by rcases fib_dvd_24 hx with ⟨c, hc⟩; omega
  have h1 := fib_shift_24_deriv0 hk hx4 t
  have h2 := (fib_modEq_of_modEq_dvd hMpos hpi h1).trans (fib_shift_24_deriv0 hk hfx4 (2 * t))
  have hneg := h2.neg
  change Kmap (x + 24 * (5 ^ k : ℤ) * t) ≡ -((Int.fib^[2]) x + 24 * (5 ^ k : ℤ) * (2 * (2 * t))) [ZMOD _] at hneg
  apply hneg.trans
  rw [Kmap, 𝒜                ]
  have hM : ((24 * 5 ^ (k + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ k * 5 := by push_cast; rw [pow_succ]; ring
  rw [hM]
  exact ⟨t, by ring⟩

lemma Kmap_iter_shift_deriv {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℤ} (hx : (24 : ℤ) ∣ x) (t : ℤ) :
    (Kmap^[m]) (x + 24 * (5 ^ k : ℤ) * t) ≡
      (Kmap^[m]) x + 24 * (5 ^ k : ℤ) * t [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] := by
  have hpi : pisano (24 * 5 ^ (k + 1)) ∣ 24 * 5 ^ (k + 1) := by rw [pisano_24_mul_five_pow]
  have hMpos : 0 < 24 * 5 ^ (k + 1) := by positivity
  induction m with
  | zero => exact 𝒦              _
  | succ m ih =>
    simp only [𝒞                           ]
    have hcong : Kmap ((Kmap^[m]) (x + 24 * (5 ^ k : ℤ) * t)) ≡
        Kmap ((Kmap^[m]) x + 24 * (5 ^ k : ℤ) * t) [ZMOD ((24 * 5 ^ (k + 1) : ℕ) : ℤ)] :=
      (fib_iter_modEq hMpos hpi 2 _ _ ih).neg
    exact hcong.trans (Kmap_shift_deriv hk (Kmap_iter_dvd_24 m hx) t)

lemma Kmap_fix_24_mod_120 : Kmap 24 ≡ 24 [ZMOD (120 : ℤ)] := by
  have hpi : pisano 120 ∣ 120 := by
    have : 120 = 24 * 5 ^ 1 := by decide
    rw [this, pisano_24_mul_five_pow]
  have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 120) (by omega) hpi 2 24
  simp only [𝒱             ] at hmod
  have hval : ((fibMod 120)^[2] (24 % 120)) % 120 = 96 := by decide
  have hf2 : (Int.fib^[2]) 24 % 120 = 96 := by
    rw [hmod]
    have h1 : (24 % (120 : ℤ)).toNat = 24 % 120 := by decide
    rw [h1, hval]; rfl
  rw [Kmap, Int.ModEq]
  omega

lemma Kmap_iter_fix_24 : ∀ e : ℕ, 1 ≤ e →
    (Kmap^[5 ^ (e - 1)]) 24 ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
  intro e he
  obtain ⟨m, rfl⟩ := 𝒶                        he
  clear he
  induction m with
  | zero => simpa using Kmap_fix_24_mod_120
  | succ m ih =>
    set e := m + 1
    have he1 : 1 ≤ e := by omega
    have hpi : pisano (24 * 5 ^ (e + 1)) ∣ 24 * 5 ^ (e + 1) := by rw [pisano_24_mul_five_pow]
    have hMpos : 0 < 24 * 5 ^ (e + 1) := by positivity
    let H : ℤ → ℤ := Kmap^[5 ^ (e - 1)]
    have hH_cong : ∀ a b : ℤ, a ≡ b [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] →
        H a ≡ H b [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
      intro a b hab
      have hcong_iter : ∀ n, (Kmap^[n]) a ≡ (Kmap^[n]) b [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
        intro n
        induction n with
        | zero => exact hab
        | succ n ihn => rw [𝒞                           , 𝒞                           ]; exact (fib_iter_modEq hMpos hpi 2 _ _ ihn).neg
      exact hcong_iter _
    obtain ⟨w, hw⟩ := 𝒜.mp                 ih.symm
    have hHx : H 24 = 24 + 24 * (5 ^ e : ℤ) * w := by push_cast at hw; linarith
    have hHj : ∀ j : ℕ, (H^[j]) 24 ≡ 24 + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
      intro j
      induction j with
      | zero => simp [𝒦             ]
      | succ j ihj =>
        simp only [𝒞                           ]
        have h1 := hH_cong _ _ ihj
        have h2 := Kmap_iter_shift_deriv he1 (5 ^ (e - 1)) (dvd_refl (24 : ℤ)) ((j : ℤ) * w)
        apply (h1.trans h2).trans
        change H 24 + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) ≡ _ [ZMOD _]
        rw [hHx]
        have heq : 24 + 24 * (5 ^ e : ℤ) * w + 24 * (5 ^ e : ℤ) * ((j : ℤ) * w) =
            24 + 24 * (5 ^ e : ℤ) * (((j + 1 : ℕ) : ℤ) * w) := by push_cast; ring
        rw [heq]
    have h5 := hHj 5
    have h5eq : (H^[5]) 24 = (Kmap^[5 ^ (m + 1 + 1 - 1)]) 24 := by
      simp only [H, ← 𝓃                   ]
      have hidx : 5 ^ (e - 1) * 5 = 5 ^ (m + 1 + 1 - 1) := by
        have hsub : m + 1 + 1 - 1 = e := by omega
        have h5e : 5 ^ e = 5 ^ (e - 1) * 5 := by
          have : e = (e - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [hsub, h5e]
      rw [hidx]
    rw [← h5eq]
    apply h5.trans
    rw [𝒜                ]
    have hM : ((24 * 5 ^ (e + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ e * 5 := by push_cast; rw [pow_succ]; ring
    change ((24 * 5 ^ (e + 1) : ℕ) : ℤ) ∣ 24 - (24 + 24 * (5 : ℤ) ^ e * ((5 : ℕ) * w))
    rw [hM]
    exact ⟨-w, by push_cast; ring⟩

lemma fib_half_period_24 {e : ℕ} (he : 1 ≤ e) :
    (Int.fib^[2 * 5 ^ (e - 1)]) 24 ≡ -24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
  have hodd : Odd (5 ^ (e - 1)) := Odd.pow (by decide : Odd 5)
  obtain ⟨j, hj⟩ := hodd
  have hK := Kmap_iter_fix_24 e he
  rw [hj, (Kmap_iter_eq_fib_iter j (dvd_refl 24)).2] at hK
  have hexp : 2 * 5 ^ (e - 1) = 4 * j + 2 := by omega
  rw [hexp]
  simpa using hK.neg

/-- Order-2 precision linear shift for `e ≥ 2` modulo `24 * 5^(e+2)`. -/
lemma fib_shift_24_prec2 {e : ℕ} (he : 2 ≤ e) :
    ∃ c : ℤ → ℤ,
      (∀ z : ℤ, z % 4 = 0 → c z ≡ 2 [ZMOD 5]) ∧
      (∀ z z' : ℤ, z ≡ z' [ZMOD 100] → c z ≡ c z' [ZMOD 25]) ∧
      (∀ z t : ℤ,
        Int.fib (z + 24 * (5 ^ e : ℤ) * t) ≡
          Int.fib z + 24 * (5 ^ e : ℤ) * t * c z [ZMOD ((24 * 5 ^ (e + 2) : ℕ) : ℤ)]) := by
  have hQ := Q_pow_four_mul_five_pow e (by omega)
  let A : Mat2 := Q ^ (4 * 5 ^ e)
  let B : Mat2 := 𝔄         fun i j => (A i j - (1 : Mat2) i j) / (5 ^ e : ℤ)
  have hAB : A = 1 + (5 ^ e : ℤ) • B := by
    ext i j
    simp only [𝒰               , 𝒬                , smul_eq_mul, B, 𝒸              ]
    have hdvd : (5 ^ e : ℤ) ∣ A i j - (1 : Mat2) i j := by
      have h1 := matModEq_of_dvd (pow_dvd_pow 5 (by omega : e ≤ e + 1)) hQ i j
      have h2 : (1 + (5 ^ e : ℤ) • B5) i j ≡ (1 : Mat2) i j [ZMOD ((5 ^ e : ℕ) : ℤ)] := by
        simp only [𝒰               , 𝒬                , smul_eq_mul]
        rw [𝒜                , 𝓊           , 𝒱             ]
        exact ⟨-B5 i j, by ring⟩
      simpa [𝓊           ] using 𝒜.mp                 (h1.trans h2).symm
    have hmul := 𝓨                    hdvd
    linarith
  have hB_mod5 : MatModEq 5 B B5 := by
    intro i j
    have h1 := 𝒜.mp                 (hQ i j).symm
    have hsub : A i j - (1 + (5 ^ e : ℤ) • B5) i j = (5 ^ e : ℤ) * (B i j - B5 i j) := by
      have hAij := congrFun (congrFun hAB i) j
      simp only [𝒰               , 𝒬                , smul_eq_mul] at hAij ⊢
      linarith
    rw [hsub, 𝓊           , 𝒱             , pow_succ] at h1
    have h5 : (5 : ℤ) ∣ B i j - B5 i j :=
      (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ e ≠ 0)).mp h1
    exact (𝒜.mpr                 h5).symm
  -- Multiply linear approximations mod 5^(e+2) since 2*e >= e + 2
  have hlin_mul : ∀ a b : ℤ,
      MatModEq (5 ^ (e + 2)) ((1 + ((5 ^ e : ℤ) * a) • B) * (1 + ((5 ^ e : ℤ) * b) • B))
        (1 + ((5 ^ e : ℤ) * (a + b)) • B) := by
    intro a b i j
    have hexp : (1 + ((5 ^ e : ℤ) * a) • B) * (1 + ((5 ^ e : ℤ) * b) • B) =
        (1 + ((5 ^ e : ℤ) * (a + b)) • B) + (((5 ^ e : ℤ) * (5 ^ e : ℤ)) * (a * b)) • (B * B) := by
      rw [𝔎             , 𝓥             , 𝓥             , one_mul, one_mul, mul_one, smul_mul_smul_comm]
      ext r c; simp only [𝒰               , 𝒬                , smul_eq_mul]; ring
    rw [hexp]
    simp only [𝒰               , 𝒬                , smul_eq_mul]
    rw [𝒜                ]
    have hM : ((5 ^ (e + 2) : ℕ) : ℤ) = (5 : ℤ) ^ (e + 2) := by push_cast; rfl
    rw [hM]
    have h2e : (5 : ℤ) ^ (e + 2) ∣ (5 : ℤ) ^ e * (5 : ℤ) ^ e := by
      rw [← pow_add]; exact pow_dvd_pow 5 (by omega)
    have hsub : ((1 : Mat2) i j + 5 ^ e * (a + b) * B i j) -
        ((1 : Mat2) i j + 5 ^ e * (a + b) * B i j + 5 ^ e * 5 ^ e * (a * b) * (B * B) i j) =
        -((5 : ℤ) ^ e * (5 : ℤ) ^ e * ((a * b) * (B * B) i j)) := by ring
    rw [hsub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left h2e _)
  have hmat_s : ∀ s : ℤ, MatModEq (5 ^ (e + 2)) (fibMat ((4 * 5 ^ e : ℕ) * s)) (1 + ((5 ^ e : ℤ) * s) • B) := by
    intro s
    have hnat : ∀ n : ℕ, MatModEq (5 ^ (e + 2)) (fibMat ((4 * 5 ^ e : ℕ) * (n : ℤ))) (1 + ((5 ^ e : ℤ) * (n : ℤ)) • B) := by
      intro n
      induction n with
      | zero =>
        simp only [𝔓            , mul_zero, zero_smul, add_zero]
        have : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
        rw [this]; exact matModEq_refl _ _
      | succ n ihn =>
        have hadd : (4 * 5 ^ e : ℕ) * ((n + 1 : ℕ) : ℤ) = (4 * 5 ^ e : ℕ) * (n : ℤ) + ((4 * 5 ^ e : ℕ) : ℤ) := by
          push_cast; ring
        rw [hadd, ← fibMat_mul, ← Q_pow_eq_fibMat]
        have hA1 : MatModEq (5 ^ (e + 2)) (Q ^ (4 * 5 ^ e)) (1 + ((5 ^ e : ℤ) * 1) • B) := by
          change MatModEq (5 ^ (e + 2)) A _; rw [hAB, mul_one]; exact matModEq_refl _ _
        have hm := matModEq_trans (matModEq_mul ihn hA1) (hlin_mul (n : ℤ) 1)
        simpa [𝓯           , 𝓢           ] using hm
    obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
    · exact hnat n
    · have hpos := hnat n
      have hmul := matModEq_mul (matModEq_refl (5 ^ (e + 2)) (fibMat ((4 * 5 ^ e : ℕ) * -(n : ℤ)))) hpos
      rw [fibMat_mul] at hmul
      have hzero : (4 * 5 ^ e : ℕ) * -(n : ℤ) + (4 * 5 ^ e : ℕ) * (n : ℤ) = 0 := by ring
      rw [hzero] at hmul
      have h1eq : fibMat 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [h1eq] at hmul
      have hinv : MatModEq (5 ^ (e + 2)) ((1 + ((5 ^ e : ℤ) * (n : ℤ)) • B) * (1 + ((5 ^ e : ℤ) * -(n : ℤ)) • B)) 1 := by
        simpa [add_neg_cancel] using hlin_mul (n : ℤ) (-(n : ℤ))
      have hmul2 := matModEq_mul hmul (matModEq_refl (5 ^ (e + 2)) (1 + ((5 ^ e : ℤ) * -(n : ℤ)) • B))
      rw [one_mul, 𝔅               ] at hmul2
      have hmul3 := matModEq_trans hmul2 (matModEq_mul (matModEq_refl _ _) hinv)
      rw [mul_one] at hmul3
      exact matModEq_symm hmul3
  refine ⟨fun z => 19 * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z), ?_, ?_, ?_⟩
  · intro z hz
    have hB10 : B 1 0 ≡ 3 [ZMOD 5] := hB_mod5 1 0
    have hB11 : B 1 1 ≡ 1 [ZMOD 5] := hB_mod5 1 1
    have heig := fib_eigenvector_zero_mod4 hz
    have hlin : B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z ≡ 3 [ZMOD 5] := by
      have h1 : B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z ≡ 3 * Int.fib (z + 1) + Int.fib z [ZMOD 5] := by
        simpa [one_mul] using (hB10.mul_right (Int.fib (z + 1))).add (hB11.mul_right (Int.fib z))
      exact h1.trans heig
    have h19 : (19 : ℤ) ≡ 4 [ZMOD 5] := by decide
    have := h19.mul hlin
    exact this.trans (by decide : (4 * 3 : ℤ) ≡ 2 [ZMOD 5])
  · intro z z' hzz'
    have hpi25 : pisano 25 = 100 := by
      have : 25 = 5 ^ 2 := by decide
      rw [this, pisano_five_pow (by omega)]; decide
    have hf0 : Int.fib z ≡ Int.fib z' [ZMOD (25 : ℤ)] :=
      fib_modEq_of_modEq_pisano (by omega : 0 < 25) (by rwa [hpi25])
    have hf1 : Int.fib (z + 1) ≡ Int.fib (z' + 1) [ZMOD (25 : ℤ)] :=
      fib_modEq_of_modEq_pisano (by omega : 0 < 25) (by rw [hpi25]; exact hzz'.add_right 1)
    exact ((hf1.mul_left (B 1 0)).add (hf0.mul_left (B 1 1))).mul_left 19
  · intro z t
    have hcop : Nat.Coprime 24 (5 ^ (e + 2)) := 𝓇                     _ (by decide)
    rw [𝒜                ]
    have h24 : (24 : ℤ) ∣ Int.fib z + 24 * (5 ^ e : ℤ) * t * (19 * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z)) -
        Int.fib (z + 24 * (5 ^ e : ℤ) * t) := by
      have hf : Int.fib (z + 24 * (5 ^ e : ℤ) * t) ≡ Int.fib z [ZMOD (24 : ℤ)] := by
        apply fib_modEq_of_modEq_pisano (by omega : 0 < 24)
        rw [pisano_24, 𝒜                ]
        exact ⟨-(5 ^ e * t), by ring⟩
      have hd := 𝒜.mp                 hf
      have : Int.fib z + 24 * (5 ^ e : ℤ) * t * (19 * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z)) -
          Int.fib (z + 24 * (5 ^ e : ℤ) * t) =
          (Int.fib z - Int.fib (z + 24 * (5 ^ e : ℤ) * t)) +
            24 * ((5 ^ e : ℤ) * t * (19 * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z))) := by ring
      rw [this]; exact dvd_add hd (dvd_mul_right _ _)
    have h5 : ((5 ^ (e + 2) : ℕ) : ℤ) ∣ Int.fib z + 24 * (5 ^ e : ℤ) * t * (19 * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z)) -
        Int.fib (z + 24 * (5 ^ e : ℤ) * t) := by
      rw [← 𝒜                ]
      have hmul := matModEq_mul (hmat_s (6 * t)) (matModEq_refl (5 ^ (e + 2)) (fibMat z))
      rw [fibMat_mul] at hmul
      have harg : (4 * 5 ^ e : ℕ) * (6 * t) + z = z + 24 * (5 ^ e : ℤ) * t := by push_cast; ring
      rw [harg] at hmul
      have h10 := hmul 1 0
      simp only [fibMat, 𝒾               , Fin.sum_univ_two, 𝒰               , 𝒬                ,
        smul_eq_mul, 𝒸              , 𝒵                   , 𝒷                  ,
        𝓗                   (by decide : (1 : Fin 2) ≠ 0), 𝓧                  , zero_add] at h10
      apply h10.trans
      rw [𝒜                ]
      have hM : ((5 ^ (e + 2) : ℕ) : ℤ) = (5 : ℤ) ^ e * 25 := by push_cast; rw [pow_add]; ring
      rw [hM]
      exact ⟨18 * t * (B 1 0 * Int.fib (z + 1) + B 1 1 * Int.fib z), by ring⟩
    rw [← hcop.lcm_eq_mul]
    exact int_lcm_dvd h24 h5

/-- Exact 5-adic valuation of `F^[4 * 5^(e-1)] 24 - 24` for all `e ≥ 2`. -/
lemma fib_period_24_exact : ∀ e : ℕ, 2 ≤ e →
    (Int.fib^[4 * 5 ^ (e - 1)]) 24 ≡ 24 + 24 * (5 ^ e : ℤ) [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := by
  intro e he
  obtain ⟨m, rfl⟩ := 𝒶                        he
  clear he
  induction m with
  | zero =>
    -- Base case e = 2: Int.fib^[20] 24 ≡ 624 [ZMOD 3000]
    have hpi : pisano 3000 ∣ 3000 := by
      have : 3000 = 24 * 5 ^ 3 := by decide
      rw [this, pisano_24_mul_five_pow]
    have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 3000) (by omega) hpi 20 24
    simp only [𝒱             ] at hmod
    have hval : ((fibMod 3000)^[20] (24 % 3000)) % 3000 = 624 := by decide
    change (Int.fib^[20]) 24 ≡ 624 [ZMOD (3000 : ℤ)]
    rw [Int.ModEq, hmod]
    have h1 : (24 % (3000 : ℤ)).toNat = 24 % 3000 := by decide
    rw [h1, hval]; decide
  | succ m ih =>
    set e := m + 2
    have he2 : 2 ≤ e := by omega
    have hpi : pisano (24 * 5 ^ (e + 2)) ∣ 24 * 5 ^ (e + 2) := by rw [pisano_24_mul_five_pow]
    have hMpos : 0 < 24 * 5 ^ (e + 2) := by positivity
    obtain ⟨c, hc_mod5, hc_mod25, hc_shift⟩ := fib_shift_24_prec2 he2
    -- Build the composed derivative D k = ∏_{j<k} c (F^[j] 24)
    let D : ℕ → ℤ := fun k => Nat.rec 1 (fun j acc => acc * c ((Int.fib^[j]) 24)) k
    have hD_mod5 : ∀ k : ℕ, D k ≡ (2 : ℤ) ^ k [ZMOD 5] := by
      intro k
      induction k with
      | zero => exact 𝒦              1
      | succ k ihk =>
        change D k * c ((Int.fib^[k]) 24) ≡ 2 ^ (k + 1) [ZMOD 5]
        have h4 : (Int.fib^[k]) 24 % 4 = 0 := by
          rcases fib_iter_dvd_24 k (dvd_refl 24) with ⟨q, hq⟩; omega
        rw [pow_succ]
        exact ihk.mul (hc_mod5 _ h4)
    have hD_shift : ∀ k : ℕ, ∀ y t : ℤ, y ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] →
        (Int.fib^[k]) (y + 24 * (5 ^ e : ℤ) * t) ≡
          (Int.fib^[k]) y + 24 * (5 ^ e : ℤ) * t * D k [ZMOD ((24 * 5 ^ (e + 2) : ℕ) : ℤ)] := by
      intro k
      induction k with
      | zero => intro y t _; simp [D, 𝒦             ]
      | succ k ihk =>
        intro y t hy
        simp only [𝒞                           ]
        have h1 := fib_modEq_of_modEq_dvd hMpos hpi (ihk y t hy)
        have h2 := hc_shift ((Int.fib^[k]) y) (t * D k)
        have harg : (Int.fib^[k]) y + 24 * (5 ^ e : ℤ) * t * D k =
            (Int.fib^[k]) y + 24 * (5 ^ e : ℤ) * (t * D k) := by ring
        rw [harg] at h1
        apply (h1.trans h2).trans
        -- Replace c (F^[k] y) by c (F^[k] 24) mod 25 since F^[k] y ≡ F^[k] 24 mod 100
        have hy100 : (Int.fib^[k]) y ≡ (Int.fib^[k]) 24 [ZMOD 100] := by
          have h600 : 100 ∣ 24 * 5 ^ e := by
            have h25 : 25 ∣ 5 ^ e := by
              have : 25 = 5 ^ 2 := by decide
              rw [this]; exact pow_dvd_pow 5 he2
            have h4 : 4 ∣ 24 := by decide
            simpa using mul_dvd_mul h4 h25
          have hiter := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) k y 24 hy
          exact hiter.of_dvd (𝒢.mpr             h600)
        have hc_eq := hc_mod25 _ _ hy100
        rw [𝒜                ]
        obtain ⟨q, hq⟩ := 𝒜.mp                 hc_eq
        have hM : ((24 * 5 ^ (e + 2) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ e * 25 := by push_cast; rw [pow_add]; ring
        rw [hM]
        change 24 * (5 : ℤ) ^ e * 25 ∣
          (Int.fib ((Int.fib^[k]) y) + 24 * (5 ^ e : ℤ) * t * (D k * c ((Int.fib^[k]) 24))) -
          (Int.fib ((Int.fib^[k]) y) + 24 * (5 ^ e : ℤ) * (t * D k) * c ((Int.fib^[k]) y))
        have hdiff : (Int.fib ((Int.fib^[k]) y) + 24 * (5 ^ e : ℤ) * t * (D k * c ((Int.fib^[k]) 24))) -
            (Int.fib ((Int.fib^[k]) y) + 24 * (5 ^ e : ℤ) * (t * D k) * c ((Int.fib^[k]) y)) =
            24 * (5 ^ e : ℤ) * 25 * (t * D k * q) := by
          have : c ((Int.fib^[k]) 24) - c ((Int.fib^[k]) y) = 25 * q := by linarith
          calc _ = 24 * (5 ^ e : ℤ) * (t * D k) * (c ((Int.fib^[k]) 24) - c ((Int.fib^[k]) y)) := by ring
            _ = 24 * (5 ^ e : ℤ) * (t * D k) * (25 * q) := by rw [this]
            _ = 24 * (5 ^ e : ℤ) * 25 * (t * D k * q) := by ring
        rw [hdiff]
        exact dvd_mul_right _ _
    let H : ℤ → ℤ := Int.fib^[4 * 5 ^ (e - 1)]
    set De := D (4 * 5 ^ (e - 1))
    have hDe1 : De ≡ 1 [ZMOD 5] := by
      apply (hD_mod5 _).trans
      rw [pow_mul]
      have h16 : (2 : ℤ) ^ 4 ≡ 1 [ZMOD 5] := by decide
      simpa using h16.pow (5 ^ (e - 1))
    -- Write H 24 = 24 + 24 * 5^e * w with w ≡ 1 [ZMOD 5]
    have hH24_mod := G_iter_fix_mod_24_five_pow e (by omega) 24 (Or.inl (by decide))
    obtain ⟨w, hw⟩ := 𝒜.mp                 hH24_mod.symm
    have hH24 : H 24 = 24 + 24 * (5 ^ e : ℤ) * w := by push_cast at hw; linarith
    have hw1 : w ≡ 1 [ZMOD 5] := by
      have hih : H 24 ≡ 24 + 24 * (5 ^ e : ℤ) [ZMOD ((24 * 5 ^ (e + 1) : ℕ) : ℤ)] := ih
      rw [hH24, 𝒜                ] at hih
      have hM : ((24 * 5 ^ (e + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ e * 5 := by push_cast; rw [pow_succ]; ring
      rw [hM] at hih
      have hsub : 24 + 24 * (5 ^ e : ℤ) - (24 + 24 * (5 ^ e : ℤ) * w) = 24 * (5 ^ e : ℤ) * (1 - w) := by ring
      rw [hsub] at hih
      have h5 : (5 : ℤ) ∣ 1 - w :=
        (mul_dvd_mul_iff_left (by positivity : (24 : ℤ) * (5 : ℤ) ^ e ≠ 0)).mp hih
      exact 𝒜.mpr                 h5
    -- Geometric sum S(j) = ∑_{i<j} De^i
    let S : ℕ → ℤ := fun j => Nat.rec 0 (fun i acc => 1 + De * acc) j
    have hHj : ∀ j : ℕ, (H^[j]) 24 ≡ 24 + 24 * (5 ^ e : ℤ) * (w * S j) [ZMOD ((24 * 5 ^ (e + 2) : ℕ) : ℤ)] := by
      intro j
      induction j with
      | zero => simp [S, 𝒦             ]
      | succ j ihj =>
        simp only [𝒞                           ]
        have h1 := fib_iter_modEq hMpos hpi (4 * 5 ^ (e - 1)) _ _ ihj
        have h2 := hD_shift (4 * 5 ^ (e - 1)) 24 (w * S j) (𝒦              _)
        apply (h1.trans h2).trans
        change H 24 + 24 * (5 ^ e : ℤ) * (w * S j) * De ≡ _ [ZMOD _]
        rw [hH24]
        have heq : 24 + 24 * (5 ^ e : ℤ) * w + 24 * (5 ^ e : ℤ) * (w * S j) * De =
            24 + 24 * (5 ^ e : ℤ) * (w * S (j + 1)) := by
          change _ = 24 + 24 * (5 ^ e : ℤ) * (w * (1 + De * S j))
          ring
        rw [heq]
    -- Key miracle: for De ≡ 1 [ZMOD 5], S 5 = 1 + De + De^2 + De^3 + De^4 ≡ 5 [ZMOD 25]!
    have hS5 : S 5 ≡ 5 [ZMOD 25] := by
      obtain ⟨u, hu⟩ := 𝒜.mp                 hDe1.symm
      have hDe : De = 1 + 5 * u := by linarith
      have hS5_exp : S 5 = 1 + De * (1 + De * (1 + De * (1 + De * (1 + De * 0)))) := rfl
      rw [𝒜                , hS5_exp, hDe]
      exact ⟨-(2 * u + 10 * u ^ 2 + 25 * u ^ 3 + 25 * u ^ 4), by ring⟩
    have h5 := hHj 5
    have h5eq : (H^[5]) 24 = (Int.fib^[4 * 5 ^ (m + 2 + 1 - 1)]) 24 := by
      simp only [H, ← 𝓃                   ]
      have hidx : 4 * 5 ^ (e - 1) * 5 = 4 * 5 ^ (m + 2 + 1 - 1) := by
        have hsub : m + 2 + 1 - 1 = e := by omega
        have h5e : 5 ^ e = 5 ^ (e - 1) * 5 := by
          have : e = (e - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [hsub, h5e]; ring
      rw [hidx]
    rw [← h5eq]
    apply h5.trans
    rw [𝒜                ]
    obtain ⟨a, ha⟩ := 𝒜.mp                 hw1.symm
    obtain ⟨b, hb⟩ := 𝒜.mp                 hS5.symm
    have hw_eq : w = 1 + 5 * a := by linarith
    have hS5_eq : S 5 = 5 + 25 * b := by linarith
    have hM : ((24 * 5 ^ (e + 1 + 1) : ℕ) : ℤ) = 24 * (5 : ℤ) ^ e * 25 := by push_cast; rw [pow_add]; ring
    change ((24 * 5 ^ (e + 1 + 1) : ℕ) : ℤ) ∣
      (24 + 24 * (5 : ℤ) ^ (e + 1)) - (24 + 24 * (5 ^ e : ℤ) * (w * S 5))
    rw [hM, hw_eq, hS5_eq, pow_succ]
    exact ⟨-(a + b + 5 * a * b), by ring⟩

/-! ### General `eventualPeriod` Algebra and Proof of Conjecture 2 -/

lemma eventualPeriod_add {n a b : ℕ} (ha : eventualPeriod n a) (hb : eventualPeriod n b) :
    eventualPeriod n (a + b) := by
  rcases ha with ⟨Na, hNa⟩
  rcases hb with ⟨Nb, hNb⟩
  refine ⟨max Na Nb, fun m hm x => ?_⟩
  have h1 : (Int.fib^[m + (a + b)]) x = (Int.fib^[(m + a) + b]) x := by congr 1; omega
  rw [h1]
  exact (hNb (m + a) (by omega) x).trans (hNa m (by omega) x)

lemma eventualPeriod_mul {n a : ℕ} (ha : eventualPeriod n a) (k : ℕ) :
    eventualPeriod n (a * k) := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ => 𝒦              _⟩
  | succ k ih =>
    rw [𝓽           ]
    exact eventualPeriod_add ih ha

lemma eventualPeriod_sub {n a b : ℕ} (hab : b ≤ a)
    (ha : eventualPeriod n a) (hb : eventualPeriod n b) :
    eventualPeriod n (a - b) := by
  rcases ha with ⟨Na, hNa⟩
  rcases hb with ⟨Nb, hNb⟩
  refine ⟨max Na Nb, fun m hm x => ?_⟩
  have h1 : (Int.fib^[(m + (a - b)) + b]) x ≡ (Int.fib^[m + (a - b)]) x [ZMOD (n : ℤ)] :=
    hNb (m + (a - b)) (by omega) x
  have h2 : (m + (a - b)) + b = m + a := by omega
  rw [h2] at h1
  exact h1.symm.trans (hNa m (by omega) x)

lemma eventualPeriod_gcd {n a b : ℕ} (ha : eventualPeriod n a) (hb : eventualPeriod n b) :
    eventualPeriod n (Nat.gcd a b) := by
  induction b using 𝒹                       generalizing a with
  | _ b ih =>
    by_cases hb0 : b = 0
    · simpa [hb0] using ha
    · have hmod : eventualPeriod n (a % b) := by
        have hq : eventualPeriod n (b * (a / b)) := eventualPeriod_mul hb (a / b)
        have hsub : a - b * (a / b) = a % b := by
          have := 𝓵               a b; omega
        rw [← hsub]
        exact eventualPeriod_sub (Nat.mul_div_le a b) ha hq
      rw [𝔘           , Nat.gcd_rec, 𝔘           ]
      exact ih (a % b) (𝓛          a (𝔉                  hb0)) hb hmod

lemma leastPeriod_iff_not_div_prime {n T : ℕ} (hT : 0 < T) (hev : eventualPeriod n T) :
    leastPeriod n T ↔ ∀ q : ℕ, q.Prime → q ∣ T → ¬ eventualPeriod n (T / q) := by
  constructor
  · intro ⟨_, _, hmin⟩ q hq hqT hevq
    have hpos : 0 < T / q := 𝓳           (𝒳             hT hqT) hq.pos
    have hle := hmin (T / q) hpos hevq
    have hlt : T / q < T := Nat.div_lt_self hT hq.one_lt
    omega
  · intro hnot
    refine ⟨hT, hev, fun u hu hevu => ?_⟩
    set g := Nat.gcd T u
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hT
    have hgT : g ∣ T := 𝔏                T u
    have hgu : g ∣ u := 𝔊                 T u
    have hevg : eventualPeriod n g := eventualPeriod_gcd hev hevu
    by_cases hg_eq : g = T
    · rw [hg_eq] at hgu
      exact 𝒳             hu hgu
    · obtain ⟨k, hk⟩ := hgT
      have hk1 : 1 < k := by
        rcases k with _ | _ | k'
        · simp at hk; omega
        · simp at hk; exact absurd hk.symm hg_eq
        · omega
      obtain ⟨q, hq, hqk⟩ := 𝓌                        (by omega : k ≠ 1)
      obtain ⟨r, hr⟩ := hqk
      have hqT : q ∣ T := ⟨g * r, by rw [hk, hr]; ring⟩
      have hdiv : T / q = g * r := by
        have : T = q * (g * r) := by rw [hk, hr]; ring
        rw [this, 𝓏                 _ hq.pos]
      have hev_div : eventualPeriod n (T / q) := by
        rw [hdiv]; exact eventualPeriod_mul hevg r
      exact absurd hev_div (hnot q hq hqT)

lemma leastPeriod_unique {n t1 t2 : ℕ} (h1 : leastPeriod n t1) (h2 : leastPeriod n t2) :
    t1 = t2 :=
  le_antisymm (h1.2.2 t2 h2.1 h2.2.1) (h2.2.2 t1 h1.1 h1.2.1)

lemma conjectureTwo_proof : conjectureTwo := by
  intro d e hd he
  have h5pos : 0 < 5 ^ e := pow_pos (by omega) e
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hTpos : 0 < 4 * 5 ^ (e - 1) := by positivity
  have hev : eventualPeriod (d * 5 ^ e) (4 * 5 ^ (e - 1)) :=
    eventualPeriod_of_dvd (mul_dvd_mul_right hd (5 ^ e)) (eventualPeriod_24_five_pow he)
  rw [leastPeriod_iff_not_div_prime hTpos hev]
  intro q hq hqT hbad
  have hbad5 : eventualPeriod (5 ^ e) (4 * 5 ^ (e - 1) / q) :=
    eventualPeriod_of_dvd (dvd_mul_left (5 ^ e) d) hbad
  -- q | 4 * 5^(e-1) implies q = 2 or (q = 5 and 2 ≤ e)
  have hq_cases : q = 2 ∨ (q = 5 ∧ 2 ≤ e) := by
    rcases hq.dvd_mul.mp hqT with hq4 | hq5
    · left
      have hle := 𝒳             (by omega) hq4
      have h2 := hq.two_le
      interval_cases q <;> first | rfl | exact absurd hq (by decide) | exact absurd hq4 (by decide)
    · right
      have hq5' : q ∣ 5 := hq.dvd_of_dvd_pow hq5
      have hqeq : q = 5 := (𝒻                          hq 𝒿             ).mp hq5'
      refine ⟨hqeq, ?_⟩
      by_contra hlt
      have he1 : e - 1 = 0 := by omega
      rw [hqeq, he1, pow_zero] at hq5
      exact absurd (𝒳             (by omega) hq5) (by omega)
  rcases hq_cases with rfl | ⟨rfl, he2⟩
  · -- q = 2: 4 * 5^(e-1) / 2 = 2 * 5^(e-1)
    have hdiv : 4 * 5 ^ (e - 1) / 2 = 2 * 5 ^ (e - 1) := by
      have : 4 * 5 ^ (e - 1) = 2 * (2 * 5 ^ (e - 1)) := by ring
      rw [this, 𝓏                 _ (by omega)]
    rw [hdiv] at hbad5
    have hbad5' : eventualPeriod 5 (2 * 5 ^ (e - 1)) :=
      eventualPeriod_of_dvd (dvd_pow_self 5 (by omega)) hbad5
    rcases hbad5' with ⟨N, hN⟩
    set m := (4 * 5 ^ (e - 1)) * (N + 1)
    have hmN : N ≤ m := by
      dsimp only [m]
      have : 1 ≤ 4 * 5 ^ (e - 1) := hTpos
      nlinarith
    have hspec := hN m hmN 24
    -- F^[m] 24 ≡ 24 [ZMOD 24 * 5^e]
    have hFm : (Int.fib^[m]) 24 ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
      have hiter : ∀ k : ℕ, (Int.fib^[4 * 5 ^ (e - 1) * k]) 24 ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
        intro k
        induction k with
        | zero => exact 𝒦              24
        | succ k ihk =>
          rw [𝓽           , add_comm, 𝒥                         ]
          have h1 := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) (4 * 5 ^ (e - 1)) _ _ ihk
          exact h1.trans (G_iter_fix_mod_24_five_pow e he 24 (Or.inl (by decide)))
      exact hiter (N + 1)
    have hFm_half : (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
      rw [add_comm, 𝒥                         ]
      have h1 := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) (2 * 5 ^ (e - 1)) _ _ hFm
      exact h1.trans (fib_half_period_24 he)
    have h5dvd : (5 : ℤ) ∣ ((24 * 5 ^ e : ℕ) : ℤ) :=
      𝒢.mpr             (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 24)
    have hcon : (-24 : ℤ) ≡ 24 [ZMOD 5] :=
      (hFm_half.of_dvd h5dvd).symm.trans (hspec.trans (hFm.of_dvd h5dvd))
    revert hcon; decide
  · -- q = 5 and 2 ≤ e: 4 * 5^(e-1) / 5 = 4 * 5^(e-2)
    have hdiv : 4 * 5 ^ (e - 1) / 5 = 4 * 5 ^ (e - 2) := by
      have : 4 * 5 ^ (e - 1) = 5 * (4 * 5 ^ (e - 2)) := by
        have hpow : 5 ^ (e - 1) = 5 ^ (e - 2) * 5 := by
          have : e - 1 = (e - 2) + 1 := by omega
          rw [this, pow_succ]
        rw [hpow]; ring
      rw [this, 𝓏                 _ (by omega)]
    rw [hdiv] at hbad5
    rcases hbad5 with ⟨N, hN⟩
    set m := (4 * 5 ^ (e - 1)) * (N + 1)
    have hmN : N ≤ m := by
      dsimp only [m]
      have : 1 ≤ 4 * 5 ^ (e - 1) := hTpos
      nlinarith
    have hspec := hN m hmN 24
    have hFm : (Int.fib^[m]) 24 ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
      have hiter : ∀ k : ℕ, (Int.fib^[4 * 5 ^ (e - 1) * k]) 24 ≡ 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
        intro k
        induction k with
        | zero => exact 𝒦              24
        | succ k ihk =>
          rw [𝓽           , add_comm, 𝒥                         ]
          have h1 := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) (4 * 5 ^ (e - 1)) _ _ ihk
          exact h1.trans (G_iter_fix_mod_24_five_pow e he 24 (Or.inl (by decide)))
      exact hiter (N + 1)
    have hshift : (Int.fib^[m + 4 * 5 ^ (e - 2)]) 24 ≡ (Int.fib^[4 * 5 ^ (e - 2)]) 24 [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
      rw [add_comm, 𝒥                         ]
      exact fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) (4 * 5 ^ (e - 2)) _ _ hFm
    have h5e_dvd : ((5 ^ e : ℕ) : ℤ) ∣ ((24 * 5 ^ e : ℕ) : ℤ) :=
      𝒢.mpr             (dvd_mul_left _ _)
    have hcon : (Int.fib^[4 * 5 ^ (e - 2)]) 24 ≡ 24 [ZMOD ((5 ^ e : ℕ) : ℤ)] :=
      (hshift.of_dvd h5e_dvd).symm.trans (hspec.trans (hFm.of_dvd h5e_dvd))
    by_cases he2_eq : e = 2
    · subst he2_eq
      -- Int.fib^[4] 24 ≡ 144 ≢ 24 [ZMOD 25]
      have hpi : pisano 600 ∣ 600 := by
        have : 600 = 24 * 5 ^ 2 := by decide
        rw [this, pisano_24_mul_five_pow]
      have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 600) (by omega) hpi 4 24
      simp only [𝒱             ] at hmod
      have hval : ((fibMod 600)^[4] (24 % 600)) % 600 = 144 := by decide
      have hf4 : (Int.fib^[4]) 24 ≡ 144 [ZMOD (600 : ℤ)] := by
        rw [Int.ModEq, hmod]
        have h1 : (24 % (600 : ℤ)).toNat = 24 % 600 := by decide
        rw [h1, hval]; decide
      have h25 : (144 : ℤ) ≡ 24 [ZMOD 25] :=
        (hf4.of_dvd (by decide : (25 : ℤ) ∣ 600)).symm.trans (by simpa using hcon)
      revert h25; decide
    · -- e ≥ 3: apply fib_period_24_exact at e - 1 ≥ 2!
      have hexact := fib_period_24_exact (e - 1) (by omega)
      have he_sub1 : e - 1 - 1 = e - 2 := by omega
      have he_add1 : e - 1 + 1 = e := by omega
      rw [he_sub1, he_add1] at hexact
      have hcontra := (hexact.of_dvd h5e_dvd).symm.trans hcon
      rw [𝒜                ] at hcontra
      have hsub : (24 : ℤ) - (24 + 24 * (5 : ℤ) ^ (e - 1)) = -(24 * (5 : ℤ) ^ (e - 1)) := by ring
      rw [hsub, dvd_neg, 𝓊           , 𝒱             ] at hcontra
      have hpow : (5 : ℤ) ^ e = (5 : ℤ) ^ (e - 1) * 5 := by
        have : e = (e - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      rw [hpow, mul_comm (24 : ℤ)] at hcontra
      have h524 : (5 : ℤ) ∣ 24 :=
        (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (e - 1) ≠ 0)).mp hcontra
      revert h524; decide

/-! ### Part 4: Stabilized 5-adic Exponent `v5`, Rank of Apparition, and Proof of Conjecture 1 -/

lemma eventualPeriod_lcm {a b t : ℕ} :
    eventualPeriod (Nat.lcm a b) t ↔ eventualPeriod a t ∧ eventualPeriod b t := by
  constructor
  · intro h
    exact ⟨eventualPeriod_of_dvd (𝓔                a b) h,
           eventualPeriod_of_dvd (𝓐                 a b) h⟩
  · rintro ⟨⟨Na, hNa⟩, ⟨Nb, hNb⟩⟩
    refine ⟨max Na Nb, fun m hm x => ?_⟩
    rw [𝒜                ]
    exact int_lcm_dvd (𝒜.mp                 (hNa m (by omega) x))
      (𝒜.mp                 (hNb m (by omega) x))

lemma eventualPeriod_of_pisano {n t : ℕ} (hn : 0 < n) (h : eventualPeriod (pisano n) t) :
    eventualPeriod n t := by
  rcases h with ⟨N, hN⟩
  refine ⟨N + 1, fun m hm x => ?_⟩
  have h1 : m + t = (m - 1 + t) + 1 := by omega
  have h2 : m = (m - 1) + 1 := by omega
  rw [h1, 𝒞                           ]
  conv_rhs => rw [h2, 𝒞                           ]
  exact fib_modEq_of_modEq_pisano hn (hN (m - 1) (by omega) x)

lemma eventualPeriod_one (t : ℕ) : eventualPeriod 1 t :=
  ⟨0, fun _ _ _ => 𝓬            ⟩

lemma leastPeriod_one : leastPeriod 1 1 :=
  ⟨by omega, eventualPeriod_one 1, fun _ hu _ => hu⟩

lemma eventualPeriod_24_two : eventualPeriod 24 2 := by
  have hcheck : ∀ r : Fin 24,
      (r.val = 0 ∨ r.val = 1 ∨ r.val = 5 ∨ r.val = 13 ∨ r.val = 17) →
      ((fibMod 24)^[2] r.val) % 24 = r.val := by decide
  refine ⟨4, fun m hm x => ?_⟩
  obtain ⟨k, rfl⟩ := 𝒶                        hm
  have hR0 : InR0 ((Int.fib^[k + 4]) x) := by
    rw [𝒥                         ]
    exact inR0_fib_iter k (fib_iter4_inR0 x)
  have h1 : (Int.fib^[k + 4 + 2]) x = (Int.fib^[2]) ((Int.fib^[k + 4]) x) := by
    rw [← 𝒥                         , add_comm]
  rw [h1]
  set y := (Int.fib^[k + 4]) x
  have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 24) (by omega) (by rw [pisano_24]) 2 y
  simp only [𝒱             ] at hmod
  have hrlt : (y % 24).toNat < 24 := by
    have h0 := 𝓁               y (by omega : (24 : ℤ) ≠ 0)
    have h2 := 𝓈                  y (by omega : (0 : ℤ) < 24)
    omega
  have hr : (y % 24).toNat = 0 ∨ (y % 24).toNat = 1 ∨ (y % 24).toNat = 5 ∨
      (y % 24).toNat = 13 ∨ (y % 24).toNat = 17 := by
    rcases hR0 with h | h | h | h | h <;> omega
  have hc := hcheck ⟨(y % 24).toNat, hrlt⟩ hr
  simp only [Int.ModEq, 𝒱             ]
  rw [hmod, hc]
  exact 𝓚                   (𝓁               y (by omega))

/-- Orbit of `13` modulo 24 alternates `13 → 17 → 13 → 17`. -/
lemma fib_iter_13_mod24 (m : ℕ) :
    (Even m → (Int.fib^[m]) 13 % 24 = 13) ∧ (Odd m → (Int.fib^[m]) 13 % 24 = 17) := by
  have hstep : ∀ y : ℤ, (y % 24 = 13 → Int.fib y % 24 = 17) ∧ (y % 24 = 17 → Int.fib y % 24 = 13) := by
    intro y
    have h := fib_mod_eq_fibMod (by omega : 0 < 24) (by omega) (by rw [pisano_24]) y
    simp only [𝒱             ] at h
    constructor
    · intro hy; rw [h, hy]; decide
    · intro hy; rw [h, hy]; decide
  induction m with
  | zero => exact ⟨fun _ => by decide, fun h => absurd h (by decide)⟩
  | succ m ih =>
    rw [𝒞                           ]
    constructor
    · intro hev
      have hodd : Odd m := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      exact (hstep _).2 (ih.2 hodd)
    · intro hodd
      have hev : Even m := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      exact (hstep _).1 (ih.1 hev)

lemma not_eventualPeriod_3_one : ¬ eventualPeriod 3 1 := by
  rintro ⟨N, hN⟩
  have h := hN (2 * N) (by omega) 13
  have hev : (Int.fib^[2 * N]) 13 % 24 = 13 := (fib_iter_13_mod24 (2 * N)).1 ⟨N, by omega⟩
  have hodd : (Int.fib^[2 * N + 1]) 13 % 24 = 17 := (fib_iter_13_mod24 (2 * N + 1)).2 ⟨N, by omega⟩
  have h3a : (Int.fib^[2 * N]) 13 % 3 = 1 := by
    have := 𝓅                    ((Int.fib^[2 * N]) 13) (by decide : (3 : ℤ) ∣ 24); omega
  have h3b : (Int.fib^[2 * N + 1]) 13 % 3 = 2 := by
    have := 𝓅                    ((Int.fib^[2 * N + 1]) 13) (by decide : (3 : ℤ) ∣ 24); omega
  rw [Int.ModEq] at h
  simp only [𝒱             ] at h
  omega

lemma not_eventualPeriod_8_one : ¬ eventualPeriod 8 1 := by
  rintro ⟨N, hN⟩
  have h := hN (2 * N) (by omega) 13
  have hev : (Int.fib^[2 * N]) 13 % 24 = 13 := (fib_iter_13_mod24 (2 * N)).1 ⟨N, by omega⟩
  have hodd : (Int.fib^[2 * N + 1]) 13 % 24 = 17 := (fib_iter_13_mod24 (2 * N + 1)).2 ⟨N, by omega⟩
  have h8a : (Int.fib^[2 * N]) 13 % 8 = 5 := by
    have := 𝓅                    ((Int.fib^[2 * N]) 13) (by decide : (8 : ℤ) ∣ 24); omega
  have h8b : (Int.fib^[2 * N + 1]) 13 % 8 = 1 := by
    have := 𝓅                    ((Int.fib^[2 * N + 1]) 13) (by decide : (8 : ℤ) ∣ 24); omega
  rw [Int.ModEq] at h
  simp only [𝒱             ] at h
  omega

/-- Target period `a(n)` as a function of the stabilized 5-adic exponent `e`. -/
def target (e : ℕ) : ℕ := if e = 0 then 2 else 4 * 5 ^ (e - 1)

lemma target_pos (e : ℕ) : 0 < target e := by
  unfold target; split_ifs <;> positivity

lemma target_dvd_of_le {a b : ℕ} (hab : a ≤ b) : target a ∣ target b := by
  unfold target
  split_ifs with ha hb
  · exact dvd_refl 2
  · exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _
  · omega
  · exact mul_dvd_mul_left 4 (pow_dvd_pow 5 (by omega))

/-- Stabilized 5-adic exponent for a prime `p > 5`, defined by strong recursion on `p`. -/
noncomputable def v5Prime (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 5 < p then
    max ((pisano p).factorization 5)
      ((pisano p).primeFactors.attach.sup fun ⟨q, hq⟩ =>
        if 5 < q then
          have : q < p := prime_factor_pisano_lt h.1 h.2
            (𝒩                             hq) (𝒯                           hq)
          v5Prime q
        else 0)
  else 0
termination_by p

/-- Stabilized 5-adic exponent `v5 n` for any `n : ℕ`. -/
noncomputable def v5 (n : ℕ) : ℕ :=
  max (n.factorization 5) (n.primeFactors.sup fun p => if 5 < p then v5Prime p else 0)

lemma v5Prime_eq_v5_pisano {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    v5Prime p = v5 (pisano p) := by
  rw [v5Prime, dif_pos ⟨hp, hp5⟩, v5]
  congr 1
  apply le_antisymm
  · apply 𝓒            
    rintro ⟨q, hq⟩ _
    exact 𝓶             (f := fun r => if 5 < r then v5Prime r else 0) hq
  · apply 𝓒            
    intro q hq
    exact 𝓶             (f := fun x : {r // r ∈ (pisano p).primeFactors} =>
      if 5 < x.1 then v5Prime x.1 else 0) (𝔮                 _ ⟨q, hq⟩)

lemma v5_one : v5 1 = 0 := by
  simp [v5]

lemma v5_dvd_le {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) : v5 a ≤ v5 b := by
  unfold v5
  apply max_le_max
  · exact (Nat.factorization_le_iff_dvd (by intro h; subst h; simp at hab; omega) (by omega)).mpr hab 5
  · apply 𝔥              
    exact Nat.primeFactors_mono hab (by omega)

lemma v5_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : v5 (Nat.lcm a b) = max (v5 a) (v5 b) := by
  have hab : Nat.lcm a b ≠ 0 := 𝔐               (by omega) (by omega)
  unfold v5
  have hfac : (Nat.lcm a b).factorization 5 = max (a.factorization 5) (b.factorization 5) := by
    rw [Nat.factorization_lcm (by omega) (by omega)]
    rfl
  have hpf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext q
    simp only [𝔂                   , 𝔭               ]
    constructor
    · rintro ⟨hq, hqd, _⟩
      have hmul : q ∣ a * b := dvd_trans hqd (Nat.lcm_dvd_mul a b)
      rcases hq.dvd_mul.mp hmul with hqa | hqb
      · left; exact ⟨hq, hqa, by omega⟩
      · right; exact ⟨hq, hqb, by omega⟩
    · rintro (⟨hq, hqa, _⟩ | ⟨hq, hqb, _⟩)
      · exact ⟨hq, dvd_trans hqa (𝓔                a b), hab⟩
      · exact ⟨hq, dvd_trans hqb (𝓐                 a b), hab⟩
  rw [hfac, hpf, 𝔇               ]
  omega

lemma prime_eq_2_3_5_or_gt5 {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ p = 5 ∨ 5 < p := by
  by_cases h : 5 < p
  · exact Or.inr (Or.inr (Or.inr h))
  · have := hp.two_le
    interval_cases p <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact absurd hp (by decide)

lemma v5_prime_pow_of_gt5 {p k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hk : 1 ≤ k) :
    v5 (p ^ k) = v5Prime p := by
  unfold v5
  have h5 : (p ^ k).factorization 5 = 0 := by
    apply 𝓫                                   
    intro h5p
    have h1 := 𝒿.dvd_of_dvd_pow              h5p
    have h2 := (𝒻                          𝒿              hp).mp h1
    omega
  have hpf : (p ^ k).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors]
  rw [h5, hpf, 𝔤                   , if_pos hp5, 𝓼           ]

lemma v5_two_pow (k : ℕ) : v5 (2 ^ k) = 0 := by
  unfold v5
  have h5 : (2 ^ k).factorization 5 = 0 := by
    rw [𝓦                    , Finsupp.smul_apply, 𝓖.factorization            ]
    simp
  have hsup : ((2 ^ k).primeFactors.sup fun p => if 5 < p then v5Prime p else 0) = 0 := by
    apply 𝓣                     
    apply 𝓒            
    intro q hq
    have hq2 : q = 2 := by
      have hqp := 𝒩                             hq
      have hqd := hqp.dvd_of_dvd_pow (𝒯                           hq)
      exact (𝒻                          hqp 𝓖            ).mp hqd
    subst hq2; simp
  rw [h5, hsup]; rfl

lemma v5_three_pow (k : ℕ) : v5 (3 ^ k) = 0 := by
  unfold v5
  have h5 : (3 ^ k).factorization 5 = 0 := by
    rw [𝓦                    , Finsupp.smul_apply, 𝓘.factorization              ]
    simp
  have hsup : ((3 ^ k).primeFactors.sup fun p => if 5 < p then v5Prime p else 0) = 0 := by
    apply 𝓣                     
    apply 𝓒            
    intro q hq
    have hq3 : q = 3 := by
      have hqp := 𝒩                             hq
      have hqd := hqp.dvd_of_dvd_pow (𝒯                           hq)
      exact (𝒻                          hqp 𝓘              ).mp hqd
    subst hq3; simp
  rw [h5, hsup]; rfl

lemma v5_five_pow (k : ℕ) : v5 (5 ^ k) = k := by
  unfold v5
  have h5 : (5 ^ k).factorization 5 = k := by
    rw [𝓦                    , Finsupp.smul_apply, 𝒿.factorization_self             , smul_eq_mul, mul_one]
  have hsup : ((5 ^ k).primeFactors.sup fun p => if 5 < p then v5Prime p else 0) = 0 := by
    apply 𝓣                     
    apply 𝓒            
    intro q hq
    have hq5 : q = 5 := by
      have hqp := 𝒩                             hq
      have hqd := hqp.dvd_of_dvd_pow (𝒯                           hq)
      exact (𝒻                          hqp 𝒿             ).mp hqd
    subst hq5; simp
  rw [h5, hsup, Nat.max_zero]

lemma v5_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    v5 (a * b) = max (v5 a) (v5 b) := by
  rw [← hcop.lcm_eq_mul, v5_lcm ha hb]

lemma v5_mul_le_of_not_five {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h5a : ¬ 5 ∣ a) :
    v5 (a * b) ≤ max (v5 a) (v5 b) := by
  unfold v5
  have hfac : (a * b).factorization 5 = b.factorization 5 := by
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have ha5 : a.factorization 5 = 0 := 𝓫                                    h5a
    omega
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  rw [hfac, hpf, 𝔇               ]
  omega

lemma v5_pisano_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    v5 (pisano (p ^ k)) = v5 (p ^ k) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpi_pos : 0 < pisano (p ^ k) := pisano_pos hpk
  by_cases hp2 : p = 2
  · subst hp2
    rw [v5_two_pow]
    have hdvd : pisano (2 ^ k) ∣ 2 ^ (k - 1) * 3 := by
      simpa [pisano_2] using pisano_prime_pow_dvd 𝓖             k hk
    have hcop : Nat.Coprime (2 ^ (k - 1)) 3 := 𝒴                    _ (by decide)
    have hle := v5_dvd_le (by positivity : 0 < 2 ^ (k - 1) * 3) hdvd
    rw [v5_mul (by positivity) (by omega) hcop, v5_two_pow] at hle
    have h3 : v5 3 = 0 := by simpa using v5_three_pow 1
    rw [h3] at hle; omega
  · by_cases hp3 : p = 3
    · subst hp3
      rw [v5_three_pow]
      have hdvd : pisano (3 ^ k) ∣ 3 ^ (k - 1) * 8 := by
        simpa [pisano_3] using pisano_prime_pow_dvd 𝓘               k hk
      have hcop : Nat.Coprime (3 ^ (k - 1)) 8 := 𝒴                    _ (by decide)
      have hle := v5_dvd_le (by positivity : 0 < 3 ^ (k - 1) * 8) hdvd
      rw [v5_mul (by positivity) (by omega) hcop, v5_three_pow] at hle
      have h8 : v5 8 = 0 := by simpa using v5_two_pow 3
      rw [h8] at hle; omega
    · by_cases hp5 : p = 5
      · subst hp5
        rw [pisano_five_pow hk, v5_five_pow]
        have hcop : Nat.Coprime 4 (5 ^ k) := 𝓇                     _ (by decide)
        rw [v5_mul (by omega) (by positivity) hcop, v5_five_pow]
        have h4 : v5 4 = 0 := by simpa using v5_two_pow 2
        rw [h4, 𝓼           ]
      · have hp_gt5 : 5 < p := by
          rcases prime_eq_2_3_5_or_gt5 hp with rfl | rfl | rfl | h <;> first | exact h | contradiction
        rw [v5_prime_pow_of_gt5 hp hp_gt5 hk]
        apply le_antisymm
        · have hdvd := pisano_prime_pow_dvd hp k hk
          have h5p : ¬ 5 ∣ p ^ (k - 1) := by
            intro h
            have := 𝒿.dvd_of_dvd_pow              h
            have := (𝒻                          𝒿              hp).mp this
            omega
          have hle1 := v5_dvd_le (Nat.mul_pos (pow_pos hp.pos _) (pisano_pos hp.pos)) hdvd
          have hle2 := v5_mul_le_of_not_five (pow_pos hp.pos _) (pisano_pos hp.pos) h5p
          have hpk1 : v5 (p ^ (k - 1)) ≤ v5Prime p := by
            cases hkm : k - 1 with
            | zero => rw [pow_zero, v5_one]; omega
            | succ m => rw [v5_prime_pow_of_gt5 hp hp_gt5 (by omega)]
          rw [← v5Prime_eq_v5_pisano hp hp_gt5] at hle2
          omega
        · rw [v5Prime_eq_v5_pisano hp hp_gt5]
          exact v5_dvd_le hpi_pos (pisano_dvd_of_dvd hp.pos hpk (dvd_pow_self p (by omega)))

/-- Fundamental invariance: `v5 (pisano n) = v5 n` for all `n > 0`. -/
lemma v5_pisano : ∀ n : ℕ, 0 < n → v5 (pisano n) = v5 n := by
  intro n
  induction n using 𝒹                       with
  | _ n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1; rw [pisano_one]
    · obtain ⟨p, hp, hpn⟩ := 𝓌                        hn1
      set k := n.factorization p
      have hk : 1 ≤ k := 𝓀                                  hp (by omega) hpn
      have hpk_dvd : p ^ k ∣ n := 𝓙               n p
      set m := n / p ^ k
      have hm_pos : 0 < m := 𝓳           (𝒳             hn hpk_dvd) (pow_pos hp.pos k)
      have hn_eq : n = p ^ k * m := (𝓪                   hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) m := by
        apply 𝒴                   
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ n := by
          rw [hn_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hpm
        have hle := (𝓉                                      hp (by omega)).mp hpk1
        omega
      by_cases hm1 : m = 1
      · rw [hn_eq, hm1, mul_one]
        exact v5_pisano_prime_pow hp hk
      · have hmlt : m < n := by
          have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        rw [hn_eq, ← hcop.lcm_eq_mul, pisano_lcm (pow_pos hp.pos k) hm_pos,
            v5_lcm (pisano_pos (pow_pos hp.pos k)) (pisano_pos hm_pos),
            v5_lcm (pow_pos hp.pos k) hm_pos,
            v5_pisano_prime_pow hp hk, ih m hmlt hm_pos]

lemma pisano_ge_six {n : ℕ} (hn : 3 ≤ n) : 6 ≤ pisano n := by
  have h2 := two_dvd_pisano hn
  have hpos := pisano_pos (by omega : 0 < n)
  have hspec := pisano_spec (by omega : 0 < n)
  obtain ⟨k, hk⟩ := h2
  have hk0 : k ≠ 0 := by omega
  by_contra hlt
  have hk_le : k = 1 ∨ k = 2 := by omega
  rcases hk_le with rfl | rfl
  · rw [hk] at hspec
    have : 1 % n = 0 := hspec.2.1
    rw [𝓓                (by omega)] at this
    omega
  · rw [hk] at hspec
    have h4 : Nat.fib 4 = 3 := by decide
    have h5 : Nat.fib 5 = 5 := by decide
    rw [show 2 * 2 = 4 by omega, show 4 + 1 = 5 by omega, h4, h5] at hspec
    have hdvd3 : n ∣ 3 := 𝓑                      hspec.2.1
    have hle3 : n ≤ 3 := 𝒳             (by omega) hdvd3
    have hn3 : n = 3 := by omega
    subst hn3
    norm_num at hspec

/-! #### Half A: Upper Bound `eventualPeriod n (target (v5 n))` for All `n > 0` -/

lemma eventualPeriod_two_pow (k : ℕ) : eventualPeriod (2 ^ k) 2 := by
  induction k with
  | zero => exact eventualPeriod_one 2
  | succ k ih =>
    apply eventualPeriod_of_pisano (pow_pos (by omega) _)
    have hdvd : pisano (2 ^ (k + 1)) ∣ 2 ^ k * 3 := by
      simpa [pisano_2] using pisano_prime_pow_dvd 𝓖             (k + 1) (by omega)
    apply eventualPeriod_of_dvd hdvd
    have hcop : Nat.Coprime (2 ^ k) 3 := 𝒴                    _ (by decide)
    rw [← hcop.lcm_eq_mul, eventualPeriod_lcm]
    exact ⟨ih, eventualPeriod_of_dvd (by decide : 3 ∣ 24) eventualPeriod_24_two⟩

lemma eventualPeriod_three_pow (k : ℕ) : eventualPeriod (3 ^ k) 2 := by
  induction k with
  | zero => exact eventualPeriod_one 2
  | succ k ih =>
    apply eventualPeriod_of_pisano (pow_pos (by omega) _)
    have hdvd : pisano (3 ^ (k + 1)) ∣ 3 ^ k * 8 := by
      simpa [pisano_3] using pisano_prime_pow_dvd 𝓘               (k + 1) (by omega)
    apply eventualPeriod_of_dvd hdvd
    have hcop : Nat.Coprime (3 ^ k) 8 := 𝒴                    _ (by decide)
    rw [← hcop.lcm_eq_mul, eventualPeriod_lcm]
    exact ⟨ih, eventualPeriod_of_dvd (by decide : 8 ∣ 24) eventualPeriod_24_two⟩

lemma eventualPeriod_five_pow (k : ℕ) : eventualPeriod (5 ^ k) (target k) := by
  cases k with
  | zero => exact eventualPeriod_one 2
  | succ k' =>
    have h := eventualPeriod_of_dvd (dvd_mul_left (5 ^ (k' + 1)) 24)
      (eventualPeriod_24_five_pow (by omega : 1 ≤ k' + 1))
    simpa [target] using h

lemma eventualPeriod_of_bound (B : ℕ) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q ≤ B) →
      eventualPeriod n (target (v5 n)) := by
  induction B using 𝒹                       with
  | _ B ihB =>
    -- First prove for every prime power p^k with p ≤ B
    have hpp : ∀ p k : ℕ, p.Prime → p ≤ B → 1 ≤ k →
        eventualPeriod (p ^ k) (target (v5 (p ^ k))) := by
      intro p k hp hpB hk
      by_cases hp2 : p = 2
      · subst hp2; rw [v5_two_pow]; exact eventualPeriod_two_pow k
      · by_cases hp3 : p = 3
        · subst hp3; rw [v5_three_pow]; exact eventualPeriod_three_pow k
        · by_cases hp5 : p = 5
          · subst hp5; rw [v5_five_pow]; exact eventualPeriod_five_pow k
          · have hp_gt5 : 5 < p := by
              rcases prime_eq_2_3_5_or_gt5 hp with rfl | rfl | rfl | h <;> first | exact h | contradiction
            have hpi_ev : eventualPeriod (pisano p) (target (v5Prime p)) := by
              rw [v5Prime_eq_v5_pisano hp hp_gt5]
              exact ihB (p - 1) (by omega) (pisano p) (pisano_pos hp.pos)
                (fun q hq hqp => 𝔃                    (prime_factor_pisano_lt hp hp_gt5 hq hqp))
            rw [v5_prime_pow_of_gt5 hp hp_gt5 hk]
            obtain ⟨m, rfl⟩ := 𝒶                        hk
            clear hk
            induction m with
            | zero =>
              simpa using eventualPeriod_of_pisano hp.pos hpi_ev
            | succ m ihm =>
              apply eventualPeriod_of_pisano (pow_pos hp.pos _)
              have hdvd : pisano (p ^ (m + 1 + 1)) ∣ p ^ (m + 1) * pisano p := by
                simpa using pisano_prime_pow_dvd hp (m + 1 + 1) (by omega)
              apply eventualPeriod_of_dvd hdvd
              have hcop : Nat.Coprime (p ^ (m + 1)) (pisano p) := by
                apply 𝒴                   
                rw [hp.coprime_iff_not_dvd]
                intro hpp'
                have := prime_factor_pisano_lt hp hp_gt5 hp hpp'
                omega
              rw [← hcop.lcm_eq_mul, eventualPeriod_lcm]
              exact ⟨ihm, hpi_ev⟩
    -- Now assemble any n > 0 with all prime factors ≤ B by strong induction on n
    intro n
    induction n using 𝒹                       with
    | _ n ihn =>
      intro hn hbound
      by_cases hn1 : n = 1
      · subst hn1; rw [v5_one]; exact eventualPeriod_one 2
      · obtain ⟨p, hp, hpn⟩ := 𝓌                        hn1
        set k := n.factorization p
        have hk : 1 ≤ k := 𝓀                                  hp (by omega) hpn
        have hpk_dvd : p ^ k ∣ n := 𝓙               n p
        set m := n / p ^ k
        have hm_pos : 0 < m := 𝓳           (𝒳             hn hpk_dvd) (pow_pos hp.pos k)
        have hn_eq : n = p ^ k * m := (𝓪                   hpk_dvd).symm
        have hcop : Nat.Coprime (p ^ k) m := by
          apply 𝒴                   
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
          have hle := (𝓉                                      hp (by omega)).mp hpk1
          omega
        have hpB : p ≤ B := hbound p hp hpn
        by_cases hm1 : m = 1
        · rw [hn_eq, hm1, mul_one]
          exact hpp p k hp hpB hk
        · have hmlt : m < n := by
            have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
            nlinarith
          have hev1 := hpp p k hp hpB hk
          have hev2 := ihn m hmlt hm_pos (fun q hq hqm => hbound q hq (dvd_trans hqm (by rw [hn_eq]; exact dvd_mul_left _ _)))
          rw [hn_eq, ← hcop.lcm_eq_mul, eventualPeriod_lcm, v5_lcm (pow_pos hp.pos k) hm_pos]
          have hd1 := target_dvd_of_le (le_max_left (v5 (p ^ k)) (v5 m))
          have hd2 := target_dvd_of_le (le_max_right (v5 (p ^ k)) (v5 m))
          rcases hd1 with ⟨c1, hc1⟩
          rcases hd2 with ⟨c2, hc2⟩
          exact ⟨hc1 ▸ eventualPeriod_mul hev1 c1, hc2 ▸ eventualPeriod_mul hev2 c2⟩

lemma eventualPeriod_target_v5 {n : ℕ} (hn : 0 < n) :
    eventualPeriod n (target (v5 n)) :=
  eventualPeriod_of_bound n n hn (fun _ _ hqn => 𝒳             hn hqn)

/-! #### Rank of Apparition `rankApp p` for Prime `p > 5` -/

noncomputable def rankApp (p : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (p : ℤ) ∣ Int.fib (k : ℤ)}

lemma rankApp_spec {p : ℕ} (hp : p.Prime) :
    0 < rankApp p ∧ (p : ℤ) ∣ Int.fib (rankApp p : ℤ) := by
  have hne : {k : ℕ | 0 < k ∧ (p : ℤ) ∣ Int.fib (k : ℤ)}.Nonempty := by
    refine ⟨pisano p, pisano_pos hp.pos, ?_⟩
    rw [𝒪              , 𝒢            ]
    exact 𝓑                      (pisano_spec hp.pos).2.1
  exact 𝔗            hne

lemma prime_dvd_fib_iff {p : ℕ} (hp : p.Prime) (k : ℤ) :
    (p : ℤ) ∣ Int.fib k ↔ (rankApp p : ℤ) ∣ k := by
  have hr := rankApp_spec hp
  have habs_dvd : (p : ℤ) ∣ Int.fib k ↔ p ∣ Nat.fib k.natAbs := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · simp [𝒪              , 𝒢            ]
    · simp only [Int.natAbs_neg, 𝓍                 , 𝔁          ]
      split_ifs
      · simp [𝒪              , dvd_neg, 𝒢            ]
      · simp [𝒪              , 𝒢            ]
  rw [habs_dvd, ← 𝓿                    , 𝓍                 ]
  constructor
  · intro hpk
    by_cases hk0 : k.natAbs = 0
    · simp [hk0]
    · set g := Nat.gcd k.natAbs (rankApp p)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hr.1
      have hpr : p ∣ Nat.fib (rankApp p) := by
        simpa [𝒪              , 𝒢            ] using hr.2
      have hpg : p ∣ Nat.fib g := by
        have hgcd : Nat.fib g = Nat.gcd (Nat.fib k.natAbs) (Nat.fib (rankApp p)) :=
          Nat.fib_gcd k.natAbs (rankApp p)
        rw [hgcd]
        exact Nat.dvd_gcd hpk hpr
      have hmem : g ∈ {m : ℕ | 0 < m ∧ (p : ℤ) ∣ Int.fib (m : ℤ)} :=
        ⟨hg_pos, by simpa [𝒪              , 𝒢            ] using hpg⟩
      have hle1 : rankApp p ≤ g := 𝔀           hmem
      have hle2 : g ≤ rankApp p := 𝒳             hr.1 (𝔊                 _ _)
      have hgeq : g = rankApp p := le_antisymm hle2 hle1
      rw [← hgeq]
      exact 𝔏                _ _
  · intro hdvd
    have hpr : p ∣ Nat.fib (rankApp p) := by
      simpa [𝒪              , 𝒢            ] using hr.2
    exact dvd_trans hpr (Nat.fib_dvd _ _ hdvd)

lemma rankApp_dvd_pisano {p : ℕ} (hp : p.Prime) : rankApp p ∣ pisano p := by
  have h : (p : ℤ) ∣ Int.fib (pisano p : ℤ) := by
    rw [𝒪              , 𝒢            ]
    exact 𝓑                      (pisano_spec hp.pos).2.1
  exact 𝒢.mp             ((prime_dvd_fib_iff hp _).mp h)

lemma pisano_dvd_four_mul_rankApp {p : ℕ} (hp : p.Prime) : pisano p ∣ 4 * rankApp p := by
  set r := rankApp p
  have hr := rankApp_spec hp
  set c := Int.fib ((r : ℤ) + 1)
  have hFr0 : Int.fib (r : ℤ) ≡ 0 [ZMOD (p : ℤ)] := 𝒽.mpr                      hr.2
  have hFrm1 : Int.fib ((r : ℤ) - 1) ≡ c [ZMOD (p : ℤ)] := by
    have hstep : Int.fib ((r : ℤ) - 1) = c - Int.fib (r : ℤ) := by
      have h := 𝒲               ((r : ℤ) - 1)
      have e1 : (r : ℤ) - 1 + 2 = (r : ℤ) + 1 := by omega
      have e2 : (r : ℤ) - 1 + 1 = (r : ℤ) := by omega
      rw [e1, e2] at h; linarith
    rw [hstep]; simpa using (𝒦              c).sub hFr0
  have hQr : MatModEq p (Q ^ r) (c • (1 : Mat2)) := by
    rw [Q_pow_eq_fibMat]
    intro i j
    match i, j with
    | 0, 0 => simp [fibMat, c]
    | 0, 1 => simp [fibMat]; exact hFr0
    | 1, 0 => simp [fibMat]; exact hFr0
    | 1, 1 => simp [fibMat]; exact hFrm1
  have hdet : (Q ^ r).det ≡ (c • (1 : Mat2)).det [ZMOD (p : ℤ)] := by
    simp only [𝓾                 ]
    exact ((hQr 0 0).mul (hQr 1 1)).sub ((hQr 0 1).mul (hQr 1 0))
  rw [Q_pow_eq_fibMat, fibMat_det, 𝓍                 ] at hdet
  have hcdet : (c • (1 : Mat2)).det = c ^ 2 := by
    rw [𝔡              , Fintype.card_fin, 𝓴             , mul_one]
  rw [hcdet] at hdet
  have hc4 : c ^ 4 ≡ 1 [ZMOD (p : ℤ)] := by
    have hsq := hdet.symm.pow 2
    have e1 : (c ^ 2) ^ 2 = c ^ 4 := by ring
    have e2 : ((-1 : ℤ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rwa [e1, e2] at hsq
  rw [pisano_dvd_iff hp.pos, mul_comm, pow_mul]
  have hpow := matModEq_pow hQr 4
  rw [smul_mat_pow, one_pow] at hpow
  apply matModEq_trans hpow
  intro i j
  simp only [𝒬                , smul_eq_mul]
  simpa using hc4.mul_right ((1 : Mat2) i j)

lemma v5_rankApp_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    v5 (rankApp p) = v5Prime p := by
  have hr_pos := (rankApp_spec hp).1
  apply le_antisymm
  · rw [v5Prime_eq_v5_pisano hp hp5]
    exact v5_dvd_le (pisano_pos hp.pos) (rankApp_dvd_pisano hp)
  · rw [v5Prime_eq_v5_pisano hp hp5]
    have hle1 := v5_dvd_le (by omega : 0 < 4 * rankApp p) (pisano_dvd_four_mul_rankApp hp)
    have hle2 := v5_mul_le_of_not_five (by omega : 0 < 4) hr_pos (by decide : ¬ 5 ∣ 4)
    have h4 : v5 4 = 0 := by simpa using v5_two_pow 2
    rw [h4, 𝓼           ] at hle2
    exact le_trans hle1 hle2

/-! #### Half B, Case 1: Prime Lower Bound when `v5Prime p = 0` -/

lemma pisano_9_dvd_24 : pisano 9 ∣ 24 := by
  rw [pisano_dvd_iff (by omega : 0 < 9), matModEq_one_iff_fib]
  decide

lemma fib_iter_13_mod9 {m : ℕ} (hm : 1 ≤ m) :
    (Even m → (Int.fib^[m]) 13 % 9 = 4) ∧ (Odd m → (Int.fib^[m]) 13 % 9 = 8) := by
  have hmod9 : ∀ x : ℤ,
      (x % 24 = 13 → Int.fib x % 9 = 8) ∧ (x % 24 = 17 → Int.fib x % 9 = 4) := by
    intro x
    constructor
    · intro hx
      have hcon : x ≡ 13 [ZMOD (24 : ℤ)] := by rw [Int.ModEq, hx]; decide
      have hf := fib_modEq_of_modEq_dvd (by omega : 0 < 9) pisano_9_dvd_24 hcon
      rw [Int.ModEq] at hf
      have h13 : Int.fib 13 % 9 = 8 := by decide
      simpa [h13] using hf
    · intro hx
      have hcon : x ≡ 17 [ZMOD (24 : ℤ)] := by rw [Int.ModEq, hx]; decide
      have hf := fib_modEq_of_modEq_dvd (by omega : 0 < 9) pisano_9_dvd_24 hcon
      rw [Int.ModEq] at hf
      have h17 : Int.fib 17 % 9 = 4 := by decide
      simpa [h17] using hf
  have h1 : (Int.fib^[m]) 13 = Int.fib ((Int.fib^[m - 1]) 13) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, 𝒞                           ]
  rw [h1]
  constructor
  · intro hev
    have hodd : Odd (m - 1) := by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    exact (hmod9 _).2 ((fib_iter_13_mod24 (m - 1)).2 hodd)
  · intro hodd
    have hev : Even (m - 1) := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact (hmod9 _).1 ((fib_iter_13_mod24 (m - 1)).1 hev)

lemma prime_v5_zero_not_dvd_13_diff_sum :
    ∀ p : ℕ, p.Prime → 5 < p → v5Prime p = 0 →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ¬ (p : ℤ) ∣ ((Int.fib^[m + 1]) 13 - (Int.fib^[m]) 13) ∧
        ¬ (p : ℤ) ∣ ((Int.fib^[m + 1]) 13 + (Int.fib^[m]) 13) := by
  intro p
  induction p using 𝒹                       with
  | _ p ih =>
    intro hp hp5 hv0
    -- Every prime factor q > 5 of rankApp p satisfies q < p and v5Prime q = 0
    have hq_ih : ∀ q ∈ (rankApp p).primeFactors, 5 < q →
        ∃ Nq : ℕ, ∀ m : ℕ, Nq ≤ m →
          ¬ (q : ℤ) ∣ ((Int.fib^[m + 1]) 13 - (Int.fib^[m]) 13) ∧
          ¬ (q : ℤ) ∣ ((Int.fib^[m + 1]) 13 + (Int.fib^[m]) 13) := by
      intro q hq hq5
      have hqp := 𝒩                             hq
      have hqd_r := 𝒯                           hq
      have hqd_pi := dvd_trans hqd_r (rankApp_dvd_pisano hp)
      have hqlt := prime_factor_pisano_lt hp hp5 hqp hqd_pi
      have hqv0 : v5Prime q = 0 := by
        have h1 : v5 q ≤ v5 (pisano p) := v5_dvd_le (pisano_pos hp.pos) hqd_pi
        rw [← v5Prime_eq_v5_pisano hp hp5, hv0] at h1
        have h2 : v5 q = v5Prime q := by simpa using v5_prime_pow_of_gt5 hqp hq5 (by omega : 1 ≤ 1)
        omega
      exact ih q hqlt hqp hq5 hqv0
    -- Take N0 = max of thresholds over prime factors q > 5 of rankApp p, plus 2
    have hexN : ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ q ∈ (rankApp p).primeFactors, 5 < q →
        ∀ m : ℕ, N0 ≤ m →
          ¬ (q : ℤ) ∣ ((Int.fib^[m + 1]) 13 - (Int.fib^[m]) 13) ∧
          ¬ (q : ℤ) ∣ ((Int.fib^[m + 1]) 13 + (Int.fib^[m]) 13) := by
      classical
      let f : ℕ → ℕ := fun q =>
        if h : q ∈ (rankApp p).primeFactors ∧ 5 < q then Classical.choose (hq_ih q h.1 h.2) else 0
      refine ⟨max 2 ((rankApp p).primeFactors.sup f), le_max_left _ _, fun q hq hq5 m hm => ?_⟩
      have hle : f q ≤ max 2 ((rankApp p).primeFactors.sup f) :=
        le_trans (𝓶             (f := f) hq) (le_max_right _ _)
      have hfq : f q = Classical.choose (hq_ih q hq hq5) := dif_pos ⟨hq, hq5⟩
      exact Classical.choose_spec (hq_ih q hq hq5) m (by omega)
    obtain ⟨N0, hN0_ge, hN0⟩ := hexN
    refine ⟨N0 + 1, fun m hm => ?_⟩
    set k := m - 1
    have hk_ge : N0 ≤ k := by omega
    have hm_eq : m = k + 1 := by omega
    set u := (Int.fib^[k]) 13
    set v := (Int.fib^[k + 1]) 13
    have hFm : (Int.fib^[m]) 13 = Int.fib u := by
      rw [hm_eq, 𝒞                           ]
    have hFm1 : (Int.fib^[m + 1]) 13 = Int.fib v := by
      rw [hm_eq, 𝒞                           ]
    -- Parity: u and v are both odd (mod 24 they are 13 and 17)
    have huv_mod24 : (u % 24 = 13 ∧ v % 24 = 17) ∨ (u % 24 = 17 ∧ v % 24 = 13) := by
      rcases 𝔑               k with hev | hodd
      · left; exact ⟨(fib_iter_13_mod24 k).1 hev, (fib_iter_13_mod24 (k + 1)).2 (hev.add_one)⟩
      · right; exact ⟨(fib_iter_13_mod24 k).2 hodd, (fib_iter_13_mod24 (k + 1)).1 (hodd.add_odd odd_one)⟩
    have huv_mod9 : (u + v) % 9 = 3 := by
      rcases 𝔑               k with hev | hodd
      · have hu9 := (fib_iter_13_mod9 (by omega : 1 ≤ k)).1 hev
        have hv9 := (fib_iter_13_mod9 (by omega : 1 ≤ k + 1)).2 (hev.add_one)
        omega
      · have hu9 := (fib_iter_13_mod9 (by omega : 1 ≤ k)).2 hodd
        have hv9 := (fib_iter_13_mod9 (by omega : 1 ≤ k + 1)).1 (hodd.add_odd odd_one)
        omega
    have hpar : (u + v) % 2 = 0 := by rcases huv_mod24 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- Helper: if (p : ℤ) ∣ Int.fib v - Int.fib u or Int.fib v + Int.fib u, contradiction!
    have hbot : ¬ ((p : ℤ) ∣ (Int.fib v - Int.fib u) ∨ (p : ℤ) ∣ (Int.fib v + Int.fib u)) := by
      intro hor
      have hfib := prime_dvd_fib_sub_or_add hp hpar hor
      have hr_dvd : (rankApp p : ℤ) ∣ (v - u) ∨ (rankApp p : ℤ) ∣ (v + u) := by
        rcases hfib with h1 | h2
        · left; exact (prime_dvd_fib_iff hp _).mp h1
        · right; exact (prime_dvd_fib_iff hp _).mp h2
      -- rankApp p has no prime factor ≥ 5!
      have hr_3smooth : ∀ q : ℕ, q.Prime → q ∣ rankApp p → q = 2 ∨ q = 3 := by
        intro q hq hqr
        by_contra hnot
        have hq5_or : q = 5 ∨ 5 < q := by
          rcases prime_eq_2_3_5_or_gt5 hq with rfl | rfl | rfl | h
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · exact Or.inl rfl
          · exact Or.inr h
        rcases hq5_or with rfl | hqgt5
        · -- 5 | rankApp p contradicts v5 (rankApp p) = 0
          have h5le : 1 ≤ (rankApp p).factorization 5 :=
            𝓀                                  𝒿              (by have := (rankApp_spec hp).1; omega) hqr
          have hv : (rankApp p).factorization 5 ≤ v5 (rankApp p) := le_max_left _ _
          rw [v5_rankApp_eq hp hp5, hv0] at hv
          omega
        · -- 5 < q contradicts hN0!
          have hmem : q ∈ (rankApp p).primeFactors :=
            𝔂.mpr                    ⟨hq, hqr, by have := (rankApp_spec hp).1; omega⟩
          have hcontra := hN0 q hmem hqgt5 k hk_ge
          rcases hr_dvd with hd | hd
          · exact hcontra.1 (dvd_trans (𝒢.mpr             hqr) hd)
          · exact hcontra.2 (dvd_trans (𝒢.mpr             hqr) hd)
      have hr_pos := (rankApp_spec hp).1
      -- Helper: any 3-smooth number dividing M divides 4 (if M ≡ ±4 mod 24) or 6 (if M ≡ 6 mod 24 and ≡ 3 mod 9)
      rcases hr_dvd with hdsub | hdadd
      · -- v - u ≡ ±4 mod 24, so 3 ∤ (v - u) and 8 ∤ (v - u), hence rankApp p ∣ 4!
        have h3nd : ¬ 3 ∣ rankApp p := by
          intro h3
          have : (3 : ℤ) ∣ v - u := dvd_trans (𝒢.mpr             h3) hdsub
          rcases huv_mod24 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have h8nd : ¬ 8 ∣ rankApp p := by
          intro h8
          have : (8 : ℤ) ∣ v - u := dvd_trans (𝒢.mpr             h8) hdsub
          rcases huv_mod24 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hr4 : rankApp p ∣ 4 := by
          have hprod : rankApp p = 2 ^ ((rankApp p).factorization 2) := by
            conv_lhs => rw [← 𝓎                                  (by omega : rankApp p ≠ 0), Finsupp.prod]
            have hsub : (rankApp p).factorization.support ⊆ {2} := by
              intro q hq
              rw [𝓜                        ] at hq
              have hqp := 𝒩                             hq
              have hqd := 𝒯                           hq
              rcases hr_3smooth q hqp hqd with rfl | rfl
              · simp
              · exact absurd hqd h3nd
            have hprod_eq := 𝓩                  hsub (f := fun q => q ^ (rankApp p).factorization q) (fun q _ hqnot => by
              have h0 : (rankApp p).factorization q = 0 := Finsupp.notMem_support_iff.mp hqnot
              rw [h0, pow_zero])
            rw [hprod_eq, 𝓺                    ]
          have hle2 : (rankApp p).factorization 2 ≤ 2 := by
            by_contra hgt
            have : 8 ∣ rankApp p := by
              rw [hprod]; exact pow_dvd_pow 2 (by omega : 3 ≤ (rankApp p).factorization 2)
            exact h8nd this
          rw [hprod]
          exact pow_dvd_pow 2 hle2
        have hp3 : (p : ℤ) ∣ Int.fib 4 := (prime_dvd_fib_iff hp 4).mpr (𝒢.mpr             hr4)
        have hF4 : Int.fib 4 = 3 := by decide
        rw [hF4] at hp3
        have hle := 𝓭             (by omega) hp3
        omega
      · -- v + u ≡ 6 mod 24 and ≡ 3 mod 9, so 4 ∤ (v + u) and 9 ∤ (v + u), hence rankApp p ∣ 6!
        have h4nd : ¬ 4 ∣ rankApp p := by
          intro h4
          have : (4 : ℤ) ∣ v + u := dvd_trans (𝒢.mpr             h4) hdadd
          rcases huv_mod24 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have h9nd : ¬ 9 ∣ rankApp p := by
          intro h9
          have : (9 : ℤ) ∣ v + u := dvd_trans (𝒢.mpr             h9) hdadd
          omega
        have hr6 : rankApp p ∣ 6 := by
          have hprod : rankApp p = 2 ^ ((rankApp p).factorization 2) * 3 ^ ((rankApp p).factorization 3) := by
            conv_lhs => rw [← 𝓎                                  (by omega : rankApp p ≠ 0), Finsupp.prod]
            have hsub : (rankApp p).factorization.support ⊆ ({2, 3} : Finset ℕ) := by
              intro q hq
              rw [𝓜                        ] at hq
              rcases hr_3smooth q (𝒩                             hq) (𝒯                           hq) with rfl | rfl <;> simp
            have hprod_eq := 𝓩                  hsub (f := fun q => q ^ (rankApp p).factorization q) (fun q _ hqnot => by
              have h0 : (rankApp p).factorization q = 0 := Finsupp.notMem_support_iff.mp hqnot
              rw [h0, pow_zero])
            rw [hprod_eq, 𝔬                (by decide : (2 : ℕ) ≠ 3)]
          have hle2 : (rankApp p).factorization 2 ≤ 1 := by
            by_contra hgt
            apply h4nd
            rw [hprod]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ (rankApp p).factorization 2)) _
          have hle3 : (rankApp p).factorization 3 ≤ 1 := by
            by_contra hgt
            apply h9nd
            rw [hprod]; exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ (rankApp p).factorization 3)) _
          rw [hprod]
          exact mul_dvd_mul (pow_dvd_pow 2 hle2) (pow_dvd_pow 3 hle3)
        have hp8 : (p : ℤ) ∣ Int.fib 6 := (prime_dvd_fib_iff hp 6).mpr (𝒢.mpr             hr6)
        have hF6 : Int.fib 6 = 8 := by decide
        rw [hF6] at hp8
        have hp8nat : p ∣ 8 := 𝒢.mp             hp8
        have hle := 𝒳             (by omega) hp8nat
        interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hp8nat (by decide)
    rw [hFm, hFm1]
    exact ⟨fun h => hbot (Or.inl h), fun h => hbot (Or.inr h)⟩

lemma not_eventualPeriod_prime_v5_zero_one {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hv0 : v5Prime p = 0) :
    ¬ eventualPeriod p 1 := by
  rintro ⟨N1, hN1⟩
  obtain ⟨N2, hN2⟩ := prime_v5_zero_not_dvd_13_diff_sum p hp hp5 hv0
  have h1 := hN1 (max N1 N2) (le_max_left _ _) 13
  have h2 := (hN2 (max N1 N2) (le_max_right _ _)).1
  exact h2 (𝒜.mp                 h1.symm)

/-! #### Half B, Case 2: Prime Lower Bound when `v5Prime p = e ≥ 1` -/

lemma fib_iter_24_not_dvd_5 (m : ℕ) : ¬ (5 : ℤ) ∣ (Int.fib^[m]) 24 := by
  have hcheck : ∀ r : Fin 4,
      let v := ((fibMod 120)^[r.val] 24) % 5
      v ≠ 0 := by decide
  have hpi : pisano 120 ∣ 120 := by
    have : 120 = 24 * 5 ^ 1 := by decide
    rw [this, pisano_24_mul_five_pow]
  -- F^[m] 24 ≡ F^[m % 4] 24 [ZMOD 120]
  have hper : (Int.fib^[m]) 24 ≡ (Int.fib^[m % 4]) 24 [ZMOD (120 : ℤ)] := by
    have hq : ∀ q : ℕ, (Int.fib^[4 * q + m % 4]) 24 ≡ (Int.fib^[m % 4]) 24 [ZMOD (120 : ℤ)] := by
      intro q
      induction q with
      | zero => simp [𝒦             ]
      | succ q ihq =>
        have hstep : 4 * (q + 1) + m % 4 = (4 * q + m % 4) + 4 := by omega
        rw [hstep, add_comm, 𝒥                         ]
        have hR0 : InR0 ((Int.fib^[4 * q + m % 4]) 24) :=
          inR0_fib_iter _ (Or.inl (by decide))
        exact (G_fix_mod_120 hR0).trans ihq
    have hdiv : 4 * (m / 4) + m % 4 = m := 𝓵               m 4
    simpa [hdiv] using hq (m / 4)
  have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 120) (by omega) hpi (m % 4) 24
  simp only [𝒱             ] at hmod
  have h5 := hper.of_dvd (by decide : (5 : ℤ) ∣ 120)
  intro hdvd
  have h0 : (Int.fib^[m % 4]) 24 % 5 = 0 := by
    have h1 := 𝓻                       hdvd
    rw [Int.ModEq] at h5; omega
  have h120 : ((Int.fib^[m % 4]) 24 % 120) % 5 = 0 := by
    rwa [𝓅                    _ (by decide : (5 : ℤ) ∣ 120)]
  rw [hmod] at h120
  have h24 : (24 % (120 : ℤ)).toNat = 24 := by decide
  rw [h24] at h120
  have hlt : m % 4 < 4 := 𝓛          m (by omega)
  have hne := hcheck ⟨m % 4, hlt⟩
  simp only at hne
  have hmod5 : (((fibMod 120)^[m % 4] 24) % 120) % 5 = ((fibMod 120)^[m % 4] 24) % 5 :=
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 120)
  have h5nat : (((fibMod 120)^[m % 4] 24) % 120) % 5 = 0 := by exact_mod_cast h120
  rw [hmod5] at h5nat
  exact hne h5nat

/-- Non-divisibility on the `24` orbit: for every prime `p > 5` with `v5Prime p ≥ 1`, eventually `p ∤ F^[m] 24`. -/
lemma prime_v5_pos_not_dvd_24_orbit :
    ∀ p : ℕ, p.Prime → 5 < p → 1 ≤ v5Prime p →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ¬ (p : ℤ) ∣ (Int.fib^[m]) 24 := by
  intro p
  induction p using 𝒹                       with
  | _ p ih =>
    intro hp hp5 hvpos
    have hvr : 1 ≤ v5 (rankApp p) := by rwa [v5_rankApp_eq hp hp5]
    -- Either 5 | rankApp p or some prime q > 5 divides rankApp p with v5Prime q ≥ 1
    have hex_d : 5 ∣ rankApp p ∨ ∃ q : ℕ, q.Prime ∧ 5 < q ∧ q ∣ rankApp p ∧ 1 ≤ v5Prime q := by
      unfold v5 at hvr
      rcases le_max_iff.mp hvr with h5 | hsup
      · left
        have hr_ne : rankApp p ≠ 0 := by have := (rankApp_spec hp).1; omega
        exact (𝔚                                      𝒿              hr_ne).mpr h5
      · right
        have hpos : 0 < (rankApp p).primeFactors.sup (fun q => if 5 < q then v5Prime q else 0) := by omega
        obtain ⟨q, hq_mem, hq_pos⟩ : ∃ q ∈ (rankApp p).primeFactors, 0 < (if 5 < q then v5Prime q else 0) := by
          by_contra hall
          push Not at hall
          have hle0 : (rankApp p).primeFactors.sup (fun q => if 5 < q then v5Prime q else 0) ≤ 0 :=
            𝓒             (fun q hq => hall q hq)
          omega
        split_ifs at hq_pos with hq5
        · exact ⟨q, 𝒩                             hq_mem, hq5, 𝒯                           hq_mem, hq_pos⟩
        · omega
    rcases hex_d with h5r | ⟨q, hq, hq5, hqr, hqv⟩
    · refine ⟨1, fun m hm hp_dvd => ?_⟩
      have hprev : (Int.fib^[m]) 24 = Int.fib ((Int.fib^[m - 1]) 24) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, 𝒞                           ]
      rw [hprev] at hp_dvd
      have hr_dvd := (prime_dvd_fib_iff hp _).mp hp_dvd
      exact fib_iter_24_not_dvd_5 (m - 1) (dvd_trans (𝒢.mpr             h5r) hr_dvd)
    · have hqlt := prime_factor_pisano_lt hp hp5 hq (dvd_trans hqr (rankApp_dvd_pisano hp))
      obtain ⟨Nq, hNq⟩ := ih q hqlt hq hq5 hqv
      refine ⟨Nq + 1, fun m hm hp_dvd => ?_⟩
      have hprev : (Int.fib^[m]) 24 = Int.fib ((Int.fib^[m - 1]) 24) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, 𝒞                           ]
      rw [hprev] at hp_dvd
      have hr_dvd := (prime_dvd_fib_iff hp _).mp hp_dvd
      exact hNq (m - 1) (by omega) (dvd_trans (𝒢.mpr             hqr) hr_dvd)

/-- On the `24` orbit, `F^[m] 24` is eventually `0 mod 2^k` and `0 mod 3^k`. -/
lemma fib_iter_24_zero_two_pow (k : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (Int.fib^[m]) 24 ≡ 0 [ZMOD ((2 ^ k : ℕ) : ℤ)] := by
  induction k with
  | zero => exact ⟨0, fun _ _ => 𝓬            ⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun m hm => ?_⟩
    have hdvd : pisano (2 ^ (k + 1)) ∣ 2 ^ k * 3 := by
      simpa [pisano_2] using pisano_prime_pow_dvd 𝓖             (k + 1) (by omega)
    have hcop : Nat.Coprime (2 ^ k) 3 := 𝒴                    _ (by decide)
    have hprev : (Int.fib^[m - 1]) 24 ≡ 0 [ZMOD ((2 ^ k * 3 : ℕ) : ℤ)] := by
      rw [𝒽                     , ← hcop.lcm_eq_mul]
      have h2k : ((2 ^ k : ℕ) : ℤ) ∣ (Int.fib^[m - 1]) 24 :=
        𝒽.mp                      (hN (m - 1) (by omega))
      have h3 : (3 : ℤ) ∣ (Int.fib^[m - 1]) 24 :=
        dvd_trans (by decide : (3 : ℤ) ∣ 24) (fib_iter_dvd_24 (m - 1) (dvd_refl 24))
      exact int_lcm_dvd h2k h3
    have hm_eq : (Int.fib^[m]) 24 = Int.fib ((Int.fib^[m - 1]) 24) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, 𝒞                           ]
    rw [hm_eq]
    simpa using fib_modEq_of_modEq_dvd (pow_pos (by omega) _) hdvd hprev

lemma fib_iter_24_zero_three_pow (k : ℕ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (Int.fib^[m]) 24 ≡ 0 [ZMOD ((3 ^ k : ℕ) : ℤ)] := by
  induction k with
  | zero => exact ⟨0, fun _ _ => 𝓬            ⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, fun m hm => ?_⟩
    have hdvd : pisano (3 ^ (k + 1)) ∣ 3 ^ k * 8 := by
      simpa [pisano_3] using pisano_prime_pow_dvd 𝓘               (k + 1) (by omega)
    have hcop : Nat.Coprime (3 ^ k) 8 := 𝒴                    _ (by decide)
    have hprev : (Int.fib^[m - 1]) 24 ≡ 0 [ZMOD ((3 ^ k * 8 : ℕ) : ℤ)] := by
      rw [𝒽                     , ← hcop.lcm_eq_mul]
      have h3k : ((3 ^ k : ℕ) : ℤ) ∣ (Int.fib^[m - 1]) 24 :=
        𝒽.mp                      (hN (m - 1) (by omega))
      have h8 : (8 : ℤ) ∣ (Int.fib^[m - 1]) 24 :=
        dvd_trans (by decide : (8 : ℤ) ∣ 24) (fib_iter_dvd_24 (m - 1) (dvd_refl 24))
      exact int_lcm_dvd h3k h8
    have hm_eq : (Int.fib^[m]) 24 = Int.fib ((Int.fib^[m - 1]) 24) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, 𝒞                           ]
    rw [hm_eq]
    simpa using fib_modEq_of_modEq_dvd (pow_pos (by omega) _) hdvd hprev

/-- Half-period negation on the `24` orbit: for all `e ≥ 1` and all `n > 0` with `v5 n ≤ e`,
eventually `F^[m + 2 * 5^(e-1)] 24 ≡ -(F^[m] 24) [ZMOD n]`. -/
lemma fib_iter_24_half_neg_of_bound {e : ℕ} (he : 1 ≤ e) (B : ℕ) :
    ∀ n : ℕ, 0 < n → v5 n ≤ e → (∀ q : ℕ, q.Prime → q ∣ n → q ≤ B) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (n : ℤ)] := by
  have hstep_pisano : ∀ n : ℕ, 0 < n →
      (∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (pisano n : ℤ)]) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (n : ℤ)] := by
    rintro n hn ⟨N, hN⟩
    refine ⟨N + 1, fun m hm => ?_⟩
    have h1 : (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 = Int.fib ((Int.fib^[m - 1 + 2 * 5 ^ (e - 1)]) 24) := by
      have : m + 2 * 5 ^ (e - 1) = (m - 1 + 2 * 5 ^ (e - 1)) + 1 := by omega
      rw [this, 𝒞                           ]
    have h2 : (Int.fib^[m]) 24 = Int.fib ((Int.fib^[m - 1]) 24) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, 𝒞                           ]
    rw [h1, h2]
    have hmod := fib_modEq_of_modEq_pisano hn (hN (m - 1) (by omega))
    have heven : Even ((Int.fib^[m - 1]) 24) := by
      rcases fib_iter_dvd_24 (m - 1) (dvd_refl 24) with ⟨c, hc⟩
      exact ⟨12 * c, by linarith⟩
    rwa [fib_neg_even heven] at hmod
  have hlcm : ∀ a b : ℕ,
      (∃ N, ∀ m, N ≤ m → (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (a : ℤ)]) →
      (∃ N, ∀ m, N ≤ m → (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (b : ℤ)]) →
      ∃ N, ∀ m, N ≤ m → (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD ((Nat.lcm a b : ℕ) : ℤ)] := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun m hm => ?_⟩
    rw [𝒜                ]
    exact int_lcm_dvd (𝒜.mp                 (hNa m (by omega))) (𝒜.mp                 (hNb m (by omega)))
  induction B using 𝒹                       with
  | _ B ihB =>
    have hpp : ∀ p k : ℕ, p.Prime → p ≤ B → 1 ≤ k → v5 (p ^ k) ≤ e →
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      intro p k hp hpB hk hv
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨N, hN⟩ := fib_iter_24_zero_two_pow k
        refine ⟨N, fun m hm => ?_⟩
        exact (hN (m + 2 * 5 ^ (e - 1)) (by omega)).trans (by simpa using (hN m hm).neg.symm)
      · by_cases hp3 : p = 3
        · subst hp3
          obtain ⟨N, hN⟩ := fib_iter_24_zero_three_pow k
          refine ⟨N, fun m hm => ?_⟩
          exact (hN (m + 2 * 5 ^ (e - 1)) (by omega)).trans (by simpa using (hN m hm).neg.symm)
        · by_cases hp5 : p = 5
          · subst hp5
            rw [v5_five_pow] at hv
            refine ⟨0, fun m _ => ?_⟩
            have hhalf := fib_half_period_24 he
            have hiter := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) (by rw [pisano_24_mul_five_pow]) m _ _ hhalf
            rw [← 𝒥                         , fib_iter_neg_of_dvd_24 m (dvd_refl 24)] at hiter
            have hdvd : 5 ^ k ∣ 24 * 5 ^ e := dvd_mul_of_dvd_right (pow_dvd_pow 5 hv) 24
            exact hiter.of_dvd (𝒢.mpr             hdvd)
          · have hp_gt5 : 5 < p := by
              rcases prime_eq_2_3_5_or_gt5 hp with rfl | rfl | rfl | h <;> first | exact h | contradiction
            rw [v5_prime_pow_of_gt5 hp hp_gt5 hk] at hv
            have hpi_neg : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
                (Int.fib^[m + 2 * 5 ^ (e - 1)]) 24 ≡ -((Int.fib^[m]) 24) [ZMOD (pisano p : ℤ)] := by
              have hvp : v5 (pisano p) ≤ e := by rwa [← v5Prime_eq_v5_pisano hp hp_gt5]
              exact ihB (p - 1) (by omega) (pisano p) (pisano_pos hp.pos) hvp
                (fun q hq hqp => 𝔃                    (prime_factor_pisano_lt hp hp_gt5 hq hqp))
            obtain ⟨r, rfl⟩ := 𝒶                        hk
            clear hk
            induction r with
            | zero => simpa using hstep_pisano p hp.pos hpi_neg
            | succ r ihr =>
              apply hstep_pisano (p ^ (r + 1 + 1)) (pow_pos hp.pos _)
              have hdvd : pisano (p ^ (r + 1 + 1)) ∣ p ^ (r + 1) * pisano p := by
                simpa using pisano_prime_pow_dvd hp (r + 1 + 1) (by omega)
              have hcop : Nat.Coprime (p ^ (r + 1)) (pisano p) := by
                apply 𝒴                   
                rw [hp.coprime_iff_not_dvd]
                intro hpp'
                have := prime_factor_pisano_lt hp hp_gt5 hp hpp'
                omega
              obtain ⟨N, hN⟩ := hlcm (p ^ (r + 1)) (pisano p) ihr hpi_neg
              rw [hcop.lcm_eq_mul] at hN
              exact ⟨N, fun m hm => (hN m hm).of_dvd (𝒢.mpr             hdvd)⟩
    intro n
    induction n using 𝒹                       with
    | _ n ihn =>
      intro hn hv hbound
      by_cases hn1 : n = 1
      · subst hn1; exact ⟨0, fun _ _ => 𝓬            ⟩
      · obtain ⟨p, hp, hpn⟩ := 𝓌                        hn1
        set k := n.factorization p
        have hk : 1 ≤ k := 𝓀                                  hp (by omega) hpn
        have hpk_dvd : p ^ k ∣ n := 𝓙               n p
        set m := n / p ^ k
        have hm_pos : 0 < m := 𝓳           (𝒳             hn hpk_dvd) (pow_pos hp.pos k)
        have hn_eq : n = p ^ k * m := (𝓪                   hpk_dvd).symm
        have hcop : Nat.Coprime (p ^ k) m := by
          apply 𝒴                   
          rw [hp.coprime_iff_not_dvd]
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
          have hle := (𝓉                                      hp (by omega)).mp hpk1
          omega
        have hpB : p ≤ B := hbound p hp hpn
        have hv1 : v5 (p ^ k) ≤ e := le_trans (v5_dvd_le hn hpk_dvd) hv
        by_cases hm1 : m = 1
        · rw [hn_eq, hm1, mul_one]; exact hpp p k hp hpB hk hv1
        · have hmlt : m < n := by
            have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
            nlinarith
          have hv2 : v5 m ≤ e := le_trans (v5_dvd_le hn (by rw [hn_eq]; exact dvd_mul_left _ _)) hv
          have h1 := hpp p k hp hpB hk hv1
          have h2 := ihn m hmlt hm_pos hv2 (fun q hq hqm => hbound q hq (dvd_trans hqm (by rw [hn_eq]; exact dvd_mul_left _ _)))
          rw [hn_eq, ← hcop.lcm_eq_mul]
          exact hlcm (p ^ k) m h1 h2

lemma not_eventualPeriod_prime_half {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (he : 1 ≤ v5Prime p) :
    ¬ eventualPeriod p (2 * 5 ^ (v5Prime p - 1)) := by
  rintro ⟨N1, hN1⟩
  obtain ⟨N2, hN2⟩ := prime_v5_pos_not_dvd_24_orbit p hp hp5 he
  have hvp : v5 p ≤ v5Prime p := by
    have : v5 p = v5Prime p := by simpa using v5_prime_pow_of_gt5 hp hp5 (by omega : 1 ≤ 1)
    omega
  obtain ⟨N3, hN3⟩ := fib_iter_24_half_neg_of_bound he p p hp.pos hvp (fun _ _ hqp => 𝒳             hp.pos hqp)
  set m := max (max N1 N2) N3
  have hper := hN1 m (le_trans (le_max_left _ _) (le_max_left _ _)) 24
  have hneg := hN3 m (le_max_right _ _)
  have h2u : (p : ℤ) ∣ 2 * (Int.fib^[m]) 24 := by
    have heq := hneg.symm.trans hper
    have hdvd := 𝒜.mp                 heq
    have hsub : (Int.fib^[m]) 24 - -((Int.fib^[m]) 24) = 2 * (Int.fib^[m]) 24 := by ring
    rwa [hsub] at hdvd
  have hpZ : Prime (p : ℤ) := 𝓆.mp                       hp
  rcases hpZ.dvd_or_dvd h2u with h2 | hu
  · have hle := 𝓭             (by omega) h2; omega
  · exact hN2 m (le_trans (le_max_right _ _) (le_max_left _ _)) hu

/-- Combined pairwise-distinct & non-negation property for the 5 shifted points on the `24` orbit
(modulo `d`, for `e ≥ 2` and `t = 4 * 5^(e-2)`). -/
def FiveDistinct24 (d e : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a b : Fin 5,
    (a ≠ b → ¬ (d : ℤ) ∣ ((Int.fib^[m + a.val * (4 * 5 ^ (e - 2))]) 24 -
                           (Int.fib^[m + b.val * (4 * 5 ^ (e - 2))]) 24)) ∧
    ¬ (d : ℤ) ∣ ((Int.fib^[m + a.val * (4 * 5 ^ (e - 2))]) 24 +
                 (Int.fib^[m + b.val * (4 * 5 ^ (e - 2))]) 24)

lemma fiveDistinct24_five_pow {e : ℕ} (he : 2 ≤ e) : FiveDistinct24 (5 ^ e) e := by
  set t := 4 * 5 ^ (e - 2)
  -- Step 1: F^[t] 24 ≡ 24 + 24 * 5^(e-1) [ZMOD 24 * 5^e]
  have hFt : (Int.fib^[t]) 24 ≡ 24 + 24 * (5 ^ (e - 1) : ℤ) [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
    by_cases he2 : e = 2
    · subst he2
      have hpi : pisano 600 ∣ 600 := by
        have : 600 = 24 * 5 ^ 2 := by decide
        rw [this, pisano_24_mul_five_pow]
      have hmod := fib_iter_mod_eq_fibMod (by omega : 0 < 600) (by omega) hpi 4 24
      simp only [𝒱             ] at hmod
      have hval : ((fibMod 600)^[4] (24 % 600)) % 600 = 144 := by decide
      change (Int.fib^[4]) 24 ≡ 144 [ZMOD (600 : ℤ)]
      rw [Int.ModEq, hmod]
      have h1 : (24 % (600 : ℤ)).toNat = 24 % 600 := by decide
      rw [h1, hval]; decide
    · have hex := fib_period_24_exact (e - 1) (by omega)
      have h1 : e - 1 - 1 = e - 2 := by omega
      have h2 : e - 1 + 1 = e := by omega
      rwa [h1, h2] at hex
  -- Step 2: By fib_shift_24_deriv0 at k = e - 1, F^[m + t] 24 ≡ F^[m] 24 + 24 * 5^(e-1) * 2^m [ZMOD 24 * 5^e]
  have hFmt : ∀ m : ℕ, (Int.fib^[m + t]) 24 ≡
      (Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * (2 ^ m : ℤ) [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
    intro m
    have hM_eq : 24 * 5 ^ e = 24 * 5 ^ ((e - 1) + 1) := by congr 2; omega
    have hpi : pisano (24 * 5 ^ e) ∣ 24 * 5 ^ e := by rw [pisano_24_mul_five_pow]
    induction m with
    | zero => simpa using hFt
    | succ m ihm =>
      have h1 : m + 1 + t = (m + t) + 1 := by omega
      rw [h1, 𝒞                           , 𝒞                           ]
      have hcong := fib_modEq_of_modEq_dvd (by positivity : 0 < 24 * 5 ^ e) hpi ihm
      have h4 : (Int.fib^[m]) 24 % 4 = 0 := by
        rcases fib_iter_dvd_24 m (dvd_refl 24) with ⟨c, hc⟩; omega
      have hderiv := fib_shift_24_deriv0 (by omega : 1 ≤ e - 1) h4 ((2 : ℤ) ^ m)
      rw [← hM_eq] at hderiv
      apply (hcong.trans hderiv).trans
      have hpow : 2 * (2 : ℤ) ^ m = (2 : ℤ) ^ (m + 1) := by rw [pow_succ, mul_comm]
      rw [hpow]
  -- Step 3: For all j : ℕ, F^[m + j * t] 24 ≡ F^[m] 24 + 24 * 5^(e-1) * (j * 2^m) [ZMOD 24 * 5^e]
  have hFmjt : ∀ m j : ℕ, (Int.fib^[m + j * t]) 24 ≡
      (Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * ((j : ℤ) * (2 ^ m : ℤ)) [ZMOD ((24 * 5 ^ e : ℕ) : ℤ)] := by
    intro m j
    have hM_eq : 24 * 5 ^ e = 24 * 5 ^ ((e - 1) + 1) := by congr 2; omega
    have hpi : pisano (24 * 5 ^ e) ∣ 24 * 5 ^ e := by rw [pisano_24_mul_five_pow]
    induction j with
    | zero => simp [𝒦             ]
    | succ j ihj =>
      have harg : m + (j + 1) * t = t + (m + j * t) := by ring
      rw [harg, 𝒥                         ]
      have hcong := fib_iter_modEq (by positivity : 0 < 24 * 5 ^ e) hpi t _ _ ihj
      have hR0 : InR0 ((Int.fib^[m]) 24) := inR0_fib_iter m (Or.inl (by decide))
      have hderiv := G_iter_shift_deriv (by omega : 1 ≤ e - 1) (5 ^ (e - 2)) hR0 ((j : ℤ) * (2 ^ m : ℤ))
      have hGeq : ((Int.fib^[4])^[5 ^ (e - 2)]) = Int.fib^[t] := by
        rw [← 𝓃                   ]
      rw [hGeq, ← hM_eq] at hderiv
      apply (hcong.trans hderiv).trans
      have hmt := hFmt m
      rw [add_comm m t, 𝒥                         ] at hmt
      have hadd := hmt.add_right (24 * (5 ^ (e - 1) : ℤ) * ((j : ℤ) * (2 ^ m : ℤ)))
      apply hadd.trans
      have heq : (Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * (2 ^ m : ℤ) +
          24 * (5 ^ (e - 1) : ℤ) * ((j : ℤ) * (2 ^ m : ℤ)) =
          (Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (2 ^ m : ℤ)) := by
        push_cast; ring
      rw [heq]
  -- Step 4: Verify both conjuncts for N = 0!
  refine ⟨0, fun m _ a b => ⟨?_, ?_⟩⟩
  · intro hab hdvd
    have h5e_dvd : ((5 ^ e : ℕ) : ℤ) ∣ ((24 * 5 ^ e : ℕ) : ℤ) :=
      𝒢.mpr             (dvd_mul_left _ _)
    have ha := (hFmjt m a.val).of_dvd h5e_dvd
    have hb := (hFmjt m b.val).of_dvd h5e_dvd
    have hsub := ha.sub hb
    have h0 : (Int.fib^[m + a.val * t]) 24 - (Int.fib^[m + b.val * t]) 24 ≡ 0 [ZMOD ((5 ^ e : ℕ) : ℤ)] :=
      𝒽.mpr                      hdvd
    have hcon := h0.symm.trans hsub
    rw [𝒜                ] at hcon
    have hsimp : ((Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * ((a.val : ℤ) * (2 ^ m : ℤ))) -
        ((Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * ((b.val : ℤ) * (2 ^ m : ℤ))) - 0 =
        (5 : ℤ) ^ (e - 1) * (24 * (((a.val : ℤ) - (b.val : ℤ)) * (2 ^ m : ℤ))) := by ring
    rw [hsimp, 𝓊           , 𝒱             ] at hcon
    have hpow : (5 : ℤ) ^ e = (5 : ℤ) ^ (e - 1) * 5 := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow] at hcon
    have h5d : (5 : ℤ) ∣ 24 * (((a.val : ℤ) - (b.val : ℤ)) * (2 ^ m : ℤ)) :=
      (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (e - 1) ≠ 0)).mp hcon
    have hp5Z : Prime (5 : ℤ) := 𝓆.mp                       𝒿             
    rcases hp5Z.dvd_or_dvd h5d with h24 | hrest
    · revert h24; decide
    · rcases hp5Z.dvd_or_dvd hrest with hdiff | h2m
      · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have ha5 := a.isLt; have hb5 := b.isLt
        rcases hdiff with ⟨c, hc⟩
        omega
      · have h52 : (5 : ℤ) ∣ 2 := hp5Z.dvd_of_dvd_pow h2m
        revert h52; decide
  · intro hdvd
    have h5d : (5 : ℤ) ∣ (Int.fib^[m + a.val * t]) 24 + (Int.fib^[m + b.val * t]) 24 :=
      dvd_trans (𝒢.mpr             (dvd_pow_self 5 (by omega))) hdvd
    have h5dvdM : (5 : ℤ) ∣ ((24 * 5 ^ e : ℕ) : ℤ) :=
      𝒢.mpr             (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) 24)
    have ha : (Int.fib^[m + a.val * t]) 24 ≡ (Int.fib^[m]) 24 [ZMOD 5] := by
      apply ((hFmjt m a.val).of_dvd h5dvdM).trans
      rw [𝒜                ]
      have h5pow : (5 : ℤ) ∣ (5 : ℤ) ^ (e - 1) := dvd_pow_self 5 (by omega)
      have hsub : (Int.fib^[m]) 24 - ((Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * ((a.val : ℤ) * (2 ^ m : ℤ))) =
          -((5 ^ (e - 1) : ℤ) * (24 * ((a.val : ℤ) * (2 ^ m : ℤ)))) := by ring
      rw [hsub]; exact dvd_neg.mpr (dvd_mul_of_dvd_left h5pow _)
    have hb : (Int.fib^[m + b.val * t]) 24 ≡ (Int.fib^[m]) 24 [ZMOD 5] := by
      apply ((hFmjt m b.val).of_dvd h5dvdM).trans
      rw [𝒜                ]
      have h5pow : (5 : ℤ) ∣ (5 : ℤ) ^ (e - 1) := dvd_pow_self 5 (by omega)
      have hsub : (Int.fib^[m]) 24 - ((Int.fib^[m]) 24 + 24 * (5 ^ (e - 1) : ℤ) * ((b.val : ℤ) * (2 ^ m : ℤ))) =
          -((5 ^ (e - 1) : ℤ) * (24 * ((b.val : ℤ) * (2 ^ m : ℤ)))) := by ring
      rw [hsub]; exact dvd_neg.mpr (dvd_mul_of_dvd_left h5pow _)
    have hsum : (Int.fib^[m + a.val * t]) 24 + (Int.fib^[m + b.val * t]) 24 ≡ 2 * (Int.fib^[m]) 24 [ZMOD 5] := by
      have := ha.add hb; rwa [← two_mul] at this
    have h2u : (5 : ℤ) ∣ 2 * (Int.fib^[m]) 24 :=
      𝒽.mp                      (hsum.symm.trans (𝒽.mpr                      h5d))
    have hp5Z : Prime (5 : ℤ) := 𝓆.mp                       𝒿             
    rcases hp5Z.dvd_or_dvd h2u with h2 | hu
    · revert h2; decide
    · exact fib_iter_24_not_dvd_5 m hu

/-- Strong induction for `FiveDistinct24 p (v5Prime p)` for every prime `p > 5` with `v5Prime p ≥ 2`! -/
lemma fiveDistinct24_prime :
    ∀ p : ℕ, p.Prime → 5 < p → 2 ≤ v5Prime p → FiveDistinct24 p (v5Prime p) := by
  intro p
  induction p using 𝒹                       with
  | _ p ih =>
    intro hp hp5 he2
    set e := v5Prime p
    set t := 4 * 5 ^ (e - 2)
    have hvr : v5 (rankApp p) = e := v5_rankApp_eq hp hp5
    -- Either 5^e ∣ rankApp p, or some prime q > 5 divides rankApp p with v5Prime q = e
    have hex_d : ∃ d : ℕ, d ∣ rankApp p ∧ FiveDistinct24 d e := by
      have hvr_eq : max ((rankApp p).factorization 5)
          ((rankApp p).primeFactors.sup fun q => if 5 < q then v5Prime q else 0) = e := hvr
      rcases max_eq_iff.mp hvr_eq with ⟨h5e, _⟩ | ⟨hsup, _⟩
      · refine ⟨5 ^ e, ?_, fiveDistinct24_five_pow he2⟩
        rw [← h5e]
        exact 𝓙               (rankApp p) 5
      · have hpos : 0 < (rankApp p).primeFactors.sup (fun q => if 5 < q then v5Prime q else 0) := by omega
        obtain ⟨q, hq_mem, hq_eq⟩ : ∃ q ∈ (rankApp p).primeFactors, (if 5 < q then v5Prime q else 0) = e := by
          have hne : (rankApp p).primeFactors.Nonempty := by
            by_contra hempty
            rw [𝓮                               ] at hempty
            rw [hempty, 𝔈               ] at hsup
            simp only [bot_eq_zero] at hsup
            omega
          obtain ⟨q, hq_mem, hq_max⟩ := 𝓷                        (rankApp p).primeFactors hne
            (fun q => if 5 < q then v5Prime q else 0)
          exact ⟨q, hq_mem, by rw [← hq_max, hsup]⟩
        split_ifs at hq_eq with hq5
        · have hqp := 𝒩                             hq_mem
          have hqr := 𝒯                           hq_mem
          have hqlt := prime_factor_pisano_lt hp hp5 hqp (dvd_trans hqr (rankApp_dvd_pisano hp))
          refine ⟨q, hqr, ?_⟩
          rw [← hq_eq]
          exact ih q hqlt hqp hq5 (by omega)
        · omega
    obtain ⟨d, hdr, Nd, hNd⟩ := hex_d
    refine ⟨Nd + 1, fun m hm a b => ?_⟩
    set k := m - 1
    have hk_ge : Nd ≤ k := by omega
    set wa := (Int.fib^[k + a.val * t]) 24
    set wb := (Int.fib^[k + b.val * t]) 24
    have hFa : (Int.fib^[m + a.val * t]) 24 = Int.fib wa := by
      have : m + a.val * t = (k + a.val * t) + 1 := by omega
      rw [this, 𝒞                           ]
    have hFb : (Int.fib^[m + b.val * t]) 24 = Int.fib wb := by
      have : m + b.val * t = (k + b.val * t) + 1 := by omega
      rw [this, 𝒞                           ]
    have hpar : (wb + wa) % 2 = 0 := by
      rcases fib_iter_dvd_24 (k + a.val * t) (dvd_refl 24) with ⟨ca, hca⟩
      rcases fib_iter_dvd_24 (k + b.val * t) (dvd_refl 24) with ⟨cb, hcb⟩
      omega
    rw [hFa, hFb]
    constructor
    · intro hab hdvd
      have hfib := prime_dvd_fib_sub_or_add hp hpar (Or.inl hdvd)
      rcases hfib with h1 | h2
      · exact (hNd k hk_ge a b).1 hab (dvd_trans (𝒢.mpr             hdr) ((prime_dvd_fib_iff hp _).mp h1))
      · exact (hNd k hk_ge a b).2 (dvd_trans (𝒢.mpr             hdr) ((prime_dvd_fib_iff hp _).mp h2))
    · intro hdvd
      by_cases hab : a = b
      · subst hab
        have h2a : (p : ℤ) ∣ 2 * Int.fib wa := by simpa [two_mul] using hdvd
        have hpZ : Prime (p : ℤ) := 𝓆.mp                       hp
        rcases hpZ.dvd_or_dvd h2a with h2 | hfa
        · have hle := 𝓭             (by omega) h2; omega
        · have hrw := (prime_dvd_fib_iff hp wa).mp hfa
          have hdw : (d : ℤ) ∣ wa := dvd_trans (𝒢.mpr             hdr) hrw
          exact (hNd k hk_ge a a).2 (dvd_add hdw hdw)
      · have hfib := prime_dvd_fib_sub_or_add hp hpar (Or.inr hdvd)
        rcases hfib with h1 | h2
        · exact (hNd k hk_ge a b).1 hab (dvd_trans (𝒢.mpr             hdr) ((prime_dvd_fib_iff hp _).mp h1))
        · exact (hNd k hk_ge a b).2 (dvd_trans (𝒢.mpr             hdr) ((prime_dvd_fib_iff hp _).mp h2))

lemma not_eventualPeriod_prime_div5 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (he2 : 2 ≤ v5Prime p) :
    ¬ eventualPeriod p (4 * 5 ^ (v5Prime p - 2)) := by
  rintro ⟨N1, hN1⟩
  obtain ⟨N2, hN2⟩ := fiveDistinct24_prime p hp hp5 he2
  set m := max N1 N2
  have hper := hN1 m (le_max_left _ _) 24
  have hdist := (hN2 m (le_max_right _ _) ⟨1, by omega⟩ ⟨0, by omega⟩).1 (by simp)
  simp only [one_mul, zero_mul, add_zero] at hdist
  exact hdist (𝒜.mp                 hper.symm)

/-! #### Assembly of `leastPeriod n (target (v5 n))` and `conjectureOne` -/

lemma leastPeriod_target_v5 {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n ≠ 4) :
    leastPeriod n (target (v5 n)) := by
  have hn : 0 < n := by omega
  have hev := eventualPeriod_target_v5 hn
  rw [leastPeriod_iff_not_div_prime (target_pos (v5 n)) hev]
  intro q hq hqT hbad
  by_cases hv0 : v5 n = 0
  · -- target 0 = 2, so q = 2 and target 0 / 2 = 1
    rw [hv0] at hqT hbad
    simp only [target, ↓reduceIte] at hqT hbad
    have hq2 : q = 2 := (𝒻                          hq 𝓖            ).mp hqT
    subst hq2
    norm_num at hbad
    -- Since n ≥ 3, n ≠ 4, and v5 n = 0 (so 5 ∤ n), either 3 ∣ n, 8 ∣ n, or ∃ prime p > 5 dividing n
    have hcases : 3 ∣ n ∨ 8 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ n ∧ v5Prime p = 0 := by
      by_cases h3 : 3 ∣ n
      · exact Or.inl h3
      · by_cases h8 : 8 ∣ n
        · exact Or.inr (Or.inl h8)
        · right; right
          -- Find a prime factor p > 5 of n
          by_contra hno
          push Not at hno
          have h5nd : ¬ 5 ∣ n := by
            intro h5
            have h1 := 𝓀                                  𝒿              (by omega) h5
            have h2 : n.factorization 5 ≤ v5 n := le_max_left _ _
            omega
          have hsupp : n.factorization.support ⊆ {2} := by
            intro p hp
            rw [𝓜                        ] at hp
            have hpp := 𝒩                             hp
            have hpd := 𝒯                           hp
            have hp2 : p = 2 := by
              by_contra hne2
              rcases prime_eq_2_3_5_or_gt5 hpp with rfl | rfl | rfl | hp5
              · exact hne2 rfl
              · exact h3 hpd
              · exact h5nd hpd
              · have hvp0 : v5Prime p = 0 := by
                  have hle := v5_dvd_le hn hpd
                  have hpv : v5 p = v5Prime p := by simpa using v5_prime_pow_of_gt5 hpp hp5 (by omega : 1 ≤ 1)
                  omega
                exact hno p hpp hp5 hpd hvp0
            simp [hp2]
          have hn2 : n = 2 ^ (n.factorization 2) := by
            conv_lhs => rw [← 𝓎                                  (by omega : n ≠ 0), Finsupp.prod]
            have hpeq := 𝓩                  hsupp (f := fun p => p ^ n.factorization p) (fun p _ hpnot => by
              have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
              rw [h0, pow_zero])
            rw [hpeq, 𝓺                    ]
          have hle2 : n.factorization 2 ≤ 2 := by
            by_contra hgt
            apply h8
            rw [hn2]; exact pow_dvd_pow 2 (by omega : 3 ≤ n.factorization 2)
          have hval : n.factorization 2 = 0 ∨ n.factorization 2 = 1 ∨ n.factorization 2 = 2 := by omega
          rcases hval with h | h | h <;> rw [h] at hn2 <;> omega
    rcases hcases with h3 | h8 | ⟨p, hp, hp5, hpn, hvp0⟩
    · exact not_eventualPeriod_3_one (eventualPeriod_of_dvd h3 hbad)
    · exact not_eventualPeriod_8_one (eventualPeriod_of_dvd h8 hbad)
    · exact not_eventualPeriod_prime_v5_zero_one hp hp5 hvp0 (eventualPeriod_of_dvd hpn hbad)
  · -- v5 n = e ≥ 1: target e = 4 * 5^(e-1)
    set e := v5 n
    have he1 : 1 ≤ e := by omega
    have hTeq : target e = 4 * 5 ^ (e - 1) := by unfold target; rw [if_neg hv0]
    rw [hTeq] at hqT hbad
    -- Either 5^e ∣ n or ∃ prime p > 5 dividing n with v5Prime p = e
    have hex_d : 5 ^ e ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ n ∧ v5Prime p = e := by
      have hv_eq : max (n.factorization 5) (n.primeFactors.sup fun p => if 5 < p then v5Prime p else 0) = e := rfl
      rcases max_eq_iff.mp hv_eq with ⟨h5e, _⟩ | ⟨hsup, _⟩
      · left; rw [← h5e]; exact 𝓙               n 5
      · right
        have hne : n.primeFactors.Nonempty := by
          by_contra hempty
          rw [𝓮                               ] at hempty
          rw [hempty, 𝔈               ] at hsup
          simp only [bot_eq_zero] at hsup
          omega
        obtain ⟨p, hp_mem, hp_max⟩ := 𝓷                        n.primeFactors hne
          (fun p => if 5 < p then v5Prime p else 0)
        have hpe : (if 5 < p then v5Prime p else 0) = e := by rw [← hp_max, hsup]
        split_ifs at hpe with hp5
        · exact ⟨p, 𝒩                             hp_mem, hp5, 𝒯                           hp_mem, hpe⟩
        · omega
    rcases hex_d with h5e | ⟨p, hp, hp5, hpn, hpe⟩
    · -- Use conjectureTwo_proof for d = 1, e!
      have hlp := conjectureTwo_proof 1 e (one_dvd 24) he1
      rw [one_mul] at hlp
      have hnot := (leastPeriod_iff_not_div_prime (by positivity) hlp.2.1).mp hlp q hq hqT
      exact hnot (eventualPeriod_of_dvd h5e hbad)
    · -- Use our prime lower bounds!
      have hq_cases : q = 2 ∨ (q = 5 ∧ 2 ≤ e) := by
        rcases hq.dvd_mul.mp hqT with hq4 | hq5
        · left
          have hle := 𝒳             (by omega) hq4
          have h2 := hq.two_le
          interval_cases q <;> first | rfl | exact absurd hq (by decide) | exact absurd hq4 (by decide)
        · right
          have hqeq : q = 5 := (𝒻                          hq 𝒿             ).mp (hq.dvd_of_dvd_pow hq5)
          refine ⟨hqeq, ?_⟩
          by_contra hlt
          have he1' : e - 1 = 0 := by omega
          rw [hqeq, he1', pow_zero] at hq5
          exact absurd (𝒳             (by omega) hq5) (by omega)
      rcases hq_cases with rfl | ⟨rfl, he2⟩
      · have hdiv : 4 * 5 ^ (e - 1) / 2 = 2 * 5 ^ (e - 1) := by
          have : 4 * 5 ^ (e - 1) = 2 * (2 * 5 ^ (e - 1)) := by ring
          rw [this, 𝓏                 _ (by omega)]
        rw [hdiv, ← hpe] at hbad
        exact not_eventualPeriod_prime_half hp hp5 (by omega) (eventualPeriod_of_dvd hpn hbad)
      · have hdiv : 4 * 5 ^ (e - 1) / 5 = 4 * 5 ^ (e - 2) := by
          have : 4 * 5 ^ (e - 1) = 5 * (4 * 5 ^ (e - 2)) := by
            have hpow : 5 ^ (e - 1) = 5 ^ (e - 2) * 5 := by
              have : e - 1 = (e - 2) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
            rw [hpow]; ring
          rw [this, 𝓏                 _ (by omega)]
        rw [hdiv, ← hpe] at hbad
        exact not_eventualPeriod_prime_div5 hp hp5 (by omega) (eventualPeriod_of_dvd hpn hbad)

lemma conjectureOne_proof : conjectureOne := by
  intro n hn hn2 hn4
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨1, leastPeriod_one, by rw [pisano_one]; exact leastPeriod_one⟩
  · have hn3 : 3 ≤ n := by omega
    have hpi6 : 6 ≤ pisano n := pisano_ge_six hn3
    refine ⟨target (v5 n), leastPeriod_target_v5 hn3 hn4, ?_⟩
    rw [← v5_pisano n hn]
    exact leastPeriod_target_v5 (by omega) (by omega)

end A395523Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a395523.main :=
  ⟨A395523Proof.conjectureOne_proof, A395523Proof.conjectureTwo_proof⟩
