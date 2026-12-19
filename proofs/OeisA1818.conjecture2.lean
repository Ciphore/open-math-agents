import FormalConjectures.OEIS.«1818»
import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
open Finset renaming mem_filter → 𝒜,mem_powerset → 𝒢,mem_powersetCard → 𝒥,mem_sigma → 𝒦,sum_congr → 𝒩,mem_insert → 𝒬,mem_erase → 𝒯,range → 𝒰,mem_sdiff → 𝒱,mem_range → 𝒲,mem_singleton → 𝒳,card_eq_one → 𝒴,sdiff_subset → 𝒶,mem_insert_self → 𝒸,sum_sigma' → 𝒻,Ico → 𝒾,erase_subset → 𝒿,card_pos → 𝓀,nonempty_iff_ne_empty → 𝓁,notMem_erase → 𝓂,mem_Ico → 𝓅,sum_bij' → 𝓆,mul_sum → 𝓈,mem_insert_of_mem → 𝓌,mem_product → 𝓐,sum_neg_distrib → 𝓑,strongInduction → 𝓒,card_singleton → 𝓓,card_sdiff_of_subset → 𝓔,univ → 𝓖,erase_ssubset → 𝓗,insert_erase → 𝓚,card_erase_of_mem → 𝓛,prod_congr → 𝓦,mem_univ → 𝓩,Nonempty → 𝓪,ssubset_iff_subset_ne → 𝓭,ssubset_iff_of_subset → 𝓮,card_insert_of_notMem → 𝓯,subset_sdiff → 𝓰,sum_add_distrib → 𝓷,sum_range_sub' → 𝓹,sum_singleton → 𝓽,sum_filter_add_sum_filter_not → 𝔀,prod_insert → 𝔁,mem_biUnion → 𝔂,singleton_subset_iff → 𝔊,mem_singleton_self → 𝔏,card_powersetCard → 𝔐,mul_prod_erase → 𝔗,disjoint_left → 𝔚,sum_product' → 𝔟,notMem_empty → 𝔡,card_lt_card → 𝔢,sum_mul_sum → 𝔧,sum_eq_zero → 𝔨,sum_biUnion → 𝔩,sum_subset → 𝔭,sum_attach → 𝔮,sum_const → 𝔲,sum_range_succ' → 𝕞,sum_range_succ → 𝕟,sum_mul → 𝕠,sum_eq_single → 𝕡,sum_apply → 𝕢,sum_Ico_succ_top → 𝕣,subset_erase → 𝕤,sdiff_subset_sdiff → 𝕥,sdiff_nonempty → 𝕦,sdiff_empty → 𝕧,prod_singleton → 𝕨,prod_sdiff → 𝕩,prod_mul_distrib → 𝕪,prod_bij → 𝕫,prod_apply → 𝕬,not_nonempty_iff_eq_empty → 𝕭,mem_map → 𝕮,mem_attach → 𝕯,inter_eq_right → 𝕰,insert_nonempty → 𝕱,filter_subset → 𝕲,erase_insert → 𝕳,empty_subset → 𝕴,card_univ → 𝕵,card_sdiff_add_card_inter → 𝕶,card_pair → 𝕷,card_le_card → 𝕸,card_erase_lt_of_mem → 𝕹,card_eq_zero → 𝕺
open Finset.Subset renaming rfl → 𝔑,antisymm → 𝕆
open Fintype renaming card_fin → 𝓴,card → 𝔄,sum_prod_type → 𝕒,prod_equiv → 𝕓,card_eq_zero_iff → 𝕔,card_congr → 𝕕
open Function renaming comp_apply → 𝓍,onFun → 𝔱,fixedPoints → 𝕐
open List renaming mem_toFinset → 𝒞,take_append_drop → 𝒵,nodup_cons → 𝒹,getElem_mem → 𝒽,card_toFinset → 𝓃,length_take_of_le → 𝓇,cons_append → 𝓉,length_drop → 𝓏,drop_length → 𝓙,mem_cons → 𝓠,getLastD → 𝓢,formPerm_apply_mem_ne_self_iff → 𝓣,take_append_of_le_length → 𝓫,drop_append_of_le_length → 𝓬,length_append → 𝓲,take_length → 𝓶,headD → 𝓸,nil_append → 𝓻,formPerm → 𝔃,length → 𝔉,formPerm_apply_getElem → 𝔎,perm_append_comm → 𝔜,isCycle_formPerm → 𝔞,mem_cons_of_mem → 𝔣,idxOf_cons_self → 𝔤,erase_cons_tail → 𝔥,erase_cons_head → 𝔦,take_succ_cons → 𝔫,drop_succ_cons → 𝔬,toFinset_cons → 𝔯,idxOf_cons_ne → 𝔰,nodup_append → 𝔵,length_take → 𝔷,cons_ne_nil → 𝔸,mem_append → 𝔹,length_nil → 𝔾,head_cons → 𝕁,Disjoint → 𝕂,toFinset_nil → 𝖁,toFinset_eq_empty_iff → 𝖂,take_zero → 𝖃,take_sublist → 𝖄,take_left → 𝖅,tail_nil → 𝖆,reverseRecOn → 𝖇,perm_append_comm_assoc → 𝖈,nodup_nil → 𝖉,mem_of_mem_take → 𝖊,mem_of_mem_drop → 𝖋,mem_of_formPerm_apply_ne → 𝖌,length_singleton → 𝖍,length_pos_of_mem → 𝖎,length_erase_of_mem → 𝖏,idxOf_lt_length_of_mem → 𝖐,head_eq_getElem → 𝖑,getLast_eq_getElem → 𝖒,getLast_append_singleton → 𝖓,getElem_take' → 𝖔,getElem_of_mem → 𝖕,getElem_iterate → 𝖖,getElem_drop → 𝖗,formPerm_apply_of_notMem → 𝖘,ext_getElem → 𝖙,drop_zero → 𝖚,drop_sublist → 𝖛,drop_left → 𝖜,drop_eq_getElem_cons → 𝖝,append_ne_nil_of_right_ne_nil → 𝖞
open Matrix renaming permanent → 𝓎,diagonal → 𝓜,det_mul → 𝓼,det_diagonal → 𝓿,permanent_transpose → 𝔍,transpose_apply → 𝔓,diagonal_mul → 𝔛,det_apply' → 𝔪,vandermonde_apply → 𝕖,vandermonde → 𝕗,mul_diagonal → 𝕘,mul_apply → 𝕙,det_vandermonde → 𝕚,det_submatrix_equiv_self → 𝕛,det_smul → 𝕜,det → 𝕝
open Nat renaming le_of_dvd → 𝓥,cast_sub → 𝓧,cast_mul → 𝓨,cast_one → 𝓱,cast_pow → 𝓺,factorial_succ → 𝔅,succ_pos → 𝔇,cast_add → 𝔈,cast_ofNat → 𝔒,not_dvd_of_pos_of_lt → 𝔖,strong_induction_on → 𝔙,sub_add_cancel → 𝔳,add_sub_cancel → 𝔴,factorial_pos → 𝔶,choose_self → 𝕀,sub_self → 𝕃,mul_comm → 𝕄
open ZMod renaming mul_inv_of_unit → 𝒪,isUnit_natCast_iff_not_dvd_pow → 𝒷,natCast_zmod_val → 𝓊,inv_eq_of_mul_eq_one → 𝓋,castHom → 𝓘,natCast_self → 𝓳,natCast_eq_zero_iff → 𝓵,inv_mul_of_unit → 𝓾,isUnit_iff_coprime → 𝔔,val_natCast_of_lt → 𝔘,val_one → 𝕼,val_mul → 𝕽,val_eq_zero → 𝕾,pow_card → 𝕿,card_units → 𝖀


/-! # Sun's permanent congruence (OEIS A1818 conjecture 2) -/

namespace OMA.R_OeisA1818_conjecture2_R1
open Finset

-- Each pair (p-r)(p+r) contributes minus the square of one odd r.
private theorem pair_factors (p h : ℕ) (ph : p=h+h+1) :
    (∏ i ∈ range (p-1), 2*((i : ZMod (p^2))+1)) = (-1 : ZMod (p^2))^h * (OeisA1818.a h : ZMod (p^2)) := by
  let f (i : ℕ) : ZMod (p^2) := 2*(i+1)
  have e : p-1=h+h := by omega
  have zero_sq : (p : ZMod (p^2))^2=0 := by
    rw [←𝓺           ]
    exact 𝓳                 _
  have pc : (p : ZMod (p^2)) = h+h+1 := by
    simpa only [𝔈           ,𝓱           ] using congrArg (fun n : ℕ => (n : ZMod (p^2))) ph
  change (∏ i ∈ range (p-1), f i) = _
  rw [e,prod_range_add,←prod_range_reflect f h,←prod_mul_distrib]
  calc
    _ = ∏ j ∈ range h, (-1 : ZMod (p^2)) * (2*(j : ZMod (p^2))+1)^2 := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have diff : h-1-j+1+j=h := by omega
      have castd : ((h-1-j : ℕ) : ZMod (p^2))+1+j=h := by
        simpa only [𝔈           ,𝓱           ] using congrArg (fun n : ℕ => (n : ZMod (p^2))) diff
      let r : ZMod (p^2) := 2*(j : ZMod (p^2))+1
      have left : f (h-1-j)=(p : ZMod (p^2))-r := by
        dsimp [f,r]; linear_combination 2*castd - pc
      have right : f (h+j)=(p : ZMod (p^2))+r := by
        dsimp [f,r]; push_cast; linear_combination -pc
      rw [left,right]
      change (_-r)*(_+r) = -1*r^2
      linear_combination zero_sq
    _ = _ := by
      rw [prod_mul_distrib,prod_pow]
      simp [OeisA1818.a]

/-- The matching expansion relates the two permanents by the product of the even multiples. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p≠2 →
  𝓎                (fun i j : Fin (p-1) => OeisA1818.fEntry (p:=p) (i.val+1) (j.val+1)) = (∏ i ∈ range (p-1), 2*((i : ZMod (p^2))+1)) * 𝓎                (fun i j : Fin (p-1) =>
    if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹)

/-- The reciprocal-difference permanent is a sign modulo the square of the prime. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p≠2 →
  𝓎                (fun i j : Fin (p-1) =>
    if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹) = (-1 : ZMod (p^2))^((p-1)/2)

theorem main : H1 → H2 → type_of% @OeisA1818.conjecture2 := by
  intro h1 h2 p hp hn
  let h := (p-1)/2
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two hn
  have ph : p=h+h+1 := by dsimp [h]; omega
  change 𝓎                (fun i j : Fin (p-1) => OeisA1818.fEntry (p:=p) (i.val+1) (j.val+1)) = (OeisA1818.a h : ZMod (p^2))
  rw [h1 p hp hn,h2 p hp hn,pair_factors p h ph]
  change (-1 : ZMod (p^2))^h * _ * (-1)^h = _
  rw [mul_right_comm,←mul_pow]
  simp

end OMA.R_OeisA1818_conjecture2_R1

section
section Seq

def hSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if n = 0 then 1
    else - ∑ k ∈ (𝒾          1 n).attach, (n.choose k.1 : ℤ) * hSeq k.1 * hSeq (n - k.1)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_lt (𝓅.mp              k.2).2
  · have hk := (𝓅.mp              k.2).1; omega

lemma hSeq_zero : hSeq 0 = 0 := by rw [hSeq]
lemma hSeq_one : hSeq 1 = 1 := by rw [hSeq]; simp
lemma hSeq_succ_succ (m : ℕ) :
    hSeq (m + 2) = - ∑ k ∈ 𝒾          1 (m + 1), ((m + 1).choose k : ℤ) * hSeq k * hSeq (m + 1 - k) := by
  rw [hSeq]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [𝔮                 (𝒾          1 (m + 1)) (fun k => ((m + 1).choose k : ℤ) * hSeq k * hSeq (m + 1 - k))]

lemma hSeq_even : ∀ r : ℕ, hSeq (2 * r) = 0 := by
  intro r
  induction r using 𝔙                       with
  | h r ih =>
    rcases r with _ | r
    · exact hSeq_zero
    · have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h2, hSeq_succ_succ]
      have hsum : ∑ k ∈ 𝒾          1 (2 * r + 1), ((2 * r + 1).choose k : ℤ) * hSeq k * hSeq (2 * r + 1 - k) = 0 := by
        apply 𝔨                 
        intro k hk
        rw [𝓅             ] at hk
        by_cases hk_even : k % 2 = 0
        · obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
          have hq_lt : q < r + 1 := by omega
          rw [hq, ih q hq_lt]
          ring
        · obtain ⟨q, hq⟩ : ∃ q, 2 * r + 1 - k = 2 * q := ⟨(2 * r + 1 - k) / 2, by omega⟩
          have hq_lt : q < r + 1 := by omega
          rw [hq, ih q hq_lt]
          ring
      rw [hsum, neg_zero]

def wSeq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wSeq n - ∑ k ∈ (𝒾          1 (n + 1)).attach, (n.choose k.1 : ℤ) * hSeq k.1 * wSeq (n - k.1)
termination_by n => n
decreasing_by
  · omega
  · have hk := (𝓅.mp              k.2).1; omega

lemma wSeq_zero : wSeq 0 = 1 := by rw [wSeq]

lemma wSeq_succ (n : ℕ) :
    wSeq (n + 1) = wSeq n - ∑ k ∈ (𝒾          1 (n + 1)), (n.choose k : ℤ) * hSeq k * wSeq (n - k) := by
  rw [wSeq]
  rw [𝔮                 (𝒾          1 (n + 1)) (fun k => (n.choose k : ℤ) * hSeq k * wSeq (n - k))]

lemma wSeq_eq_hSeq : ∀ n : ℕ, 1 ≤ n → wSeq n = hSeq n := by
  intro n hn
  induction n using 𝔙                       with
  | h n ih =>
    rcases n with _ | _ | m
    · omega
    · rw [wSeq_succ, wSeq_zero, hSeq_one]
      simp
    · rw [wSeq_succ, hSeq_succ_succ]
      have htop := 𝕣                       (a := 1) (b := m + 1) (by omega)
        (fun k => ((m + 1).choose k : ℤ) * hSeq k * wSeq (m + 1 - k))
      rw [htop]
      have h1 : wSeq (m + 1) = hSeq (m + 1) := ih (m + 1) (by omega) (by omega)
      have hsub : m + 1 - (m + 1) = 0 := 𝕃            _
      rw [hsub, 𝕀              , 𝓱           , one_mul, wSeq_zero, mul_one, h1]
      have hcong : ∑ k ∈ 𝒾          1 (m + 1), ((m + 1).choose k : ℤ) * hSeq k * wSeq (m + 1 - k) =
          ∑ k ∈ 𝒾          1 (m + 1), ((m + 1).choose k : ℤ) * hSeq k * hSeq (m + 1 - k) := by
        apply 𝒩                rfl
        intro k hk
        rw [𝓅             ] at hk
        rw [ih (m + 1 - k) (by omega) (by omega)]
      rw [hcong]
      ring

lemma wSeq_even_pos (r : ℕ) (hr : 1 ≤ r) : wSeq (2 * r) = 0 := by
  rw [wSeq_eq_hSeq (2 * r) (by omega), hSeq_even]

end Seq

section Alg

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] [Inv R]

noncomputable def fVal (x : α → R) (a b : α) : R :=
  if a = b then 1 else (x a + x b) * (x a - x b)⁻¹

noncomputable def gVal (x : α → R) (a b : α) : R :=
  if a = b then 0 else (x a - x b)⁻¹

noncomputable def mVal (x : α → R) (a b : α) : R :=
  (2 * x a) * (2 * x b) * (gVal x a b * gVal x b a)

lemma inv_neg_of_unit (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {u : R} (hu : IsUnit u) :
    (-u)⁻¹ = -u⁻¹ := by
  have h1 : u * u⁻¹ = 1 := hinv u hu
  have h2 : (-u) * (-u)⁻¹ = 1 := hinv (-u) hu.neg
  calc (-u)⁻¹ = (-u)⁻¹ * (u * u⁻¹) := by rw [h1, mul_one]
    _ = -((-u) * (-u)⁻¹) * u⁻¹ := by ring
    _ = -u⁻¹ := by rw [h2]; ring

lemma fVal_symm (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a b : α} (hab : a ≠ b) :
    fVal x b a = - fVal x a b := by
  simp only [fVal, if_neg hab, if_neg hab.symm]
  have hneg : x b - x a = -(x a - x b) := by ring
  rw [hneg, inv_neg_of_unit hinv (hx a b hab)]
  ring

lemma gVal_symm (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a b : α} (hab : a ≠ b) :
    gVal x b a = - gVal x a b := by
  simp only [gVal, if_neg hab, if_neg hab.symm]
  have hneg : x b - x a = -(x a - x b) := by ring
  rw [hneg, inv_neg_of_unit hinv (hx a b hab)]

lemma mul_cancel_unit {u a b : R} (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) (hu : IsUnit u)
    (heq : a * u = b * u) : a = b := by
  calc a = a * (u * u⁻¹) := by rw [hinv u hu, mul_one]
    _ = (a * u) * u⁻¹ := by ring
    _ = (b * u) * u⁻¹ := by rw [heq]
    _ = b * (u * u⁻¹) := by ring
    _ = b := by rw [hinv u hu, mul_one]

lemma fVal_insert (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a z b : α}
    (haz : a ≠ z) (hzb : z ≠ b) (hab : a ≠ b) :
    fVal x a z * fVal x z b = -1 + fVal x a b * (fVal x a z - fVal x b z) := by
  rw [fVal_symm hinv hx hzb]
  simp only [fVal, if_neg haz, if_neg hzb, if_neg hab]
  set d1 := x a - x z
  set d2 := x z - x b
  set d3 := x a - x b
  have u1 : IsUnit d1 := hx a z haz
  have u2 : IsUnit d2 := hx z b hzb
  have u3 : IsUnit d3 := hx a b hab
  apply mul_cancel_unit hinv ((u1.mul u2).mul u3)
  have h1 : d1⁻¹ * d1 = 1 := by rw [mul_comm]; exact hinv d1 u1
  have h2 : d2⁻¹ * d2 = 1 := by rw [mul_comm]; exact hinv d2 u2
  have h3 : d3⁻¹ * d3 = 1 := by rw [mul_comm]; exact hinv d3 u3
  calc
    (x a + x z) * d1⁻¹ * ((x z + x b) * d2⁻¹) * (d1 * d2 * d3)
      = (x a + x z) * (x z + x b) * (d1⁻¹ * d1) * (d2⁻¹ * d2) * d3 := by ring
    _ = (x a + x z) * (x z + x b) * d3 := by rw [h1, h2]; ring
    _ = (-(d1 * d2 * d3)) + (x a + x b) * ((x a + x z) * d2 + (x z + x b) * d1) := by
        dsimp [d1, d2, d3]; ring
    _ = (-(d1 * d2 * d3)) + (x a + x b) * (d3⁻¹ * d3) *
          ((x a + x z) * (d1⁻¹ * d1) * d2 + (x z + x b) * (d2⁻¹ * d2) * d1) := by
        rw [h1, h2, h3]; ring
    _ = (-1 + (x a + x b) * d3⁻¹ * ((x a + x z) * d1⁻¹ - -((x z + x b) * d2⁻¹))) * (d1 * d2 * d3) := by
        ring

lemma gVal_insert (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a z b : α}
    (haz : a ≠ z) (hzb : z ≠ b) (hab : a ≠ b) :
    gVal x a z * gVal x z b = gVal x a b * (gVal x a z - gVal x b z) := by
  rw [gVal_symm hinv hx hzb]
  simp only [gVal, if_neg haz, if_neg hzb, if_neg hab]
  set d1 := x a - x z
  set d2 := x z - x b
  set d3 := x a - x b
  have u1 : IsUnit d1 := hx a z haz
  have u2 : IsUnit d2 := hx z b hzb
  have u3 : IsUnit d3 := hx a b hab
  apply mul_cancel_unit hinv ((u1.mul u2).mul u3)
  have h1 : d1⁻¹ * d1 = 1 := by rw [mul_comm]; exact hinv d1 u1
  have h2 : d2⁻¹ * d2 = 1 := by rw [mul_comm]; exact hinv d2 u2
  have h3 : d3⁻¹ * d3 = 1 := by rw [mul_comm]; exact hinv d3 u3
  calc
    d1⁻¹ * d2⁻¹ * (d1 * d2 * d3) = (d1⁻¹ * d1) * (d2⁻¹ * d2) * d3 := by ring
    _ = d3 := by rw [h1, h2]; ring
    _ = (d3⁻¹ * d3) * ((d1⁻¹ * d1) * d2 + (d2⁻¹ * d2) * d1) := by
        rw [h1, h2, h3]
        dsimp [d1, d2, d3]; ring
    _ = d3⁻¹ * (d1⁻¹ - -d2⁻¹) * (d1 * d2 * d3) := by ring

lemma one_add_fVal_mul (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a b : α} (hab : a ≠ b) :
    1 + fVal x a b * fVal x b a = mVal x a b := by
  rw [fVal_symm hinv hx hab, mVal, gVal_symm hinv hx hab]
  simp only [fVal, gVal, if_neg hab]
  set d := x a - x b
  have u : IsUnit d := hx a b hab
  apply mul_cancel_unit hinv (u.mul u)
  have hd : d⁻¹ * d = 1 := by rw [mul_comm]; exact hinv d u
  calc
    (1 + (x a + x b) * d⁻¹ * -((x a + x b) * d⁻¹)) * (d * d)
      = d * d - (x a + x b) * (x a + x b) * (d⁻¹ * d) * (d⁻¹ * d) := by ring
    _ = d * d - (x a + x b) * (x a + x b) := by rw [hd]; ring
    _ = -(4 * x a * x b) := by dsimp [d]; ring
    _ = (2 * x a) * (2 * x b) * (d⁻¹ * d * -(d⁻¹ * d)) := by rw [hd]; ring
    _ = 2 * x a * (2 * x b) * (d⁻¹ * -d⁻¹) * (d * d) := by ring

end Alg

section Lists

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
def consEmb (a : α) : List α ↪ List α :=
  ⟨fun l => a :: l, fun _ _ h => (List.cons.inj h).2⟩

omit [DecidableEq α] in
lemma consEmb_apply (a : α) (l : List α) : consEmb a l = a :: l := rfl

def ordLists (S : Finset α) : Finset (List α) :=
  if _ : S = ∅ then {[]}
  else S.attach.biUnion fun a =>
    (ordLists (S.erase a.1)).map (consEmb a.1)
termination_by S.card
decreasing_by exact 𝕹                           a.2

lemma mem_ordLists : ∀ (S : Finset α) (l : List α), l ∈ ordLists S ↔ l.Nodup ∧ l.toFinset = S := by
  intro S
  induction S using 𝓒                      with
  | H S ih =>
    intro l
    rw [ordLists]
    split_ifs with hS
    · subst hS
      simp only [𝒳                   ]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hl⟩
        rw [← 𝖂                         ]
        exact hl
    · simp only [𝔂                 , 𝕯                , 𝕮             , consEmb_apply, true_and]
      constructor
      · rintro ⟨⟨a, ha⟩, l', hl', rfl⟩
        have hsub : S.erase a ⊂ S := 𝓗                    ha
        rw [ih _ hsub] at hl'
        refine ⟨𝒹.mpr               ⟨?_, hl'.1⟩, ?_⟩
        · intro hmem
          have hmem' := 𝒞.mpr                 hmem
          rw [hl'.2] at hmem'
          exact (𝓂                   a S) hmem'
        · rw [𝔯                 , hl'.2, 𝓚                   ha]
      · rintro ⟨hnodup, hfin⟩
        rcases l with _ | ⟨a, l'⟩
        · simp at hfin
          exact (hS hfin.symm).elim
        · have ha : a ∈ S := by rw [← hfin]; simp
          have ha_not : a ∉ l' := (𝒹.mp               hnodup).1
          have hsub : S.erase a ⊂ S := 𝓗                    ha
          refine ⟨⟨a, ha⟩, l', (ih _ hsub l').mpr ⟨(𝒹.mp               hnodup).2, ?_⟩, rfl⟩
          ext x
          simp only [𝒞                , 𝒯               , ne_eq]
          constructor
          · intro hx
            refine ⟨fun hxa => ha_not (hxa ▸ hx), ?_⟩
            rw [← hfin]
            simp [hx]
          · rintro ⟨hxa, hx⟩
            rw [← hfin, 𝒞                , 𝓠            ] at hx
            exact hx.resolve_left hxa

lemma length_of_mem_ordLists {S : Finset α} {l : List α} (hl : l ∈ ordLists S) :
    l.length = S.card := by
  have ⟨hn, hf⟩ := (mem_ordLists S l).mp hl
  rw [← hn.dedup, ← 𝓃                 , hf]

lemma ordLists_empty : ordLists (∅ : Finset α) = {[]} := by rw [ordLists]; simp

lemma ordLists_singleton (a : α) : ordLists ({a} : Finset α) = {[a]} := by
  ext l
  rw [mem_ordLists, 𝒳                   ]
  constructor
  · rintro ⟨hn, hf⟩
    have hlen : l.length = 1 := by rw [← hn.dedup, ← 𝓃                 , hf]; simp
    rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp at hlen
    have hx : x ∈ ({a} : Finset α) := by rw [← hf]; simp
    simp only [𝒳                   ] at hx
    simp [hx]
  · rintro rfl; simp

lemma insert_list_props (z : α) : ∀ (l : List α) (k : ℕ),
    z ∉ l → k ≤ l.length →
    (l.take k ++ z :: l.drop k).erase z = l ∧ (l.take k ++ z :: l.drop k).idxOf z = k := by
  intro l
  induction l with
  | nil =>
    intro k _ hk
    simp at hk
    subst hk
    simp
  | cons a t ih =>
    intro k hz hk
    have haz : a ≠ z := fun h => hz (by simp [h])
    have hzt : z ∉ t := fun h => hz (by simp [h])
    cases k with
    | zero =>
      simp [𝔦                   , 𝔤                   ]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have ⟨he, hi⟩ := ih k' hzt hk'
      simp only [𝔫                  , 𝔬                  , 𝓉               ]
      rw [𝔥                    (h := by simp [haz]), he,
        𝔰                  _ haz, hi]
      exact ⟨rfl, rfl⟩

lemma split_erase_idxOf (z : α) : ∀ (l' : List α),
    z ∈ l' → l'.Nodup →
    (l'.erase z).take (l'.idxOf z) ++ z :: (l'.erase z).drop (l'.idxOf z) = l' := by
  intro l'
  induction l' with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro hz hnd
    have htnd : t.Nodup := (𝒹.mp               hnd).2
    by_cases haz : a = z
    · subst haz
      simp [𝔦                   , 𝔤                   ]
    · have hzt : z ∈ t := (𝓠.mp             hz).resolve_left (Ne.symm haz)
      rw [𝔥                    (h := by simp [haz]), 𝔰                  _ haz]
      simp only [𝔫                  , 𝔬                  , 𝓉               ]
      rw [ih hzt htnd]

lemma ordLists_insert_sum {R : Type*} [AddCommMonoid R] {S : Finset α} {z : α} (hz : z ∉ S)
    (F : List α → R) :
    ∑ l' ∈ ordLists (insert z S), F l' =
      ∑ l ∈ ordLists S, ∑ k ∈ 𝒰            (l.length + 1), F (l.take k ++ z :: l.drop k) := by
  have hsig :
      ∑ l ∈ ordLists S, ∑ k ∈ 𝒰            (l.length + 1), F (l.take k ++ z :: l.drop k) =
        ∑ lk ∈ (ordLists S).sigma (fun l => 𝒰            (l.length + 1)),
          F (lk.1.take lk.2 ++ z :: lk.1.drop lk.2) :=
    𝒻                 (ordLists S) (fun l => 𝒰            (l.length + 1))
      (fun l k => F (l.take k ++ z :: l.drop k))
  rw [hsig]
  refine 𝓆              
    (fun l' _ => ⟨l'.erase z, l'.idxOf z⟩)
    (fun lk _ => lk.1.take lk.2 ++ z :: lk.1.drop lk.2)
    ?_ ?_ ?_ ?_ ?_
  · intro l' hl'
    rw [mem_ordLists] at hl'
    have hzl : z ∈ l' := by rw [← 𝒞                , hl'.2]; exact 𝒸                      z S
    have he_mem : l'.erase z ∈ ordLists S := by
      rw [mem_ordLists]
      refine ⟨hl'.1.erase z, ?_⟩
      ext x
      simp only [𝒞                ]
      rw [hl'.1.mem_erase_iff, ← 𝒞                , hl'.2, 𝒬                ]
      constructor
      · rintro ⟨hxz, rfl | hx⟩
        · exact (hxz rfl).elim
        · exact hx
      · intro hx
        exact ⟨fun h => hz (h ▸ hx), Or.inr hx⟩
    rw [𝒦               ]
    refine ⟨he_mem, 𝒲.mpr                ?_⟩
    have hlen : (l'.erase z).length + 1 = l'.length := by
      rw [𝖏                        hzl]; have := 𝖎                      hzl; omega
    rw [hlen]
    exact 𝖐                           hzl
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , mem_ordLists, 𝒲               ] at hlk
    dsimp only at hlk
    rw [mem_ordLists]
    have hzl : z ∉ l := fun h => hz (hlk.1.2 ▸ 𝒞.mpr                 h)
    have hperm : (l.take k ++ z :: l.drop k).Perm (z :: l) := by
      simpa using 𝖈                           (l.take k) [z] (l.drop k)
        |>.trans (by simp [𝒵                    ])
    refine ⟨?_, ?_⟩
    · rw [hperm.nodup_iff, 𝒹              ]
      exact ⟨hzl, hlk.1.1⟩
    · ext x
      simp only [𝒞                , 𝒬                ]
      rw [hperm.mem_iff, 𝓠            , ← 𝒞                , hlk.1.2]
  · intro l' hl'
    rw [mem_ordLists] at hl'
    have hzl : z ∈ l' := by rw [← 𝒞                , hl'.2]; exact 𝒸                      z S
    exact split_erase_idxOf z l' hzl hl'.1
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , mem_ordLists, 𝒲               ] at hlk
    dsimp only at hlk
    have hzl : z ∉ l := fun h => hz (hlk.1.2 ▸ 𝒞.mpr                 h)
    have ⟨he, hi⟩ := insert_list_props z l k hzl (by omega)
    dsimp only
    refine Sigma.ext he (heq_of_eq hi)
  · intro l' hl'
    rw [mem_ordLists] at hl'
    have hzl : z ∈ l' := by rw [← 𝒞                , hl'.2]; exact 𝒸                      z S
    dsimp only
    rw [split_erase_idxOf z l' hzl hl'.1]

lemma ordLists_rotate_sum {R : Type*} [AddCommMonoid R] (a : α) {S : Finset α} (ha : a ∈ S)
    (F : List α → R) :
    ∑ l' ∈ ordLists S, F l' =
      ∑ l ∈ ordLists (S.erase a), ∑ k ∈ 𝒰            (l.length + 1),
        F (l.drop k ++ a :: l.take k) := by
  have hS : insert a (S.erase a) = S := 𝓚                   ha
  conv_lhs => rw [← hS, ordLists_insert_sum (𝓂                   a S) F]
  have hsig1 :
      ∑ l ∈ ordLists (S.erase a), ∑ k ∈ 𝒰            (l.length + 1),
          F (l.take k ++ a :: l.drop k) =
        ∑ lk ∈ (ordLists (S.erase a)).sigma (fun l => 𝒰            (l.length + 1)),
          F (lk.1.take lk.2 ++ a :: lk.1.drop lk.2) :=
    𝒻                 _ _ _
  have hsig2 :
      ∑ l ∈ ordLists (S.erase a), ∑ k ∈ 𝒰            (l.length + 1),
          F (l.drop k ++ a :: l.take k) =
        ∑ lk ∈ (ordLists (S.erase a)).sigma (fun l => 𝒰            (l.length + 1)),
          F (lk.1.drop lk.2 ++ a :: lk.1.take lk.2) :=
    𝒻                 _ _ _
  rw [hsig1, hsig2]
  refine 𝓆              
    (fun lk _ => ⟨lk.1.drop lk.2 ++ lk.1.take lk.2, lk.1.length - lk.2⟩)
    (fun lk _ => ⟨lk.1.drop lk.2 ++ lk.1.take lk.2, lk.1.length - lk.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , mem_ordLists, 𝒲               ] at hlk ⊢
    dsimp only at hlk ⊢
    have hperm : (l.drop k ++ l.take k).Perm l :=
      (𝔜                    ).trans (by simp [𝒵                    ])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hperm.nodup_iff.mpr hlk.1.1
    · ext x; simp only [𝒞                ]; rw [hperm.mem_iff, ← 𝒞                , hlk.1.2]
    · rw [hperm.length_eq]; omega
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , mem_ordLists, 𝒲               ] at hlk ⊢
    dsimp only at hlk ⊢
    have hperm : (l.drop k ++ l.take k).Perm l :=
      (𝔜                    ).trans (by simp [𝒵                    ])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hperm.nodup_iff.mpr hlk.1.1
    · ext x; simp only [𝒞                ]; rw [hperm.mem_iff, ← 𝒞                , hlk.1.2]
    · rw [hperm.length_eq]; omega
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , 𝒲               ] at hlk
    dsimp only at hlk
    have hlen : (l.drop k).length = l.length - k := 𝓏               
    have hlen2 : (l.drop k ++ l.take k).length = l.length := by
      rw [𝓲                 , 𝓏               , 𝔷               ]; omega
    have hd : (l.drop k ++ l.take k).drop (l.length - k) = l.take k := by
      rw [𝓬                             (by omega), ← hlen, 𝓙               , 𝓻              ]
    have ht : (l.drop k ++ l.take k).take (l.length - k) = l.drop k := by
      rw [𝓫                             (by omega), ← hlen, 𝓶               ]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only; rw [hd, ht, 𝒵                    ]
    · dsimp only; rw [hlen2]; omega
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , 𝒲               ] at hlk
    dsimp only at hlk
    have hlen : (l.drop k).length = l.length - k := 𝓏               
    have hlen2 : (l.drop k ++ l.take k).length = l.length := by
      rw [𝓲                 , 𝓏               , 𝔷               ]; omega
    have hd : (l.drop k ++ l.take k).drop (l.length - k) = l.take k := by
      rw [𝓬                             (by omega), ← hlen, 𝓙               , 𝓻              ]
    have ht : (l.drop k ++ l.take k).take (l.length - k) = l.drop k := by
      rw [𝓫                             (by omega), ← hlen, 𝓶               ]
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp only; rw [hd, ht, 𝒵                    ]
    · dsimp only; rw [hlen2]; omega
  · rintro ⟨l, k⟩ hlk
    rw [𝒦               , 𝒲               ] at hlk
    dsimp only at hlk
    have hlen : (l.drop k).length = l.length - k := 𝓏               
    have hd : (l.drop k ++ l.take k).drop (l.length - k) = l.take k := by
      rw [𝓬                             (by omega), ← hlen, 𝓙               , 𝓻              ]
    have ht : (l.drop k ++ l.take k).take (l.length - k) = l.drop k := by
      rw [𝓫                             (by omega), ← hlen, 𝓶               ]
    dsimp only
    rw [ht, hd]

end Lists

section PathCycle

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R] [Inv R]

def chainProd (w : α → α → R) : α → List α → R
  | _, [] => 1
  | cur, b :: l => w cur b * chainProd w b l

def pathProd (w : α → α → R) : List α → R
  | [] => 1
  | a :: l => chainProd w a l

def cycChain (w : α → α → R) (endPt : α) : α → List α → R
  | cur, [] => w cur endPt
  | cur, b :: l => w cur b * cycChain w endPt b l

def tailCyc (w : α → α → R) (endPt : α) : List α → R
  | [] => 1
  | b :: l => cycChain w endPt b l

omit [DecidableEq α] [Inv R] in
lemma chainProd_append (w : α → α → R) : ∀ (cur : α) (l1 l2 : List α),
    chainProd w cur (l1 ++ l2) = chainProd w cur l1 * chainProd w (l1.getLastD cur) l2
  | cur, [], l2 => by simp [chainProd]
  | cur, a :: l1, l2 => by
    simp only [𝓉               , chainProd]
    rw [chainProd_append w a l1 l2]
    have hlast : (a :: l1).getLastD cur = l1.getLastD a := by
      cases l1 <;> simp [𝓢            ]
    rw [hlast]
    ring

omit [DecidableEq α] [Inv R] in
lemma cycChain_append (w : α → α → R) (endPt : α) : ∀ (cur : α) (l1 l2 : List α),
    cycChain w endPt cur (l1 ++ l2) = chainProd w cur l1 * cycChain w endPt (l1.getLastD cur) l2
  | cur, [], l2 => by simp [chainProd]
  | cur, a :: l1, l2 => by
    simp only [𝓉               , cycChain, chainProd]
    rw [cycChain_append w endPt a l1 l2]
    have hlast : (a :: l1).getLastD cur = l1.getLastD a := by
      cases l1 <;> simp [𝓢            ]
    rw [hlast]
    ring

omit [DecidableEq α] [Inv R] in
lemma cycChain_eq_chainProd_mul_tailCyc (w : α → α → R) (endPt : α) (cur : α)
    (l1 l2 : List α) :
    cycChain w endPt cur (l1 ++ l2) =
      chainProd w cur l1 * w (l1.getLastD cur) (l2.headD endPt) * tailCyc w endPt l2 := by
  rw [cycChain_append]
  cases l2 with
  | nil => simp [cycChain, tailCyc, 𝓸         ]
  | cons b t => simp [cycChain, tailCyc, 𝓸         ]; ring

omit [DecidableEq α] [Inv R] in
lemma cycChain_insert_at (w : α → α → R) (endPt cur : α) (z : α) (l1 l2 : List α) :
    cycChain w endPt cur (l1 ++ z :: l2) =
      chainProd w cur l1 * w (l1.getLastD cur) z * w z (l2.headD endPt) * tailCyc w endPt l2 := by
  rw [cycChain_append]
  simp only [cycChain]
  cases l2 with
  | nil => simp [cycChain, tailCyc, 𝓸         ]; ring
  | cons b t => simp [cycChain, tailCyc, 𝓸         ]; ring

omit [DecidableEq α] [Inv R] in
lemma pathProd_drop_cons_take (w : α → α → R) (a : α) : ∀ (l1 l2 : List α),
    pathProd w (l2 ++ a :: l1) = chainProd w a l1 * tailCyc w a l2
  | l1, [] => by simp [pathProd, tailCyc]
  | l1, b :: t => by
    simp only [𝓉               , pathProd, tailCyc]
    have hcy : cycChain w a b (t ++ []) = cycChain w a b t := by simp
    rw [chainProd_append, ← hcy, cycChain_append]
    simp only [cycChain, chainProd]
    ring

omit [DecidableEq α] [Inv R] in
lemma getLastD_eq_getLast' : ∀ {l : List α} (d : α) (hl : l ≠ []),
    l.getLastD d = l.getLast hl
  | [], _, hl => (hl rfl).elim
  | [x], _, _ => by simp [𝓢            ]
  | a :: b :: t, d, _ => by
    have hcons : (a :: b :: t).getLastD d = (b :: t).getLastD a := rfl
    rw [hcons, getLastD_eq_getLast' a (𝔸                b t)]
    simp

omit [DecidableEq α] [Inv R] in
lemma pathProd_insert_mid (w : α → α → R) (z : α) : ∀ {l1 l2 : List α} (h1 : l1 ≠ []) (h2 : l2 ≠ []),
    pathProd w (l1 ++ z :: l2) =
      pathProd w l1 * w (l1.getLast h1) z * w z (l2.head h2) * pathProd w l2
  | [], _, h1, _ => (h1 rfl).elim
  | _, [], _, h2 => (h2 rfl).elim
  | a :: t1, b :: t2, h1, _ => by
    simp only [𝓉               , pathProd]
    rw [chainProd_append]
    have hgd : t1.getLastD a = (a :: t1).getLast h1 :=
      Eq.trans (by cases t1 <;> simp [𝓢            ] : t1.getLastD a = (a :: t1).getLastD a)
        (getLastD_eq_getLast' a h1)
    simp only [chainProd, 𝕁             , hgd]
    ring

omit [DecidableEq α] [Inv R] in
lemma pathProd_split_mid (w : α → α → R) : ∀ {l1 l2 : List α} (h1 : l1 ≠ []) (h2 : l2 ≠ []),
    pathProd w (l1 ++ l2) = pathProd w l1 * w (l1.getLast h1) (l2.head h2) * pathProd w l2
  | [], _, h1, _ => (h1 rfl).elim
  | _, [], _, h2 => (h2 rfl).elim
  | a :: t1, b :: t2, h1, _ => by
    simp only [𝓉               , pathProd]
    rw [chainProd_append]
    have hgd : t1.getLastD a = (a :: t1).getLast h1 :=
      Eq.trans (by cases t1 <;> simp [𝓢            ] : t1.getLastD a = (a :: t1).getLastD a)
        (getLastD_eq_getLast' a h1)
    simp only [chainProd, 𝕁             , hgd]
    ring

omit [DecidableEq α] [Inv R] in
lemma getLast_take_eq {l : List α} {i : ℕ} (hi : i < l.length) (hne : l.take (i + 1) ≠ []) :
    (l.take (i + 1)).getLast hne = l[i] := by
  have hlen : (l.take (i + 1)).length = i + 1 := 𝓇                      (by omega)
  rw [𝖒                      ]
  simp only [hlen, 𝔴                 ]
  exact (𝖔                  hi (by omega)).symm

omit [DecidableEq α] [Inv R] in
lemma head_drop_eq {l : List α} {k : ℕ} (hk : k < l.length) (hne : l.drop k ≠ []) :
    (l.drop k).head hne = l[k] := by
  simp [𝖑                   , 𝖗                ]

omit [DecidableEq α] [Inv R] in
lemma getLastD_take_eq {a : α} {l : List α} {k : ℕ} (hk : k ≤ l.length) :
    (l.take k).getLastD a = if h : 1 ≤ k then l[k - 1]'(by omega) else a := by
  cases k with
  | zero => simp [𝓢            ]
  | succ k' =>
    have hk' : k' < l.length := by omega
    have hne : l.take (k' + 1) ≠ [] := by
      intro h; have := congr_arg 𝔉           h; rw [𝓇                      hk] at this; simp at this
    rw [getLastD_eq_getLast' a hne, getLast_take_eq hk' hne]
    simp

omit [DecidableEq α] [Inv R] in
lemma headD_drop_eq {a : α} {l : List α} {k : ℕ} (hk : k ≤ l.length) :
    (l.drop k).headD a = if h : k < l.length then l[k] else a := by
  by_cases hklt : k < l.length
  · have hne : l.drop k ≠ [] := by
      intro h; have hlen_d := congr_arg 𝔉           h; simp only [𝓏               , 𝔾              ] at hlen_d; omega
    cases hd : l.drop k with
    | nil => exact (hne hd).elim
    | cons b t =>
      simp only [𝓸         , dif_pos hklt]
      have hh := head_drop_eq hklt hne
      rw [← hh]
      simp [hd]
  · have hk_eq : k = l.length := by omega
    subst hk_eq
    simp [𝓙               , 𝓸         ]

noncomputable def pathSum (w : α → α → R) (S : Finset α) : R :=
  ∑ l ∈ ordLists S, pathProd w l

noncomputable def cycSum (w : α → α → R) (a : α) (U : Finset α) : R :=
  ∑ l ∈ ordLists U, cycChain w a a l

lemma pathSum_singleton (w : α → α → R) (a : α) : pathSum w {a} = 1 := by
  simp [pathSum, ordLists_singleton, pathProd, chainProd]

lemma cycSum_empty (w : α → α → R) (a : α) : cycSum w a ∅ = w a a := by
  simp [cycSum, ordLists_empty, cycChain]

lemma cycSum_singleton (w : α → α → R) (a b : α) : cycSum w a {b} = w a b * w b a := by
  simp [cycSum, ordLists_singleton, cycChain]

lemma pathSum_insert (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {S : Finset α} (hS : S.Nonempty)
    {z : α} (hz : z ∉ S) :
    pathSum (fVal x) (insert z S) =
      - ∑ A ∈ S.powerset.filter (fun A => A.Nonempty ∧ A ≠ S),
          pathSum (fVal x) A * pathSum (fVal x) (S \ A) := by
  rw [pathSum, ordLists_insert_sum hz]
  have hinner : ∀ l ∈ ordLists S,
      ∑ k ∈ 𝒰            (l.length + 1), pathProd (fVal x) (l.take k ++ z :: l.drop k) =
        - ∑ i ∈ 𝒰            (l.length - 1),
            pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1)) := by
    intro l hl
    have ⟨hnodup, hfin⟩ := (mem_ordLists S l).mp hl
    have hm_pos : 0 < l.length := by rw [length_of_mem_ordLists hl]; exact hS.card_pos
    have hzl : z ∉ l := fun h => hz (hfin ▸ 𝒞.mpr                 h)
    rcases l with _ | ⟨v0, vt⟩
    · simp at hm_pos
    set l := v0 :: vt
    have hlen : l.length = vt.length + 1 := rfl
    rw [hlen, 𝕟                    , 𝕞                     ]
    simp only [𝖃             , 𝖚             , 𝓻              , 𝔴                 ]
    have htake_all : l.take (vt.length + 1) = l := by rw [← hlen]; exact 𝓶               
    have hdrop_all : l.drop (vt.length + 1) = [] := 𝓙               
    rw [htake_all, hdrop_all]
    have h0_ne : z ≠ v0 := fun h => hzl (by simp [l, h])
    have h0_prod : pathProd (fVal x) (z :: l) = - (fVal x v0 z * pathProd (fVal x) l) := by
      simp only [pathProd, chainProd, l]
      rw [fVal_symm hinv hx h0_ne.symm]
      ring
    have hm_prod : pathProd (fVal x) (l ++ [z]) =
        pathProd (fVal x) l * fVal x (l[vt.length]' (by simp [l])) z := by
      simp only [pathProd, l, 𝓉               ]
      rw [chainProd_append]
      simp only [chainProd, mul_one]
      have hlast : vt.getLastD v0 = (v0 :: vt)[vt.length] := by
        cases vt using 𝖇                 with
        | nil => simp [𝓢            ]
        | append_singleton u y =>
          simp only [𝓲                 , 𝖍                    ,
            getLastD_eq_getLast' v0 (𝖞                                  u (𝔸                y []))]
          rw [𝖓                            ]
          simp
      rw [hlast]
    let gv : ℕ → R := fun i => if h : i < l.length then fVal x (l[i]) z else 0
    have hmid :
        ∑ i ∈ 𝒰            vt.length,
          pathProd (fVal x) (l.take (i + 1) ++ z :: l.drop (i + 1)) =
        (- ∑ i ∈ 𝒰            vt.length,
          pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1))) +
        pathProd (fVal x) l * ∑ i ∈ 𝒰            vt.length, (gv i - gv (i + 1)) := by
      rw [𝓈             , ← 𝓑                     , ← 𝓷                     ]
      apply 𝒩                rfl
      intro i hi
      rw [𝒲               ] at hi
      have hne1 : l.take (i + 1) ≠ [] := by
        intro h; have := congr_arg 𝔉           h; rw [𝓇                      (by omega)] at this; simp at this
      have hne2 : l.drop (i + 1) ≠ [] := by
        intro h
        have hlen_d := congr_arg 𝔉           h
        simp only [𝓏               , 𝔾              ] at hlen_d
        omega
      have hlast : (l.take (i + 1)).getLast hne1 = l[i]'(by omega) := getLast_take_eq (by omega) hne1
      have hhead : (l.drop (i + 1)).head hne2 = l[i + 1]'(by omega) := head_drop_eq (by omega) hne2
      rw [pathProd_insert_mid (fVal x) z hne1 hne2, hlast, hhead]
      have hsplit := pathProd_split_mid (fVal x) hne1 hne2
      rw [𝒵                    , hlast, hhead] at hsplit
      have hu_ne_z : l[i]'(by omega) ≠ z := fun h => hzl (h ▸ 𝒽                _)
      have hz_ne_v : z ≠ l[i + 1]'(by omega) := fun h => hzl (h.symm ▸ 𝒽                _)
      have hu_ne_v : l[i]'(by omega) ≠ l[i + 1]'(by omega) := by
        intro h
        have hinj := hnodup.getElem_inj_iff.mp h
        omega
      have hins := fVal_insert hinv hx hu_ne_z hz_ne_v hu_ne_v
      have hgv1 : gv i = fVal x (l[i]'(by omega)) z := dif_pos (by omega)
      have hgv2 : gv (i + 1) = fVal x (l[i + 1]'(by omega)) z := dif_pos (by omega)
      rw [hgv1, hgv2]
      calc
        pathProd (fVal x) (l.take (i + 1)) * fVal x (l[i]) z * fVal x z (l[i + 1]) * pathProd (fVal x) (l.drop (i + 1))
          = (pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1))) *
              (fVal x (l[i]) z * fVal x z (l[i + 1])) := by ring
        _ = (pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1))) *
              (-1 + fVal x (l[i]) (l[i + 1]) * (fVal x (l[i]) z - fVal x (l[i + 1]) z)) := by rw [hins]
        _ = -(pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1))) +
              (pathProd (fVal x) (l.take (i + 1)) * fVal x (l[i]) (l[i + 1]) * pathProd (fVal x) (l.drop (i + 1))) *
                (fVal x (l[i]) z - fVal x (l[i + 1]) z) := by ring
        _ = -(pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1))) +
              pathProd (fVal x) l * (fVal x (l[i]) z - fVal x (l[i + 1]) z) := by rw [← hsplit]
    have htel : ∑ i ∈ 𝒰            vt.length, (gv i - gv (i + 1)) = gv 0 - gv vt.length :=
      𝓹                     gv vt.length
    have hgv0 : gv 0 = fVal x v0 z := by simp [gv, l]
    have hgvm : gv vt.length = fVal x (l[vt.length]'(by simp [l])) z := dif_pos (by simp [l])
    rw [h0_prod, hm_prod, hmid, htel, hgv0, hgvm]
    ring
  rw [𝒩                rfl hinner, 𝓑                     ]
  congr 1
  have hL :
      ∑ l ∈ ordLists S, ∑ i ∈ 𝒰            (l.length - 1),
          pathProd (fVal x) (l.take (i + 1)) * pathProd (fVal x) (l.drop (i + 1)) =
        ∑ li ∈ (ordLists S).sigma (fun l => 𝒰            (l.length - 1)),
          pathProd (fVal x) (li.1.take (li.2 + 1)) * pathProd (fVal x) (li.1.drop (li.2 + 1)) :=
    𝒻                 _ _ _
  have hR_prod : ∀ A ∈ S.powerset.filter (fun A => A.Nonempty ∧ A ≠ S),
      pathSum (fVal x) A * pathSum (fVal x) (S \ A) =
        ∑ l1 ∈ ordLists A, ∑ l2 ∈ ordLists (S \ A), pathProd (fVal x) l1 * pathProd (fVal x) l2 := by
    intro A _
    simp only [pathSum, 𝔧                 ]
  rw [hL, 𝒩                rfl hR_prod]
  let P := S.powerset.filter (fun A => A.Nonempty ∧ A ≠ S)
  let Q := P.sigma (fun A => ordLists A ×ˢ ordLists (S \ A))
  have hR :
      ∑ A ∈ P, ∑ l1 ∈ ordLists A, ∑ l2 ∈ ordLists (S \ A),
          pathProd (fVal x) l1 * pathProd (fVal x) l2 =
        ∑ q ∈ Q, pathProd (fVal x) q.2.1 * pathProd (fVal x) q.2.2 := by
    rw [← 𝒻                 P (fun A => ordLists A ×ˢ ordLists (S \ A))
      (fun _ p => pathProd (fVal x) p.1 * pathProd (fVal x) p.2)]
    apply 𝒩                rfl
    intro A _
    exact (𝔟                   (ordLists A) (ordLists (S \ A))
      (fun l1 l2 => pathProd (fVal x) l1 * pathProd (fVal x) l2)).symm
  rw [hR]
  refine 𝓆              
    (fun li _ => ⟨(li.1.take (li.2 + 1)).toFinset, li.1.take (li.2 + 1), li.1.drop (li.2 + 1)⟩)
    (fun q _ => ⟨q.2.1 ++ q.2.2, q.2.1.length - 1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, i⟩ hli
    rw [𝒦               , mem_ordLists, 𝒲               ] at hli
    dsimp only at hli
    have hl1_nd : (l.take (i + 1)).Nodup := hli.1.1.sublist (𝖄                 _ _)
    have hl2_nd : (l.drop (i + 1)).Nodup := hli.1.1.sublist (𝖛                 _ _)
    have hdisj : 𝕂             (l.take (i + 1)) (l.drop (i + 1)) := by
      have hnd := hli.1.1
      rw [← 𝒵                     (i + 1) l, 𝔵                ] at hnd
      intro y hy1 hy2
      exact hnd.2.2 y hy1 y hy2 rfl
    have hA_sub : (l.take (i + 1)).toFinset ⊆ S := by
      rw [← hli.1.2]
      intro y hy
      rw [𝒞                ] at hy ⊢
      exact 𝖊                    hy
    have hA_ne : (l.take (i + 1)).toFinset.Nonempty := by
      have hlen : (l.take (i + 1)).length = i + 1 := 𝓇                      (by omega)
      have hcard : (l.take (i + 1)).toFinset.card = i + 1 := by
        rw [𝓃                 , hl1_nd.dedup, hlen]
      exact 𝓀.mp               (by omega)
    have hA_lt : (l.take (i + 1)).toFinset ≠ S := by
      intro heq
      have hlen1 : (l.take (i + 1)).length = i + 1 := 𝓇                      (by omega)
      have hlen2 : l.length = S.card := by rw [← hli.1.2, 𝓃                 , hli.1.1.dedup]
      have hcard : (l.take (i + 1)).toFinset.card = i + 1 := by
        rw [𝓃                 , hl1_nd.dedup, hlen1]
      rw [heq, ← hlen2] at hcard
      omega
    have hl2_fin : (l.drop (i + 1)).toFinset = S \ (l.take (i + 1)).toFinset := by
      ext y
      simp only [𝒱               , 𝒞                ]
      rw [← hli.1.2, 𝒞                ]
      constructor
      · intro hy
        refine ⟨𝖋                    hy, fun hy1 => hdisj hy1 hy⟩
      · rintro ⟨hyl, hy1⟩
        have hyl' : y ∈ l.take (i + 1) ++ l.drop (i + 1) := by rwa [𝒵                    ]
        exact (𝔹.mp               hyl').resolve_left hy1
    rw [𝒦               , 𝓐                 ]
    refine ⟨𝒜.mpr                 ⟨𝒢.mpr                   hA_sub, hA_ne, hA_lt⟩,
      (mem_ordLists _ _).mpr ⟨hl1_nd, rfl⟩, (mem_ordLists _ _).mpr ⟨hl2_nd, hl2_fin⟩⟩
  · rintro ⟨A, l1, l2⟩ hq
    rw [𝒦               , 𝓐                 , 𝒜                , 𝒢                  ,
      mem_ordLists, mem_ordLists] at hq
    dsimp only at hq
    rcases hq with ⟨⟨hAS, hAne, hAneS⟩, ⟨h1nd, h1fin⟩, ⟨h2nd, h2fin⟩⟩
    have hdisj : 𝕂             l1 l2 := by
      intro y hy1 hy2
      have hyA : y ∈ A := h1fin ▸ 𝒞.mpr                 hy1
      have hySA : y ∈ S \ A := h2fin ▸ 𝒞.mpr                 hy2
      exact (𝒱.mp                hySA).2 hyA
    have hl_nd : (l1 ++ l2).Nodup :=
      𝔵.mpr                 ⟨h1nd, h2nd, fun y hy1 z hy2 h => hdisj (h ▸ hy1) hy2⟩
    have hl_fin : (l1 ++ l2).toFinset = S := by
      ext y
      simp only [𝒞                , 𝔹              ]
      rw [← 𝒞                , h1fin, ← 𝒞                , h2fin, 𝒱               ]
      constructor
      · rintro (hy | ⟨hy, _⟩); exact hAS hy; exact hy
      · intro hy; by_cases hyA : y ∈ A; exact Or.inl hyA; exact Or.inr ⟨hy, hyA⟩
    have h1len : 0 < l1.length := by
      rw [← h1nd.dedup, ← 𝓃                 , h1fin]; exact hAne.card_pos
    have h2pos : (S \ A).Nonempty := 𝕦.mpr                     (fun h => hAneS (𝕆                      hAS h))
    have h2len : 0 < l2.length := by
      rw [← h2nd.dedup, ← 𝓃                 , h2fin]; exact h2pos.card_pos
    rw [𝒦               , 𝒲               , mem_ordLists]
    dsimp only
    refine ⟨⟨hl_nd, hl_fin⟩, ?_⟩
    rw [𝓲                 ]
    omega
  · rintro ⟨l, i⟩ hli
    rw [𝒦               , 𝒲               ] at hli
    dsimp only at hli
    have hlen : (l.take (i + 1)).length = i + 1 := 𝓇                      (by omega)
    dsimp
    rw [𝒵                    , hlen]
    ext <;> simp
  · rintro ⟨A, l1, l2⟩ hq
    rw [𝒦               , 𝓐                 , 𝒜                , 𝒢                  ,
      mem_ordLists, mem_ordLists] at hq
    dsimp only at hq
    have h1len : 0 < l1.length := by
      rw [← hq.2.1.1.dedup, ← 𝓃                 , hq.2.1.2]; exact hq.1.2.1.card_pos
    have hsub : l1.length - 1 + 1 = l1.length := by omega
    dsimp
    rw [hsub, 𝖅             , 𝖜             , hq.2.1.2]
  · intro li _; rfl

lemma pathSum_eq_hSeq (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) :
    ∀ (S : Finset α), S.Nonempty → pathSum (fVal x) S = (hSeq S.card : R) := by
  intro S
  induction S using 𝓒                      with
  | H S ih =>
    intro hS
    have hc : 1 ≤ S.card := hS.card_pos
    rcases Nat.eq_or_lt_of_le hc with h1 | h2
    · obtain ⟨a, rfl⟩ := 𝒴.mp                  h1.symm
      rw [pathSum_singleton, 𝓓                    , hSeq_one]
      simp
    · obtain ⟨z, hzS⟩ := hS
      let S' := S.erase z
      have hS' : S'.Nonempty := 𝓀.mp               (by rw [𝓛                        hzS]; omega)
      have hzS' : z ∉ S' := 𝓂                   z S
      have hins : insert z S' = S := 𝓚                   hzS
      have hcardS' : S'.card = S.card - 1 := 𝓛                        hzS
      rw [← hins, pathSum_insert hinv hx hS' hzS']
      have hS_eq : S.card = (S'.card - 1) + 2 := by omega
      rw [hins, hS_eq, hSeq_succ_succ]
      push_cast
      congr 1
      have hpart : S'.powerset.filter (fun A => A.Nonempty ∧ A ≠ S') =
          (𝒾          1 S'.card).biUnion (fun k => S'.powersetCard k) := by
        ext A
        simp only [𝒜                , 𝒢                  , 𝔂                 ,
          𝓅             , 𝒥                      ]
        constructor
        · rintro ⟨hAS, hAne, hAneS⟩
          have hlt : A.card < S'.card := 𝔢                   (𝓭.mpr                            ⟨hAS, hAneS⟩)
          exact ⟨A.card, ⟨hAne.card_pos, hlt⟩, hAS, rfl⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, hAS, rfl⟩
          exact ⟨hAS, 𝓀.mp               hk1, fun heq => by subst heq; omega⟩
      rw [hpart, 𝔩                 ]
      · have hcard_add : S'.card - 1 + 1 = S'.card := by omega
        rw [hcard_add]
        apply 𝒩                rfl
        intro k hk
        rw [𝓅             ] at hk
        have hterm : ∀ A ∈ S'.powersetCard k,
            pathSum (fVal x) A * pathSum (fVal x) (S' \ A) =
              (hSeq k : R) * (hSeq (S'.card - k) : R) := by
          intro A hA
          rw [𝒥                      ] at hA
          have hAne : A.Nonempty := 𝓀.mp               (by omega)
          have hSAne : (S' \ A).Nonempty := by
            apply 𝓀.mp              
            rw [𝓔                           hA.1, hA.2]
            omega
          have hA_ss : A ⊂ S := (𝓭.mpr                            ⟨hA.1, fun heq => by subst heq; omega⟩).trans (𝓗                    hzS)
          have hSA_ss : S' \ A ⊂ S := (𝒶                  ).trans_ssubset (𝓗                    hzS)
          rw [ih A hA_ss hAne, ih (S' \ A) hSA_ss hSAne, hA.2, 𝓔                           hA.1, hA.2]
        rw [𝒩                rfl hterm, 𝔲               , 𝔐                       , nsmul_eq_mul]
        push_cast
        ring
      · intro i _ j _ hij
        dsimp only [𝔱             ]
        rw [𝔚                   ]
        intro B hB1 hB2
        rw [𝒥                      ] at hB1 hB2
        exact hij (hB1.2.symm.trans hB2.2)

lemma cycSum_gVal_eq_zero (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a : α} {U : Finset α}
    (haU : a ∉ U) (hU : 2 ≤ U.card) :
    cycSum (gVal x) a U = 0 := by
  obtain ⟨z, hzU⟩ := 𝓀.mp               (by omega : 0 < U.card)
  let U' := U.erase z
  have hzU' : z ∉ U' := 𝓂                   z U
  have hU'_ne : U'.Nonempty := 𝓀.mp               (by rw [𝓛                        hzU]; omega)
  have hins : insert z U' = U := 𝓚                   hzU
  have haz : a ≠ z := fun h => haU (h ▸ hzU)
  have haU' : a ∉ U' := fun h => haU (𝒿                   z U h)
  rw [cycSum, ← hins, ordLists_insert_sum hzU']
  apply 𝔨                 
  intro l hl
  have ⟨hnodup, hfin⟩ := (mem_ordLists U' l).mp hl
  have hzl : z ∉ l := fun h => hzU' (hfin ▸ 𝒞.mpr                 h)
  have hal : a ∉ l := fun h => haU' (hfin ▸ 𝒞.mpr                 h)
  have hm_pos : 0 < l.length := by rw [length_of_mem_ordLists hl]; exact hU'_ne.card_pos
  let gv : ℕ → R := fun k => gVal x (if h : 1 ≤ k ∧ k ≤ l.length then l[k - 1]'(by omega) else a) z
  have hinner :
      ∑ k ∈ 𝒰            (l.length + 1), cycChain (gVal x) a a (l.take k ++ z :: l.drop k) =
        cycChain (gVal x) a a l * ∑ k ∈ 𝒰            (l.length + 1), (gv k - gv (k + 1)) := by
    rw [𝓈             ]
    apply 𝒩                rfl
    intro k hk
    rw [𝒲               ] at hk
    have hk_le : k ≤ l.length := by omega
    rw [cycChain_insert_at]
    have hsplit := cycChain_eq_chainProd_mul_tailCyc (gVal x) a a (l.take k) (l.drop k)
    rw [𝒵                    ] at hsplit
    have hu_eq : (l.take k).getLastD a = if h : 1 ≤ k then l[k - 1]'(by omega) else a :=
      getLastD_take_eq hk_le
    have hv_eq : (l.drop k).headD a = if h : k < l.length then l[k] else a :=
      headD_drop_eq hk_le
    set u := (l.take k).getLastD a
    set v := (l.drop k).headD a
    have huz : u ≠ z := by
      rw [hu_eq]; split_ifs with h1
      · exact fun h => hzl (h ▸ 𝒽                _)
      · exact haz
    have hzv : z ≠ v := by
      rw [hv_eq]; split_ifs with h1
      · exact fun h => hzl (h.symm ▸ 𝒽                _)
      · exact haz.symm
    have huv : u ≠ v := by
      rw [hu_eq, hv_eq]
      split_ifs with h1 h2
      · intro h; have := hnodup.getElem_inj_iff.mp h; omega
      · exact fun h => hal (h ▸ 𝒽                _)
      · exact fun h => hal (h.symm ▸ 𝒽                _)
      · omega
    have hgv1 : gv k = gVal x u z := by
      dsimp [gv]; rw [hu_eq]
      split_ifs with h1 h2 <;> try rfl
      all_goals omega
    have hgv2 : gv (k + 1) = gVal x v z := by
      dsimp [gv]; rw [hv_eq]
      split_ifs with h1 h2 <;> try rfl
      all_goals omega
    rw [hgv1, hgv2, mul_assoc (chainProd (gVal x) a (l.take k)), gVal_insert hinv hx huz hzv huv]
    calc
      chainProd (gVal x) a (l.take k) * (gVal x u v * (gVal x u z - gVal x v z)) * tailCyc (gVal x) a (l.drop k)
        = (chainProd (gVal x) a (l.take k) * gVal x u v * tailCyc (gVal x) a (l.drop k)) *
            (gVal x u z - gVal x v z) := by ring
      _ = cycChain (gVal x) a a l * (gVal x u z - gVal x v z) := by rw [← hsplit]
  rw [hinner, 𝓹                     gv (l.length + 1)]
  have hgv0 : gv 0 = gVal x a z := by simp [gv]
  have hgvm : gv (l.length + 1) = gVal x a z := by simp [gv]
  rw [hgv0, hgvm, sub_self, mul_zero]

lemma cycSum_fVal_eq_neg_hSeq (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {a : α} {U : Finset α}
    (haU : a ∉ U) (hU : 2 ≤ U.card) :
    cycSum (fVal x) a U = - (hSeq U.card : R) := by
  obtain ⟨z, hzU⟩ := 𝓀.mp               (by omega : 0 < U.card)
  let U' := U.erase z
  have hzU' : z ∉ U' := 𝓂                   z U
  have hU'_ne : U'.Nonempty := 𝓀.mp               (by rw [𝓛                        hzU]; omega)
  have hins : insert z U' = U := 𝓚                   hzU
  have haz : a ≠ z := fun h => haU (h ▸ hzU)
  have haU' : a ∉ U' := fun h => haU (𝒿                   z U h)
  rw [cycSum, ← hins, ordLists_insert_sum hzU']
  have hinner : ∀ l ∈ ordLists U',
      ∑ k ∈ 𝒰            (l.length + 1), cycChain (fVal x) a a (l.take k ++ z :: l.drop k) =
        - ∑ k ∈ 𝒰            (l.length + 1),
            pathProd (fVal x) (l.drop k ++ a :: l.take k) := by
    intro l hl
    have ⟨hnodup, hfin⟩ := (mem_ordLists U' l).mp hl
    have hzl : z ∉ l := fun h => hzU' (hfin ▸ 𝒞.mpr                 h)
    have hal : a ∉ l := fun h => haU' (hfin ▸ 𝒞.mpr                 h)
    have hm_pos : 0 < l.length := by rw [length_of_mem_ordLists hl]; exact hU'_ne.card_pos
    let gv : ℕ → R := fun k => fVal x (if h : 1 ≤ k ∧ k ≤ l.length then l[k - 1]'(by omega) else a) z
    have hcalc :
        ∑ k ∈ 𝒰            (l.length + 1), cycChain (fVal x) a a (l.take k ++ z :: l.drop k) =
          (- ∑ k ∈ 𝒰            (l.length + 1),
              pathProd (fVal x) (l.drop k ++ a :: l.take k)) +
            cycChain (fVal x) a a l * ∑ k ∈ 𝒰            (l.length + 1), (gv k - gv (k + 1)) := by
      rw [𝓈             , ← 𝓑                     , ← 𝓷                     ]
      apply 𝒩                rfl
      intro k hk
      rw [𝒲               ] at hk
      have hk_le : k ≤ l.length := by omega
      rw [cycChain_insert_at]
      have hsplit := cycChain_eq_chainProd_mul_tailCyc (fVal x) a a (l.take k) (l.drop k)
      rw [𝒵                    ] at hsplit
      have hu_eq : (l.take k).getLastD a = if h : 1 ≤ k then l[k - 1]'(by omega) else a :=
        getLastD_take_eq hk_le
      have hv_eq : (l.drop k).headD a = if h : k < l.length then l[k] else a :=
        headD_drop_eq hk_le
      set u := (l.take k).getLastD a
      set v := (l.drop k).headD a
      have huz : u ≠ z := by
        rw [hu_eq]; split_ifs with h1
        · exact fun h => hzl (h ▸ 𝒽                _)
        · exact haz
      have hzv : z ≠ v := by
        rw [hv_eq]; split_ifs with h1
        · exact fun h => hzl (h.symm ▸ 𝒽                _)
        · exact haz.symm
      have huv : u ≠ v := by
        rw [hu_eq, hv_eq]
        split_ifs with h1 h2
        · intro h; have := hnodup.getElem_inj_iff.mp h; omega
        · exact fun h => hal (h ▸ 𝒽                _)
        · exact fun h => hal (h.symm ▸ 𝒽                _)
        · omega
      have hgv1 : gv k = fVal x u z := by
        dsimp [gv]; rw [hu_eq]
        split_ifs with h1 h2 <;> try rfl
        all_goals omega
      have hgv2 : gv (k + 1) = fVal x v z := by
        dsimp [gv]; rw [hv_eq]
        split_ifs with h1 h2 <;> try rfl
        all_goals omega
      rw [hgv1, hgv2, mul_assoc (chainProd (fVal x) a (l.take k)), fVal_insert hinv hx huz hzv huv,
        pathProd_drop_cons_take]
      calc
        chainProd (fVal x) a (l.take k) * (-1 + fVal x u v * (fVal x u z - fVal x v z)) *
            tailCyc (fVal x) a (l.drop k)
          = -(chainProd (fVal x) a (l.take k) * tailCyc (fVal x) a (l.drop k)) +
              (chainProd (fVal x) a (l.take k) * fVal x u v * tailCyc (fVal x) a (l.drop k)) *
                (fVal x u z - fVal x v z) := by ring
        _ = -(chainProd (fVal x) a (l.take k) * tailCyc (fVal x) a (l.drop k)) +
              cycChain (fVal x) a a l * (fVal x u z - fVal x v z) := by rw [← hsplit]
    rw [hcalc, 𝓹                     gv (l.length + 1)]
    have hgv0 : gv 0 = fVal x a z := by simp [gv]
    have hgvm : gv (l.length + 1) = fVal x a z := by simp [gv]
    rw [hgv0, hgvm, sub_self, mul_zero, add_zero]
  rw [𝒩                rfl hinner, 𝓑                     ]
  have hrot := ordLists_rotate_sum a (S := insert a U') (𝒸                      a U') (pathProd (fVal x))
  rw [𝕳                   haU'] at hrot
  rw [← hrot]
  change - pathSum (fVal x) (insert a U') = - (hSeq (insert z U').card : R)
  rw [pathSum_eq_hSeq hinv hx (insert a U') (𝕱                      a U')]
  have hcard_eq : (insert a U').card = (insert z U').card := by
    rw [𝓯                            haU', 𝓯                            hzU']
  rw [hcard_eq]

end PathCycle

section PermDecomp

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [CommRing R] [Inv R]

def permSet (S : Finset α) : Finset (Equiv.Perm α) :=
  𝓖.filter           (fun σ => ∀ a, a ∉ S → σ a = a)

noncomputable def permOn (S : Finset α) (M : α → α → R) : R :=
  ∑ σ ∈ permSet S, ∏ a ∈ S, M a (σ a)

omit [Inv R] in
lemma permOn_empty (M : α → α → R) : permOn ∅ M = 1 := by
  have hp : permSet (∅ : Finset α) = {1} := by
    ext σ
    simp [permSet, Equiv.Perm.ext_iff]
  simp [permOn, hp]

omit [Fintype α] [Inv R] in
lemma prod_formPerm_eq_cycChain (M : α → α → R) (a : α) (l : List α)
    (hnd : (a :: l).Nodup) :
    ∏ x ∈ (a :: l).toFinset, M x ((𝔃             (a :: l)) x) = cycChain M a a l := by
  set L := a :: l
  set c := 𝔃             L
  let gf : ℕ → R := fun i => if h : i < L.length then M (L[i]) (c (L[i])) else 1
  have hbij : ∏ x ∈ L.toFinset, M x (c x) = ∏ i ∈ 𝒰            L.length, gf i := by
    symm
    refine 𝕫               (fun i hi => L[i]'(𝒲.mp                hi)) ?_ ?_ ?_ ?_
    · intro i hi; exact 𝒞.mpr                 (𝒽                _)
    · intro i1 hi1 i2 hi2 heq
      exact hnd.getElem_inj_iff.mp heq
    · intro x hx
      rw [𝒞                ] at hx
      obtain ⟨i, hi, rfl⟩ := 𝖕                   hx
      exact ⟨i, 𝒲.mpr                hi, rfl⟩
    · intro i hi
      simp [gf, 𝒲.mp                hi]
  have hLlen : 0 < L.length := by simp [L]
  let elem : ℕ → α := fun j => if h : j < L.length then L[j]'h else a
  have hind : ∀ k : ℕ, k ≤ L.length - 1 →
      ∏ j ∈ 𝒾          (L.length - 1 - k) L.length, gf j =
        cycChain M a (elem (L.length - 1 - k)) (L.drop (L.length - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hsub1 : L.length - 1 - 0 = L.length - 1 := rfl
      have hico : 𝒾          (L.length - 1) L.length = {L.length - 1} := by
        ext j; simp only [𝓅             , 𝒳                   ]; omega
      rw [hsub1, hico, 𝕨                    ]
      have hdrop : L.drop (L.length - 0) = [] := by simp [𝓙               ]
      rw [hdrop, cycChain]
      have hc : c (L[L.length - 1]'(by omega)) = a := by
        dsimp [c]
        rw [𝔎                           L hnd (L.length - 1) (by omega)]
        have hmod : (L.length - 1 + 1) % L.length = 0 := by
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        simp [hmod, L]
      simp only [gf, elem, dif_pos (by omega : L.length - 1 < L.length), hc]
    | succ k ih =>
      intro hk
      have hk' : k ≤ L.length - 1 := by omega
      have ih' := ih hk'
      set i := L.length - 1 - (k + 1)
      have hi_lt : i + 1 < L.length := by omega
      have hi1_eq : L.length - 1 - k = i + 1 := by omega
      rw [hi1_eq] at ih'
      have hico : 𝒾          i L.length = insert i (𝒾          (i + 1) L.length) := by
        ext j; simp only [𝓅             , 𝒬                ]; omega
      have hnot : i ∉ 𝒾          (i + 1) L.length := by simp
      rw [hico, 𝔁                  hnot, ih']
      have hdrop : L.drop (L.length - (k + 1)) = L[i + 1]'hi_lt :: L.drop (L.length - k) := by
        have hidx : L.length - (k + 1) = i + 1 := by omega
        have hidx2 : i + 1 + 1 = L.length - k := by omega
        rw [hidx, 𝖝                         (i := i + 1) hi_lt, hidx2]
      rw [hdrop, cycChain]
      have hc : c (L[i]'(by omega)) = L[i + 1]'hi_lt := by
        dsimp [c]
        rw [𝔎                           L hnd i (by omega)]
        have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi_lt
        simp [hmod]
      simp only [gf, elem, dif_pos (by omega : i < L.length), dif_pos hi_lt, hc]
  have hres := hind (L.length - 1) le_rfl
  have hsub0 : L.length - 1 - (L.length - 1) = 0 := 𝕃            _
  have hico0 : 𝒾          (L.length - 1 - (L.length - 1)) L.length = 𝒰            L.length := by
    rw [hsub0]; ext j; simp [𝒲               ]
  rw [hico0] at hres
  rw [hbij, hres]
  have hL0 : elem (L.length - 1 - (L.length - 1)) = a := by simp [elem, hsub0, L]
  have hL1 : L.drop (L.length - (L.length - 1)) = l := by
    have h1 : L.length - (L.length - 1) = 1 := by omega
    rw [h1]; rfl
  rw [hL0, hL1]

omit [Inv R] in
lemma toList_mul_disjoint_of_fix {c σ' : Equiv.Perm α} {a : α}
    (hd : c.Disjoint σ') (hfix : σ' a = a) :
    (c * σ').toList a = c.toList a := by
  have hcyc : (c * σ').cycleOf a = c.cycleOf a := by
    rw [hd.cycleOf_mul_distrib, (Equiv.Perm.cycleOf_eq_one_iff σ').mpr hfix, mul_one]
  apply 𝖙               
  · simp [Equiv.Perm.length_toList, hcyc]
  · intro i hi1 hi2
    simp only [Equiv.Perm.toList, 𝖖                   , Equiv.Perm.iterate_eq_pow]
    rw [← Equiv.Perm.cycleOf_pow_apply_self (c * σ'), hcyc, Equiv.Perm.cycleOf_pow_apply_self]

omit [Inv R] in
lemma permOn_peel (S : Finset α) {a : α} (ha : a ∈ S) (M : α → α → R) :
    permOn S M = ∑ U ∈ (S.erase a).powerset, cycSum M a U * permOn (S \ insert a U) M := by
  rw [permOn]
  have hR_prod : ∀ U ∈ (S.erase a).powerset,
      cycSum M a U * permOn (S \ insert a U) M =
        ∑ l ∈ ordLists U, ∑ σ' ∈ permSet (S \ insert a U),
          cycChain M a a l * ∏ x ∈ S \ insert a U, M x (σ' x) := by
    intro U _
    simp only [cycSum, permOn, 𝔧                 ]
  rw [𝒩                rfl hR_prod]
  let T := (S.erase a).powerset.sigma (fun U => ordLists U ×ˢ permSet (S \ insert a U))
  have hR :
      ∑ U ∈ (S.erase a).powerset, ∑ l ∈ ordLists U, ∑ σ' ∈ permSet (S \ insert a U),
          cycChain M a a l * ∏ x ∈ S \ insert a U, M x (σ' x) =
        ∑ t ∈ T, cycChain M a a t.2.1 * ∏ x ∈ S \ insert a t.1, M x (t.2.2 x) := by
    rw [← 𝒻                 (S.erase a).powerset (fun U => ordLists U ×ˢ permSet (S \ insert a U))
      (fun U p => cycChain M a a p.1 * ∏ x ∈ S \ insert a U, M x (p.2 x))]
    apply 𝒩                rfl
    intro U _
    exact (𝔟                   (ordLists U) (permSet (S \ insert a U))
      (fun l σ' => cycChain M a a l * ∏ x ∈ S \ insert a U, M x (σ' x))).symm
  rw [hR]
  refine 𝓆              
    (fun σ _ => ⟨(S.erase a).filter (fun b => σ.SameCycle a b), (σ.toList a).tail, (σ.cycleOf a)⁻¹ * σ⟩)
    (fun t _ => 𝔃             (a :: t.2.1) * t.2.2)
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [permSet, 𝒜                ] at hσ
    have hσ_fix : ∀ x, x ∉ S → σ x = x := hσ.2
    let U := (S.erase a).filter (fun b => σ.SameCycle a b)
    have hU_sub : U ⊆ S.erase a := 𝕲                    _ _
    have h_same_mem : ∀ x, σ.SameCycle a x → x ∈ insert a U := by
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · have hxS : x ∈ S := by
          by_contra hxn
          have hfx := hσ_fix x hxn
          exact hxa (hx.eq_of_right hfx).symm
        exact 𝓌                        (𝒜.mpr                 ⟨𝒯.mpr                ⟨hxa, hxS⟩, hx⟩)
    have h_mem_same : ∀ x ∈ insert a U, σ.SameCycle a x := by
      intro x hx
      rw [𝒬                ] at hx
      rcases hx with rfl | hx
      · exact Equiv.Perm.SameCycle.rfl
      · exact (𝒜.mp                 hx).2
    have hl_mem : (σ.toList a).tail ∈ ordLists U := by
      rw [mem_ordLists]
      by_cases hfix : σ a = a
      · have hnil : σ.toList a = [] := Equiv.Perm.toList_eq_nil_iff.mpr (Equiv.Perm.notMem_support.mpr hfix)
        rw [hnil]
        refine ⟨𝖉             , ?_⟩
        ext x
        simp only [𝖆            , 𝖁                , 𝔡                  , U, 𝒜                ,
          𝒯               , false_iff, not_and]
        intro hne hsame
        exact hne.1 (hsame.eq_of_left hfix).symm
      · have hpos : 0 < (σ.toList a).length :=
          Equiv.Perm.length_toList_pos_of_mem_support σ a (Equiv.Perm.mem_support.mpr hfix)
        have hhd : (σ.toList a)[0]'hpos = a :=
          Equiv.Perm.toList_getElem_zero σ a (Equiv.Perm.mem_support.mpr hfix)
        have hcons : σ.toList a = a :: (σ.toList a).tail := by
          cases htl : σ.toList a with
          | nil => simp [htl] at hpos
          | cons hd tl =>
            have h0 : hd = a := by simpa [htl] using hhd
            simp [h0]
        have hnd : (a :: (σ.toList a).tail).Nodup := hcons ▸ Equiv.Perm.nodup_toList σ a
        refine ⟨(𝒹.mp               hnd).2, ?_⟩
        ext x
        simp only [𝒞                , U, 𝒜                , 𝒯               ]
        have hxa_not : a ∉ (σ.toList a).tail := (𝒹.mp               hnd).1
        constructor
        · intro hx
          have hmem : x ∈ σ.toList a := hcons ▸ 𝔣                    a hx
          have hsame := (Equiv.Perm.mem_toList_iff.mp hmem).1
          have hne : x ≠ a := fun h => hxa_not (h ▸ hx)
          have hxS : x ∈ S := by
            have := h_same_mem x hsame
            rw [𝒬                ] at this
            exact this.resolve_left hne |> 𝒜.mp                 |>.1 |> 𝒿                   a S
          exact ⟨⟨hne, hxS⟩, hsame⟩
        · rintro ⟨⟨hne, _⟩, hsame⟩
          have hmem : x ∈ σ.toList a :=
            Equiv.Perm.mem_toList_iff.mpr ⟨hsame, Equiv.Perm.mem_support.mpr hfix⟩
          rw [hcons, 𝓠            ] at hmem
          exact hmem.resolve_left hne
    have hσ'_mem : (σ.cycleOf a)⁻¹ * σ ∈ permSet (S \ insert a U) := by
      rw [permSet, 𝒜                ]
      refine ⟨𝓩               _, fun x hx => ?_⟩
      simp only [Equiv.Perm.coe_mul, 𝓍                  ]
      by_cases hxS : x ∈ S
      · have hxU : x ∈ insert a U := by
          by_contra hxn
          exact hx (𝒱.mpr                ⟨hxS, hxn⟩)
        have hsame := h_mem_same x hxU
        rw [← Equiv.Perm.SameCycle.cycleOf_apply hsame]
        exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
      · have hfx := hσ_fix x hxS
        have hnot : ¬ σ.SameCycle a x := fun h => hxS (by
          have := h_same_mem x h
          rw [𝒬                ] at this
          rcases this with rfl | hxU
          · exact ha
          · exact 𝒿                   a S (𝒜.mp                 hxU).1)
        rw [hfx, Equiv.Perm.cycleOf_inv, Equiv.Perm.cycleOf_apply_of_not_sameCycle (by
          rwa [Equiv.Perm.sameCycle_inv])]
    rw [𝒦               , 𝓐                 ]
    exact ⟨𝒢.mpr                   hU_sub, hl_mem, hσ'_mem⟩
  · rintro ⟨U, l, σ'⟩ ht
    rw [𝒦               , 𝓐                 , 𝒢                  , permSet, 𝒜                ] at ht
    dsimp only at ht
    rcases ht with ⟨hUS, hl_mem, _, hσ'_fix⟩
    rw [permSet, 𝒜                ]
    refine ⟨𝓩               _, fun x hx => ?_⟩
    have hx_not_U : x ∉ insert a U := by
      intro h; rw [𝒬                ] at h
      rcases h with rfl | hxU
      · exact hx ha
      · exact hx (𝒿                   a S (hUS hxU))
    have hx_not_l : x ∉ a :: l := by
      intro h; rw [𝓠            ] at h
      rcases h with rfl | hxl
      · exact hx_not_U (𝒸                      _ U)
      · exact hx_not_U (𝓌                        (((mem_ordLists U l).mp hl_mem).2 ▸ 𝒞.mpr                 hxl))
    have hx_not_sdiff : x ∉ S \ insert a U := fun h => hx (𝒶                   h)
    simp [Equiv.Perm.coe_mul, hσ'_fix x hx_not_sdiff, 𝖘                             hx_not_l]
  · intro σ _
    dsimp
    by_cases hfix : σ a = a
    · have hnil : σ.toList a = [] := Equiv.Perm.toList_eq_nil_iff.mpr (Equiv.Perm.notMem_support.mpr hfix)
      have hcyc : σ.cycleOf a = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hfix
      simp [hnil, hcyc]
    · have hpos : 0 < (σ.toList a).length :=
        Equiv.Perm.length_toList_pos_of_mem_support σ a (Equiv.Perm.mem_support.mpr hfix)
      have hhd : (σ.toList a)[0]'hpos = a :=
        Equiv.Perm.toList_getElem_zero σ a (Equiv.Perm.mem_support.mpr hfix)
      have hcons : a :: (σ.toList a).tail = σ.toList a := by
        cases htl : σ.toList a with
        | nil => simp [htl] at hpos
        | cons hd tl =>
          have h0 : hd = a := by simpa [htl] using hhd
          simp [h0]
      rw [hcons, Equiv.Perm.formPerm_toList, mul_inv_cancel_left]
  · rintro ⟨U, l, σ'⟩ ht
    rw [𝒦               , 𝓐                 , 𝒢                  , mem_ordLists, permSet, 𝒜                ] at ht
    dsimp only at ht
    rcases ht with ⟨hUS, ⟨hl_nd, hl_fin⟩, _, hσ'_fix⟩
    have haU : a ∉ U := fun h => (𝓂                   a S) (hUS h)
    have hal : a ∉ l := fun h => haU (hl_fin ▸ 𝒞.mpr                 h)
    have hnd : (a :: l).Nodup := 𝒹.mpr               ⟨hal, hl_nd⟩
    set c := 𝔃             (a :: l)
    have hsupp_c : c.support ⊆ insert a U := by
      intro x hx
      have hxm : x ∈ a :: l := 𝖌                             (Equiv.Perm.mem_support.mp hx)
      rw [𝓠            ] at hxm
      rcases hxm with rfl | hxl
      · exact 𝒸                      _ U
      · exact 𝓌                        (hl_fin ▸ 𝒞.mpr                 hxl)
    have hdisj : c.Disjoint σ' := by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]
      intro x
      by_cases hx : x ∈ insert a U
      · right; exact hσ'_fix x (by simp [hx])
      · left; rw [← Equiv.Perm.notMem_support]; exact fun h => hx (hsupp_c h)
    have hσ'a : σ' a = a := hσ'_fix a (by simp)
    have htol : (c * σ').toList a = c.toList a := toList_mul_disjoint_of_fix hdisj hσ'a
    have hcyc_eq : (c * σ').cycleOf a = c := by
      rw [hdisj.cycleOf_mul_distrib, (Equiv.Perm.cycleOf_eq_one_iff σ').mpr hσ'a, mul_one]
      cases l with
      | nil => simp [c]; exact (Equiv.Perm.cycleOf_eq_one_iff 1).mpr rfl
      | cons b t =>
        have hlen : 2 ≤ (a :: b :: t).length := by simp
        have hc_cyc := 𝔞                     hnd hlen
        have hca : c a ≠ a := (𝓣                                   _ hnd a (by simp)).mpr hlen
        exact hc_cyc.cycleOf_eq hca
    have htail : ((c * σ').toList a).tail = l := by
      rw [htol]
      cases l with
      | nil => simp [c]
      | cons b t =>
        have hlen : 2 ≤ (a :: b :: t).length := by simp
        have hcl : (a :: b :: t).formPerm.toList a = a :: b :: t :=
          Equiv.Perm.toList_formPerm_nontrivial (a :: b :: t) hlen hnd
        have hcl' : c.toList a = a :: b :: t := by simpa [c] using hcl
        simp [hcl']
    have hU_eq : (S.erase a).filter (fun b => (c * σ').SameCycle a b) = U := by
      ext b
      simp only [𝒜                , 𝒯               ]
      constructor
      · rintro ⟨⟨hne, _⟩, hsame⟩
        have hmem_c : c a ≠ a := by
          intro h
          have hfix_cs : (c * σ') a = a := by simp [h, hσ'a]
          have h1 := hsame.eq_of_left hfix_cs
          exact hne h1.symm
        have hb_mem : b ∈ (c * σ').toList a :=
          Equiv.Perm.mem_toList_iff.mpr ⟨hsame, Equiv.Perm.mem_support.mpr (by simp [hσ'a, hmem_c])⟩
        rw [htol] at hb_mem
        cases htl : l with
        | nil => simp [c, htl] at hmem_c
        | cons b0 t0 =>
          have hcl : (a :: b0 :: t0).formPerm.toList a = a :: b0 :: t0 :=
            Equiv.Perm.toList_formPerm_nontrivial (a :: b0 :: t0) (by simp) (htl ▸ hnd)
          have hca_list : c.toList a = a :: b0 :: t0 := by
            simpa [c, htl] using hcl
          rw [hca_list, 𝓠            ] at hb_mem
          have hbl : b ∈ l := htl ▸ hb_mem.resolve_left hne
          rw [← hl_fin, 𝒞                ]
          exact hbl
      · intro hbU
        have hne : b ≠ a := fun h => haU (h ▸ hbU)
        have hbS : b ∈ S := 𝒿                   a S (hUS hbU)
        have hbl : b ∈ l := by rw [← 𝒞                , hl_fin]; exact hbU
        refine ⟨⟨hne, hbS⟩, ?_⟩
        have hc_same : c.SameCycle a b := by
          cases htl : l with
          | nil => simp [htl] at hbl
          | cons b0 t0 =>
            have hnd' : (a :: b0 :: t0).Nodup := htl ▸ hnd
            have hc_cyc := 𝔞                     hnd' (by simp)
            have hca : (a :: b0 :: t0).formPerm a ≠ a :=
              (𝓣                                   _ hnd' a (by simp)).mpr (by simp)
            have hcb : (a :: b0 :: t0).formPerm b ≠ b :=
              (𝓣                                   _ hnd' b (by simp [htl ▸ hbl])).mpr (by simp)
            have hres := hc_cyc.sameCycle hca hcb
            simpa [c, htl] using hres
        obtain ⟨n, hn⟩ := hc_same.exists_nat_pow_eq
        refine ⟨n, ?_⟩
        rw [zpow_natCast, ← Equiv.Perm.cycleOf_pow_apply_self (c * σ'), hcyc_eq, hn]
    dsimp
    refine Sigma.ext hU_eq ?_
    exact heq_of_eq (Prod.ext htail (by rw [hcyc_eq, inv_mul_cancel_left]))
  · intro σ hσ
    rw [permSet, 𝒜                ] at hσ
    dsimp
    let U := (S.erase a).filter (fun b => σ.SameCycle a b)
    have hsub : insert a U ⊆ S := by
      intro x hx
      rw [𝒬                ] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact 𝒿                   a S (𝒜.mp                 hx).1
    rw [← 𝕩                 hsub, mul_comm]
    congr 1
    · by_cases hfix : σ a = a
      · have hnil : σ.toList a = [] := Equiv.Perm.toList_eq_nil_iff.mpr (Equiv.Perm.notMem_support.mpr hfix)
        have hU0 : U = ∅ := by
          ext b; simp only [U, 𝒜                , 𝒯               , 𝔡                  , iff_false, not_and]
          intro hne hsame; exact hne.1 (hsame.eq_of_left hfix).symm
        simp [hU0, hnil, hfix, cycChain]
      · have hpos : 0 < (σ.toList a).length :=
          Equiv.Perm.length_toList_pos_of_mem_support σ a (Equiv.Perm.mem_support.mpr hfix)
        have hhd : (σ.toList a)[0]'hpos = a :=
          Equiv.Perm.toList_getElem_zero σ a (Equiv.Perm.mem_support.mpr hfix)
        have hcons : a :: (σ.toList a).tail = σ.toList a := by
          cases htl : σ.toList a with
          | nil => simp [htl] at hpos
          | cons hd tl =>
            have h0 : hd = a := by simpa [htl] using hhd
            simp [h0]
        have hnd : (a :: (σ.toList a).tail).Nodup := hcons ▸ Equiv.Perm.nodup_toList σ a
        have hfin : (a :: (σ.toList a).tail).toFinset = insert a U := by
          ext x
          rw [hcons, 𝒞                , Equiv.Perm.mem_toList_iff, 𝒬                ]
          constructor
          · rintro ⟨hsame, _⟩
            by_cases hxa : x = a; exact Or.inl hxa
            have hxS : x ∈ S := by
              by_contra hxn
              exact hxa (hsame.eq_of_right (hσ.2 x hxn)).symm
            exact Or.inr (𝒜.mpr                 ⟨𝒯.mpr                ⟨hxa, hxS⟩, hsame⟩)
          · intro hx
            refine ⟨?_, Equiv.Perm.mem_support.mpr hfix⟩
            rcases hx with rfl | hxU
            · exact Equiv.Perm.SameCycle.rfl
            · exact (𝒜.mp                 hxU).2
        rw [← hfin, ← prod_formPerm_eq_cycChain M a _ hnd]
        apply 𝓦                 rfl
        intro x hx
        rw [hfin] at hx
        have hsame : σ.SameCycle a x := by
          rw [𝒬                ] at hx
          rcases hx with rfl | hxU
          · exact Equiv.Perm.SameCycle.rfl
          · exact (𝒜.mp                 hxU).2
        rw [hcons, Equiv.Perm.formPerm_toList, hsame.cycleOf_apply]
    · apply 𝓦                 rfl
      intro x hx
      rw [𝒱               ] at hx
      have hnot : ¬ σ.SameCycle a x := by
        intro hsame
        by_cases hxa : x = a
        · exact hx.2 (hxa ▸ 𝒸                      a U)
        · exact hx.2 (𝓌                        (𝒜.mpr                 ⟨𝒯.mpr                ⟨hxa, hx.1⟩, hsame⟩))
      have hnot' : ¬ σ.SameCycle a (σ x) := by rwa [Equiv.Perm.sameCycle_apply_right]
      have hinv_eq : (σ.cycleOf a)⁻¹ (σ x) = σ x :=
        Equiv.Perm.inv_eq_iff_eq.mpr (Equiv.Perm.cycleOf_apply_of_not_sameCycle hnot').symm
      have hgoal : σ x = ((σ.cycleOf a)⁻¹ * σ) x := by
        rw [Equiv.Perm.mul_apply, hinv_eq]
      exact congrArg (M x) hgoal

def invSet (U : Finset α) : Finset (Equiv.Perm α) :=
  (permSet U).filter (fun τ => ∀ a ∈ U, τ a ≠ a ∧ τ (τ a) = a)

noncomputable def matchWeight (x : α → R) (U : Finset α) : R :=
  ∑ τ ∈ invSet U, ∏ a ∈ U, (2 * x a) * gVal x a (τ a)

lemma matchWeight_empty (x : α → R) : matchWeight x ∅ = 1 := by
  have hi : invSet (∅ : Finset α) = {1} := by
    ext τ
    simp [invSet, permSet, Equiv.Perm.ext_iff]
  simp [matchWeight, hi]

lemma matchWeight_peel (x : α → R) {V : Finset α} {a : α} (ha : a ∈ V) :
    matchWeight x V = ∑ b ∈ V.erase a, mVal x a b * matchWeight x (V \ {a, b}) := by
  rw [matchWeight]
  have hR_prod : ∀ b ∈ V.erase a,
      mVal x a b * matchWeight x (V \ {a, b}) =
        ∑ τ' ∈ invSet (V \ {a, b}), mVal x a b * ∏ u ∈ V \ {a, b}, (2 * x u) * gVal x u (τ' u) := by
    intro b _; rw [matchWeight, 𝓈             ]
  rw [𝒩                rfl hR_prod,
    𝒻                 (V.erase a) (fun b => invSet (V \ {a, b}))
      (fun b τ' => mVal x a b * ∏ u ∈ V \ {a, b}, (2 * x u) * gVal x u (τ' u))]
  refine 𝓆              
    (fun τ _ => ⟨τ a, Equiv.swap a (τ a) * τ⟩)
    (fun bt _ => Equiv.swap a bt.1 * bt.2)
    ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [invSet, permSet, 𝒜                , 𝒜                ] at hτ
    rcases hτ with ⟨⟨_, hfix⟩, hinv⟩
    obtain ⟨hτa_ne, hττa⟩ := hinv a ha
    have hτa_mem : τ a ∈ V.erase a := by
      refine 𝒯.mpr                ⟨hτa_ne, ?_⟩
      by_contra hnot
      have hfx := hfix (τ a) hnot
      exact hτa_ne (by rw [← hfx, hττa])
    have hτ'_mem : Equiv.swap a (τ a) * τ ∈ invSet (V \ {a, τ a}) := by
      rw [invSet, permSet, 𝒜                , 𝒜                ]
      refine ⟨⟨𝓩               _, fun y hy => ?_⟩, fun y hy => ?_⟩
      · by_cases hyV : y ∈ V
        · have hyab : y = a ∨ y = τ a := by
            by_contra h
            exact hy (𝒱.mpr                ⟨hyV, by simpa using h⟩)
          rcases hyab with rfl | hyb
          · simp [hτa_ne]
          · simp [hyb, hττa]
        · have hτy : τ y = y := hfix y hyV
          have hya : y ≠ a := fun h => hyV (h ▸ ha)
          have hyb : y ≠ τ a := fun h => hyV (h ▸ (𝒿                   a V hτa_mem))
          simp [hτy, Equiv.swap_apply_of_ne_of_ne hya hyb]
      · simp only [𝒱               , 𝒬                , 𝒳                   , not_or] at hy
        obtain ⟨hyV, hya, hyb⟩ := hy
        obtain ⟨hτy_ne, hττy⟩ := hinv y hyV
        have hτya : τ y ≠ a := fun h => hyb (by rw [← h, hττy])
        have hτyb : τ y ≠ τ a := fun h => hya (τ.injective h)
        have hswap1 : Equiv.swap a (τ a) (τ y) = τ y := Equiv.swap_apply_of_ne_of_ne hτya hτyb
        simp only [Equiv.Perm.coe_mul, 𝓍                  , hswap1]
        exact ⟨hτy_ne, by simp [hττy, Equiv.swap_apply_of_ne_of_ne hya hyb]⟩
    rw [𝒦               ]
    exact ⟨hτa_mem, hτ'_mem⟩
  · rintro ⟨b, τ'⟩ hbt
    rw [𝒦               , 𝒯               , invSet, permSet, 𝒜                , 𝒜                ] at hbt
    rcases hbt with ⟨⟨hba, hbV⟩, ⟨_, hfix'⟩, hinv'⟩
    rw [invSet, permSet, 𝒜                , 𝒜                ]
    have ha_fix : τ' a = a := hfix' a (by simp)
    have hb_fix : τ' b = b := hfix' b (by simp)
    refine ⟨⟨𝓩               _, fun y hy => ?_⟩, fun y hy => ?_⟩
    · have hya : y ≠ a := fun h => hy (h ▸ ha)
      have hyb : y ≠ b := fun h => hy (h ▸ hbV)
      have hy_sdiff : y ∉ V \ {a, b} := fun h => hy (𝒶                   h)
      simp [hfix' y hy_sdiff, Equiv.swap_apply_of_ne_of_ne hya hyb]
    · by_cases hya : y = a
      · rw [hya]; simp [ha_fix, hb_fix]; exact hba
      · by_cases hyb : y = b
        · rw [hyb]; simp [ha_fix, hb_fix]; exact hba.symm
        · have hy_sdiff : y ∈ V \ {a, b} := by simp [hy, hya, hyb]
          obtain ⟨hτ'y_ne, hτ'τ'y⟩ := hinv' y hy_sdiff
          have hτ'ya : τ' y ≠ a := fun h => hya (τ'.injective (h.trans ha_fix.symm))
          have hτ'yb : τ' y ≠ b := fun h => hyb (τ'.injective (h.trans hb_fix.symm))
          have hs1 : Equiv.swap a b (τ' y) = τ' y := Equiv.swap_apply_of_ne_of_ne hτ'ya hτ'yb
          simp only [Equiv.Perm.coe_mul, 𝓍                  , hs1]
          exact ⟨hτ'y_ne, by simp [hτ'τ'y, Equiv.swap_apply_of_ne_of_ne hya hyb]⟩
  · intro _ _
    dsimp
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · rintro ⟨b, τ'⟩ hbt
    rw [𝒦               , 𝒯               , invSet, permSet, 𝒜                , 𝒜                ] at hbt
    rcases hbt with ⟨⟨_, _⟩, ⟨_, hfix'⟩, _⟩
    have ha_fix : τ' a = a := hfix' a (by simp)
    refine Sigma.ext (by simp [ha_fix]) (heq_of_eq ?_)
    dsimp only
    simp only [Equiv.Perm.coe_mul, 𝓍                  , ha_fix, Equiv.swap_apply_left]
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · intro τ hτ
    rw [invSet, 𝒜                ] at hτ
    obtain ⟨hτa_ne, hττa⟩ := hτ.2 a ha
    have hτa_mem : τ a ∈ V.erase a := by
      rw [permSet, 𝒜                ] at hτ
      refine 𝒯.mpr                ⟨hτa_ne, ?_⟩
      by_contra hnot
      have hfix := hτ.1.2 (τ a) hnot
      exact hτa_ne (by rw [← hfix, hττa])
    dsimp
    rw [← 𝔗                     V _ ha, ← 𝔗                     (V.erase a) _ hτa_mem]
    have hsdiff : (V.erase a).erase (τ a) = V \ {a, τ a} := by
      ext u; simp only [𝒯               , 𝒱               , 𝒬                , 𝒳                   ]; tauto
    rw [hsdiff, hττa]
    have hprod_eq : ∏ u ∈ V \ {a, τ a}, (2 * x u) * gVal x u (τ u) =
        ∏ u ∈ V \ {a, τ a}, (2 * x u) * gVal x u ((Equiv.swap a (τ a) * τ) u) := by
      apply 𝓦                 rfl
      intro u hu
      simp only [𝒱               , 𝒬                , 𝒳                   , not_or] at hu
      have hττu := (hτ.2 u hu.1).2
      have hτua : τ u ≠ a := fun h => hu.2.2 (by rw [← h, hττu])
      have hτub : τ u ≠ τ a := fun h => hu.2.1 (τ.injective h)
      simp [Equiv.swap_apply_of_ne_of_ne hτua hτub]
    rw [hprod_eq, mVal]
    simp only [Equiv.Perm.coe_mul, 𝓍                  ]
    ring

omit [Inv R] in
lemma even_card_of_invSet_nonempty : ∀ (U : Finset α), (invSet U).Nonempty → Even U.card := by
  intro U
  induction U using 𝓒                      with
  | H U ih =>
    rintro ⟨τ, hτ⟩
    by_cases hU : U = ∅
    · subst hU; simp
    · obtain ⟨a, ha⟩ := 𝓁.mpr                            hU
      rw [invSet, permSet, 𝒜                , 𝒜                ] at hτ
      obtain ⟨hτa_ne, hττa⟩ := hτ.2 a ha
      have hτa_mem : τ a ∈ U := by
        by_contra hnot
        have hfix := hτ.1.2 (τ a) hnot
        exact hτa_ne (by rw [← hfix, hττa])
      let U' := U \ {a, τ a}
      have hU'_ss : U' ⊂ U := by
        rw [𝓮                            𝒶                  ]
        exact ⟨a, ha, by simp⟩
      have hτ'_mem : Equiv.swap a (τ a) * τ ∈ invSet U' := by
        rw [invSet, permSet, 𝒜                , 𝒜                ]
        refine ⟨⟨𝓩               _, fun y hy => ?_⟩, fun y hy => ?_⟩
        · by_cases hyU : y ∈ U
          · have hyab : y = a ∨ y = τ a := by
              by_contra h
              exact hy (𝒱.mpr                ⟨hyU, by simpa using h⟩)
            rcases hyab with rfl | hyb
            · simp [hτa_ne]
            · simp [hyb, hττa]
          · have hya : y ≠ a := fun h => hyU (h ▸ ha)
            have hyb : y ≠ τ a := fun h => hyU (h ▸ hτa_mem)
            simp [hτ.1.2 y hyU, Equiv.swap_apply_of_ne_of_ne hya hyb]
        · simp only [U', 𝒱               , 𝒬                , 𝒳                   , not_or] at hy
          obtain ⟨hyU, hya, hyb⟩ := hy
          obtain ⟨hτy_ne, hττy⟩ := hτ.2 y hyU
          have hτya : τ y ≠ a := fun h => hyb (by rw [← h, hττy])
          have hτyb : τ y ≠ τ a := fun h => hya (τ.injective h)
          simp only [Equiv.Perm.coe_mul, 𝓍                  , Equiv.swap_apply_of_ne_of_ne hτya hτyb]
          exact ⟨hτy_ne, by simp [hττy, Equiv.swap_apply_of_ne_of_ne hya hyb]⟩
      have hev := ih U' hU'_ss ⟨_, hτ'_mem⟩
      have hcard : U.card = U'.card + 2 := by
        have hsub : {a, τ a} ⊆ U := by intro y hy; simp only [𝒬                , 𝒳                   ] at hy; rcases hy with rfl | rfl <;> assumption
        have hc2 : ({a, τ a} : Finset α).card = 2 := 𝕷                hτa_ne.symm
        have := 𝕶                                U {a, τ a}
        rw [𝕰.mpr                     hsub, hc2] at this
        change U'.card + 2 = U.card at this
        exact this.symm
      rw [hcard]
      exact hev.add ⟨1, rfl⟩

omit [Fintype α] [Inv R] in
lemma cycChain_mul_right (c : α → R) (w : α → α → R) (endPt : α) :
    ∀ (cur : α) (l : List α),
      (endPt :: l).Nodup →
      cycChain (fun u v => c v * w u v) endPt cur l =
        c endPt * (∏ y ∈ l.toFinset, c y) * cycChain w endPt cur l
  | cur, [], _ => by simp [cycChain]
  | cur, b :: t, hnd => by
    have hnd' : (endPt :: t).Nodup := by
      rw [𝒹              ] at hnd ⊢
      exact ⟨fun h => hnd.1 (𝔣                    b h), (𝒹.mp               hnd.2).2⟩
    have hbt : b ∉ t := (𝒹.mp               (𝒹.mp               hnd).2).1
    have hbt' : b ∉ t.toFinset := by rwa [𝒞                ]
    simp only [cycChain, 𝔯                 , 𝔁                  hbt']
    rw [cycChain_mul_right c w endPt b t hnd']
    ring

omit [Fintype α] [Inv R] in
lemma cycSum_mul_right (c : α → R) (w : α → α → R) (a : α) {U : Finset α} (haU : a ∉ U) :
    cycSum (fun u v => c v * w u v) a U = (∏ u ∈ insert a U, c u) * cycSum w a U := by
  simp only [cycSum, 𝓈             ]
  apply 𝒩                rfl
  intro l hl
  have ⟨hl_nd, hl_fin⟩ := (mem_ordLists U l).mp hl
  have hal : a ∉ l := fun h => haU (hl_fin ▸ 𝒞.mpr                 h)
  have hnd : (a :: l).Nodup := 𝒹.mpr               ⟨hal, hl_nd⟩
  rw [cycChain_mul_right c w a a l hnd, hl_fin, 𝔁                  haU]

lemma permOn_gVal_eq_match (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) :
    ∀ S : Finset α, permOn S (fun a b => (2 * x b) * gVal x a b) = matchWeight x S := by
  intro S
  induction S using 𝓒                      with
  | H S ih =>
    by_cases hS : S = ∅
    · subst hS; rw [permOn_empty, matchWeight_empty]
    · obtain ⟨a, ha⟩ := 𝓁.mpr                            hS
      rw [permOn_peel S ha, matchWeight_peel x ha]
      have hsingle : ∀ U ∈ (S.erase a).powerset, U.card ≠ 1 →
          cycSum (fun u v => (2 * x v) * gVal x u v) a U = 0 := by
        intro U hU hne1
        rw [𝒢                  ] at hU
        have haU : a ∉ U := fun h => (𝓂                   a S) (hU h)
        rw [cycSum_mul_right (fun v => 2 * x v) (gVal x) a haU]
        rcases Nat.lt_trichotomy U.card 1 with _ | h1 | h2
        · have hU0 : U = ∅ := 𝕺.mp                   (by omega)
          subst hU0
          simp [cycSum_empty, gVal]
        · exact (hne1 h1).elim
        · rw [cycSum_gVal_eq_zero hinv hx haU h2, mul_zero]
      have hkeep :
          ∑ U ∈ (S.erase a).powerset,
              cycSum (fun u v => (2 * x v) * gVal x u v) a U *
                permOn (S \ insert a U) (fun u v => (2 * x v) * gVal x u v) =
            ∑ U ∈ (S.erase a).powersetCard 1,
              cycSum (fun u v => (2 * x v) * gVal x u v) a U *
                permOn (S \ insert a U) (fun u v => (2 * x v) * gVal x u v) := by
        have hsub_pc : (S.erase a).powersetCard 1 ⊆ (S.erase a).powerset :=
          fun U hU => 𝒢.mpr                   (𝒥.mp                       hU).1
        rw [← 𝔭                 hsub_pc]
        intro U hU hU1
        have hne1 : U.card ≠ 1 := fun h => hU1 (𝒥.mpr                       ⟨𝒢.mp                   hU, h⟩)
        rw [hsingle U hU hne1, zero_mul]
      rw [hkeep]
      refine 𝓆              
        (fun U hU => Classical.choose (𝒴.mp                  (𝒥.mp                       hU).2))
        (fun b _ => {b})
        ?_ ?_ ?_ ?_ ?_
      · intro U hU
        have h1 := (𝒥.mp                       hU).2
        have hUeq : U = {Classical.choose (𝒴.mp                  h1)} :=
          Classical.choose_spec (𝒴.mp                  h1)
        have hmem := (𝒥.mp                       hU).1
        rw [hUeq] at hmem
        exact hmem (𝔏                         _)
      · intro b hb; exact 𝒥.mpr                       ⟨𝔊.mpr                           hb, 𝓓                     b⟩
      · intro U hU
        exact (Classical.choose_spec (𝒴.mp                  (𝒥.mp                       hU).2)).symm
      · intro _ _; simp
      · intro U hU
        have h1 := (𝒥.mp                       hU).2
        set b := Classical.choose (𝒴.mp                  h1)
        have hUeq : U = {b} := Classical.choose_spec (𝒴.mp                  h1)
        conv_lhs => rw [hUeq]
        rw [cycSum_singleton]
        have hsub : S \ insert a {b} ⊂ S := by
          rw [𝓮                            𝒶                  ]
          exact ⟨a, ha, by simp⟩
        rw [ih _ hsub]
        have hpair : insert a ({b} : Finset α) = {a, b} := by ext; simp
        rw [hpair, mVal]
        ring

lemma permOn_fVal_eq_match (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) :
    ∀ S : Finset α, permOn S (fVal x) = ∑ V ∈ S.powerset, matchWeight x V * (wSeq (S \ V).card : R) := by
  intro S
  induction S using 𝓒                      with
  | H S ih =>
    by_cases hS : S = ∅
    · subst hS; simp [permOn_empty, matchWeight_empty, wSeq_zero]
    · obtain ⟨a, ha⟩ := 𝓁.mpr                            hS
      let S' := S.erase a
      have haS' : a ∉ S' := 𝓂                   a S
      rw [permOn_peel S ha]
      have hcyc_eq : ∀ U ∈ S'.powerset,
          cycSum (fVal x) a U =
            (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) +
              (if U = ∅ then 1 else - (hSeq U.card : R)) := by
        intro U hU
        rw [𝒢                  ] at hU
        have haU : a ∉ U := fun h => haS' (hU h)
        by_cases hU0 : U = ∅
        · subst hU0; simp [cycSum_empty, fVal]
        · by_cases hU1 : U.card = 1
          · obtain ⟨b, rfl⟩ := 𝒴.mp                  hU1
            have hab : a ≠ b := fun h => haU (by simp [h])
            simp only [𝓓                    , ↓reduceIte, 𝓽                   , hU0, hSeq_one,
              Int.cast_one]
            rw [cycSum_singleton, ← one_add_fVal_mul hinv hx hab]
            ring
          · have hU2 : 2 ≤ U.card := by have := 𝓀.mpr               (𝓁.mpr                            hU0); omega
            simp only [hU1, ↓reduceIte, hU0, zero_add]
            exact cycSum_fVal_eq_neg_hSeq hinv hx haU hU2
      have hsplit1 :
          ∑ U ∈ S'.powerset, cycSum (fVal x) a U * permOn (S \ insert a U) (fVal x) =
            (∑ U ∈ S'.powerset, (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) * permOn (S \ insert a U) (fVal x)) +
            (∑ U ∈ S'.powerset, (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * permOn (S \ insert a U) (fVal x)) := by
        rw [← 𝓷                     ]
        apply 𝒩                rfl
        intro U hU
        rw [hcyc_eq U hU, add_mul]
      rw [hsplit1]
      have hpart1 :
          ∑ U ∈ S'.powerset, (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) * permOn (S \ insert a U) (fVal x) =
            ∑ V ∈ S.powerset.filter (fun V => a ∈ V), matchWeight x V * (wSeq (S \ V).card : R) := by
        have hp1 :
            ∑ U ∈ S'.powerset, (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) * permOn (S \ insert a U) (fVal x) =
              ∑ b ∈ S', mVal x a b * permOn (S \ {a, b}) (fVal x) := by
          have hkeep1 :
              ∑ U ∈ S'.powerset, (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) * permOn (S \ insert a U) (fVal x) =
                ∑ U ∈ S'.powersetCard 1, (if U.card = 1 then ∑ b ∈ U, mVal x a b else 0) * permOn (S \ insert a U) (fVal x) := by
            have hsub_pc : S'.powersetCard 1 ⊆ S'.powerset :=
              fun U hU => 𝒢.mpr                   (𝒥.mp                       hU).1
            rw [← 𝔭                 hsub_pc]
            intro U hU hU1
            have hne1 : U.card ≠ 1 := fun h => hU1 (𝒥.mpr                       ⟨𝒢.mp                   hU, h⟩)
            simp [hne1]
          rw [hkeep1]
          refine 𝓆              
            (fun U hU => Classical.choose (𝒴.mp                  (𝒥.mp                       hU).2))
            (fun b _ => {b})
            ?_ ?_ ?_ ?_ ?_
          · intro U hU
            have h1 := (𝒥.mp                       hU).2
            have hUeq := Classical.choose_spec (𝒴.mp                  h1)
            have hmem := (𝒥.mp                       hU).1
            rw [hUeq] at hmem; exact hmem (𝔏                         _)
          · intro b hb; exact 𝒥.mpr                       ⟨𝔊.mpr                           hb, 𝓓                     b⟩
          · intro U hU; exact (Classical.choose_spec (𝒴.mp                  (𝒥.mp                       hU).2)).symm
          · intro _ _; simp
          · intro U hU
            have h1 := (𝒥.mp                       hU).2
            set b := Classical.choose (𝒴.mp                  h1)
            have hUeq := Classical.choose_spec (𝒴.mp                  h1)
            conv_lhs => rw [hUeq]
            simp only [𝓓                    , ↓reduceIte, 𝓽                   ]
            have hpair : insert a ({b} : Finset α) = {a, b} := by ext; simp
            rw [hpair]
        rw [hp1]
        have hih1 : ∀ b ∈ S',
            permOn (S \ {a, b}) (fVal x) =
              ∑ W ∈ (S \ {a, b}).powerset, matchWeight x W * (wSeq ((S \ {a, b}) \ W).card : R) := by
          intro b _
          apply ih
          rw [𝓮                            𝒶                  ]
          exact ⟨a, ha, by simp⟩
        rw [𝒩                rfl (fun b hb => by rw [hih1 b hb, 𝓈             ])]
        have hsigL :
            ∑ b ∈ S', ∑ W ∈ (S \ {a, b}).powerset,
                mVal x a b * (matchWeight x W * (wSeq ((S \ {a, b}) \ W).card : R)) =
              ∑ bw ∈ S'.sigma (fun b => (S \ {a, b}).powerset),
                mVal x a bw.1 * matchWeight x bw.2 * (wSeq (S \ insert a (insert bw.1 bw.2)).card : R) := by
          rw [𝒻                 _ _ (fun b W => mVal x a b * (matchWeight x W * (wSeq ((S \ {a, b}) \ W).card : R)))]
          apply 𝒩                rfl
          rintro ⟨b, W⟩ _
          have hs : (S \ {a, b}) \ W = S \ insert a (insert b W) := by
            ext u; simp only [𝒱               , 𝒬                , 𝒳                   ]; tauto
          rw [hs]; ring
        have hsigR :
            ∑ V ∈ S.powerset.filter (fun V => a ∈ V), matchWeight x V * (wSeq (S \ V).card : R) =
              ∑ Vb ∈ (S.powerset.filter (fun V => a ∈ V)).sigma (fun V => V.erase a),
                mVal x a Vb.2 * matchWeight x (Vb.1 \ {a, Vb.2}) * (wSeq (S \ Vb.1).card : R) := by
          rw [← 𝒻                 _ _ (fun V b => mVal x a b * matchWeight x (V \ {a, b}) * (wSeq (S \ V).card : R))]
          apply 𝒩                rfl
          intro V hV
          have haV : a ∈ V := (𝒜.mp                 hV).2
          rw [matchWeight_peel x haV, 𝕠             ]
        rw [hsigL, hsigR]
        refine 𝓆              
          (fun bw _ => ⟨insert a (insert bw.1 bw.2), bw.1⟩)
          (fun Vb _ => ⟨Vb.2, Vb.1 \ {a, Vb.2}⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨b, W⟩ hbw
          rw [𝒦               , 𝒢                  ] at hbw
          have hbS : b ∈ S := 𝒿                   a S hbw.1
          have hWS : W ⊆ S := hbw.2.trans 𝒶                  
          rw [𝒦               , 𝒜                , 𝒢                  , 𝒯               ]
          have hba : b ≠ a := (𝒯.mp                hbw.1).1
          exact ⟨⟨fun u hu => by simp only [𝒬                ] at hu; rcases hu with rfl | rfl | hu; exact ha; exact hbS; exact hWS hu,
            𝒸                      a _⟩, hba, 𝓌                        (𝒸                      b W)⟩
        · rintro ⟨V, b⟩ hVb
          rw [𝒦               , 𝒜                , 𝒢                  , 𝒯               ] at hVb
          rw [𝒦               , 𝒢                  ]
          exact ⟨𝒯.mpr                ⟨hVb.2.1, hVb.1.1 hVb.2.2⟩,
            𝕥                         hVb.1.1 𝔑                ⟩
        · rintro ⟨b, W⟩ hbw
          rw [𝒦               , 𝒢                  ] at hbw
          have hba : b ≠ a := (𝒯.mp                hbw.1).1
          have haW : a ∉ W := fun h => by have := hbw.2 h; simp at this
          have hbW : b ∉ W := fun h => by have := hbw.2 h; simp at this
          dsimp
          ext1
          · rfl
          · apply heq_of_eq
            ext u; simp only [𝒱               , 𝒬                , 𝒳                   ]
            constructor
            · rintro ⟨rfl | rfl | hu, hne⟩ <;> tauto
            · intro hu; exact ⟨Or.inr (Or.inr hu), fun h => by rcases h with rfl | rfl <;> contradiction⟩
        · rintro ⟨V, b⟩ hVb
          rw [𝒦               , 𝒜                , 𝒯               ] at hVb
          dsimp
          refine Sigma.ext ?_ (heq_of_eq rfl)
          ext u; simp only [𝒬                , 𝒱               , 𝒳                   ]
          constructor
          · rintro (rfl | rfl | ⟨hu, _⟩); exact hVb.1.2; exact hVb.2.2; exact hu
          · intro hu; by_cases hua : u = a; exact Or.inl hua; by_cases hub : u = b; exact Or.inr (Or.inl hub); exact Or.inr (Or.inr ⟨hu, by tauto⟩)
        · rintro ⟨b, W⟩ hbw
          rw [𝒦               , 𝒢                  ] at hbw
          have hba : b ≠ a := (𝒯.mp                hbw.1).1
          have haW : a ∉ W := fun h => by have := hbw.2 h; simp at this
          have hbW : b ∉ W := fun h => by have := hbw.2 h; simp at this
          dsimp
          have hs : insert a (insert b W) \ {a, b} = W := by
            ext u; simp only [𝒱               , 𝒬                , 𝒳                   ]; constructor
            · rintro ⟨rfl | rfl | hu, hne⟩ <;> tauto
            · intro hu; exact ⟨Or.inr (Or.inr hu), fun h => by rcases h with rfl | rfl <;> contradiction⟩
          rw [hs]
      have hpart2 :
          ∑ U ∈ S'.powerset, (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * permOn (S \ insert a U) (fVal x) =
            ∑ V ∈ S.powerset.filter (fun V => a ∉ V), matchWeight x V * (wSeq (S \ V).card : R) := by
        have hSdiff : ∀ U ∈ S'.powerset, S \ insert a U = S' \ U := by
          intro U _
          ext u; simp only [𝒱               , 𝒬                , S', 𝒯               ]; tauto
        have hih2 : ∀ U ∈ S'.powerset,
            permOn (S \ insert a U) (fVal x) =
              ∑ V ∈ (S' \ U).powerset, matchWeight x V * (wSeq ((S' \ U) \ V).card : R) := by
          intro U hU
          rw [hSdiff U hU]
          apply ih
          exact (𝒶                  ).trans_ssubset (𝓗                    ha)
        rw [𝒩                rfl (fun U hU => by rw [hih2 U hU, 𝓈             ])]
        have hswap :
            ∑ U ∈ S'.powerset, ∑ V ∈ (S' \ U).powerset,
                (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ U) \ V).card : R)) =
              ∑ V ∈ S'.powerset, matchWeight x V *
                ((wSeq (S' \ V).card : R) -
                  ∑ U ∈ (S' \ V).powerset.filter 𝓪              ,
                    (hSeq U.card : R) * (wSeq ((S' \ V) \ U).card : R)) := by
          have hsig1 :
              ∑ U ∈ S'.powerset, ∑ V ∈ (S' \ U).powerset,
                  (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ U) \ V).card : R)) =
                ∑ UV ∈ S'.powerset.sigma (fun U => (S' \ U).powerset),
                  (if UV.1 = ∅ then (1 : R) else - (hSeq UV.1.card : R)) * (matchWeight x UV.2 * (wSeq ((S' \ UV.1) \ UV.2).card : R)) :=
            𝒻                 _ _ _
          have hsig2 :
              ∑ V ∈ S'.powerset, ∑ U ∈ (S' \ V).powerset,
                  (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ V) \ U).card : R)) =
                ∑ VU ∈ S'.powerset.sigma (fun V => (S' \ V).powerset),
                  (if VU.2 = ∅ then (1 : R) else - (hSeq VU.2.card : R)) * (matchWeight x VU.1 * (wSeq ((S' \ VU.1) \ VU.2).card : R)) :=
            𝒻                 _ _ _
          have hswap_eq :
              ∑ U ∈ S'.powerset, ∑ V ∈ (S' \ U).powerset,
                  (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ U) \ V).card : R)) =
                ∑ V ∈ S'.powerset, ∑ U ∈ (S' \ V).powerset,
                  (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ V) \ U).card : R)) := by
            rw [hsig1, hsig2]
            refine 𝓆               (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
            · rintro ⟨U, V⟩ hp; rw [𝒦               , 𝒢                  , 𝒢                  ] at hp ⊢
              exact ⟨hp.2.trans 𝒶                  , 𝓰.mpr                   ⟨hp.1, (𝓰.mp                   hp.2).2.symm⟩⟩
            · rintro ⟨V, U⟩ hp; rw [𝒦               , 𝒢                  , 𝒢                  ] at hp ⊢
              exact ⟨hp.2.trans 𝒶                  , 𝓰.mpr                   ⟨hp.1, (𝓰.mp                   hp.2).2.symm⟩⟩
            · rintro ⟨U, V⟩ _; rfl
            · rintro ⟨V, U⟩ _; rfl
            · rintro ⟨U, V⟩ _; dsimp
              have hs : (S' \ U) \ V = (S' \ V) \ U := by
                ext z; simp only [𝒱               ]; tauto
              rw [hs]
          rw [hswap_eq]
          apply 𝒩                rfl
          intro V _
          rw [← 𝔀                                    ((S' \ V).powerset) (· = ∅)]
          have hf1 : (S' \ V).powerset.filter (· = ∅) = {∅} := by
            ext U; simp only [𝒜                , 𝒢                  , 𝒳                   ]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ 𝕴                   _, h⟩⟩
          have hf2 : (S' \ V).powerset.filter (fun U => ¬ U = ∅) = (S' \ V).powerset.filter 𝓪               := by
            ext U; simp [𝓁                           ]
          rw [hf1, hf2, 𝓽                   ]
          simp only [↓reduceIte, one_mul, 𝕧                 ]
          have hneg : ∑ U ∈ (S' \ V).powerset.filter 𝓪              ,
              (if U = ∅ then (1 : R) else - (hSeq U.card : R)) * (matchWeight x V * (wSeq ((S' \ V) \ U).card : R)) =
              - (matchWeight x V * ∑ U ∈ (S' \ V).powerset.filter 𝓪              ,
                  (hSeq U.card : R) * (wSeq ((S' \ V) \ U).card : R)) := by
            rw [𝓈             , ← 𝓑                     ]
            apply 𝒩                rfl
            intro U hU
            have hne : U ≠ ∅ := 𝓁.mp                            (𝒜.mp                 hU).2
            simp only [hne, ↓reduceIte]; ring
          rw [hneg]
          ring
        rw [hswap]
        have hS'_pow : S'.powerset = S.powerset.filter (fun V => a ∉ V) := by
          ext V; simp only [𝒢                  , 𝒜                , S', 𝕤                  ]
        rw [hS'_pow]
        apply 𝒩                rfl
        intro V hV
        let T := S' \ V
        have hTcard : (S \ V).card = T.card + 1 := by
          have hs : S \ V = insert a T := by
            have haV : a ∉ V := (𝒜.mp                 hV).2
            ext u; simp only [T, S', 𝒱               , 𝒬                , 𝒯               ]
            constructor
            · rintro ⟨huS, huV⟩
              by_cases hua : u = a
              · exact Or.inl hua
              · exact Or.inr ⟨⟨hua, huS⟩, huV⟩
            · rintro (rfl | ⟨⟨_, huS⟩, huV⟩)
              · exact ⟨ha, haV⟩
              · exact ⟨huS, huV⟩
          have haT : a ∉ T := fun h => haS' (𝒶                   h)
          rw [hs, 𝓯                            haT]
        rw [hTcard]
        congr 1
        have hpartT : T.powerset.filter 𝓪               =
            (𝒾          1 (T.card + 1)).biUnion (fun k => T.powersetCard k) := by
          ext U
          simp only [𝒜                , 𝒢                  , 𝔂                 ,
            𝓅             , 𝒥                      ]
          constructor
          · rintro ⟨hUT, hUne⟩
            exact ⟨U.card, ⟨hUne.card_pos, Nat.lt_succ_of_le (𝕸                   hUT)⟩, hUT, rfl⟩
          · rintro ⟨k, ⟨hk1, _⟩, hUT, rfl⟩
            exact ⟨hUT, 𝓀.mp               hk1⟩
        rw [hpartT, 𝔩                 ]
        · have hterm : ∀ k ∈ 𝒾          1 (T.card + 1),
              ∑ U ∈ T.powersetCard k, (hSeq U.card : R) * (wSeq (T \ U).card : R) =
                ((T.card.choose k : ℤ) * hSeq k * wSeq (T.card - k) : R) := by
            intro k _
            have h1 : ∀ U ∈ T.powersetCard k,
                (hSeq U.card : R) * (wSeq (T \ U).card : R) = (hSeq k : R) * (wSeq (T.card - k) : R) := by
              intro U hU
              rw [𝒥                      ] at hU
              rw [hU.2, 𝓔                           hU.1, hU.2]
            rw [𝒩                rfl h1, 𝔲               , 𝔐                       , nsmul_eq_mul]
            push_cast; ring
          rw [𝒩                rfl hterm, wSeq_succ]
          push_cast; ring
        · intro i _ j _ hij
          dsimp only [𝔱             ]
          rw [𝔚                   ]
          intro B hB1 hB2
          rw [𝒥                      ] at hB1 hB2
          exact hij (hB1.2.symm.trans hB2.2)
      rw [hpart1, hpart2, add_comm]
      simpa only [not_not] using
        𝔀                                    S.powerset (fun V => a ∉ V)
          (fun V => matchWeight x V * (wSeq (S \ V).card : R))

lemma perm_fVal_eq_perm_gVal (hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1) {x : α → R}
    (hx : ∀ a b, a ≠ b → IsUnit (x a - x b)) {S : Finset α} (hSev : Even S.card) :
    permOn S (fVal x) = permOn S (fun a b => (2 * x b) * gVal x a b) := by
  rw [permOn_fVal_eq_match hinv hx S, permOn_gVal_eq_match hinv hx S]
  rw [𝕡                    S]
  · simp [wSeq_zero]
  · intro V hV hVS
    by_cases hne : (invSet V).Nonempty
    · have hVev := even_card_of_invSet_nonempty V hne
      have hVS_sub := 𝒢.mp                   hV
      have hlt : V.card < S.card := 𝔢                   (𝓭.mpr                            ⟨hVS_sub, hVS⟩)
      obtain ⟨s, hs⟩ := hSev
      obtain ⟨v, hv⟩ := hVev
      have hdiff : (S \ V).card = 2 * (s - v) := by
        rw [𝓔                           hVS_sub]; omega
      have hr : 1 ≤ s - v := by omega
      rw [hdiff, wSeq_even_pos (s - v) hr]
      simp
    · rw [𝕭                               ] at hne
      simp [matchWeight, hne]
  · intro h; exact (h (𝒢.mpr                   𝔑                )).elim

end PermDecomp

private theorem h1_proof : OMA.R_OeisA1818_conjecture2_R1.H1 := by
  intro p hp hne2
  let R := ZMod (p ^ 2)
  let x : Fin (p - 1) → R := fun i => (i.val : R) + 1
  have hinv : ∀ v : R, IsUnit v → v * v⁻¹ = 1 := 𝒪                   
  have hx : ∀ a b : Fin (p - 1), a ≠ b → IsUnit (x a - x b) := by
    intro a b hab
    have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
    by_cases hgt : b.val < a.val
    · have hsub : x a - x b = ((a.val - b.val : ℕ) : R) := by
        dsimp [x]
        rw [𝓧            hgt.le]
        ring
      rw [hsub, 𝔔                      ]
      have hpos : 0 < a.val - b.val := by omega
      have hlt : a.val - b.val < p := by omega
      exact ((hp.coprime_iff_not_dvd.mpr (𝔖                        hpos hlt)).symm).pow_right 2
    · have hlt_ab : a.val < b.val := by omega
      have hsub : x a - x b = - ((b.val - a.val : ℕ) : R) := by
        dsimp [x]
        rw [𝓧            hlt_ab.le]
        ring
      rw [hsub]
      apply IsUnit.neg
      rw [𝔔                      ]
      have hpos : 0 < b.val - a.val := by omega
      have hlt : b.val - a.val < p := by omega
      exact ((hp.coprime_iff_not_dvd.mpr (𝔖                        hpos hlt)).symm).pow_right 2
  have hev : Even (𝓖           : Finset (Fin (p - 1))).card := by
    rw [𝕵               , 𝓴               ]
    have hodd := hp.odd_of_ne_two hne2
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  let M1 : Matrix (Fin (p - 1)) (Fin (p - 1)) R :=
    fun i j => OeisA1818.fEntry (p := p) (i.val + 1) (j.val + 1)
  let M2 : Matrix (Fin (p - 1)) (Fin (p - 1)) R :=
    fun i j => if i = j then 0 else ((i.val : R) - j.val)⁻¹
  have hL : M1.permanent = permOn 𝓖           (fVal x) := by
    rw [← 𝔍                          M1, 𝓎               ]
    have hp_univ : permSet (𝓖           : Finset (Fin (p - 1))) = 𝓖           := by
      ext σ; simp [permSet]
    rw [permOn, hp_univ]
    apply 𝒩                rfl
    intro σ _
    apply 𝓦                 rfl
    intro i _
    rw [𝔓                     ]
    dsimp only [M1, fVal]
    unfold OeisA1818.fEntry
    by_cases h : i = σ i
    · have heq : i.val + 1 = (σ i).val + 1 := congrArg (fun k : Fin (p - 1) => k.val + 1) h
      rw [if_pos heq, if_pos h]
    · have hne_succ : i.val + 1 ≠ (σ i).val + 1 := fun heq => h (Fin.ext (by omega))
      rw [if_neg hne_succ, if_neg h]
      dsimp only [x]
      congr 1
      · push_cast; ring
      · congr 1; push_cast; ring
  have hR :
      (∏ i ∈ 𝒰            (p - 1), 2 * ((i : R) + 1)) * M2.permanent =
        permOn 𝓖           (fun a b => (2 * x b) * gVal x a b) := by
    rw [← 𝔍                          M2, 𝓎               ]
    have hp_univ : permSet (𝓖           : Finset (Fin (p - 1))) = 𝓖           := by
      ext σ; simp [permSet]
    rw [permOn, hp_univ, 𝓈             ]
    have hprod_eq : (∏ i ∈ 𝒰            (p - 1), 2 * ((i : R) + 1)) = ∏ i : Fin (p - 1), 2 * x i := by
      rw [← Fin.prod_univ_eq_prod_range (fun i => 2 * ((i : R) + 1)) (p - 1)]
    rw [hprod_eq]
    apply 𝒩                rfl
    intro σ _
    have hσ_prod : (∏ i : Fin (p - 1), 2 * x i) = ∏ i : Fin (p - 1), 2 * x (σ i) := by
      symm; exact 𝕓                  σ _ _ (fun _ => rfl)
    rw [hσ_prod, ← 𝕪                      ]
    apply 𝓦                 rfl
    intro i _
    rw [𝔓                     ]
    dsimp only [M2, gVal]
    by_cases h : i = σ i
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have hsub : (i.val : R) - (σ i).val = x i - x (σ i) := by dsimp only [x]; ring
      rw [hsub]
  change M1.permanent = (∏ i ∈ 𝒰            (p - 1), 2 * ((i : R) + 1)) * M2.permanent
  rw [hL, hR]
  exact perm_fVal_eq_perm_gVal hinv hx hev
end

namespace OMA.R_OeisA1818_conjecture2_R1_H2_R1

open Finset Equiv

private lemma signed_permanent {n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin n) (Fin n) R) (diag : ∀ i, C i i = 0)
    (cancel : ∀ c : Multiset ℕ, (∃ k ∈ c, 3 ≤ k) →
      (∑ σ ∈ univ.filter (fun σ : Perm (Fin n) => σ.cycleType = c), ∏ i, C (σ i) i) = 0) :
    C.det = (-1 : R)^(n/2) * C.permanent := by
  classical
  let w (σ : Perm (Fin n)) : R := ∏ i, C (σ i) i
  let u : R := (-1 : R)^(n/2)
  let eps (σ : Perm (Fin n)) : R := ((Perm.sign σ : ℤ) : R)
  let typ (σ : Perm (Fin n)) := σ.cycleType
  let types := univ.image typ
  have parts (f : Perm (Fin n) → R) :
      (∑ σ, f σ) = ∑ c ∈ types, ∑ σ ∈ univ.filter (fun σ => typ σ = c), f σ :=
    (sum_fiberwise_of_maps_to (fun σ hσ => mem_image_of_mem typ hσ) f).symm
  rw [𝔪                , 𝓎               ]
  change (∑ σ, eps σ * w σ) = u * ∑ σ, w σ
  rw [parts (fun σ => eps σ * w σ), parts w, mul_sum]
  apply sum_congr rfl
  intro c hc
  by_cases long : ∃ k ∈ c, 3 ≤ k
  · let v : R := ((((-1 : ℤˣ) ^ (c.sum+c.card) : ℤˣ) : ℤ) : R)
    have same : ∀ σ ∈ univ.filter (fun σ => typ σ = c), eps σ * w σ = v * w σ := by
      intro σ hσ
      have eq : σ.cycleType = c := (mem_filter.mp hσ).2
      dsimp [eps, v]
      rw [σ.sign_of_cycleType, eq]
      simp [Units.val_pow_eq_pow_val]
    rw [sum_congr rfl same, ←mul_sum]
    have vanish : (∑ σ ∈ univ.filter (fun σ => typ σ = c), w σ) = 0 := cancel c long
    rw [vanish, mul_zero, mul_zero]
  · rw [mul_sum]
    apply sum_congr rfl
    intro σ hσ
    have eq : σ.cycleType = c := (mem_filter.mp hσ).2
    by_cases fixed : ∃ i, σ i = i
    · obtain ⟨i,hi⟩ := fixed
      have zero : w σ = 0 := prod_eq_zero (mem_univ i) (by rw [hi, diag])
      rw [zero, mul_zero, mul_zero]
    · have twos : σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
        apply Multiset.eq_replicate_card.mpr
        intro k hk
        have hlow := Perm.two_le_of_mem_cycleType hk
        have hhigh : ¬ 3 ≤ k := fun h => long ⟨k, eq ▸ hk, h⟩
        omega
      have nofix : IsEmpty (𝕐                    σ) := ⟨fun x => fixed ⟨x.val,x.property⟩⟩
      have hz := 𝕔.mpr                        nofix
      have sign := Perm.sign_of_cycleType_eq_replicate zero_lt_two twos
      have e : eps σ = u := by
        dsimp [eps,u]
        rw [sign, if_neg (Nat.not_odd_iff.mpr rfl), hz]
        simp [Units.val_pow_eq_pow_val]
      rw [e]

-- Cancellation is required separately for each cycle type containing a long cycle.
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
    let C : Matrix (Fin (p-1)) (Fin (p-1)) (ZMod (p^2)) := fun i j =>
      if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹
    ∀ c : Multiset ℕ, (∃ k ∈ c, 3 ≤ k) →
      (∑ σ ∈ 𝓖.filter           (fun σ : Equiv.Perm (Fin (p-1)) => σ.cycleType = c),
        ∏ i, C (σ i) i) = 0

-- The determinant of the reciprocal-difference matrix is one modulo p squared.
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
    let C : Matrix (Fin (p-1)) (Fin (p-1)) (ZMod (p^2)) := fun i j =>
      if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹
    C.det = 1

theorem main : H1 → H2 → OMA.R_OeisA1818_conjecture2_R1.H2 := by
  intro cancellation determinant p hp hn
  let C : Matrix (Fin (p-1)) (Fin (p-1)) (ZMod (p^2)) := fun i j =>
      if i=j then 0 else ((i.val : ZMod (p^2)) - j.val)⁻¹
  have relation := signed_permanent C (fun i => by simp [C]) (cancellation p hp hn)
  have detOne : C.det = 1 := determinant p hp hn
  rw [detOne] at relation
  change C.permanent = _
  let h := (p-1)/2
  calc
    C.permanent = ((-1 : ZMod (p^2))^h * (-1)^h) * C.permanent := by
      rw [←mul_pow]; simp
    _ = (-1)^h * 1 := by rw [mul_assoc, ←relation]
    _ = _ := mul_one _

end OMA.R_OeisA1818_conjecture2_R1_H2_R1

section
open Finset Equiv

private lemma split_kernel {N : ℕ} {a b z : ZMod N}
    (haz : IsUnit (z-a)) (hbz : IsUnit (b-z)) (hba : IsUnit (b-a)) :
    (b-z)⁻¹*(z-a)⁻¹ = (b-a)⁻¹*((b-z)⁻¹+(z-a)⁻¹) := by
  calc
    _ = ((b-a)⁻¹*(b-a))*((b-z)⁻¹*(z-a)⁻¹) := by rw [𝓾                    _ hba,one_mul]
    _ = (b-a)⁻¹*((b-z)⁻¹*((z-a)*(z-a)⁻¹) + (z-a)⁻¹*((b-z)*(b-z)⁻¹)) := by ring
    _ = _ := by rw [𝒪                    _ haz,𝒪                    _ hbz,mul_one,mul_one]

-- Insertion redirects precisely the edge from the predecessor of x to x.
private lemma insert_weight {n : ℕ} {R : Type*} [CommRing R]
    (C : Fin (n+1) → Fin (n+1) → R)
    (three : ∀ x a : Fin n, x ≠ a → C x.succ 0*C 0 a.succ =
      C x.succ a.succ*(C x.succ 0+C 0 a.succ))
    (e : Perm (Fin n)) (x : Fin n) (moves : e x ≠ x) :
    (∏ i, C (Perm.decomposeFin.symm (x.succ,e) i) i) =
      (∏ i : Fin n, C (e i).succ i.succ) * (C x.succ 0 + C 0 (e.symm x).succ) := by
  classical
  let j := e.symm x
  have ej : e j = x := e.apply_symm_apply x
  have diff : x ≠ j := fun h => moves ((congrArg e h).trans ej)
  let D (i : Fin n) := C (e i).succ i.succ
  let D' (i : Fin n) := C (Perm.decomposeFin.symm (x.succ,e) i.succ) i.succ
  have pivot : D' j = C 0 j.succ := by simp [D',ej]
  have rest : ∏ i ∈ univ.erase j, D' i = ∏ i ∈ univ.erase j, D i := by
    apply prod_congr rfl
    intro i hi
    have ne := (mem_erase.mp hi).1
    have ex : e i ≠ x := fun h => ne (e.injective (h.trans ej.symm))
    simp [D',D,swap_apply_def,ex]
  rw [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero]
  change C x.succ 0*(∏ i, D' i) = (∏ i,D i)*(C x.succ 0+C 0 j.succ)
  rw [←mul_prod_erase univ D' (mem_univ j),←mul_prod_erase univ D (mem_univ j),
    pivot,rest]
  change C x.succ 0*(C 0 j.succ*_) = (C (e j).succ j.succ*_)*_
  rw [ej,←mul_assoc,three x j diff]
  ring

-- Conjugation by the old permutation takes the insertion point x to e x.
private lemma insertion_type {n : ℕ} (e : Perm (Fin n)) (x : Fin n) :
    (Perm.decomposeFin.symm (x.succ,e)).cycleType =
      (Perm.decomposeFin.symm ((e x).succ,e)).cycleType := by
  let g := Perm.decomposeFin.symm (0,e)
  apply Perm.isConj_iff_cycleType_eq.mp
  apply isConj_iff.mpr
  refine ⟨g, (mul_inv_eq_iff_eq_mul).mpr ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [g,Perm.mul_apply]
  · simp only [Perm.mul_apply,Perm.decomposeFin_symm_apply_succ]
    rw [g.injective.map_swap]
    simp [g]

private lemma sum_predecessor {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (e : Perm α) (S : Finset α) (stable : ∀ x, x ∈ S ↔ e x ∈ S) (f : α → R) :
    ∑ x ∈ S, (f x-f (e.symm x)) = 0 := by
  rw [sum_sub_distrib,sub_eq_zero]
  apply sum_bij (fun x _ => e x)
  · intro x hx; exact (stable x).mp hx
  · intro a _ b _ h; exact e.injective h
  · intro x hx; exact ⟨e.symm x,(stable _).mpr (by simpa using hx),e.apply_symm_apply _⟩
  · intro x _; simp

private lemma pivot_zero {n : ℕ} {R : Type*} [CommRing R] (C : Fin (n+1) → Fin (n+1) → R)
    (skew : ∀ i : Fin n, C 0 i.succ = -C i.succ 0)
    (three : ∀ x a : Fin n, x ≠ a → C x.succ 0*C 0 a.succ =
      C x.succ a.succ*(C x.succ 0+C 0 a.succ)) (c : Multiset ℕ) :
    (∑ σ : Perm (Fin (n+1)), if σ.cycleType = c ∧ σ (σ 0) ≠ 0 then ∏ i, C (σ i) i else 0) = 0 := by
  classical
  let F (σ : Perm (Fin (n+1))) := if σ.cycleType=c ∧ σ (σ 0) ≠ 0 then ∏ i,C (σ i) i else 0
  change ∑ σ, F σ = 0
  rw [←Perm.decomposeFin.symm.sum_comp F,𝕒                    ,sum_comm]
  apply sum_eq_zero
  intro e _
  rw [Fin.sum_univ_succ]
  have zero : F (Perm.decomposeFin.symm (0,e)) = 0 := by simp [F]
  rw [zero,zero_add]
  let ins (x : Fin n) := Perm.decomposeFin.symm (x.succ,e)
  let S := univ.filter (fun x => (ins x).cycleType=c ∧ e x ≠ x)
  have mem (x : Fin n) : x ∈ S ↔ (ins x).cycleType=c ∧ e x ≠ x := by simp [S]
  have flag (x : Fin n) : ins x (ins x 0) ≠ 0 ↔ e x ≠ x := by
    by_cases h : e x=x <;> simp [ins,h,swap_apply_def]
  have stable (x : Fin n) : x ∈ S ↔ e x ∈ S := by
    rw [mem,mem,insertion_type e x]
    simp only [ne_eq,Equiv.apply_eq_iff_eq]
    rfl
  let W := ∏ i : Fin n, C (e i).succ i.succ
  calc
    _ = ∑ x ∈ S, ∏ i,C (ins x i) i := by
      dsimp only [S]
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      change F (ins x) = _
      simp only [F,flag]
    _ = ∑ x ∈ S, W*(C x.succ 0-C (e.symm x).succ 0) := by
      apply sum_congr rfl
      intro x hx
      rw [show ins x = Perm.decomposeFin.symm (x.succ,e) by rfl,insert_weight C three e x ((mem x).1 hx).2,skew]
      simp only [W,sub_eq_add_neg]
    _ = 0 := by
      rw [←mul_sum,sum_predecessor e S stable (fun x => C x.succ 0),mul_zero]

private lemma pivot_at {n : ℕ} {R : Type*} [CommRing R] (C : Fin (n+1) → Fin (n+1) → R)
    (skew : ∀ i j, i ≠ j → C i j = -C j i)
    (three : ∀ i j z, i ≠ j → i ≠ z → z ≠ j →
      C i z*C z j = C i j*(C i z+C z j)) (c : Multiset ℕ) (a : Fin (n+1)) :
    (∑ σ : Perm (Fin (n+1)), if σ.cycleType = c ∧ σ (σ a) ≠ a then ∏ i, C (σ i) i else 0) = 0 := by
  classical
  let g := swap 0 a
  have g0 : g 0 = a := swap_apply_left _ _
  let D (i j : Fin (n+1)) := C (g i) (g j)
  have sk (i : Fin n) : D 0 i.succ = -D i.succ 0 :=
    skew _ _ (g.injective.ne (Fin.succ_ne_zero i).symm)
  have tr (x y : Fin n) (ne : x ≠ y) : D x.succ 0*D 0 y.succ = D x.succ y.succ*(D x.succ 0+D 0 y.succ) :=
    three _ _ _ (g.injective.ne (Fin.succ_injective _ |>.ne ne))
      (g.injective.ne (Fin.succ_ne_zero _)) (g.injective.ne (Fin.succ_ne_zero _).symm)
  let F (σ : Perm (Fin (n+1))) := if σ.cycleType = c ∧ σ (σ a) ≠ a then ∏ i,C (σ i) i else 0
  change ∑ σ, F σ = 0
  rw [←g.permCongr.sum_comp F]
  apply Eq.trans _ (pivot_zero D sk tr c)
  apply sum_congr rfl
  intro σ _
  have conj : g*σ*g⁻¹ = g.permCongr σ := by ext i; rfl
  have ty := Perm.isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨g,conj⟩)
  have flag : g.permCongr σ (g.permCongr σ a) ≠ a ↔ σ (σ 0) ≠ 0 := by
    rw [←g0]
    simp
  dsimp only [F]
  simp only [←ty,flag]
  split_ifs
  · rw [←Equiv.prod_comp g (fun i => C (g.permCongr σ i) i)]
    simp [D]
  · rfl

private theorem class_sum {n p : ℕ} (hp : p.Prime) (small : n+1 < p)
    (C : Fin (n+1) → Fin (n+1) → ZMod (p^2))
    (skew : ∀ i j, i ≠ j → C i j = -C j i)
    (three : ∀ i j z, i ≠ j → i ≠ z → z ≠ j →
      C i z*C z j = C i j*(C i z+C z j))
    (c : Multiset ℕ) (long : ∃ k ∈ c, 3 ≤ k) :
    (∑ σ ∈ univ.filter (fun σ : Perm (Fin (n+1)) => σ.cycleType=c), ∏ i,C (σ i) i) = 0 := by
  classical
  let P := univ.filter (fun σ : Perm (Fin (n+1)) => σ.cycleType=c)
  let W (σ : Perm (Fin (n+1))) := ∏ i,C (σ i) i
  change (∑ σ ∈ P, W σ) = 0
  rcases P.eq_empty_or_nonempty with empty|⟨τ,hτ⟩
  · simp [empty]
  have tc : τ.cycleType=c := (mem_filter.mp hτ).2
  let m := (τ^2).support.card
  have pos : 0 < m := by
    by_contra! z
    have empty : (τ^2).support = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    have id : τ^2 = 1 := by
      apply Equiv.ext
      intro i
      change (τ^2) i = i
      by_contra ne
      have mem : i ∈ (τ^2).support := Perm.mem_support.mpr ne
      simp [empty] at mem
    obtain ⟨k,hk,h3⟩ := long
    have dvd := (Perm.dvd_of_mem_cycleType (tc ▸ hk)).trans (orderOf_dvd_of_pow_eq_one id)
    have le := 𝓥             (by decide : 0 < 2) dvd
    omega
  have mp : m < p := (show m ≤ n+1 by simpa [m] using (τ^2).support.card_le_univ).trans_lt small
  have unit : IsUnit (m : ZMod (p^2)) := (𝒷                                   hp (by decide)).mpr
    (fun h => (𝓥             pos h).not_gt mp)
  have mult (σ : Perm (Fin (n+1))) (hσ : σ ∈ P) : (σ^2).support.card = m := by
    have same : σ.cycleType=τ.cycleType := (mem_filter.mp hσ).2.trans tc.symm
    have conj := Perm.isConj_iff_cycleType_eq.mpr same
    rw [←Perm.sum_cycleType]
    dsimp only [m]
    rw [←Perm.sum_cycleType]
    exact congrArg Multiset.sum (Perm.isConj_iff_cycleType_eq.mp (conj.pow 2))
  have each (a : Fin (n+1)) :
      (∑ σ ∈ P, if σ (σ a) ≠ a then W σ else 0) = 0 := by
    dsimp only [P]
    rw [sum_filter]
    simpa only [W,ite_and] using pivot_at C skew three c a
  have all : (m:ZMod (p^2))*(∑ σ ∈ P,W σ)=0 := calc
    _ = ∑ σ ∈ P, ∑ a : Fin (n+1), if σ (σ a) ≠ a then W σ else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro σ hσ
      rw [←sum_filter]
      have setEq : (univ.filter fun a => σ (σ a) ≠ a) = (σ^2).support := by
        ext i; simp [Perm.mem_support,pow_two,Perm.mul_apply]
      rw [setEq,sum_const,nsmul_eq_mul,mult σ hσ]
    _ = _ := by rw [sum_comm]; exact sum_eq_zero (fun a _ => each a)
  calc
    _ = ((m:ZMod (p^2))⁻¹*(m:ZMod (p^2)))*(∑ σ ∈ P,W σ) := by rw [𝓾                    _ unit,one_mul]
    _ = 0 := by rw [mul_assoc,all,mul_zero]

private lemma differences_unit {p d : ℕ} (hp : p.Prime) (size : d ≤ p)
    (i j : Fin d) (ne : i ≠ j) : IsUnit ((i.val : ZMod (p^2))-j.val) := by
  have dir (x y : Fin d) (h : y.val < x.val) : IsUnit ((x.val : ZMod (p^2))-y.val) := by
    rw [←𝓧            h.le]
    apply (𝒷                                   hp (by decide)).mpr
    intro hd
    have low := 𝓥             (Nat.sub_pos_of_lt h) hd
    have high := x.isLt
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with h|h
  · have neg := (dir j i h).neg
    simpa only [neg_sub] using neg
  · exact dir i j h

private theorem cycle_cancel (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) :
    let C : Matrix (Fin (p-1)) (Fin (p-1)) (ZMod (p^2)) := fun i j =>
      if i=j then 0 else ((i.val : ZMod (p^2))-j.val)⁻¹
    ∀ c : Multiset ℕ, (∃ k ∈ c, 3 ≤ k) →
      (∑ σ ∈ univ.filter (fun σ : Perm (Fin (p-1)) => σ.cycleType=c), ∏ i,C (σ i) i) = 0 := by
  have pp := hp.two_le
  obtain ⟨n,rfl⟩ : ∃ n, p=n+2 := ⟨p-2,by omega⟩
  let C (i j : Fin (n+1)) : ZMod ((n+2)^2) := if i=j then 0 else ((i.val : ZMod ((n+2)^2))-j.val)⁻¹
  have diff := differences_unit hp (show n+1 ≤ n+2 by omega)
  have sk (i j : Fin (n+1)) (ne : i ≠ j) : C i j = -C j i := by
    dsimp only [C]
    rw [if_neg ne,if_neg ne.symm]
    apply 𝓋                        
    rw [←neg_sub (j.val : ZMod ((n+2)^2)) i.val,neg_mul_neg,𝒪                    _ (diff _ _ ne.symm)]
  have tr (i j z : Fin (n+1)) (ij : i ≠ j) (iz : i ≠ z) (zj : z ≠ j) :
      C i z*C z j = C i j*(C i z+C z j) := by
    simp only [C,if_neg ij,if_neg iz,if_neg zj]
    exact split_kernel (diff _ _ zj) (diff _ _ iz) (diff _ _ ij)
  exact fun c h => class_sum hp (show n+1 < n+2 by omega) C sk tr c h

private theorem h2_h1_proof : OMA.R_OeisA1818_conjecture2_R1_H2_R1.H1 := by
  exact cycle_cancel
end

section
namespace OMA.SunCauchyDet

open Finset

-- The product of the positive odd integers is the odd part of (2m)!.
private lemma odd_factorial (m : ℕ) :
    (∏ i ∈ range m, (2*i+1))*2^m*m.factorial=(2*m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,pow_succ,𝔅                 ,show 2*(m+1)=2*m+1+1 by omega,
      𝔅                 ,𝔅                 ,←ih]
    ring

private lemma odd_binomial (m : ℕ) :
    2^(2*m)*(∏ i ∈ range m, (2*i+1))^2 =
      (2*m).factorial*(2*m).choose m := by
  have fac := odd_factorial m
  have comb := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m=m by omega] at comb
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (𝔶                 m) (𝔶                 m))
  let O : ℕ := ∏ i ∈ range m, (2*i+1)
  change 2^(2*m)*O^2*(m.factorial*m.factorial) = _
  calc _ = (O*2^m*m.factorial)^2 := by rw [two_mul,pow_add]; ring
       _ = _ := by rw [show O*2^m*m.factorial=(2*m).factorial from fac,pow_two]; nlinarith only [congrArg (fun t => (2*m).factorial*t) comb]

-- The even list of odd eigenvalues comes in opposite pairs.
private lemma odd_spectrum {R : Type*} [CommRing R] (m : ℕ) :
    (∏ i : Fin (2*m), (2*(i.val:R)+1-2*(m:R))) =
      (-1:R)^m * (((∏ i ∈ range m, (2*i+1)):ℕ):R)^2 := by
  let f (i:ℕ) := (2*(i:R)+1-2*(m:R))
  let g (i:ℕ) := (2*(i:R)+1)
  have cast : (((∏ i ∈ range m, (2*i+1)):ℕ):R) = ∏ i ∈ range m,g i := by
    simp [g]
  rw [cast]
  change (∏ i : Fin (2*m),f i.val) = _
  rw [Fin.prod_univ_eq_prod_range, two_mul m,prod_range_add]
  have left : (∏ i ∈ range m,f i)=∏ i ∈ range m, (-1:R)*g i := by
    rw [←prod_range_reflect f m]
    apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    dsimp [f,g]
    push_cast [𝓧            (show i+1 ≤ m by omega), 𝓧            (show i ≤ m-1 by omega),
      𝓧            (show 1 ≤ m by omega)]
    ring
  have right : (∏ i ∈ range m,f (m+i))=∏ i ∈ range m,g i := by
    apply prod_congr rfl
    intro i _
    dsimp [f,g]
    push_cast
    ring
  rw [left,right,prod_mul_distrib]
  simp only [prod_const,card_range,pow_two]
  ring

private lemma prime_nil (p : ℕ) : (p : ZMod (p^2))^2 = 0 := by
  rw [←𝓺           ,𝓳                ]

private lemma nat_unit {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    IsUnit (k : ZMod (p^2)) := (𝒷                                   hp (by decide)).mpr
      (fun h => (𝓥             hk h).not_gt hkp)

-- Multiplying the successive binomial factors leaves only the linear harmonic term.
private lemma binomial_first_order {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (-1 : ZMod (p^2))^k * ((p-1).choose k : ℕ) =
      1-(p : ZMod (p^2))*∑ i ∈ range k, ((i+1:ℕ) : ZMod (p^2))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t : ZMod (p^2) := ((k+1:ℕ):ZMod (p^2))
    have unit := nat_unit hp (𝔇            k) hk
    have eq : (((p-1).choose (k+1):ℕ):ZMod (p^2))*t =
        (((p-1).choose k:ℕ):ZMod (p^2))*((p:ZMod (p^2))-t) := by
      have cast := congrArg (fun n : ℕ => (n:ZMod (p^2))) (Nat.choose_succ_right_eq (p-1) k)
      have sub : p-1-k=p-(k+1) := by omega
      rw [sub] at cast
      change (((p-1).choose (k+1)*(k+1) : ℕ) : ZMod (p^2)) = (((p-1).choose k*(p-(k+1)):ℕ):ZMod (p^2)) at cast
      simpa only [𝓨           ,𝓧            hk.le,t] using cast
    have next : (((p-1).choose (k+1):ℕ):ZMod (p^2)) =
        (((p-1).choose k:ℕ):ZMod (p^2))*((p:ZMod (p^2))*t⁻¹-1) := calc
      _ = ((((p-1).choose (k+1):ℕ):ZMod (p^2))*t)*t⁻¹ := by rw [mul_assoc,𝒪                    _ unit,mul_one]
      _ = _ := by rw [eq,mul_assoc,sub_mul,𝒪                    _ unit]
    let H : ZMod (p^2) := ∑ i ∈ range k, ((i+1:ℕ):ZMod (p^2))⁻¹
    have prev := ih (by omega : k < p)
    rw [pow_succ (-1:ZMod (p^2)),next,sum_range_succ]
    change (-1:ZMod (p^2))^k*(-1)*((((p-1).choose k:ℕ):ZMod (p^2))*((p:ZMod (p^2))*t⁻¹-1)) = 1-(p:ZMod (p^2))*(H+t⁻¹)
    calc _ = ((-1:ZMod (p^2))^k * (((p-1).choose k:ℕ):ZMod (p^2)))*(1-(p:ZMod (p^2))*t⁻¹) := by ring
         _ = (1-(p:ZMod (p^2))*H)*(1-(p:ZMod (p^2))*t⁻¹) := by rw [prev]
         _ = _ := by linear_combination H*t⁻¹ * (prime_nil p)

private lemma row_term {p k : ℕ} (hp : p.Prime) (hk : k+1 < p) :
    (p.choose (k+1) : ZMod (p^2)) = (p : ZMod (p^2))*(-1)^k*((k+1:ℕ):ZMod (p^2))⁻¹ := by
  have pp := hp.pos
  have eqn := Nat.add_one_mul_choose_eq (p-1) k
  rw [𝔳                  pp] at eqn
  let t := ((k+1:ℕ):ZMod (p^2))
  have u := nat_unit hp (𝔇            k) hk
  have cast : (p : ZMod (p^2))*((p-1).choose k:ℕ) = (p.choose (k+1):ℕ)*t := by
    simpa only [𝓨           ,t] using congrArg (fun v : ℕ => (v:ZMod (p^2))) eqn
  have h := binomial_first_order hp k (by omega)
  let H := ∑ i ∈ range k, ((i+1:ℕ):ZMod (p^2))⁻¹
  have sgn : ((-1:ZMod (p^2))^k)^2=1 := by rw [←pow_mul,𝕄           ,pow_mul]; simp
  have mul : (p : ZMod (p^2))*((p-1).choose k:ℕ)=(p : ZMod (p^2))*(-1)^k := by
    have mulh := congrArg (fun v : ZMod (p^2) => (p:ZMod (p^2)) * (-1)^k * v) h
    change (p:ZMod (p^2)) * (-1)^k * ((-1)^k*((p-1).choose k:ℕ)) =
      (p:ZMod (p^2)) * (-1)^k * (1-(p:ZMod (p^2))*H) at mulh
    linear_combination mulh - ((p:ZMod (p^2))*((p-1).choose k:ℕ))*sgn - ((-1:ZMod (p^2))^k*H)*(prime_nil p)
  calc _ = ((p.choose (k+1):ZMod (p^2))*t)*t⁻¹ := by rw [mul_assoc,𝒪                    _ u,mul_one]
       _ = _ := by rw [←cast,mul]

private lemma harmonic_pair {p : ℕ} (hp : p.Prime) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (total : a+b=p) :
    (p:ZMod (p^2))*((a:ZMod (p^2))⁻¹ + (b:ZMod (p^2))⁻¹) = 0 := by
  have ua := nat_unit hp ha (by omega)
  have ub := nat_unit hp hb (by omega)
  have eq : (a:ZMod (p^2))+(b:ZMod (p^2))=p := by rw [←𝔈           ,total]
  calc
    _ = (p:ZMod (p^2))*(((a:ZMod (p^2))+(b:ZMod (p^2)))*((a:ZMod (p^2))⁻¹*(b:ZMod (p^2))⁻¹)) := by
      rw [add_mul]
      rw [show (a:ZMod (p^2))*((a:ZMod (p^2))⁻¹*(b:ZMod (p^2))⁻¹) = (b:ZMod (p^2))⁻¹ by rw [←mul_assoc,𝒪                    _ ua,one_mul]]
      rw [show (b:ZMod (p^2))*((a:ZMod (p^2))⁻¹*(b:ZMod (p^2))⁻¹) = (a:ZMod (p^2))⁻¹ by rw [mul_left_comm,𝒪                    _ ub,mul_one]]
      ring
    _ = 0 := by rw [eq,←mul_assoc,←pow_two,prime_nil,zero_mul]

private lemma harmonic_all {p m : ℕ} (hp : p.Prime) (odd : 2*m+1=p) :
    (p:ZMod (p^2))*∑ i ∈ range (2*m), ((i+1:ℕ):ZMod (p^2))⁻¹ = 0 := by
  let f (i:ℕ) := (p:ZMod (p^2))*((i+1:ℕ):ZMod (p^2))⁻¹
  rw [mul_sum]
  change ∑ i ∈ range (2*m), f i = 0
  rw [two_mul,sum_range_add]
  rw [←sum_range_reflect (fun i => f (m+i)) m,←sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have il := mem_range.mp hi
  dsimp only [f]
  rw [←mul_add]
  exact harmonic_pair hp _ _ (by omega) (by omega) (by omega)

private lemma alternating {p m : ℕ} (hp : p.Prime) (odd : 2*m+1=p) :
    (∑ i ∈ range (2*m), (p:ZMod (p^2))*(-1)^i*((i+1:ℕ):ZMod (p^2))⁻¹) =
      -(p:ZMod (p^2))*(∑ j ∈ range m, ((j+1:ℕ):ZMod (p^2))⁻¹) := by
  let f (i:ℕ) := (p:ZMod (p^2))*((i+1:ℕ):ZMod (p^2))⁻¹
  let g (i:ℕ) := (p:ZMod (p^2))*(-1)^i*((i+1:ℕ):ZMod (p^2))⁻¹
  have layer (k : ℕ) (hk : k ≤ m) :
      (∑ i ∈ range (2*k),g i)=(∑ i ∈ range (2*k),f i)-(∑ j ∈ range k,f j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have ua := nat_unit hp (𝔇            k) (by omega : k+1 < p)
      have ub := nat_unit hp (by omega : 0 < 2*k+1+1) (by omega : 2*k+1+1 < p)
      let a := ((k+1:ℕ):ZMod (p^2))
      let b := ((2*k+1+1:ℕ):ZMod (p^2))
      have ba : b=2*a := by dsimp [b,a]; push_cast; ring
      have inv : 2*b⁻¹=a⁻¹ := calc
        _ = (2*b⁻¹)*(a*a⁻¹) := by rw [𝒪                    _ ua,mul_one]
        _ = (b*b⁻¹)*a⁻¹ := by rw [ba]; ring
        _ = _ := by rw [𝒪                    _ ub,one_mul]
      have evenpow : (-1:ZMod (p^2))^(2*k)=1 := by rw [pow_mul]; simp
      have evenVal : g (2*k)=f (2*k) := by simp [g,f,evenpow]
      have oddVal : g (2*k+1)= -f (2*k+1) := by simp [g,f,pow_succ (-1:ZMod (p^2)),evenpow]
      have halve : 2*f (2*k+1)=f k := by
        change 2*((p:ZMod (p^2))*b⁻¹)=(p:ZMod (p^2))*a⁻¹
        rw [mul_left_comm,inv]
      rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_succ,prev,evenVal,oddVal]
      linear_combination -halve
  have all := harmonic_all hp odd
  rw [mul_sum] at all
  change (∑ i ∈ range (2*m),g i) = _
  rw [layer m le_rfl,show (∑ i ∈ range (2*m),f i)=0 from all,zero_sub,neg_mul,mul_sum]

private theorem morley_mod_square {p m : ℕ} (hp : p.Prime) (odd : 2*m+1=p) :
    (-1 : ZMod (p^2))^m * ((2*m).choose m:ℕ) = (4 : ZMod (p^2))^(p-1) := by
  have p2 := hp.two_le
  have mpos : 0 < m := by omega
  let H := ∑ i ∈ range m, ((i+1:ℕ):ZMod (p^2))⁻¹
  have first := binomial_first_order hp m (by omega)
  rw [show p-1=2*m by omega] at first
  have total : (2:ZMod (p^2))^p =
      2+(∑ i ∈ range (2*m), (p:ZMod (p^2))*(-1)^i*((i+1:ℕ):ZMod (p^2))⁻¹) := by
    have raw := congrArg (fun z:ℕ => (z:ZMod (p^2))) (Nat.sum_range_choose p)
    simp only [Nat.cast_sum,𝓺           ,𝔒             ] at raw
    rw [←raw, sum_range_succ,𝕀              ,𝓱           ]
    let f (j : ℕ) := (p.choose j : ZMod (p^2))
    have mid : (∑ i ∈ range p, f i)=(∑ i ∈ range (2*m), f (i+1))+f 0 := calc
      _ = ∑ i ∈ range (2*m+1), f i := congrArg (fun v : ℕ => ∑ i ∈ range v, f i) odd.symm
      _ = _ := sum_range_succ' f _
    change (∑ i ∈ range p, f i)+1 = _
    rw [mid]
    simp only [f,Nat.choose_zero_right,𝓱           ]
    have terms : (∑ i ∈ range (2*m), (p.choose (i+1):ZMod (p^2))) =
      ∑ i ∈ range (2*m), (p:ZMod (p^2))*(-1)^i*((i+1:ℕ):ZMod (p^2))⁻¹ :=
      sum_congr rfl (fun i hi => row_term hp (by have := mem_range.mp hi; omega))
    rw [terms]
    ring
  rw [alternating hp odd] at total
  have half : 2*((2:ZMod (p^2))^(p-1)) = 2-(p:ZMod (p^2))*H := by
    have pow : (2:ZMod (p^2))^p=(2:ZMod (p^2))^(p-1)*2 := calc
      _ = (2:ZMod (p^2))^(p-1+1) := congrArg (fun e : ℕ => (2:ZMod (p^2))^e) (by omega)
      _ = _ := pow_succ _ _
    rw [pow] at total
    change _ = 2 + -(p:ZMod (p^2))*H at total
    linear_combination total
  have unit : IsUnit (2:ZMod (p^2)) := by
    simpa using nat_unit hp (by decide : 0<2) (by omega : 2<p)
  have four : IsUnit (4:ZMod (p^2)) := by convert unit.mul unit using 1 <;> norm_num
  have eqfour : (4:ZMod (p^2))^(p-1)=((2:ZMod (p^2))^(p-1))^2 := by
    rw [show (4:ZMod (p^2))=2^2 by norm_num,←pow_mul,𝕄           ,pow_mul]
  rw [eqfour,first]
  change 1-(p:ZMod (p^2))*H = _
  apply four.mul_left_cancel
  have squares := congrArg (fun z : ZMod (p^2) => z^2) half
  linear_combination -squares - H^2*(prime_nil p)

/-- Lift the nonzero residues to their Teichmüller representatives. Multiplying the
original determinant by the product of its nodes normalizes its degree to zero. -/
def H1 : Prop := ∀ m : ℕ, (2*m+1).Prime →
  let p := 2*m+1
  let C : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else ((i.val : ZMod (p^2))-j.val)⁻¹
  let y (i : Fin (2*m)) := ((i.val+1 : ℕ) : ZMod (p^2))^p
  let B : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else y i*(y i-y j)⁻¹
  ((2*m).factorial : ZMod (p^2))*C.det = B.det

/-- The normalized kernel on the lifted roots of unity has a Fourier eigenbasis.
Twice its eigenvalues run through the odd integers from 1-2m to 2m-1. -/
def H2 : Prop := ∀ m : ℕ, (2*m+1).Prime →
  let p := 2*m+1
  let y (i : Fin (2*m)) := ((i.val+1 : ℕ) : ZMod (p^2))^p
  let B : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else y i*(y i-y j)⁻¹
  ∃ V : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)), IsUnit V.det ∧
    ((2 : ZMod (p^2)) • B)*V =
      V*𝓜               (fun i : Fin (2*m) => 2*(i.val:ZMod (p^2))+1-2*m)

private theorem combine : H1 → H2 → OMA.R_OeisA1818_conjecture2_R1_H2_R1.H2 := by
  intro lift spectrum p hp hn
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hn
  have odd : 2*m+1=p := by omega
  subst p
  let p := 2*m+1
  let C : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else ((i.val : ZMod (p^2))-j.val)⁻¹
  let y (i : Fin (2*m)) := ((i.val+1 : ℕ) : ZMod (p^2))^p
  let B : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else y i*(y i-y j)⁻¹
  have hLift : ((2*m).factorial : ZMod (p^2))*C.det=B.det := lift m hp
  obtain ⟨V,vu,hV⟩ := spectrum m hp
  change ((2:ZMod (p^2)) • B)*V = V*𝓜              
    (fun i : Fin (2*m) => 2*(i.val:ZMod (p^2))+1-2*m) at hV
  have de := congrArg 𝕝          hV
  rw [𝓼             ,𝓼             ,𝕜              ,𝓿                  ,
    𝓴               ,odd_spectrum,mul_comm V.det] at de
  have pair := vu.mul_right_cancel de
  let O := (((∏ i ∈ range m, (2*i+1)):ℕ):ZMod (p^2))
  let L := ((2*m).factorial:ZMod (p^2))
  let A := ((2*m).choose m:ZMod (p^2))
  have hodd : (2:ZMod (p^2))^(2*m)*O^2=L*A := by
    simpa only [O,L,A,𝓨           ,𝓺           ,𝔒             ] using
      congrArg (fun z : ℕ => (z:ZMod (p^2))) (odd_binomial m)
  have mor : (-1:ZMod (p^2))^m*A=4^(2*m) := by simpa [p,A] using morley_mod_square hp (m:=m) rfl
  have comb : (4:ZMod (p^2))^(2*m)*B.det=L*(4:ZMod (p^2))^(2*m) := calc
    _ = (2:ZMod (p^2))^(2*m)*((2:ZMod (p^2))^(2*m)*B.det) := by
      rw [show (4:ZMod (p^2))=2*2 by norm_num,mul_pow,mul_assoc]
    _ = (-1:ZMod (p^2))^m*((2:ZMod (p^2))^(2*m)*O^2) := by rw [pair]; ring
    _ = _ := by rw [hodd,←mor]; ring
  have mp := hp.two_le
  have four : IsUnit (4:ZMod (p^2)) := by
    have u := nat_unit hp (by decide : 0<2) (by dsimp [p]; omega : 2<p)
    convert u.mul u using 1 <;> norm_num
  have lu : IsUnit L := by
    apply (𝒷                                   hp (by decide)).mpr
    exact fun h => ((Nat.Prime.dvd_factorial hp).mp h).not_gt (show 2*m<p by dsimp [p]; omega)
  rw [mul_comm L] at comb
  have b := (four.pow (2*m)).mul_left_cancel comb
  change C.det = 1
  apply lu.mul_left_cancel
  rw [mul_one]
  exact hLift.trans b

-- Dependence on the perturbations is affine when the step size squares to zero.
private def AffineStep {I R : Type*} [CommRing R] (t : R) (f : (I → R) → R) : Prop :=
  ∃ L : (I → R) →ₗ[R] R, ∀ h, f h = f 0 + t*L h

private lemma affine_const {I R : Type*} [CommRing R] (t r : R) :
    AffineStep (I:=I) t (fun _ => r) := ⟨0,by simp⟩

private lemma affine_add {I R : Type*} [CommRing R] {t : R} {f g : (I → R) → R}
    (hf : AffineStep t f) (hg : AffineStep t g) : AffineStep t (fun h => f h+g h) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  refine ⟨L+M,fun h => ?_⟩
  change f h+g h = f 0+g 0 + t*(L h+M h)
  rw [hL h,hM h]
  ring

private lemma affine_mul {I R : Type*} [CommRing R] {t : R} (nilp : t^2=0)
    {f g : (I → R) → R} (hf : AffineStep t f) (hg : AffineStep t g) :
    AffineStep t (fun h => f h*g h) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  refine ⟨f 0 • M + g 0 • L,fun h => ?_⟩
  change f h*g h = f 0*g 0 + t*(f 0*M h+g 0*L h)
  rw [hL h,hM h]
  linear_combination L h*M h*nilp

private lemma affine_inv {I : Type*} {n : ℕ} {t : ZMod n} (nilp : t^2=0)
    {f : (I → ZMod n) → ZMod n} (hf : AffineStep t f) (unit : IsUnit (f 0)) :
    AffineStep t (fun h => (f h)⁻¹) := by
  obtain ⟨L,hL⟩ := hf
  let b := (f 0)⁻¹
  have ub : f 0*b=1 := 𝒪                    _ unit
  refine ⟨(-b^2) • L,fun h => ?_⟩
  change (f h)⁻¹=b+t*(-b^2*L h)
  apply 𝓋                        
  rw [hL h]
  linear_combination (1-t*b*L h)*ub - b^2*(L h)^2*nilp

private lemma affine_det {I J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    {t : R} (nilp : t^2=0) (A : (I→R) → Matrix J J R)
    (lin : ∀ i j, AffineStep t (fun h => A h i j)) :
    AffineStep t (fun h => (A h).det) := by
  classical
  let S : Subsemiring ((I→R)→R) := {
    carrier := {f | AffineStep t f}
    zero_mem' := affine_const t 0
    one_mem' := affine_const t 1
    add_mem' := affine_add
    mul_mem' := affine_mul nilp }
  have prod (σ : Equiv.Perm J) : (fun h => ∏ i,A h (σ i) i) ∈ S := by
    have h := S.prod_mem (t:=univ) (f:=fun (i:J) (h:I→R) => A h (σ i) i) (fun i _ => lin (σ i) i)
    convert h using 1
    ext x
    simp only [𝕬                ]
  change (fun h => (A h).det) ∈ S
  let w (σ : Equiv.Perm J) (h : I→R) := ((Equiv.Perm.sign σ:ℤ):R)*(∏ i,A h (σ i) i)
  have val (σ : Equiv.Perm J) : w σ ∈ S := S.mul_mem (affine_const t ((Equiv.Perm.sign σ:ℤ):R)) (prod σ)
  have sum := S.sum_mem (t:=univ) (f:=w) (fun σ _ => val σ)
  convert sum using 1
  ext h
  simp [𝔪                ,w,𝕢               ]
-- The only permutation-invariant linear functional on the coordinate axes is
-- a multiple of their sum. Common rescaling annihilates that multiple here.
private lemma affine_stationary {I R : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [CommRing R]
    {t : R} {F : (I→R)→R} (lin : AffineStep t F)
    (unit : IsUnit (𝔄            I : R))
    (axis : ∀ i j : I, F (Pi.single i 1) = F (Pi.single j 1))
    (scale : F (fun _ => 1)=F 0) (h : I→R) : F h = F 0 := by
  classical
  obtain ⟨L,hL⟩ := lin
  let i₀ : I := Classical.choice ‹Nonempty I›
  let D := t • L
  have axes (i : I) : D (Pi.single i 1) = D (Pi.single i₀ 1) := by
    have eq := axis i i₀
    rw [hL (Pi.single i 1),hL (Pi.single i₀ 1)] at eq
    exact add_left_cancel eq
  have one : D (fun _ => 1) = 0 := by
    have e := hL (fun _ => 1)
    rw [scale] at e
    exact (add_eq_left.mp e.symm)
  have null : D (Pi.single i₀ 1) = 0 := by
    have sum := congrArg D (univ_sum_single (fun _ : I => (1:R)))
    rw [map_sum,one] at sum
    simp only [axes,sum_const,card_univ,nsmul_eq_mul] at sum
    apply unit.mul_left_cancel
    simpa only [mul_zero] using sum
  rw [hL h]
  suffices z : D h=0 by change F 0+D h=F 0; rw [z,add_zero]
  rw [←univ_sum_single h,map_sum]
  apply sum_eq_zero
  intro i _
  have e : Pi.single i (h i) = h i • Pi.single i (1:R) := by
    ext j
    by_cases eq : j=i <;> simp [eq,Pi.single_apply]
  rw [e,map_smul,axes,null,smul_zero]
private lemma nil_prime (p : ℕ) : (p:ZMod (p^2))^2=0 := by rw [←𝓺           ,𝓳                ]

-- Raising a representative to p is independent of its lift modulo p.
private lemma lift_pow_mod {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((a%p:ℕ):ZMod (p^2))^p = (a:ZMod (p^2))^p := by
  let x := ((a%p:ℕ):ZMod (p^2))
  let d := ((a/p:ℕ):ZMod (p^2))
  have rep : x+(p:ZMod (p^2))*d=(a:ZMod (p^2)) := by
    simpa only [x,d,𝔈           ,𝓨           ] using congrArg (fun v:ℕ => (v:ZMod (p^2))) (Nat.mod_add_div a p)
  have zero : ((p:ZMod (p^2))*d)^p=0 := by
    rw [mul_pow,pow_eq_zero_of_le (n:=p) hp.two_le (nil_prime p),zero_mul]
  obtain ⟨w,hw⟩ := (Commute.all x ((p:ZMod (p^2))*d)).exists_add_pow_prime_eq hp
  change x^p=_
  rw [←rep,hw,zero,add_zero]
  linear_combination -(x*d*w)*(nil_prime p)

private noncomputable def liftHom (p : ℕ) (hp : p.Prime) : ZMod p →* ZMod (p^2) where
  toFun z := (z.val : ZMod (p^2))^p
  map_one' := by haveI : Fact (1<p) := ⟨hp.one_lt⟩; rw [𝕼           ,𝓱           ,one_pow]
  map_mul' x y := by
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rw [𝕽           ,lift_pow_mod hp,𝓨           ,mul_pow]

private lemma lift_reduces (p : ℕ) (hp : p.Prime) (x : ZMod p) :
    𝓘            (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (liftHom p hp x) = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  change 𝓘            (dvd_pow_self p (by decide : 2≠0)) (ZMod p) ((x.val : ZMod (p^2))^p)=x
  rw [map_pow,map_natCast,𝓊                    ,𝕿            ]

private lemma delta_multiple (p : ℕ) (hp : p.Prime) (z : ZMod (p^2))
    (vanish : 𝓘            (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z=0) :
    ∃ d : ZMod (p^2), z=(p:ZMod (p^2))*d := by
  haveI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have v : (z.val:ZMod p)=0 := by
    simpa only [map_natCast] using ((𝓊                     z).symm ▸ vanish :
      𝓘            (dvd_pow_self p (by decide : 2≠0)) (ZMod p) (z.val : ZMod (p^2)) = 0)
  obtain ⟨k,hk⟩ := (𝓵                        _ _).mp v
  exact ⟨k, by calc z = (z.val:ZMod (p^2)) := (𝓊                     z).symm
                    _ = _ := by rw [hk,𝓨           ]⟩
private lemma unit_of_reduction_ne {p : ℕ} (hp : p.Prime) (z : ZMod (p^2))
    (nonzero : 𝓘            (dvd_pow_self p (by decide : 2≠0)) (ZMod p) z ≠ 0) : IsUnit z := by
  haveI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [←𝓊                     z]
  apply (𝒷                                   hp (by decide)).mpr
  intro dvd
  apply nonzero
  rw [←𝓊                     z,map_natCast]
  exact (𝓵                        _ _).mpr dvd

private noncomputable def residueIndex {d p : ℕ} (hp : p.Prime) (size : d+1=p) :
    Fin d ≃ (ZMod p)ˣ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have nonzero (i : Fin d) : ((i.val+1:ℕ):ZMod p) ≠ 0 := by
    intro hz
    have h := (𝓵                        (i.val+1) p).mp hz
    have tooBig := 𝓥             (𝔇            i.val) h
    have := i.isLt
    omega
  have pos (u : (ZMod p)ˣ) : 0 < (u:ZMod p).val := Nat.pos_of_ne_zero
    (fun e => u.ne_zero ((𝕾                _).mp e))
  refine {
    toFun := fun i => Units.mk0 _ (nonzero i)
    invFun := fun u => ⟨(u:ZMod p).val-1, by have := (u:ZMod p).val_lt; have := pos u; omega⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i
    apply Fin.ext
    change (((i.val+1:ℕ):ZMod p).val)-1=i.val
    rw [𝔘                      (by have := i.isLt; omega)]
    omega
  · intro u
    apply Units.ext
    change (((u:ZMod p).val-1+1:ℕ):ZMod p)=(u:ZMod p)
    rw [𝔳                  (pos u),𝓊                    ]

private lemma residueIndex_apply {d p : ℕ} (hp : p.Prime) (size : d+1=p) (i : Fin d) :
    ((residueIndex hp size i : (ZMod p)ˣ):ZMod p)=((i.val+1:ℕ):ZMod p) := rfl

private lemma lift_index {d p : ℕ} (hp : p.Prime) (size : d+1=p) (i : Fin d) :
    liftHom p hp ((residueIndex hp size i : (ZMod p)ˣ):ZMod p) =
      ((i.val+1:ℕ):ZMod (p^2))^p := by
  change (((((i.val+1:ℕ):ZMod p).val : ℕ):ZMod (p^2)))^p=_
  rw [𝔘                      (by have := i.isLt; omega)]
private lemma affine_sub {I R : Type*} [CommRing R] {t : R} {f g : (I → R) → R}
    (hf : AffineStep t f) (hg : AffineStep t g) : AffineStep t (fun h => f h-g h) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  refine ⟨L-M,fun h => ?_⟩
  change f h-g h = f 0-g 0 + t*(L h-M h)
  rw [hL h,hM h]
  ring

private noncomputable def kernelMatrix {I : Type*} [DecidableEq I] {n : ℕ} (x : I → ZMod n) :
    Matrix I I (ZMod n) := fun i j => if i=j then 0 else x i*(x i-x j)⁻¹

private lemma kernel_affine {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (y : I→ZMod n) {t : ZMod n} (nilp : t^2=0)
    (diff : ∀ i j, i≠j → IsUnit (y i-y j)) :
    AffineStep t (fun h => (kernelMatrix (fun i => y i*(1+t*h i))).det) := by
  apply affine_det nilp
  intro i j
  by_cases eq : i=j
  · subst j; simpa [kernelMatrix] using affine_const (I:=I) t 0
  have node (i : I) : AffineStep t (fun h => y i*(1+t*h i)) := by
    refine ⟨y i • LinearMap.proj i,fun h => ?_⟩
    change y i*(1+t*h i)=y i*(1+t*0)+t*(y i*h i)
    ring
  have delta := affine_sub (node i) (node j)
  have unit : IsUnit (y i*(1+t*(0 : I→ZMod n) i)-y j*(1+t*(0 : I→ZMod n) j)) := by
    simpa using diff i j eq
  simpa only [kernelMatrix,if_neg eq] using affine_mul nilp (node i) (affine_inv nilp delta unit)

private lemma kernel_scale {I : Type*} [DecidableEq I] {n : ℕ} (x : I→ZMod n) (z : ZMod n)
    (uz : IsUnit z) (diff : ∀ i j, i≠j → IsUnit (x i-x j)) :
    kernelMatrix (fun i => z*x i) = kernelMatrix x := by
  ext i j
  by_cases eq : i=j
  · simp [kernelMatrix,eq]
  simp only [kernelMatrix,if_neg eq,←mul_sub]
  have inv : (z*(x i-x j))⁻¹=z⁻¹*(x i-x j)⁻¹ := by
    apply 𝓋                        
    rw [mul_mul_mul_comm,𝒪                    _ uz,𝒪                    _ (diff _ _ eq),mul_one]
  rw [inv,mul_mul_mul_comm,𝒪                    _ uz,one_mul]

private lemma kernel_relabel {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (x : I→ZMod n) (e : Equiv.Perm I) :
    (kernelMatrix (fun i => x (e i))).det = (kernelMatrix x).det := by
  have eq : kernelMatrix (fun i => x (e i))=(kernelMatrix x).submatrix e e := by
    ext i j
    simp [kernelMatrix]
  rw [eq,𝕛                              ]

private lemma kernel_stationary {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ}
    (y : I→ZMod n) {t : ZMod n} (nilp : t^2=0) (card : IsUnit (𝔄            I : ZMod n))
    (transitive : ∀ a b : I, ∃ e : Equiv.Perm I, e a=b ∧ ∃ z : ZMod n, IsUnit z ∧ ∀ i, y (e i)=z*y i)
    (sep : ∀ (h : I→ZMod n) i j, i≠j → IsUnit (y i*(1+t*h i)-y j*(1+t*h j))) (h : I→ZMod n) :
    (kernelMatrix (fun i => y i*(1+t*h i))).det = (kernelMatrix y).det := by
  let X (v : I→ZMod n) (i:I) := y i*(1+t*v i)
  let F (v : I→ZMod n) := (kernelMatrix (X v)).det
  have zero : X 0=y := by ext i; simp [X]
  have diff (i j : I) (ij : i≠j) : IsUnit (y i-y j) := by simpa using sep 0 i j ij
  have lin : AffineStep t F := kernel_affine y nilp diff
  have axis (a b : I) : F (Pi.single a 1)=F (Pi.single b 1) := by
    obtain ⟨e,ea,z,uz,mul⟩ := transitive a b
    have re : (fun i => X (Pi.single b 1) (e i)) = fun i => z*X (Pi.single a 1) i := by
      ext i
      by_cases eq : i=a
      · subst i; simp [X,←ea,mul,mul_assoc]
      · have ne : e i ≠ b := ea ▸ e.injective.ne eq
        simp [X,Pi.single_eq_of_ne eq,Pi.single_eq_of_ne ne,mul]
    dsimp only [F]
    rw [←kernel_relabel (X (Pi.single b 1)) e,re,kernel_scale _ z uz (sep _)]
  have common : F (fun _ => 1)=F 0 := by
    dsimp only [F]
    rw [zero]
    have ux : IsUnit (1+t) := IsUnit.of_mul_eq_one (1-t) (by linear_combination -nilp)
    have eq : X (fun _ => 1) = fun i => (1+t)*y i := by ext i; simp [X,mul_comm]
    rw [eq,kernel_scale _ _ ux diff]
  have ans := affine_stationary lin card axis common h
  simpa only [F,zero] using ans

-- The normalized determinant at 1,...,d equals the determinant on their
-- multiplicative lifts. Multiplication permutes the nonzero residues transitively.
private lemma actual_lift {d p : ℕ} (hp : p.Prime) (size : d+1=p) :
    let a (i : Fin d) := ((i.val+1:ℕ) : ZMod (p^2))
    (kernelMatrix a).det = (kernelMatrix (fun i => (a i)^p)).det := by
  classical
  have pp := hp.two_le
  haveI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let r := residueIndex hp size
  let a (i:Fin d) := ((i.val+1:ℕ):ZMod (p^2))
  let y (i:Fin d) := liftHom p hp ((r i):(ZMod p))
  let red := 𝓘            (dvd_pow_self p (by decide : 2≠0)) (ZMod p)
  have yr (i:Fin d) : red (y i) = (r i:ZMod p) := lift_reduces p hp _
  have ar (i:Fin d) : red (a i) = (r i:ZMod p) := by rw [residueIndex_apply]; exact map_natCast red _
  have yu (i:Fin d) : IsUnit (y i) := (r i).isUnit.map (liftHom p hp)
  have transi (i j : Fin d) : ∃ e : Equiv.Perm (Fin d), e i=j ∧ ∃ z : ZMod (p^2), IsUnit z ∧ ∀ k, y (e k)=z*y k := by
    let b := (r j)*(r i)⁻¹
    let e := (r.trans (Equiv.mulLeft b)).trans r.symm
    have eq (k:Fin d) : r (e k)=b*r k := by simp [e]
    refine ⟨e,r.injective ?_,liftHom p hp (b:ZMod p),b.isUnit.map _,?_⟩
    · rw [eq]; simp [b]
    · intro k
      simp only [y,eq,Units.val_mul,map_mul]
  have card : IsUnit (𝔄            (Fin d):ZMod (p^2)) := by
    rw [𝓴               ]
    apply (𝒷                                   hp (by decide)).mpr
    intro dvd
    have := 𝓥             (by omega : 0 < d) dvd
    omega
  have sep (h:Fin d→ZMod (p^2)) (i j:Fin d) (ne:i≠j) :
      IsUnit (y i*(1+(p:ZMod (p^2))*h i)-y j*(1+(p:ZMod (p^2))*h j)) := by
    apply unit_of_reduction_ne hp
    change red _ ≠ 0
    simp only [map_sub,map_mul,map_add,map_one,map_natCast,𝓳                ,zero_mul,add_zero,mul_one,yr]
    exact sub_ne_zero.mpr (fun eq => ne (r.injective (Units.ext eq)))
  have offsets (i:Fin d) : ∃ b : ZMod (p^2), a i-y i=(p:ZMod (p^2))*b :=
    delta_multiple p hp _ (by change red _=0; rw [map_sub,ar,yr,sub_self])
  choose b hb using offsets
  let h (i:Fin d) := b i*(y i)⁻¹
  have rep : (fun i => y i*(1+(p:ZMod (p^2))*h i))=a := by
    ext i
    calc _ = y i+((p:ZMod (p^2))*b i)*(y i*(y i)⁻¹) := by dsimp only [h]; ring
         _ = _ := by rw [𝒪                    _ (yu i),mul_one,←hb]; ring
  have ans := kernel_stationary y (nil_prime p) card transi sep h
  rw [rep] at ans
  have yEq : y = fun i => (a i)^p := funext (lift_index hp size)
  rw [yEq] at ans
  exact ans

private theorem lift_input : ∀ m : ℕ, (2*m+1).Prime →
  let p := 2*m+1
  let C : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else ((i.val : ZMod (p^2))-j.val)⁻¹
  let y (i : Fin (2*m)) := ((i.val+1 : ℕ) : ZMod (p^2))^p
  let B : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else y i*(y i-y j)⁻¹
  ((2*m).factorial : ZMod (p^2))*C.det = B.det := by
  intro m hp
  let p := 2*m+1
  let a (i:Fin (2*m)) := ((i.val+1:ℕ):ZMod (p^2))
  let C : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else ((i.val : ZMod (p^2))-j.val)⁻¹
  have matrix : kernelMatrix a = 𝓜               a*C := by
    ext i j
    rw [𝔛                  ]
    by_cases eq : i=j
    · simp [C,kernelMatrix,eq]
    · simp [C,kernelMatrix,eq,a]
  have prod : (∏ i : Fin (2*m), a i) = ((2*m).factorial:ZMod (p^2)) := by
    change (∏ i : Fin (2*m), (((i.val+1):ℕ):ZMod (p^2)))=_
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1:ℕ):ZMod (p^2))) (2*m),←Nat.cast_prod,prod_range_add_one_eq_factorial]
  have h := actual_lift hp (d:=2*m) rfl
  change (kernelMatrix a).det = _ at h
  rw [matrix,𝓼             ,𝓿                  ,prod] at h
  exact h

-- Orthogonality over the ring modulo p² follows because a primitive character
-- value differs from one by a unit whenever its exponent is between 1 and p-2.
private lemma teich_orthogonal {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) (pos : 0<k) (lt : k<p-1) :
    (∑ x : (ZMod p)ˣ, (liftHom p hp (x:ZMod p))^k)=0 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,𝖀              ] at hg
  have ne : (g:ZMod p)^k ≠ 1 := by
    intro eq
    have unitEq : g^k=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using eq)
    have d := orderOf_dvd_of_pow_eq_one unitEq
    rw [hg] at d
    exact (𝓥             pos d).not_gt lt
  let v := liftHom p hp (g:ZMod p)
  have diff : IsUnit (v^k-1) := by
    apply unit_of_reduction_ne hp
    dsimp only [v]
    rw [map_sub,map_one,map_pow,lift_reduces]
    exact sub_ne_zero.mpr ne
  let f (x:(ZMod p)ˣ) := (liftHom p hp (x:ZMod p))^k
  have reindex := Equiv.sum_comp (Equiv.mulLeft g) f
  have scale : (∑ x, f (g*x))=v^k*∑ x,f x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    simp [f,v,mul_pow]
  change ∑ x,f (g*x)=∑ x,f x at reindex
  rw [scale] at reindex
  change (∑ x,f x)=0
  apply diff.mul_left_cancel
  rw [sub_mul,one_mul,reindex,sub_self,mul_zero]

private noncomputable def groupWeight {G : Type*} [CommGroup G] [DecidableEq G] {N : ℕ}
    (φ : G →* ZMod N) (g : G) : ZMod N := if g=1 then 0 else (1-φ g)⁻¹

private lemma inverse_pair {G : Type*} [CommGroup G] [DecidableEq G] {N : ℕ}
    (φ : G →* ZMod N) (nonzero : ∀ g : G, g≠1 → IsUnit (1-φ g)) {g : G} (h : g≠1) :
    groupWeight φ g + groupWeight φ g⁻¹ = 1 := by
  have h' : g⁻¹ ≠ 1 := by simpa only [ne_eq,inv_eq_one] using h
  let x := φ g
  let y := φ g⁻¹
  have xy : x*y=1 := by dsimp [x,y]; rw [←map_mul,mul_inv_cancel,map_one]
  have u : IsUnit (1-x) := nonzero g h
  have w := 𝒪                    _ u
  have yy : (1-y)⁻¹= -x*(1-x)⁻¹ := by
    apply 𝓋                        
    have e : (1-y)*(-x)=1-x := by linear_combination xy
    rw [←mul_assoc,e,w]
  simp only [groupWeight,if_neg h,if_neg h']
  change (1-x)⁻¹+(1-y)⁻¹=1
  rw [yy]
  linear_combination w

private lemma eigen_sums {G : Type*} [Fintype G] [CommGroup G] [DecidableEq G] {N : ℕ}
    (φ : G →* ZMod N) (nonzero : ∀ g : G, g≠1 → IsUnit (1-φ g)) (d : ℕ)
    (card : 𝔄            G = d) (orth : ∀ k : ℕ, 0<k → k<d → ∑ g : G, (φ g)^k=0)
    (k : ℕ) (hk : k<d) :
    2*(∑ g : G, groupWeight φ g*(φ g)^(k+1)) = 2*(k:ZMod N)+1-d := by
  classical
  let mu (k:ℕ) := ∑ g : G, groupWeight φ g*(φ g)^k
  have pair (g:G) : groupWeight φ g + groupWeight φ g⁻¹ = if g=1 then 0 else 1 := by
    by_cases h : g=1
    · simp [h,groupWeight]
    · simp [h,inverse_pair φ nonzero h]
  have base : 2*mu 0 = (d:ZMod N)-1 := by
    have re := Equiv.sum_comp (Equiv.inv G) (groupWeight φ)
    change (∑ i : G,groupWeight φ i⁻¹)=_ at re
    calc
      _ = (∑ g:G,groupWeight φ g)+(∑ g:G,groupWeight φ g⁻¹) := by rw [re,two_mul]; simp [mu]
      _ = ∑ g:G,(groupWeight φ g+groupWeight φ g⁻¹) := sum_add_distrib.symm
      _ = ∑ g:G,((1:ZMod N)-(if g=1 then 1 else 0)) := by
        apply sum_congr rfl; intro g _
        rw [pair]; split_ifs <;> simp
      _ = _ := by rw [sum_sub_distrib]; simp [card]
  have recurrence (j:ℕ) : mu j-mu (j+1) = (∑ g:G,(φ g)^j)-1 := by
    dsimp only [mu]
    rw [←sum_sub_distrib]
    have localEq (g:G) : groupWeight φ g*(φ g)^j-groupWeight φ g*(φ g)^(j+1) =
        (φ g)^j-(if g=1 then 1 else 0) := by
      by_cases h : g=1
      · simp [h,groupWeight]
      · simp only [groupWeight,if_neg h,sub_zero,pow_succ]
        have u := 𝓾                    _ (nonzero g h)
        linear_combination (φ g)^j*u
    simp_rw [localEq]
    rw [sum_sub_distrib]
    simp
  change 2*mu (k+1)=_
  induction k with
  | zero =>
    have recu := recurrence 0
    simp [card] at recu
    push_cast
    linear_combination base - 2*recu
  | succ k ih =>
    have prev := ih (by omega)
    have recu := recurrence (k+1)
    rw [orth _ (by omega) hk,zero_sub] at recu
    push_cast
    linear_combination prev - 2*recu

private lemma fourier_matrix {G : Type*} [Fintype G] [CommGroup G] [DecidableEq G] {N d : ℕ}
    (φ : G →* ZMod N) (r : Fin d ≃ G) (diff : ∀ a b : G, a≠b → IsUnit (φ a-φ b))
    (orth : ∀ k : ℕ, 0<k → k<d → ∑ g : G, (φ g)^k=0) :
    let y (i : Fin d) := φ (r i)
    ∃ V : Matrix (Fin d) (Fin d) (ZMod N), IsUnit V.det ∧
      ((2:ZMod N) • kernelMatrix y)*V =
        V*𝓜               (fun i : Fin d => 2*(i.val:ZMod N)+1-d) := by
  classical
  let y (i:Fin d) := φ (r i)
  let V := 𝓜               y*𝕗                  y
  have vu (g:G) : IsUnit (φ g) := (Group.isUnit g).map φ
  have nonzero (g:G) (h:g≠1) : IsUnit (1-φ g) := by simpa using diff 1 g (Ne.symm h)
  have eig := eigen_sums φ nonzero d ((𝕕                  r.symm).trans (𝓴                _)) orth
  refine ⟨V,?_,?_⟩
  · dsimp only [V]
    rw [𝓼             ,𝓿                  ,𝕚                     ]
    exact (IsUnit.prod_univ_iff.mpr fun i => vu _).mul
      (IsUnit.prod_univ_iff.mpr fun i => IsUnit.prod_iff.mpr fun j hj =>
        diff _ _ (r.injective.ne (ne_of_gt (mem_Ioi.mp hj))))
  have ve (i k : Fin d) : V i k = (y i)^(k.val+1) := by
    dsimp only [V]
    rw [𝔛                  ,𝕖                       ,pow_succ,mul_comm]
  have entry (i j : Fin d) : kernelMatrix y i j = groupWeight φ ((r i)⁻¹*r j) := by
    by_cases eq : i=j
    · simp [eq,kernelMatrix,groupWeight]
    have h : (r i)⁻¹*r j≠1 := by
      intro he
      apply eq
      apply r.injective
      simpa only [mul_inv_cancel_left,mul_one] using (congrArg (fun t : G => r i*t) he).symm
    simp only [kernelMatrix,if_neg eq,groupWeight,if_neg h]
    let z := φ ((r i)⁻¹*r j)
    have zy : y i*z=y j := by dsimp [y,z]; rw [←map_mul]; simp
    have split : y i-y j=y i*(1-z) := by rw [mul_sub,mul_one,zy]
    have inv : (y i*(1-z))⁻¹=(y i)⁻¹*(1-z)⁻¹ := by
      apply 𝓋                        
      rw [mul_mul_mul_comm,𝒪                    _ (vu _),𝒪                    _ (nonzero _ h),one_mul]
    change y i*(y i-y j)⁻¹ = (1-z)⁻¹
    rw [split,inv,←mul_assoc,𝒪                    _ (vu _),one_mul]
  ext i k
  rw [𝕙               ,𝕘                  ,ve]
  let e : G ≃ Fin d := (Equiv.mulLeft (r i)).trans r.symm
  let f (j:Fin d) := (2:ZMod N)*kernelMatrix y i j * (y j)^(k.val+1)
  change (∑ j, (2:ZMod N)*kernelMatrix y i j*V j k) = _
  simp_rw [ve]
  change (∑ j,f j)=_
  rw [←Equiv.sum_comp e f]
  have fact (g:G) : f (e g) = (y i)^(k.val+1)*(2*(groupWeight φ g*(φ g)^(k.val+1))) := by
    have rg : r (e g)=r i*g := by simp [e]
    dsimp only [f]
    rw [entry,rg,inv_mul_cancel_left]
    change 2*groupWeight φ g* (φ (r (e g)))^(k.val+1) = _
    rw [rg,map_mul,mul_pow]
    dsimp only [y]
    ring
  simp_rw [fact]
  rw [←mul_sum,←mul_sum,eig k.val k.isLt]

private theorem fourier_input : ∀ m : ℕ, (2*m+1).Prime →
  let p := 2*m+1
  let y (i : Fin (2*m)) := ((i.val+1 : ℕ) : ZMod (p^2))^p
  let B : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)) := fun i j =>
    if i=j then 0 else y i*(y i-y j)⁻¹
  ∃ V : Matrix (Fin (2*m)) (Fin (2*m)) (ZMod (p^2)), IsUnit V.det ∧
    ((2 : ZMod (p^2)) • B)*V =
      V*𝓜               (fun i : Fin (2*m) => 2*(i.val:ZMod (p^2))+1-2*m) := by
  intro m hp
  let d := 2*m
  let p := 2*m+1
  haveI : Fact p.Prime := ⟨hp⟩
  let r : Fin d ≃ (ZMod p)ˣ := residueIndex hp rfl
  let φ : (ZMod p)ˣ →* ZMod (p^2) := (liftHom p hp).comp (Units.coeHom (ZMod p))
  have diff (a b : (ZMod p)ˣ) (h : a≠b) : IsUnit (φ a-φ b) := by
    apply unit_of_reduction_ne hp
    rw [map_sub]
    change (𝓘            _ (ZMod p)) (liftHom p hp (a:ZMod p)) -
      (𝓘            _ (ZMod p)) (liftHom p hp (b:ZMod p)) ≠ 0
    rw [lift_reduces,lift_reduces]
    exact sub_ne_zero.mpr (fun eq => h (Units.ext eq))
  have orth (k : ℕ) (pos : 0<k) (lt : k<d) : (∑ g, (φ g)^k)=0 :=
    teich_orthogonal hp k pos (by dsimp [p,d] at *; omega)
  have res := fourier_matrix φ r diff orth
  have label (i : Fin d) : φ (r i)=((i.val+1:ℕ):ZMod (p^2))^p := lift_index hp rfl i
  dsimp only at res
  simp only [label,d,𝓨           ,𝔒             ] at res
  obtain ⟨V,inv,eq⟩ := res
  refine ⟨V,inv,?_⟩
  convert eq using 1
  congr 1

end OMA.SunCauchyDet

private theorem h2_h2_proof : OMA.R_OeisA1818_conjecture2_R1_H2_R1.H2 := by
  exact OMA.SunCauchyDet.combine OMA.SunCauchyDet.lift_input OMA.SunCauchyDet.fourier_input
end

private theorem h2_proof : OMA.R_OeisA1818_conjecture2_R1.H2 :=
  OMA.R_OeisA1818_conjecture2_R1_H2_R1.main h2_h1_proof h2_h2_proof

theorem OMA.solution : type_of% @OeisA1818.conjecture2 :=
  OMA.R_OeisA1818_conjecture2_R1.main h1_proof h2_proof
