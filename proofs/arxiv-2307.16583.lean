import OMAStatements.S_arxiv_2307_16583
open ArithmeticFunction renaming moebius → 𝒞,coe_mul_zeta_apply → 𝓘,abs_moebius_le_one → 𝓙,zeta → 𝔓,sum_Ioc_sigma0_eq_sum_div → 𝔔,sum_Ioc_mul_zeta_eq_sum → 𝔖,sigma_zero_apply → 𝔗,one_apply → 𝔘,moebius_mul_coe_zeta → 𝔙,coe_mk → 𝔚,LSeriesSummable_moebius_iff → 𝔛
open Complex renaming normSq → 𝒴,normSq_eq_norm_sq → 𝓌,normSq_apply → 𝓩,ofReal_re → 𝓯,exp → 𝓺,ofReal_im → 𝔁,norm_real → 𝔂,sub_re → 𝔉,sub_im → 𝔊,mul_re → 𝔍,mul_im → 𝔎,re_sum → 𝔴,reCLM_apply → 𝔵,reCLM → 𝔶,one_re → 𝔷,one_im → 𝔸,ofReal_sub → 𝔹,ofReal_prod → 𝔾,ofReal_pow → 𝕀,ofReal_one → 𝕁,ofReal_natCast → 𝕂,ofReal_div → 𝕃,norm_exp_I_mul_ofReal_sub_one → 𝕄,normSq_nonneg → 𝕆,natCast_re → 𝕊,im_sum → 𝕌,cpow_natCast → 𝕍,add_re → 𝕎,add_im → 𝕏
open ENNReal renaming ofReal → 𝓉,tsum_le_tsum → 𝔱,ofReal_sum_of_nonneg → 𝔲,ofReal_le_ofReal → 𝔳
open Finset renaming sum_congr → 𝒢,mul_sum → 𝒦,sum_le_sum → 𝒩,mem_univ → 𝒪,univ → 𝒬,sum_add_distrib → 𝒯,mem_filter → 𝒳,range → 𝒵,sum_comm → 𝒶,sum_mul → 𝒷,sum_nonneg → 𝒾,sum_sub_distrib → 𝒿,Ioc → 𝓂,mem_range → 𝓃,single_le_sum → 𝓅,mem_Ioc → 𝓆,card_image_of_injective → 𝓇,prod_congr → 𝓈,sum_const → 𝓋,sum_le_sum_of_subset_of_nonneg → 𝓍,abs_sum_le_sum_abs → 𝓎,prod_nonneg → 𝓏,card_univ → 𝓓,card_le_card → 𝓔,mem_image → 𝓛,prod_mul_distrib → 𝓠,sum_div → 𝓪,sum_filter → 𝓰,Icc → 𝓳,sum_ite → 𝓴,sum_bij → 𝓵,mem_Icc → 𝓶,exists_min_image → 𝓸,mem_union_left → 𝓻,card_union_le → 𝓼,card_le_univ → 𝓿,dvd_gcd_iff → 𝔀,card_range → 𝔅,mem_compl → 𝔇,card_bij → 𝔈,sum_pos → 𝔒,sum_update_of_mem → 𝕓,sum_sdiff_eq_sub → 𝕔,sum_range_add → 𝕕,sum_ite_eq' → 𝕖,sum_boole → 𝕗,subset_univ → 𝕘,singleton_subset_iff → 𝕙,prod_mul_prod_compl → 𝕚,prod_coe_sort → 𝕛,mem_union_right → 𝕜,mem_union → 𝕝,mem_biUnion → 𝕞,induction_on → 𝕟,gcd_dvd → 𝕠,exists_max_image → 𝕡,dvd_sum → 𝕢,card_compl → 𝕣,card_biUnion_le → 𝕤
open Fintype renaming card → 𝒥,card_fin → 𝒹,prod_sum → 𝓊,sum_prod_type → 𝓑,sum_option → 𝓬,sum_subtype_add_sum_subtype → 𝔬,prod_ite_zero → 𝔭,prod_ite_eq' → 𝔮,card_subtype_compl → 𝔯,card_coe → 𝔰
open Function renaming update → 𝓣,comp_apply → 𝔫
open Nat renaming cast_nonneg → 𝒰,succ_le_of_lt → 𝒲,pos_of_ne_zero → 𝒸,le_add_right → 𝒻,pos_of_mem_divisors → 𝒽,sub_add_cancel → 𝓐,cast_add → 𝓒,ne_of_gt → 𝓗,add_assoc → 𝓢,cast_sum → 𝓦,cast_pow → 𝓧,add_le_add_left → 𝓮,ceil → 𝓷,cast_zero → 𝓹,cast_one → 𝓽,cast_ite → 𝓾,mem_divisors → 𝔟,cast_div_le → 𝔡,cast_sub → 𝔦,add_comm → 𝔧
open Rat renaming cast_natCast → 𝔞,cast_sum → 𝔤,cast_inv → 𝔥
open Real renaming exp → 𝒱,log → 𝓁,exp_le_exp → 𝓖,log_le_sub_one_of_pos → 𝓚,norm_eq_abs → 𝓥,log_le_log → 𝓨,pi_pos → 𝓫,add_one_le_exp → 𝓭,exp_pos → 𝓱,rpow_nonneg → 𝔐,exp_nat_mul → 𝔑,mul_le_sin → 𝔜,log_div → 𝔢,dist_eq → 𝔣,sin → 𝔪,summable_nat_pow_inv → 𝕪,sin_pi_sub → 𝕫,sin_nonneg_of_nonneg_of_le_pi → 𝕬,rpow_pos_of_pos → 𝕭,rpow_natCast_mul → 𝕮,rpow_natCast → 𝕯,rpow_le_rpow_of_exponent_le → 𝕰,rpow_le_rpow → 𝕱,rpow_def_of_pos → 𝕲,mul_rpow → 𝕳,log_pow → 𝕴,log_nonneg → 𝕵,log_mul → 𝕶,exp_neg → 𝕷,div_rpow → 𝕸
open ZMod renaming stdAddChar → 𝒜,stdAddChar_apply → 𝓀,natCast_eq_zero_iff → 𝓜,val_lt → 𝓲,toCircle_apply → 𝔄,card → 𝔏,val → 𝔩,val_neg_of_ne_zero → 𝕦,val_injective → 𝕧,val_eq_zero → 𝕨,isPrimitive_stdAddChar → 𝕩


/-! Owned whole-root proof attempt for Lu--Meng's twisted Pólya visibility
conjecture. Source: European Journal of Combinatorics 126 (2025),104116,
DOI 10.1016/j.ejc.2024.104116. This file is UNCHECKED until an official
ACCEPTED verdict is attached to this exact hash. -/

noncomputable section

-- SOURCE PolyaLyapunov_attempt002.lean

/-!
Owned auxiliary argument for arxiv-2307.16583. This file proves no root target.
The reciprocal-coordinate potential avoids an irreducibility assumption on the urn.
-/

open scoped BigOperators Classical

namespace AXPolya

def mass {k : ℕ} (q : Fin k → ℝ) : ℝ := ∑ i, q i

def prob {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℝ)
    (i : Fin k) : ℝ := (∑ j, γ i j * q j) / mass q

def potential {k : ℕ} (q : Fin k → ℝ) : ℝ := ∑ i, (q i)⁻¹

def bump {k : ℕ} (q : Fin k → ℝ) (i : Fin k) : Fin k → ℝ :=
  𝓣               q i (q i + 1)

lemma mass_pos {k : ℕ} (hk : 0 < k) (q : Fin k → ℝ)
    (hq : ∀ i, 1 ≤ q i) : 0 < mass q := by
  classical
  unfold mass
  exact 𝔒              (fun i _ => by linarith [hq i]) ⟨⟨0, hk⟩, 𝒪               _⟩

lemma prob_nonneg {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (hq : ∀ i, 1 ≤ q i) (i : Fin k) :
    0 ≤ prob γ q i := by
  unfold prob
  exact div_nonneg (𝒾                 fun j _ => mul_nonneg (hγ i j) (by linarith [hq j]))
    (mass_pos hk q hq).le

lemma sum_prob {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℝ) (hcol : ∀ j, ∑ i, γ i j = 1) (hq : ∀ i, 1 ≤ q i) :
    ∑ i, prob γ q i = 1 := by
  classical
  unfold prob
  rw [← 𝓪             , 𝒶              ]
  simp_rw [← 𝒷             , hcol, one_mul]
  exact div_self (mass_pos hk q hq).ne'

lemma prob_lower {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℝ) (ρ m : ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hrow : ∀ i, ρ ≤ ∑ j, γ i j) (hq : ∀ i, 1 ≤ q i)
    (hm : 0 ≤ m) (hmin : ∀ i, m ≤ q i) (i : Fin k) :
    ρ * m / mass q ≤ prob γ q i := by
  apply div_le_div_of_nonneg_right _ (mass_pos hk q hq).le
  calc
    ρ * m ≤ (∑ j, γ i j) * m := mul_le_mul_of_nonneg_right (hrow i) hm
    _ = ∑ j, γ i j * m := 𝒷              ..
    _ ≤ ∑ j, γ i j * q j := 𝒩                 fun j _ =>
      mul_le_mul_of_nonneg_left (hmin j) (hγ i j)

lemma inverse_drop (x : ℝ) (hx : 0 < x) :
    x⁻¹ - (x + 1)⁻¹ = 1 / (x * (x + 1)) := by
  have hx1 : x + 1 ≠ 0 := by positivity
  field_simp [hx.ne', hx1]
  <;> ring

lemma potential_bump {k : ℕ} (q : Fin k → ℝ) (i : Fin k) :
    potential (bump q i) = potential q - (q i)⁻¹ + (q i + 1)⁻¹ := by
  classical
  unfold potential bump
  have hu : (fun j => (𝓣               q i (q i + 1) j)⁻¹) =
      𝓣               (fun j => (q j)⁻¹) i ((q i + 1)⁻¹) := by
    funext j
    by_cases h : j = i <;> simp [h, 𝓣              ]
  rw [hu, 𝕓                        (𝒪               i)]
  have hs : (∑ j ∈ (𝒬           : Finset (Fin k)) \ {i}, (q j)⁻¹) =
      (∑ j, (q j)⁻¹) - (q i)⁻¹ := by
    rw [𝕔                       (𝕙.mpr                           (𝒪               i))]
    simp
  rw [hs]
  ring

lemma expected_potential {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℝ) (hcol : ∀ j, ∑ i, γ i j = 1) (hq : ∀ i, 1 ≤ q i) :
    (∑ i, prob γ q i * potential (bump q i)) =
      potential q - ∑ i, prob γ q i / (q i * (q i + 1)) := by
  classical
  simp_rw [potential_bump]
  have hid (i : Fin k) : prob γ q i *
      (potential q - (q i)⁻¹ + (q i + 1)⁻¹) =
      prob γ q i * potential q - prob γ q i / (q i * (q i + 1)) := by
    rw [show potential q - (q i)⁻¹ + (q i + 1)⁻¹ =
      potential q - ((q i)⁻¹ - (q i + 1)⁻¹) by ring,
      inverse_drop (q i) (by linarith [hq i])]
    ring
  simp_rw [hid, 𝒿                     , ← 𝒷             , sum_prob hk γ q hcol hq,
    one_mul]

lemma potential_le_min {k : ℕ} (q : Fin k → ℝ) (i₀ : Fin k)
    (hq : ∀ i, 1 ≤ q i) (hmin : ∀ i, q i₀ ≤ q i) :
    potential q ≤ (k : ℝ) / q i₀ := by
  unfold potential
  calc
    ∑ i, (q i)⁻¹ ≤ ∑ _i : Fin k, (q i₀)⁻¹ := 𝒩                 fun i _ =>
      inv_anti₀ (by linarith [hq i₀]) (hmin i)
    _ = (k : ℝ) / q i₀ := by simp [div_eq_mul_inv]

lemma expected_potential_decrement {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hγ : ∀ i j, 0 ≤ γ i j) (hrow : ∀ i, ρ ≤ ∑ j, γ i j)
    (hcol : ∀ j, ∑ i, γ i j = 1) (hq : ∀ i, 1 ≤ q i)
    (i₀ : Fin k) (hmin : ∀ i, q i₀ ≤ q i) :
    (∑ i, prob γ q i * potential (bump q i)) ≤
      potential q - ρ / (mass q * (q i₀ + 1)) := by
  have hm : 0 < q i₀ := by linarith [hq i₀]
  have hs : 0 < mass q := mass_pos hk q hq
  have hp := prob_lower hk γ q ρ (q i₀) hγ hrow hq hm.le hmin i₀
  rw [expected_potential hk γ q hcol hq]
  apply sub_le_sub_left
  calc
    ρ / (mass q * (q i₀ + 1)) =
        (ρ * q i₀ / mass q) / (q i₀ * (q i₀ + 1)) := by
      field_simp [hm.ne', hs.ne', (show q i₀ + 1 ≠ 0 by positivity)]
    _ ≤ prob γ q i₀ / (q i₀ * (q i₀ + 1)) := by
      exact div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ ∑ i, prob γ q i / (q i * (q i + 1)) := by
      have hn : ∀ j : Fin k, 0 ≤ prob γ q j / (q j * (q j + 1)) := by
        intro j
        have hjq : 0 < q j := by linarith [hq j]
        exact div_nonneg (prob_nonneg hk γ q hγ hq j) (by positivity)
      exact 𝓅                    (fun j _ => hn j) (𝒪               i₀)

lemma expected_potential_contraction {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hγ : ∀ i j, 0 ≤ γ i j) (hrow : ∀ i, ρ ≤ ∑ j, γ i j)
    (hcol : ∀ j, ∑ i, γ i j = 1) (hq : ∀ i, 1 ≤ q i) :
    (∑ i, prob γ q i * potential (bump q i)) ≤
      (1 - ρ / (2 * (k : ℝ) * mass q)) * potential q := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < mass q := mass_pos hk q hq
  obtain ⟨i₀, hi₀, hmin⟩ := 𝓸                      
    (𝒬           : Finset (Fin k)) q ⟨⟨0, hk⟩, 𝒪               _⟩
  have hmin' : ∀ i, q i₀ ≤ q i := fun i => hmin i (𝒪               i)
  have hm : 0 < q i₀ := by linarith [hq i₀]
  have hv := potential_le_min q i₀ hq hmin'
  have hd := expected_potential_decrement hk γ q ρ hρ hγ hrow hcol hq i₀ hmin'
  have hc : ρ / (2 * (k : ℝ) * mass q) * potential q ≤
      ρ / (mass q * (q i₀ + 1)) := by
    calc
      ρ / (2 * (k : ℝ) * mass q) * potential q ≤
          ρ / (2 * (k : ℝ) * mass q) * ((k : ℝ) / q i₀) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ρ / (2 * q i₀ * mass q) := by
        field_simp [hkR.ne', hs.ne', hm.ne']
        <;> ring
      _ ≤ ρ / (mass q * (q i₀ + 1)) := by
        apply div_le_div_of_nonneg_left hρ (by positivity)
        nlinarith [mul_nonneg hs.le (show 0 ≤ q i₀ - 1 by linarith [hq i₀])]
  nlinarith

end AXPolya



-- SOURCE PolyaForest.lean

/-! Owned finite parent-forest combinatorics; not a proof of the root. -/

open scoped BigOperators

namespace AXPolya

abbrev Parent (L : ℕ) := Fin L → Option (Fin L)

def validParent {L : ℕ} (p : Parent L) : Prop :=
  ∀ i j, p i = some j → j < i

def internalVertices {L : ℕ} (p : Parent L) : Finset (Fin L) :=
  𝒬.filter           fun i => (p i).isSome

def parentTargets {L : ℕ} (p : Parent L) : Finset (Fin L) :=
  (internalVertices p).biUnion fun i => (p i).toFinset

def goodLeaves {L : ℕ} (p : Parent L) : Finset (Fin L) :=
  (internalVertices p ∪ parentTargets p)ᶜ

lemma targets_card_le {L : ℕ} (p : Parent L) :
    (parentTargets p).card ≤ (internalVertices p).card := by
  classical
  unfold parentTargets
  calc
    ((internalVertices p).biUnion fun i => (p i).toFinset).card ≤
        ∑ i ∈ internalVertices p, (p i).toFinset.card := 𝕤                     
    _ ≤ ∑ _i ∈ internalVertices p, 1 := by
      apply 𝒩                
      intro i hi
      cases h : p i <;> simp [h]
    _ = (internalVertices p).card := by simp

lemma bad_vertices_card_le {L : ℕ} (p : Parent L) :
    (internalVertices p ∪ parentTargets p).card ≤ 2 * (internalVertices p).card := by
  calc
    (internalVertices p ∪ parentTargets p).card ≤
        (internalVertices p).card + (parentTargets p).card := 𝓼                    ..
    _ ≤ 2 * (internalVertices p).card := by linarith [targets_card_le p]

lemma good_leaves_card {L : ℕ} (p : Parent L) :
    L ≤ (goodLeaves p).card + 2 * (internalVertices p).card := by
  classical
  have hb := bad_vertices_card_le p
  have hu := 𝓿                   (internalVertices p ∪ parentTargets p)
  simp only [𝒹               ] at hu
  simp only [goodLeaves, 𝕣                , 𝒹               ]
  omega

lemma mem_targets_iff {L : ℕ} (p : Parent L) (i : Fin L) :
    i ∈ parentTargets p ↔ ∃ j, p j = some i := by
  classical
  simp only [parentTargets, 𝕞                 , internalVertices, 𝒳                ,
    𝒪              , true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, he⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [hj], hj⟩

lemma mem_good_leaves_iff {L : ℕ} (p : Parent L) (i : Fin L) :
    i ∈ goodLeaves p ↔ p i = none ∧ ∀ j, p j ≠ some i := by
  classical
  simp only [goodLeaves, 𝔇               , 𝕝               , not_or,
    mem_targets_iff, not_exists]
  have hi : i ∉ internalVertices p ↔ p i = none := by
    cases h : p i <;> simp [internalVertices, h]
  rw [hi]

lemma leaf_parent_outside {L : ℕ} (p : Parent L) {i j : Fin L}
    (hj : j ∈ goodLeaves p) : p i ≠ some j :=
  (mem_good_leaves_iff p j).mp hj |>.2 i

def labelFactor {L : ℕ} {C : Type*} (p : Parent L) (old : C → ℝ)
    (γ : C → C → ℝ) (c : Fin L → C) (i : Fin L) : ℝ :=
  match p i with
  | none => old (c i)
  | some j => γ (c i) (c j)

def forestWeight {L : ℕ} {C : Type*} (p : Parent L) (old : C → ℝ)
    (γ : C → C → ℝ) (c : Fin L → C) : ℝ :=
  ∏ i, labelFactor p old γ c i

def nonLeafWeight {L : ℕ} {C : Type*} (p : Parent L) (old : C → ℝ)
    (γ : C → C → ℝ) (c : Fin L → C) : ℝ :=
  ∏ i ∈ (goodLeaves p)ᶜ, labelFactor p old γ c i

lemma forestWeight_factor_leaves {L : ℕ} {C : Type*} (p : Parent L)
    (old : C → ℝ) (γ : C → C → ℝ) (c : Fin L → C) :
    forestWeight p old γ c =
      (∏ i ∈ goodLeaves p, old (c i)) * nonLeafWeight p old γ c := by
  classical
  unfold forestWeight nonLeafWeight
  rw [← 𝕚                          (goodLeaves p)]
  congr 1
  apply 𝓈                 rfl
  intro i hi
  simp [labelFactor, ((mem_good_leaves_iff p i).mp hi).1]

lemma nonLeafWeight_congr {L : ℕ} {C : Type*} (p : Parent L)
    (old : C → ℝ) (γ : C → C → ℝ) (c d : Fin L → C)
    (h : ∀ i, i ∉ goodLeaves p → c i = d i) :
    nonLeafWeight p old γ c = nonLeafWeight p old γ d := by
  classical
  apply 𝓈                 rfl
  intro i hi
  have hci := h i (𝔇.mp                hi)
  unfold labelFactor
  cases hp : p i with
  | none => simp [hci]
  | some j =>
      have hj : j ∉ goodLeaves p := fun hj => leaf_parent_outside p hj hp
      simp [hci, h j hj]

lemma forestWeight_nonneg {L : ℕ} {C : Type*} (p : Parent L)
    (old : C → ℝ) (γ : C → C → ℝ) (c : Fin L → C)
    (ho : ∀ a, 0 ≤ old a) (hγ : ∀ a b, 0 ≤ γ a b) :
    0 ≤ forestWeight p old γ c := by
  apply 𝓏                 
  intro i hi
  unfold labelFactor
  cases p i <;> simp [ho, hγ]

end AXPolya


-- SOURCE PolyaWeights.lean

/-! Draft assembled after PolyaForest.lean by the owned bundle script. -/

open scoped BigOperators

namespace AXPolya

def histPrefix {C : Type*} {n : ℕ} (c : Fin n → C) (i : Fin n) : Fin i.val → C :=
  fun j => c ⟨j.val, lt_trans j.isLt i.isLt⟩

def chainWeight {C : Type*}
    (K : (i : ℕ) → (Fin i → C) → C → ℝ) {n : ℕ} (c : Fin n → C) : ℝ :=
  ∏ i, K i.val (histPrefix c i) (c i)

lemma histPrefix_snoc_castSucc {C : Type*} {n : ℕ} (c : Fin n → C)
    (a : C) (i : Fin n) : histPrefix (Fin.snoc c a) i.castSucc = histPrefix c i := by
  funext j
  change (Fin.snoc (α := fun _ : Fin (n + 1) => C) c a)
    (Fin.castSucc ⟨j.val, lt_trans j.isLt i.isLt⟩) = _
  simp only [Fin.snoc_castSucc, histPrefix]

lemma histPrefix_snoc_last {C : Type*} {n : ℕ} (c : Fin n → C) (a : C) :
    histPrefix (Fin.snoc c a) (Fin.last n) = c := by
  funext j
  change (Fin.snoc (α := fun _ : Fin (n + 1) => C) c a) j.castSucc = c j
  simp

lemma chainWeight_snoc {C : Type*}
    (K : (i : ℕ) → (Fin i → C) → C → ℝ) {n : ℕ} (c : Fin n → C) (a : C) :
    chainWeight K (Fin.snoc c a) = chainWeight K c * K n c a := by
  unfold chainWeight
  rw [Fin.prod_univ_castSucc]
  simp only [histPrefix_snoc_castSucc, Fin.coe_castSucc, Fin.snoc_castSucc,
    Fin.val_last, histPrefix_snoc_last, Fin.snoc_last]

lemma sum_chainWeight {C : Type*} [Fintype C]
    (K : (i : ℕ) → (Fin i → C) → C → ℝ)
    (hK : ∀ i c, ∑ a, K i c a = 1) (n : ℕ) :
    ∑ c : Fin n → C, chainWeight K c = 1 := by
  classical
  induction n with
  | zero => simp [chainWeight]
  | succ n ih =>
      rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => C)).sum_comp
        (fun c => chainWeight K c)]
      rw [𝓑                    ]
      change (∑ a : C, ∑ c : Fin n → C, chainWeight K (Fin.snoc c a)) = 1
      simp_rw [chainWeight_snoc]
      rw [𝒶              ]
      simp_rw [← 𝒦             , hK, mul_one]
      exact ih

def parentKernel {L : ℕ} {C : Type*} (p : Parent L) (old : C → ℝ)
    (γ : C → C → ℝ) (i : ℕ) (c : Fin i → C) (a : C) : ℝ :=
  if hi : i < L then
    match p ⟨i, hi⟩ with
    | none => old a
    | some j => if hj : j.val < i then γ a (c ⟨j.val, hj⟩) else old a
  else old a

lemma sum_parentKernel {L : ℕ} {C : Type*} [Fintype C]
    (p : Parent L) (old : C → ℝ) (γ : C → C → ℝ)
    (ho : ∑ a, old a = 1) (hγ : ∀ b, ∑ a, γ a b = 1)
    (i : ℕ) (c : Fin i → C) : ∑ a, parentKernel p old γ i c a = 1 := by
  classical
  unfold parentKernel
  split_ifs with hi
  · cases hp : p ⟨i, hi⟩ with
    | none => simpa [hp] using ho
    | some j =>
        by_cases hj : j.val < i
        · simpa [hp, hj] using hγ (c ⟨j.val, hj⟩)
        · simpa [hp, hj] using ho
  · exact ho

lemma chainWeight_parentKernel {L : ℕ} {C : Type*}
    (p : Parent L) (hp : validParent p) (old : C → ℝ) (γ : C → C → ℝ)
    (c : Fin L → C) :
    chainWeight (parentKernel p old γ) c = forestWeight p old γ c := by
  classical
  unfold chainWeight forestWeight
  apply 𝓈                 rfl
  intro i hi
  unfold parentKernel labelFactor
  rw [dif_pos i.isLt]
  cases hij : p i with
  | none => simp [hij]
  | some j =>
      have hji : j.val < i.val := hp i j hij
      simp [hij, hji, histPrefix]

lemma sum_forestWeight {L : ℕ} {C : Type*} [Fintype C]
    (p : Parent L) (hp : validParent p) (old : C → ℝ) (γ : C → C → ℝ)
    (ho : ∑ a, old a = 1) (hγ : ∀ b, ∑ a, γ a b = 1) :
    ∑ c : Fin L → C, forestWeight p old γ c = 1 := by
  simp_rw [← chainWeight_parentKernel p hp old γ]
  exact sum_chainWeight (parentKernel p old γ) (sum_parentKernel p old γ ho hγ) L

end AXPolya

-- SOURCE PolyaMixture.lean

/-! Draft assembled after PolyaForest and PolyaWeights. No root theorem. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

abbrev Leaf {L : ℕ} (p : Parent L) := {i : Fin L // i ∈ goodLeaves p}
abbrev NonLeaf {L : ℕ} (p : Parent L) := {i : Fin L // i ∉ goodLeaves p}

def joinLabels {L : ℕ} {C : Type*} (p : Parent L)
    (σ : NonLeaf p → C) (τ : Leaf p → C) : Fin L → C :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ goodLeaves p) (fun _ => C)).symm (τ, σ)

lemma joinLabels_leaf {L : ℕ} {C : Type*} (p : Parent L)
    (σ : NonLeaf p → C) (τ : Leaf p → C) (i : Leaf p) :
    joinLabels p σ τ i = τ i := by
  classical
  simp [joinLabels, Equiv.piEquivPiSubtypeProd, i.property]

lemma joinLabels_nonleaf {L : ℕ} {C : Type*} (p : Parent L)
    (σ : NonLeaf p → C) (τ : Leaf p → C) (i : NonLeaf p) :
    joinLabels p σ τ i = σ i := by
  classical
  simp [joinLabels, Equiv.piEquivPiSubtypeProd, i.property]

def iidLeafWeight {L : ℕ} {C : Type*} (p : Parent L) (old : C → ℝ)
    (τ : Leaf p → C) : ℝ := ∏ i, old (τ i)

def nonLeafCoefficient {L : ℕ} {C : Type*} [Nonempty C] (p : Parent L)
    (old : C → ℝ) (γ : C → C → ℝ) (σ : NonLeaf p → C) : ℝ :=
  nonLeafWeight p old γ
    (joinLabels p σ (fun _ => Classical.choice (inferInstance : Nonempty C)))

lemma forestWeight_join {L : ℕ} {C : Type*} [Nonempty C] (p : Parent L)
    (old : C → ℝ) (γ : C → C → ℝ) (σ : NonLeaf p → C) (τ : Leaf p → C) :
    forestWeight p old γ (joinLabels p σ τ) =
      iidLeafWeight p old τ * nonLeafCoefficient p old γ σ := by
  classical
  rw [forestWeight_factor_leaves]
  have hl : (∏ i ∈ goodLeaves p, old (joinLabels p σ τ i)) = iidLeafWeight p old τ := by
    rw [← 𝕛                   ]
    exact 𝓈                 rfl fun i _ => congrArg old (joinLabels_leaf p σ τ i)
  rw [hl]
  congr 1
  apply nonLeafWeight_congr
  intro i hi
  change joinLabels p σ τ (⟨i, hi⟩ : NonLeaf p) = _
  rw [joinLabels_nonleaf]
  exact (joinLabels_nonleaf p σ
    (fun _ => Classical.choice (inferInstance : Nonempty C)) ⟨i, hi⟩).symm

lemma sum_iidLeafWeight {L : ℕ} {C : Type*} [Fintype C]
    (p : Parent L) (old : C → ℝ) (ho : ∑ a, old a = 1) :
    ∑ τ : Leaf p → C, iidLeafWeight p old τ = 1 := by
  classical
  unfold iidLeafWeight
  rw [← 𝓊               ]
  simp [ho]

lemma sum_joinLabels {L : ℕ} {C : Type*} [Fintype C] (p : Parent L)
    (F : (Fin L → C) → ℝ) :
    ∑ c, F c = ∑ σ : NonLeaf p → C, ∑ τ : Leaf p → C, F (joinLabels p σ τ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ goodLeaves p) (fun _ => C)
  rw [← e.symm.sum_comp F]
  simp only [𝓑                    ]
  rw [𝒶              ]
  rfl

lemma forest_mixture {L : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (p : Parent L) (old : C → ℝ) (γ : C → C → ℝ) (F : (Fin L → C) → ℝ) :
    (∑ c, forestWeight p old γ c * F c) =
      ∑ σ : NonLeaf p → C, nonLeafCoefficient p old γ σ *
        ∑ τ : Leaf p → C, iidLeafWeight p old τ * F (joinLabels p σ τ) := by
  classical
  rw [sum_joinLabels p]
  apply 𝒢                rfl
  intro σ hσ
  rw [𝒦             ]
  apply 𝒢                rfl
  intro τ hτ
  rw [forestWeight_join]
  ring

lemma sum_nonLeafCoefficient {L : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (p : Parent L) (hp : validParent p) (old : C → ℝ) (γ : C → C → ℝ)
    (ho : ∑ a, old a = 1) (hγ : ∀ b, ∑ a, γ a b = 1) :
    ∑ σ : NonLeaf p → C, nonLeafCoefficient p old γ σ = 1 := by
  classical
  have h := forest_mixture p old γ (fun _ => 1)
  simp only [mul_one] at h
  rw [sum_forestWeight p hp old γ ho hγ] at h
  simp_rw [sum_iidLeafWeight p old ho, mul_one] at h
  exact h.symm

end AXPolya

-- SOURCE PolyaParentChoice.lean

/-! Draft assembled after PolyaForest and PolyaWeights. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

abbrev ParentCategories (L : ℕ) := (i : Fin L) → Option (Fin i.val)

def liftParent {L : ℕ} (p : ParentCategories L) : Parent L :=
  fun i => (p i).map fun j => ⟨j.val, lt_trans j.isLt i.isLt⟩

lemma liftParent_valid {L : ℕ} (p : ParentCategories L) : validParent (liftParent p) := by
  intro i j hij
  unfold liftParent at hij
  cases h : p i with
  | none => simp [h] at hij
  | some a =>
      simp only [h, Option.map_some, Option.some.injEq] at hij
      subst j
      exact a.isLt

def choiceWeight (s : ℝ) (i : ℕ) (a : Option (Fin i)) : ℝ :=
  match a with
  | none => s / (s + i)
  | some _ => 1 / (s + i)

def categoryWeight {L : ℕ} (s : ℝ) (p : ParentCategories L) : ℝ :=
  ∏ i, choiceWeight s i.val (p i)

lemma choiceWeight_nonneg (s : ℝ) (hs : 0 < s) (i : ℕ) (a : Option (Fin i)) :
    0 ≤ choiceWeight s i a := by
  cases a <;> unfold choiceWeight <;> positivity

lemma sum_choiceWeight (s : ℝ) (hs : 0 < s) (i : ℕ) :
    ∑ a : Option (Fin i), choiceWeight s i a = 1 := by
  classical
  rw [𝓬                 ]
  simp only [choiceWeight, 𝓋               , 𝓓               , 𝒹               ,
    nsmul_eq_mul]
  have hi : s + (i : ℝ) ≠ 0 := by positivity
  field_simp [hi]
  <;> ring

lemma sum_choiceWeight_internal (s : ℝ) (hs : 0 < s) (i : ℕ) :
    (∑ a : Option (Fin i), choiceWeight s i a * (if a.isSome then 1 else 0)) =
      (i : ℝ) / (s + i) := by
  classical
  rw [𝓬                 ]
  simp [choiceWeight, div_eq_mul_inv]

lemma categoryWeight_nonneg {L : ℕ} (s : ℝ) (hs : 0 < s)
    (p : ParentCategories L) : 0 ≤ categoryWeight s p := by
  exact 𝓏                  fun i _ => choiceWeight_nonneg s hs i.val (p i)

lemma sum_categoryWeight (s : ℝ) (hs : 0 < s) (L : ℕ) :
    ∑ p : ParentCategories L, categoryWeight s p = 1 := by
  classical
  unfold categoryWeight
  rw [← 𝓊               ]
  simp_rw [sum_choiceWeight s hs]
  simp

end AXPolya

-- SOURCE PolyaUrn.lean

/-! Draft assembled after the owned finite-weight modules. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def histogram {k n : ℕ} (c : Fin n → Fin k) (j : Fin k) : ℕ :=
  ∑ i, if c i = j then 1 else 0

def state {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) : Fin k → ℕ :=
  fun j => q j + histogram c j

lemma histogram_eq_card {k n : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    histogram c j = (𝒬.filter           fun i => c i = j).card := by
  simp [histogram, 𝕗               ]

lemma sum_histogram {k n : ℕ} (c : Fin n → Fin k) : ∑ j, histogram c j = n := by
  unfold histogram
  rw [𝒶              ]
  simp

lemma histogram_snoc {k n : ℕ} (c : Fin n → Fin k) (a j : Fin k) :
    histogram (Fin.snoc c a) j = histogram c j + if a = j then 1 else 0 := by
  unfold histogram
  rw [Fin.sum_univ_castSucc]
  simp

lemma state_pos {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k)
    (hq : ∀ j, 0 < q j) (j : Fin k) : 0 < state q c j := by
  exact Nat.add_pos_left (hq j) _

lemma state_cast_one_le {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k)
    (hq : ∀ j, 0 < q j) (j : Fin k) : 1 ≤ (state q c j : ℝ) := by
  exact_mod_cast (𝒲                 (state_pos q c hq j))

lemma mass_state {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) :
    mass (fun j => (state q c j : ℝ)) = mass (fun j => (q j : ℝ)) + n := by
  unfold mass state
  simp only [𝓒           , 𝒯                     , ← 𝓦           , sum_histogram]

lemma weighted_histogram {k n : ℕ} (γ : Fin k → Fin k → ℝ)
    (c : Fin n → Fin k) (a : Fin k) :
    ∑ j, γ a j * (histogram c j : ℝ) = ∑ i, γ a (c i) := by
  unfold histogram
  simp only [𝓦           , 𝓾           , 𝓽           , 𝓹            , 𝒦             ,
    mul_ite, mul_one, mul_zero]
  rw [𝒶              ]
  simp

lemma prob_state_expansion {k n : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (c : Fin n → Fin k)
    (hq : ∀ j, 0 < q j) (a : Fin k) :
    prob γ (fun j => (state q c j : ℝ)) a =
      (mass (fun j => (q j : ℝ)) * prob γ (fun j => (q j : ℝ)) a +
        ∑ i, γ a (c i)) / (mass (fun j => (q j : ℝ)) + n) := by
  have hqR : ∀ j, 1 ≤ (q j : ℝ) := by
    intro j
    exact_mod_cast (𝒲                 (hq j))
  have hs := mass_pos hk (fun j => (q j : ℝ)) hqR
  have he : mass (fun j => (q j : ℝ)) * prob γ (fun j => (q j : ℝ)) a =
      ∑ j, γ a j * (q j : ℝ) := by
    unfold prob
    field_simp [hs.ne']
  rw [he]
  unfold prob
  rw [mass_state]
  congr 1
  simp only [state, 𝓒           , mul_add, 𝒯                     ]
  rw [weighted_histogram]

def urnKernel {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (i : ℕ) (c : Fin i → Fin k) (a : Fin k) : ℝ :=
  prob γ (fun j => (state q c j : ℝ)) a

def urnWeight {k n : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (c : Fin n → Fin k) : ℝ := chainWeight (urnKernel γ q) c

lemma sum_urnKernel {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (hq : ∀ j, 0 < q j) (hcol : ∀ j, ∑ a, γ a j = 1)
    (i : ℕ) (c : Fin i → Fin k) : ∑ a, urnKernel γ q i c a = 1 := by
  exact sum_prob hk γ (fun j => (state q c j : ℝ)) hcol (state_cast_one_le q c hq)

lemma sum_urnWeight {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (hq : ∀ j, 0 < q j) (hcol : ∀ j, ∑ a, γ a j = 1) (n : ℕ) :
    ∑ c : Fin n → Fin k, urnWeight γ q c = 1 :=
  sum_chainWeight (urnKernel γ q) (sum_urnKernel hk γ q hq hcol) n

lemma urnWeight_nonneg {k n : ℕ} (hk : 0 < k) (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (hq : ∀ j, 0 < q j) (hγ : ∀ i j, 0 ≤ γ i j)
    (c : Fin n → Fin k) : 0 ≤ urnWeight γ q c := by
  unfold urnWeight chainWeight urnKernel
  exact 𝓏                  fun i _ => prob_nonneg hk γ _ hγ
    (state_cast_one_le q (histPrefix c i) hq) (c i)

lemma cast_state_snoc {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) (a : Fin k) :
    (fun j => (state q (Fin.snoc c a) j : ℝ)) =
      bump (fun j => (state q c j : ℝ)) a := by
  classical
  funext j
  by_cases h : j = a
  · subst j
    simp [state, histogram_snoc, bump, add_assoc]
  · simp [state, histogram_snoc, bump, h, Ne.symm h]

lemma urnWeight_snoc {k n : ℕ} (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (c : Fin n → Fin k) (a : Fin k) :
    urnWeight γ q (Fin.snoc c a) =
      urnWeight γ q c * prob γ (fun j => (state q c j : ℝ)) a :=
  chainWeight_snoc (urnKernel γ q) c a

def averagePotential {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ c : Fin n → Fin k, urnWeight γ q c * potential (fun j => (state q c j : ℝ))

lemma averagePotential_zero {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) :
    averagePotential γ q 0 = potential (fun j => (q j : ℝ)) := by
  simp [averagePotential, urnWeight, chainWeight, state, histogram]

lemma averagePotential_succ_le {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hrow : ∀ i, ρ ≤ ∑ j, γ i j) (hcol : ∀ j, ∑ i, γ i j = 1) (n : ℕ) :
    averagePotential γ q (n + 1) ≤
      (1 - ρ / (2 * (k : ℝ) * (mass (fun j => (q j : ℝ)) + n))) *
        averagePotential γ q n := by
  classical
  unfold averagePotential
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin k)).sum_comp
    (fun c => urnWeight γ q c * potential (fun j => (state q c j : ℝ)))]
  rw [𝓑                    ]
  change (∑ a : Fin k, ∑ c : Fin n → Fin k,
    urnWeight γ q (Fin.snoc c a) * potential (fun j => (state q (Fin.snoc c a) j : ℝ))) ≤ _
  simp_rw [urnWeight_snoc, cast_state_snoc]
  rw [𝒶              ]
  simp_rw [mul_assoc, ← 𝒦             ]
  calc
    _ ≤ ∑ c : Fin n → Fin k, urnWeight γ q c *
        ((1 - ρ / (2 * (k : ℝ) * mass (fun j => (state q c j : ℝ)))) *
          potential (fun j => (state q c j : ℝ))) := by
      apply 𝒩                
      intro c hc
      exact mul_le_mul_of_nonneg_left
        (expected_potential_contraction hk γ (fun j => (state q c j : ℝ)) ρ hρ
          hγ hrow hcol (state_cast_one_le q c hq))
        (urnWeight_nonneg hk γ q hq hγ c)
    _ = _ := by
      rw [𝒦             ]
      apply 𝒢                rfl
      intro c hc
      rw [mass_state]
      ring

end AXPolya

-- SOURCE PolyaParentExpansion.lean

/-! Draft assembled after PolyaParentChoice and PolyaUrn. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def categoryLabelFactor {k L : ℕ} (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (c : Fin L → Fin k) (i : Fin L)
    (a : Option (Fin i.val)) : ℝ :=
  match a with
  | none => prob γ (fun j => (q j : ℝ)) (c i)
  | some h => γ (c i) (c ⟨h.val, lt_trans h.isLt i.isLt⟩)

lemma local_parent_expansion {k L : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (c : Fin L → Fin k) (i : Fin L) :
    (∑ a : Option (Fin i.val),
      choiceWeight (mass (fun j => (q j : ℝ))) i.val a *
        categoryLabelFactor γ q c i a) =
      urnKernel γ q i.val (histPrefix c i) (c i) := by
  classical
  have hqR : ∀ j, 1 ≤ (q j : ℝ) := by
    intro j
    exact_mod_cast (𝒲                 (hq j))
  have hs := mass_pos hk (fun j => (q j : ℝ)) hqR
  have hden : mass (fun j => (q j : ℝ)) + (i.val : ℝ) ≠ 0 := by positivity
  unfold urnKernel
  rw [prob_state_expansion hk γ q (histPrefix c i) hq (c i)]
  rw [𝓬                 ]
  simp only [choiceWeight, categoryLabelFactor]
  rw [← 𝒦             ]
  unfold histPrefix
  field_simp [hden]
  <;> ring

lemma categoryLabelFactor_lift {k L : ℕ} (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (c : Fin L → Fin k) (p : ParentCategories L) (i : Fin L) :
    categoryLabelFactor γ q c i (p i) =
      labelFactor (liftParent p) (fun a => prob γ (fun j => (q j : ℝ)) a) γ c i := by
  cases h : p i <;> simp [categoryLabelFactor, labelFactor, liftParent, h]

lemma urnWeight_parent_expansion {k L : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (c : Fin L → Fin k) :
    urnWeight γ q c =
      ∑ p : ParentCategories L, categoryWeight (mass (fun j => (q j : ℝ))) p *
        forestWeight (liftParent p) (fun a => prob γ (fun j => (q j : ℝ)) a) γ c := by
  classical
  calc
    urnWeight γ q c = ∏ i : Fin L, ∑ a : Option (Fin i.val),
        choiceWeight (mass (fun j => (q j : ℝ))) i.val a *
          categoryLabelFactor γ q c i a := by
      unfold urnWeight chainWeight
      apply 𝓈                 rfl
      intro i hi
      exact (local_parent_expansion hk γ q hq c i).symm
    _ = ∑ p : ParentCategories L, ∏ i,
        choiceWeight (mass (fun j => (q j : ℝ))) i.val (p i) *
          categoryLabelFactor γ q c i (p i) := 𝓊                _
    _ = _ := by
      apply 𝒢                rfl
      intro p hp
      rw [𝓠                      ]
      unfold categoryWeight forestWeight
      congr 1
      exact 𝓈                 rfl fun i _ => categoryLabelFactor_lift γ q c p i

end AXPolya

-- SOURCE PolyaDecay.lean

/-! Owned deterministic decay estimate for the reciprocal-count argument. -/

noncomputable section

namespace AXPolya

lemma one_sub_div_le_rpow_ratio (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) :
    1 - c / x ≤ (x / (x + 1)) ^ c := by
  have hx1 : 0 < x + 1 := by linarith
  have hlog := 𝓚                          (div_pos hx1 hx)
  have he : (x + 1) / x - 1 = 1 / x := by
    field_simp [hx.ne']
    <;> ring
  rw [he] at hlog
  have hm : -c / x ≤ -c * 𝓁        ((x + 1) / x) := by
    have h := mul_le_mul_of_nonneg_left hlog hc
    simpa [div_eq_mul_inv, neg_mul] using neg_le_neg h
  calc
    1 - c / x ≤ 𝒱        (-c / x) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using
        𝓭                   (-c / x)
    _ ≤ 𝒱        (-c * 𝓁        ((x + 1) / x)) := 𝓖.mpr               hm
    _ = (x / (x + 1)) ^ c := by
      rw [𝕲                    (div_pos hx hx1)]
      congr 1
      rw [𝔢            hx1.ne' hx.ne', 𝔢            hx.ne' hx1.ne']
      ring

lemma power_decay_of_step (s c : ℝ) (E : ℕ → ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) (hcs : c ≤ s) (hE : 0 ≤ E 0)
    (hstep : ∀ n, E (n + 1) ≤ (1 - c / (s + n)) * E n) (n : ℕ) :
    E n ≤ E 0 * (s / (s + n)) ^ c := by
  induction n with
  | zero => simp [hs.ne']
  | succ n ih =>
      have hx : 0 < s + (n : ℝ) := by positivity
      have ha : 0 ≤ 1 - c / (s + n) := by
        apply sub_nonneg.mpr
        apply (div_le_one hx).mpr
        linarith [𝒰               (α := ℝ) n]
      have hp : 0 ≤ E 0 * (s / (s + n)) ^ c := by positivity
      calc
        E (n + 1) ≤ (1 - c / (s + n)) * E n := hstep n
        _ ≤ (1 - c / (s + n)) * (E 0 * (s / (s + n)) ^ c) :=
          mul_le_mul_of_nonneg_left ih ha
        _ = (E 0 * (s / (s + n)) ^ c) * (1 - c / (s + n)) := by ring
        _ ≤ (E 0 * (s / (s + n)) ^ c) * ((s + n) / (s + n + 1)) ^ c :=
          mul_le_mul_of_nonneg_left (one_sub_div_le_rpow_ratio _ _ hx hc) hp
        _ = E 0 * (s / (s + (n + 1 : ℕ))) ^ c := by
          rw [mul_assoc, ← 𝕳             (by positivity : 0 ≤ s / (s + n))
            (by positivity : 0 ≤ (s + n) / (s + n + 1))]
          congr 1
          congr 1
          push_cast
          field_simp [hx.ne']
          <;> ring

end AXPolya

-- SOURCE PolyaArithmetic.lean

/-! Draft fixed-total arithmetic for the owned visibility argument. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma harmonic_nonneg (n : ℕ) : (0 : ℚ) ≤ harmonic n := by
  unfold harmonic
  exact 𝒾                 fun i _ => inv_nonneg.mpr (𝒰               _)

def arithWeight (k H : ℕ) : ℝ :=
  ∑ d ∈ H.divisors, (𝒞                          d : ℝ) / (d : ℝ) ^ (k - 1)

lemma sum_moebius_divisors_real (H : ℕ) :
    (∑ d ∈ H.divisors, (𝒞                          d : ℝ)) =
      if H = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f H)
    𝔙                                      
  have hz : (∑ d ∈ H.divisors, 𝒞                          d) =
      if H = 1 then 1 else 0 := by
    simpa only [𝓘                                    , 𝔘                           ] using h
  exact_mod_cast hz

lemma gcd_dvd_total {k : ℕ} (q : Fin k → ℕ) :
    𝒬.gcd           q ∣ ∑ i, q i := by
  apply 𝕢             
  intro i hi
  exact 𝕠              (f := q) (𝒪               i)

lemma visibility_moebius {k : ℕ} (q : Fin k → ℕ) (hH : 0 < ∑ i, q i) :
    (if 𝒬.gcd           q = 1 then (1 : ℝ) else 0) =
      ∑ d ∈ (∑ i, q i).divisors, (𝒞                          d : ℝ) *
        (if ∀ i, d ∣ q i then 1 else 0) := by
  classical
  let H := ∑ i, q i
  let g := 𝒬.gcd           q
  have hgH : g ∣ H := gcd_dvd_total q
  have hg : g ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hgH
    exact (𝓗            hH) hgH
  have hf : (H.divisors.filter fun d => ∀ i, d ∣ q i) = g.divisors := by
    ext d
    simp only [𝒳                , 𝔟               ]
    constructor
    · rintro ⟨⟨hdH, hH0⟩, hd⟩
      exact ⟨𝔀.mpr                  (fun i _ => hd i), hg⟩
    · rintro ⟨hdg, hg0⟩
      exact ⟨⟨hdg.trans hgH, 𝓗            hH⟩,
        fun i => (𝔀.mp                  hdg) i (𝒪               i)⟩
  symm
  calc
    _ = ∑ d ∈ H.divisors.filter (fun d => ∀ i, d ∣ q i),
        (𝒞                          d : ℝ) := by
      rw [𝓰                ]
      apply 𝒢                rfl
      intro d hd
      split_ifs <;> simp
    _ = ∑ d ∈ g.divisors, (𝒞                          d : ℝ) := by rw [hf]
    _ = _ := sum_moebius_divisors_real g

lemma abs_arithWeight_le_harmonic (k H : ℕ) (hk : 2 ≤ k) :
    |arithWeight k H| ≤ (harmonic H : ℝ) := by
  classical
  unfold arithWeight
  calc
    _ ≤ ∑ d ∈ H.divisors,
        |(𝒞                          d : ℝ) / (d : ℝ) ^ (k - 1)| :=
      𝓎                         _ _
    _ ≤ ∑ d ∈ H.divisors, (d : ℝ)⁻¹ := by
      apply 𝒩                
      intro d hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast 𝒽                       hd
      have hd1 : 1 ≤ (d : ℝ) := by
        exact_mod_cast 𝒲                 (𝒽                       hd)
      have hm : |(𝒞                          d : ℝ)| ≤ 1 := by
        exact_mod_cast (𝓙                                     (n := d))
      have hp : (d : ℝ) ≤ (d : ℝ) ^ (k - 1) := by
        simpa using pow_le_pow_right₀ hd1 (show 1 ≤ k - 1 by omega)
      rw [abs_div, abs_of_nonneg (pow_nonneg hd0.le _)]
      calc
        _ ≤ 1 / (d : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right hm (by positivity)
        _ ≤ (d : ℝ)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hd0 hp
    _ ≤ ∑ d ∈ 𝓳          1 H, (d : ℝ)⁻¹ := by
      apply 𝓍                                    
      · intro d hd
        exact 𝓶.mpr              ⟨𝒽                       hd, Nat.divisor_le hd⟩
      · intro d hd hd'
        positivity
    _ = (harmonic H : ℝ) := by
      simp only [harmonic_eq_sum_Icc, 𝔤           , 𝔥           , 𝔞               ]

lemma abs_arithWeight_le_log (k H : ℕ) (hk : 2 ≤ k) :
    |arithWeight k H| ≤ 1 + 𝓁        H :=
  (abs_arithWeight_le_harmonic k H hk).trans (harmonic_le_one_add_log H)

lemma sum_divisor_count_le_harmonic (N : ℕ) :
    (∑ n ∈ 𝓂          0 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (harmonic N : ℝ) := by
  have hid : 𝓂          0 N = 𝓳          1 N := by
    ext n
    simp only [𝓆             , 𝓶             ]
    omega
  have he := 𝔔                                            N
  have hcast : (∑ n ∈ 𝓂          0 N, (n.divisors.card : ℝ)) =
      ∑ d ∈ 𝓂          0 N, ((N / d : ℕ) : ℝ) := by
    exact_mod_cast (by simpa only [𝔗                                  ] using he)
  rw [hcast]
  calc
    _ ≤ ∑ d ∈ 𝓂          0 N, (N : ℝ) / d :=
      𝒩                 fun d _ => 𝔡              
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      rw [hid]
      simp only [harmonic_eq_sum_Icc, 𝔤           , 𝔥           , 𝔞               ,
        div_eq_mul_inv, 𝒦             ]

lemma sum_divisor_count_le_log (N : ℕ) :
    (∑ n ∈ 𝓂          0 N, (n.divisors.card : ℝ)) ≤
      (N : ℝ) * (1 + 𝓁        N) :=
  (sum_divisor_count_le_harmonic N).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (𝒰               N))

def sieveArithmetic (k : ℕ) : ArithmeticFunction ℝ where
  toFun d := (𝒞                          d : ℝ) / (d : ℝ) ^ (k - 1)
  map_zero' := by simp

lemma arithWeight_eq_convolution (k H : ℕ) :
    arithWeight k H = (sieveArithmetic k * 𝔓                      ) H := by
  calc
    arithWeight k H = ∑ d ∈ H.divisors, sieveArithmetic k d := rfl
    _ = _ := (𝓘                                    
      (f := sieveArithmetic k) (x := H)).symm

lemma sum_arithWeight (k N : ℕ) :
    (∑ n ∈ 𝓂          0 N, arithWeight k n) =
      ∑ d ∈ 𝓂          0 N,
        ((𝒞                          d : ℝ) / (d : ℝ) ^ (k - 1)) * (N / d : ℕ) := by
  simp_rw [arithWeight_eq_convolution]
  simpa only [sieveArithmetic, 𝔚                        ] using
    𝔖                                          (sieveArithmetic k) N

end AXPolya

-- SOURCE PolyaParentMoments.lean

/-! Owned finite estimates for the independent parent categories.
Assemble after PolyaParentChoice; this is not a root submission. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma category_internal_marginal {L : ℕ} (s : ℝ) (hs : 0 < s) (j : Fin L) :
    (∑ p : ParentCategories L, categoryWeight s p *
      (if (p j).isSome then 1 else 0)) = (j.val : ℝ) / (s + j.val) := by
  classical
  let f : (i : Fin L) → Option (Fin i.val) → ℝ := fun i a =>
    choiceWeight s i.val a * (if i = j then (if a.isSome then 1 else 0) else 1)
  have hp (p : ParentCategories L) :
      categoryWeight s p * (if (p j).isSome then 1 else 0) = ∏ i, f i (p i) := by
    dsimp [f, categoryWeight]
    rw [𝓠                      ]
    rw [𝔮                   ]
  have hf (i : Fin L) :
      (∑ a : Option (Fin i.val), f i a) =
        if i = j then (j.val : ℝ) / (s + j.val) else 1 := by
    by_cases h : i = j
    · subst i
      simpa [f] using sum_choiceWeight_internal s hs j.val
    · simpa [f, h] using sum_choiceWeight s hs i.val
  calc
    _ = ∑ p : ParentCategories L, ∏ i, f i (p i) :=
      𝒢                rfl fun p _ => hp p
    _ = ∏ i, ∑ a : Option (Fin i.val), f i a := (𝓊                f).symm
    _ = _ := by simp_rw [hf]; simp

lemma internal_count_lift {L : ℕ} (p : ParentCategories L) :
    ((internalVertices (liftParent p)).card : ℝ) =
      ∑ i, (if (p i).isSome then (1 : ℝ) else 0) := by
  classical
  simp [internalVertices, liftParent, 𝓴             ]

lemma expected_internal_count (s : ℝ) (hs : 0 < s) (L : ℕ) :
    (∑ p : ParentCategories L, categoryWeight s p *
      ((internalVertices (liftParent p)).card : ℝ)) =
        ∑ i : Fin L, (i.val : ℝ) / (s + i.val) := by
  simp_rw [internal_count_lift, 𝒦             ]
  rw [𝒶              ]
  exact 𝒢                rfl fun i _ => category_internal_marginal s hs i

lemma expected_internal_count_le (s : ℝ) (hs : 0 < s) (L : ℕ) :
    (∑ p : ParentCategories L, categoryWeight s p *
      ((internalVertices (liftParent p)).card : ℝ)) ≤ (L : ℝ)^2 / s := by
  rw [expected_internal_count s hs]
  calc
    _ ≤ ∑ _i : Fin L, (L : ℝ) / s := by
      apply 𝒩                
      intro i hi
      have hi0 : 0 ≤ (i.val : ℝ) := 𝒰               _
      have hiL : (i.val : ℝ) ≤ L := by exact_mod_cast i.isLt.le
      calc
        (i.val : ℝ) / (s + i.val) ≤ (i.val : ℝ) / s :=
          div_le_div_of_nonneg_left hi0 hs (by linarith)
        _ ≤ (L : ℝ) / s := div_le_div_of_nonneg_right hiL hs.le
    _ = _ := by simp [pow_two]; ring

lemma bad_leaf_mass_le (s : ℝ) (hs : 0 < s) (L : ℕ) (hL : 0 < L) :
    (∑ p : ParentCategories L, categoryWeight s p *
      (if 2 * (goodLeaves (liftParent p)).card < L then 1 else 0)) ≤
        4 * (L : ℝ) / s := by
  classical
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hp (p : ParentCategories L) :
      (if 2 * (goodLeaves (liftParent p)).card < L then (1 : ℝ) else 0) ≤
        (4 / (L : ℝ)) * ((internalVertices (liftParent p)).card : ℝ) := by
    split_ifs with hbad
    · have hg := good_leaves_card (liftParent p)
      have hn : L ≤ 4 * (internalVertices (liftParent p)).card := by omega
      have hr : (L : ℝ) ≤ 4 * ((internalVertices (liftParent p)).card : ℝ) := by
        exact_mod_cast hn
      have hdiv : (1 : ℝ) ≤
          (4 * ((internalVertices (liftParent p)).card : ℝ)) / (L : ℝ) :=
        (le_div_iff₀ hLr).mpr (by simpa using hr)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
    · positivity
  calc
    _ ≤ ∑ p : ParentCategories L, categoryWeight s p *
        ((4 / (L : ℝ)) * ((internalVertices (liftParent p)).card : ℝ)) := by
      exact 𝒩                 fun p _ =>
        mul_le_mul_of_nonneg_left (hp p) (categoryWeight_nonneg s hs p)
    _ = (4 / (L : ℝ)) * ∑ p : ParentCategories L, categoryWeight s p *
        ((internalVertices (liftParent p)).card : ℝ) := by
      rw [𝒦             ]
      exact 𝒢                rfl fun p _ => by ring
    _ ≤ (4 / (L : ℝ)) * ((L : ℝ)^2 / s) :=
      mul_le_mul_of_nonneg_left (expected_internal_count_le s hs L) (by positivity)
    _ = _ := by field_simp <;> ring

end AXPolya

-- SOURCE PolyaCoordinateGrowth.lean

/-! Finite-history coordinate-growth estimates. Assemble after PolyaDecay. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma exists_row_lower_bound {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hrow : ∀ i, ∃ j, 0 < γ i j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ρ ≤ ∑ j, γ i j := by
  classical
  have hpos (i : Fin k) : 0 < ∑ j, γ i j := by
    obtain ⟨j, hj⟩ := hrow i
    exact hj.trans_le (𝓅                    (fun a _ => hγ i a) (𝒪               j))
  obtain ⟨i, hi, hmin⟩ := 𝓸                      
    (𝒬           : Finset (Fin k)) (fun i => ∑ j, γ i j)
      ⟨⟨0, hk⟩, 𝒪               _⟩
  refine ⟨min 1 (∑ j, γ i j), lt_min (by norm_num) (hpos i), min_le_left _ _, ?_⟩
  intro a
  exact (min_le_right _ _).trans (hmin a (𝒪               a))

lemma potential_nonneg {k : ℕ} (q : Fin k → ℝ) (hq : ∀ j, 0 ≤ q j) :
    0 ≤ potential q :=
  𝒾                 fun j _ => inv_nonneg.mpr (hq j)

lemma averagePotential_nonneg {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (hγ : ∀ i j, 0 ≤ γ i j) (n : ℕ) :
    0 ≤ averagePotential γ q n := by
  exact 𝒾                 fun c _ =>
    mul_nonneg (urnWeight_nonneg hk γ q hq hγ c)
      (potential_nonneg _ fun j => 𝒰               _)

lemma averagePotential_power_bound {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hγ : ∀ i j, 0 ≤ γ i j)
    (hrow : ∀ i, ρ ≤ ∑ j, γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (hc : ρ / (2 * (k : ℝ)) ≤ mass (fun j => (q j : ℝ))) (n : ℕ) :
    averagePotential γ q n ≤ potential (fun j => (q j : ℝ)) *
      (mass (fun j => (q j : ℝ)) / (mass (fun j => (q j : ℝ)) + n)) ^
        (ρ / (2 * (k : ℝ))) := by
  have hs := mass_pos hk (fun j => (q j : ℝ)) (by
    intro j; exact_mod_cast 𝒲                 (hq j))
  have hstep (m : ℕ) : averagePotential γ q (m + 1) ≤
      (1 - (ρ / (2 * (k : ℝ))) / (mass (fun j => (q j : ℝ)) + m)) *
        averagePotential γ q m := by
    simpa only [div_div] using averagePotential_succ_le hk γ q hq ρ hρ hγ hrow hcol m
  have he := power_decay_of_step (mass (fun j => (q j : ℝ)))
    (ρ / (2 * (k : ℝ))) (averagePotential γ q) hs (by positivity) hc
    (averagePotential_nonneg hk γ q hq hγ 0) hstep n
  simpa only [averagePotential_zero] using he

lemma small_coordinate_indicator_le {k : ℕ} (q : Fin k → ℝ)
    (hq : ∀ j, 0 < q j) (r : ℝ) (hr : 0 < r) :
    (if ∃ j, q j < r then (1 : ℝ) else 0) ≤ r * potential q := by
  classical
  have hv : 0 ≤ potential q := potential_nonneg q fun j => (hq j).le
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hinv : (q j)⁻¹ ≤ potential q :=
      𝓅                    (fun a _ => inv_nonneg.mpr (hq a).le) (𝒪               j)
    calc
      1 = q j * (q j)⁻¹ := (mul_inv_cancel₀ (hq j).ne').symm
      _ ≤ r * (q j)⁻¹ :=
        mul_le_mul_of_nonneg_right hj.le (inv_nonneg.mpr (hq j).le)
      _ ≤ r * potential q := mul_le_mul_of_nonneg_left hinv hr.le
  · exact mul_nonneg hr.le hv

lemma small_coordinate_mass_le {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (hγ : ∀ i j, 0 ≤ γ i j) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (∑ c : Fin n → Fin k, urnWeight γ q c *
      (if ∃ j, (state q c j : ℝ) < r then 1 else 0)) ≤
        r * averagePotential γ q n := by
  classical
  calc
    _ ≤ ∑ c : Fin n → Fin k, urnWeight γ q c *
        (r * potential (fun j => (state q c j : ℝ))) := by
      exact 𝒩                 fun c _ =>
        mul_le_mul_of_nonneg_left
          (small_coordinate_indicator_le _ (fun j => by
            exact_mod_cast state_pos q c hq j) r hr)
          (urnWeight_nonneg hk γ q hq hγ c)
    _ = _ := by
      unfold averagePotential
      rw [𝒦             ]
      exact 𝒢                rfl fun c _ => by ring

end AXPolya

-- SOURCE PolyaFourier.lean

/-! Finite Fourier ingredients for the owned urn argument. No root theorem. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma real_pair_variance {C : Type*} [Fintype C] (p x : C → ℝ) :
    (∑ i, ∑ j, p i * p j * (x i - x j)^2) =
      2 * (∑ i, p i) * (∑ i, p i * (x i)^2) - 2 * (∑ i, p i * x i)^2 := by
  have h (i j : C) : p i * p j * (x i - x j)^2 =
      (p i * (x i)^2) * p j + p i * (p j * (x j)^2) -
        2 * (p i * x i) * (p j * x j) := by ring
  simp_rw [h]
  simp only [𝒯                     , 𝒿                     ,
    ← 𝒦             , ← 𝒷             ]
  ring

lemma complex_pair_variance {C : Type*} [Fintype C] (p : C → ℝ) (z : C → ℂ) :
    𝒴              (∑ i, (p i : ℂ) * z i) =
      (∑ i, p i) * (∑ i, p i * 𝒴              (z i)) -
        (1 / 2 : ℝ) * ∑ i, ∑ j, p i * p j * 𝒴              (z i - z j) := by
  have hd : (∑ i, ∑ j, p i * p j * 𝒴              (z i - z j)) =
      (∑ i, ∑ j, p i * p j * ((z i).re - (z j).re)^2) +
        (∑ i, ∑ j, p i * p j * ((z i).im - (z j).im)^2) := by
    simp only [𝓩                   , 𝔉             , 𝔊             ,
      mul_add, 𝒯                     , pow_two]
  rw [hd, real_pair_variance, real_pair_variance]
  simp only [𝓩                   , 𝔴             , 𝕌             , 𝔍             ,
    𝔎             , 𝓯                , 𝔁                , zero_mul, mul_zero,
    sub_zero, zero_add]
  have hn : (∑ i, p i * ((z i).re * (z i).re + (z i).im * (z i).im)) =
      (∑ i, p i * (z i).re ^ 2) + (∑ i, p i * (z i).im ^ 2) := by
    simp [mul_add, 𝒯                     , pow_two]
  rw [hn]
  ring

lemma complex_pair_gap {C : Type*} [Fintype C] (p : C → ℝ) (z : C → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hz : ∀ i, 𝒴              (z i) = 1) (a b : C) :
    𝒴              (∑ i, (p i : ℂ) * z i) ≤
      1 - (1 / 2 : ℝ) * p a * p b * 𝒴              (z a - z b) := by
  classical
  have hn (i j : C) : 0 ≤ p i * p j * 𝒴              (z i - z j) := by
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (𝕆                     _)
  have hrow : p a * p b * 𝒴              (z a - z b) ≤
      ∑ j, p a * p j * 𝒴              (z a - z j) :=
    𝓅                    (fun j _ => hn a j) (𝒪               b)
  have hcol : (∑ j, p a * p j * 𝒴              (z a - z j)) ≤
      ∑ i, ∑ j, p i * p j * 𝒴              (z i - z j) :=
    𝓅                   
      (fun i _ => 𝒾                 fun j _ => hn i j) (𝒪               a)
  rw [complex_pair_variance]
  simp only [hz, mul_one, hs, one_mul]
  nlinarith [hrow.trans hcol]

lemma zmod_character_orthogonality (d : ℕ) [NeZero d] (t : ZMod d) :
    (∑ r : ZMod d, 𝒜               (t * r)) = if t = 0 then (d : ℂ) else 0 := by
  classical
  split_ifs with ht
  · simp [ht, 𝔏        ]
  · exact AddChar.sum_eq_zero_of_ne_one (𝕩                           d ht)

lemma zmod_character_norm (d : ℕ) [NeZero d] (t : ZMod d) :
    𝒴              (𝒜               t) = 1 := by
  rw [𝓀                    ]
  exact Circle.normSq_coe _

def iidWeight {I C : Type*} [Fintype I] (p : C → ℝ) (c : I → C) : ℝ :=
  ∏ i, p (c i)

lemma iidWeight_nonneg {I C : Type*} [Fintype I] (p : C → ℝ)
    (hp : ∀ a, 0 ≤ p a) (c : I → C) : 0 ≤ iidWeight p c :=
  𝓏                  fun i _ => hp (c i)

lemma iid_characteristic {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℝ) (z : C → ℂ) :
    (∑ c : I → C, (iidWeight p c : ℂ) * ∏ i, z (c i)) =
      (∑ a, (p a : ℂ) * z a) ^ 𝒥            I := by
  classical
  simp_rw [iidWeight, 𝔾                  , ← 𝓠                      ]
  rw [← 𝓊                (ι := I)
    (fun (_ : I) (a : C) => (p a : ℂ) * z a)]
  simp

end AXPolya

-- SOURCE PolyaTrig.lean

/-! Quantitative separation of distinct residue characters. -/

noncomputable section

namespace AXPolya

lemma sin_pi_mul_lower (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ 𝔪        (Real.pi * x) := by
  by_cases h : x ≤ 1 - x
  · rw [min_eq_left h]
    have hx2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [𝓫          ]
    have hs := 𝔜               (mul_nonneg 𝓫.le           hx0) hx2
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rwa [he] at hs
  · rw [min_eq_right (le_of_not_ge h)]
    have hy0 : 0 ≤ 1 - x := by linarith
    have hy2 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith [𝓫          ]
    have hs := 𝔜               (mul_nonneg 𝓫.le           hy0) hy2
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp
    rw [he] at hs
    have ht : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
    rwa [ht, 𝕫              ] at hs

lemma exp_circle_gap (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤
      ‖𝓺           (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ := by
  rw [𝕄                                    ]
  have he : (2 * Real.pi * x) / 2 = Real.pi * x := by ring
  rw [he, 𝓥               ]
  have hs := sin_pi_mul_lower x hx0 hx1
  have hs0 : 0 ≤ 𝔪        (Real.pi * x) :=
    𝕬                                  (by positivity) (by nlinarith [𝓫          ])
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  linarith

lemma character_value_gap (d : ℕ) [NeZero d] (t : ZMod d) (ht : t ≠ 0) :
    4 / (d : ℝ) ≤ ‖𝒜               t - 1‖ := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  have hv0 : 0 < t.val := 𝒸                  (by
    intro h
    exact ht ((𝕨                t).mp h))
  have hvd := 𝓲           t
  have hxmin : (1 : ℝ) / d ≤ min ((t.val : ℝ) / d) (1 - (t.val : ℝ) / d) := by
    apply le_min
    · apply div_le_div_of_nonneg_right _ hd.le
      exact_mod_cast hv0
    · apply (le_sub_iff_add_le).mpr
      rw [← add_div]
      apply (div_le_one hd).mpr
      exact_mod_cast (show 1 + t.val ≤ d by omega)
  have hx0 : 0 ≤ (t.val : ℝ) / d := by positivity
  have hx1 : (t.val : ℝ) / d ≤ 1 := by
    apply (div_le_one hd).mpr
    exact_mod_cast hvd.le
  have he : 𝒜               t =
      𝓺           (Complex.I * (2 * Real.pi * ((t.val : ℝ) / d) : ℝ)) := by
    rw [𝓀                    , 𝔄                  ]
    congr 1
    push_cast
    ring
  rw [he]
  calc
    4 / (d : ℝ) = 4 * (1 / (d : ℝ)) := by ring
    _ ≤ 4 * min ((t.val : ℝ) / d) (1 - (t.val : ℝ) / d) := by linarith
    _ ≤ _ := exp_circle_gap _ hx0 hx1

lemma character_pair_gap (d : ℕ) [NeZero d] (a b : ZMod d) (hab : a ≠ b) :
    16 / (d : ℝ)^2 ≤ 𝒴              (𝒜               a - 𝒜               b) := by
  have hb : 𝒜               b ≠ 0 := by
    rw [𝓀                    ]
    exact (Circle.coe_ne_zero _)
  have hn : ‖𝒜               b‖ = 1 := by
    rw [𝓀                    ]
    exact Circle.norm_coe _
  have he : 𝒜               (a - b) - 1 =
      (𝒜               a - 𝒜               b) / 𝒜               b := by
    rw [AddChar.map_sub_eq_div, sub_div, div_self hb]
  have h := character_value_gap d (a - b) (sub_ne_zero.mpr hab)
  rw [he, norm_div, hn, div_one] at h
  rw [𝓌                        ]
  have h0 : 0 ≤ 4 / (d : ℝ) := by positivity
  have hs := sq_le_sq₀ h0 (norm_nonneg _) |>.mpr h
  norm_num [div_pow] at hs
  exact hs

end AXPolya

-- SOURCE PolyaSpectral.lean

/-! Assemble after PolyaFourier and PolyaTrig. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma norm_pow_le_exp_of_sq (z : ℂ) (a : ℝ)
    (h : ‖z‖^2 ≤ 1 - a) (M : ℕ) :
    ‖z^M‖ ≤ 𝒱        (-a * M / 2) := by
  have hexp : 𝒱        (-a / 2)^2 = 𝒱        (-a) := by
    rw [← 𝔑               ]
    congr 1
    ring
  have hsq : ‖z‖^2 ≤ 𝒱        (-a) := by
    exact h.trans (by simpa [sub_eq_add_neg, add_comm] using 𝓭                   (-a))
  have hn : ‖z‖ ≤ 𝒱        (-a / 2) :=
    (sq_le_sq₀ (norm_nonneg _) (𝓱            _).le).mp (by rwa [hexp])
  rw [norm_pow]
  calc
    ‖z‖^M ≤ (𝒱        (-a / 2))^M := pow_le_pow_left₀ (norm_nonneg _) hn M
    _ = _ := by rw [← 𝔑               ]; congr 1; ring

lemma exists_probability_large {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (hs : ∑ i, p i = 1) : ∃ a, 1 / (k : ℝ) ≤ p a := by
  classical
  obtain ⟨a, ha, hmax⟩ := 𝕡                      
    (𝒬           : Finset (Fin k)) p ⟨⟨0, hk⟩, 𝒪               _⟩
  have h : (∑ i, p i) ≤ ∑ _i : Fin k, p a :=
    𝒩                 fun i _ => hmax i (𝒪               i)
  simp only [hs, 𝓋               , 𝓓               , 𝒹               , nsmul_eq_mul] at h
  exact ⟨a, (div_le_iff₀ (by exact_mod_cast hk : 0 < (k : ℝ))).mpr
    (by simpa only [mul_comm] using h)⟩

lemma exists_phase_different {C A : Type*} (r : C → A) (a : C)
    (h : ∃ i j, r i ≠ r j) : ∃ b, r a ≠ r b := by
  obtain ⟨i, j, hij⟩ := h
  by_cases hi : r i = r a
  · exact ⟨j, fun hj => hij (hi.trans hj)⟩
  · exact ⟨i, Ne.symm hi⟩

lemma categorical_character_bound {k : ℕ} (hk : 0 < k) (d : ℕ) [NeZero d]
    (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (r : Fin k → ZMod d) (hr : ∃ i j, r i ≠ r j)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i) (M : ℕ) :
    ‖(∑ i, (p i : ℂ) * 𝒜               (r i))^M‖ ≤
      𝒱        (-(pmin / ((k : ℝ) * (d : ℝ)^2)) * M / 2) := by
  obtain ⟨a, ha⟩ := exists_probability_large hk p hs
  obtain ⟨b, hab⟩ := exists_phase_different r a hr
  have h := complex_pair_gap p (fun i => 𝒜               (r i)) hp hs
    (fun i => zmod_character_norm d (r i)) a b
  have hgap := character_pair_gap d (r a) (r b) hab
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdR : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  have hpa : 1 ≤ (k : ℝ) * p a := by
    simpa [mul_comm] using (div_le_iff₀ hkR).mp ha
  have hprod : pmin ≤ (k : ℝ) * p a * p b :=
    (hmin b).trans (by nlinarith [mul_le_mul_of_nonneg_right hpa (hp b)])
  have hgap' : 16 ≤ 𝒴              (𝒜               (r a) - 𝒜               (r b)) *
      (d : ℝ)^2 := (div_le_iff₀ (by positivity)).mp hgap
  have hterm : pmin / ((k : ℝ) * (d : ℝ)^2) ≤
      (1 / 2 : ℝ) * p a * p b *
        𝒴              (𝒜               (r a) - 𝒜               (r b)) := by
    apply (div_le_iff₀ (mul_pos hkR (sq_pos_of_pos hdR))).mpr
    have ht := mul_le_mul_of_nonneg_left hgap'
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hkR.le)
        (hp a)) (hp b))
    nlinarith
  apply norm_pow_le_exp_of_sq
  rw [← 𝓌                        ]
  exact h.trans (by linarith)

end AXPolya

-- SOURCE PolyaTallies.lean

/-! Finite categorical tallies, assembled after the owned mixture/Fourier files. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma char_sum {A J : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ)
    (s : Finset J) (f : J → A) : ψ (∑ j ∈ s, f j) = ∏ j ∈ s, ψ (f j) := by
  classical
  induction s using 𝕟                   with
  | empty => simp
  | @insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]

def tally {I C : Type*} [Fintype I] [DecidableEq C] (c : I → C) (a : C) : ℕ :=
  ∑ i, if c i = a then 1 else 0

lemma sum_tally {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C] (c : I → C) :
    ∑ a, tally c a = 𝒥            I := by
  unfold tally
  rw [𝒶              ]
  simp

lemma tally_joinLabels {L : ℕ} {C : Type*} [DecidableEq C]
    (p : Parent L) (σ : NonLeaf p → C) (τ : Leaf p → C) (a : C) :
    tally (joinLabels p σ τ) a = tally σ a + tally τ a := by
  classical
  unfold tally
  have h := 𝔬                                   (fun i : Fin L => i ∈ goodLeaves p)
    (fun i => if joinLabels p σ τ i = a then (1 : ℕ) else 0)
  simp_rw [joinLabels_leaf, joinLabels_nonleaf] at h
  have h' := h.symm.trans (𝔧            _ _)
  convert h' using 1 <;> congr!

lemma histogram_eq_tally {k n : ℕ} (c : Fin n → Fin k) : histogram c = tally c := rfl

lemma weighted_tally_zmod {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (d : ℕ) (c : I → C) (θ : C → ZMod d) :
    (∑ a, θ a * (tally c a : ZMod d)) = ∑ i, θ (c i) := by
  unfold tally
  simp only [𝓦           , 𝓾           , 𝓽           , 𝓹            , 𝒦             ,
    mul_ite, mul_one, mul_zero]
  rw [𝒶              ]
  simp

def charPhase {C : Type*} [Fintype C] (d : ℕ) [NeZero d]
    (θ : C → ZMod d) (x : C → ℕ) : ℂ :=
  𝒜               (∑ a, θ a * (x a : ZMod d))

lemma charPhase_tally {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (d : ℕ) [NeZero d] (θ : C → ZMod d) (b : C → ℕ) (c : I → C) :
    charPhase d θ (fun a => b a + tally c a) =
      charPhase d θ b * ∏ i, 𝒜               (θ (c i)) := by
  unfold charPhase
  simp only [𝓒           , mul_add, 𝒯                     , weighted_tally_zmod,
    AddChar.map_add_eq_mul, char_sum]

lemma iid_tally_characteristic {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (d : ℕ) [NeZero d] (θ : C → ZMod d) (b : C → ℕ) (p : C → ℝ) :
    (∑ c : I → C, (iidWeight p c : ℂ) *
      charPhase d θ (fun a => b a + tally c a)) =
        charPhase d θ b * (∑ a, (p a : ℂ) * 𝒜               (θ a)) ^ 𝒥            I := by
  simp_rw [charPhase_tally]
  calc
    _ = charPhase d θ b * ∑ c : I → C,
        (iidWeight p c : ℂ) * ∏ i, 𝒜               (θ (c i)) := by
      rw [𝒦             ]
      exact 𝒢                rfl fun c _ => by ring
    _ = _ := by
      rw [iid_characteristic (I := I) (C := C) p (fun a => 𝒜               (θ a))]

lemma vector_character_orthogonality {C : Type*} [Fintype C] [DecidableEq C]
    (d : ℕ) [NeZero d] (x : C → ℕ) :
    (∑ θ : C → ZMod d, charPhase d θ x) =
      if ∀ a, d ∣ x a then (d : ℂ) ^ 𝒥            C else 0 := by
  classical
  unfold charPhase
  simp_rw [char_sum]
  rw [← 𝓊                (ι := C)
    (fun (j : C) (r : ZMod d) => 𝒜               (r * (x j : ZMod d)))]
  have h (a : C) : (∑ r : ZMod d, 𝒜               (r * (x a : ZMod d))) =
      if d ∣ x a then (d : ℂ) else 0 := by
    simpa only [mul_comm, 𝓜                       ] using
      zmod_character_orthogonality d (x a : ZMod d)
  simp_rw [h]
  rw [𝔭                    ]
  simp

lemma iid_divisibility_fourier {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (d : ℕ) [NeZero d] (b : C → ℕ) (p : C → ℝ) :
    (d : ℂ) ^ 𝒥            C *
      (∑ c : I → C, (iidWeight p c : ℂ) *
        (if ∀ a, d ∣ b a + tally c a then 1 else 0)) =
      ∑ θ : C → ZMod d, charPhase d θ b *
        (∑ a, (p a : ℂ) * 𝒜               (θ a)) ^ 𝒥            I := by
  classical
  have h (c : I → C) : (d : ℂ) ^ 𝒥            C *
      (if ∀ a, d ∣ b a + tally c a then 1 else 0) =
        ∑ θ : C → ZMod d, charPhase d θ (fun a => b a + tally c a) := by
    rw [vector_character_orthogonality]
    split_ifs <;> simp
  calc
    _ = ∑ c : I → C, (iidWeight p c : ℂ) *
        ∑ θ : C → ZMod d, charPhase d θ (fun a => b a + tally c a) := by
      rw [𝒦             ]
      apply 𝒢                rfl
      intro c hc
      rw [← h c]
      ring
    _ = ∑ θ : C → ZMod d, ∑ c : I → C, (iidWeight p c : ℂ) *
        charPhase d θ (fun a => b a + tally c a) := by
      simp_rw [𝒦             ]
      exact 𝒶              
    _ = _ := by simp_rw [iid_tally_characteristic]

end AXPolya

-- SOURCE PolyaFrequencyCount.lean

/-! Elementary near-zero frequency count; no Gaussian integral is needed. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def residueDistance (d : ℕ) [NeZero d] (r : ZMod d) : ℝ :=
  min ((r.val : ℝ) / d) (1 - (r.val : ℝ) / d)

lemma residueDistance_nonneg (d : ℕ) [NeZero d] (r : ZMod d) :
    0 ≤ residueDistance d r := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  unfold residueDistance
  apply le_min (by positivity)
  apply sub_nonneg.mpr
  apply (div_le_one hd).mpr
  exact_mod_cast (𝓲           r).le

lemma neg_residue_value {d : ℕ} [NeZero d] (r : ZMod d) (hr : r ≠ 0) :
    (((-r).val : ℝ) / d) = 1 - (r.val : ℝ) / d := by
  letI : NeZero r := ⟨hr⟩
  rw [𝕦                      , 𝔦            (𝓲           r).le, sub_div]
  rw [div_self (by exact_mod_cast NeZero.ne d : (d : ℝ) ≠ 0)]

lemma low_frequency_card (d : ℕ) [NeZero d] (t : ℝ) :
    (𝒬.filter           fun r : ZMod d => (r.val : ℝ) < (d : ℝ) * t).card ≤
      𝓷        ((d : ℝ) * t) := by
  classical
  let S := 𝒬.filter           fun r : ZMod d => (r.val : ℝ) < (d : ℝ) * t
  have hsub : S.image 𝔩        ⊆ 𝒵            (𝓷        ((d : ℝ) * t)) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := 𝓛.mp                hn
    exact 𝓃.mpr                (Nat.lt_ceil.mpr (𝒳.mp                 hr).2)
  calc
    S.card = (S.image 𝔩       ).card :=
      (𝓇                              S (𝕧                  d)).symm
    _ ≤ (𝒵            (𝓷        ((d : ℝ) * t))).card := 𝓔                   hsub
    _ = _ := 𝔅                 _

lemma near_frequency_card (d : ℕ) [NeZero d] (t : ℝ) (ht : 0 < t) :
    ((𝒬.filter           fun r : ZMod d => residueDistance d r < t).card : ℝ) ≤
      2 * ((d : ℝ) * t + 1) := by
  classical
  have hd : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  let S := 𝒬.filter           fun r : ZMod d => (r.val : ℝ) < (d : ℝ) * t
  let T := 𝒬.filter           fun r : ZMod d => residueDistance d r < t
  have hsub : T ⊆ S ∪ S.image (fun r => -r) := by
    intro r hr
    have hx : min ((r.val : ℝ) / d) (1 - (r.val : ℝ) / d) < t :=
      (𝒳.mp                 hr).2
    rcases min_lt_iff.mp hx with h | h
    · apply 𝓻                    
      exact 𝒳.mpr                 ⟨𝒪               _, by
        simpa [mul_comm] using (div_lt_iff₀ hd).mp h⟩
    · by_cases hr0 : r = 0
      · subst r
        apply 𝓻                    
        exact 𝒳.mpr                 ⟨𝒪               _, by simpa using mul_pos hd ht⟩
      · apply 𝕜                     
        apply 𝓛.mpr               
        refine ⟨-r, 𝒳.mpr                 ⟨𝒪               _, ?_⟩, neg_neg r⟩
        rw [← neg_residue_value r hr0] at h
        simpa [mul_comm] using (div_lt_iff₀ hd).mp h
  have hc : T.card ≤ 2 * 𝓷        ((d : ℝ) * t) := by
    calc
      T.card ≤ (S ∪ S.image (fun r => -r)).card := 𝓔                   hsub
      _ ≤ S.card + (S.image (fun r => -r)).card := 𝓼                    ..
      _ = 2 * S.card := by rw [𝓇                              S neg_injective]; omega
      _ ≤ _ := Nat.mul_le_mul_left 2 (low_frequency_card d t)
  have hcr : (T.card : ℝ) ≤ 2 * (𝓷        ((d : ℝ) * t) : ℝ) := by exact_mod_cast hc
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ) * t by positivity)
  exact hcr.trans (by linarith)

lemma character_distance_gap (d : ℕ) [NeZero d] (r : ZMod d) :
    16 * (residueDistance d r)^2 ≤ 𝒴              (𝒜               r - 1) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  have hx0 : 0 ≤ (r.val : ℝ) / d := by positivity
  have hx1 : (r.val : ℝ) / d ≤ 1 := by
    apply (div_le_one hd).mpr
    exact_mod_cast (𝓲           r).le
  have he : 𝒜               r =
      𝓺           (Complex.I * (2 * Real.pi * ((r.val : ℝ) / d) : ℝ)) := by
    rw [𝓀                    , 𝔄                  ]
    congr 1
    push_cast
    ring
  have h := exp_circle_gap _ hx0 hx1
  rw [← he] at h
  change 4 * residueDistance d r ≤ ‖𝒜               r - 1‖ at h
  have h0 : 0 ≤ 4 * residueDistance d r := by
    exact mul_nonneg (by norm_num) (residueDistance_nonneg d r)
  have hsq := (sq_le_sq₀ h0 (norm_nonneg _)).mpr h
  rw [← 𝓌                        ] at hsq
  nlinarith

end AXPolya

-- SOURCE PolyaSmallMod.lean

/-! Small-modulus Fourier mixing, assembled after the owned tally/spectral files. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma sum_constant_functions {C A : Type*} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
    (a : C) (F : (C → A) → ℂ) :
    (∑ θ : C → A, if ∀ i, θ i = θ a then F θ else 0) =
      ∑ r : A, F (fun _ => r) := by
  classical
  rw [← 𝓰                ]
  symm
  apply 𝓵              (fun r _ => fun _ : C => r)
  · intro r hr
    simp
  · intro r hr s hs hrs
    exact congrFun hrs a
  · intro θ hθ
    refine ⟨θ a, 𝒪               _, ?_⟩
    funext i
    exact ((𝒳.mp                 hθ).2 i).symm
  · intro r hr
    rfl

lemma charPhase_norm {C : Type*} [Fintype C] (d : ℕ) [NeZero d]
    (θ : C → ZMod d) (b : C → ℕ) : ‖charPhase d θ b‖ = 1 := by
  unfold charPhase
  rw [𝓀                    ]
  exact Circle.norm_coe _

lemma constant_character_summand {C : Type*} [Fintype C]
    (d : ℕ) [NeZero d] (r : ZMod d) (b : C → ℕ)
    (p : C → ℝ) (hs : ∑ a, p a = 1) (M : ℕ) :
    charPhase d (fun _ : C => r) b * (∑ a, (p a : ℂ) * 𝒜               r)^M =
      𝒜               (r * (((∑ a, b a) + M : ℕ) : ZMod d)) := by
  have hsc : (∑ a, (p a : ℂ)) = 1 := by exact_mod_cast hs
  rw [← 𝒷             , hsc, one_mul, ← AddChar.map_nsmul_eq_pow]
  unfold charPhase
  rw [← 𝒦             , ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring

lemma sum_constant_character_summands {C : Type*} [Fintype C] [DecidableEq C]
    (a : C) (d : ℕ) [NeZero d] (b : C → ℕ) (p : C → ℝ)
    (hs : ∑ a, p a = 1) (M : ℕ) :
    (∑ θ : C → ZMod d, if ∀ i, θ i = θ a then
      charPhase d θ b * (∑ i, (p i : ℂ) * 𝒜               (θ i))^M else 0) =
        if d ∣ (∑ i, b i) + M then (d : ℂ) else 0 := by
  have hc := sum_constant_functions (C := C) (A := ZMod d) a
    (fun θ => charPhase d θ b * (∑ i, (p i : ℂ) * 𝒜               (θ i))^M)
  have hc' : (∑ θ : C → ZMod d, if ∀ i, θ i = θ a then
      charPhase d θ b * (∑ i, (p i : ℂ) * 𝒜               (θ i))^M else 0) =
        ∑ r : ZMod d, charPhase d (fun _ : C => r) b *
          (∑ i, (p i : ℂ) * 𝒜               r)^M := by
    convert hc using 1 <;> congr!
  rw [hc']
  simp_rw [constant_character_summand d _ b p hs M]
  simpa only [mul_comm, 𝓜                       ] using
    zmod_character_orthogonality d (((∑ i, b i) + M : ℕ) : ZMod d)

lemma fourier_remainder_bound {k : ℕ} (hk : 0 < k)
    (d : ℕ) [NeZero d] (b : Fin k → ℕ) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i) (M : ℕ) :
    ‖(∑ θ : Fin k → ZMod d, charPhase d θ b *
        (∑ i, (p i : ℂ) * 𝒜               (θ i))^M) -
        (if d ∣ (∑ i, b i) + M then (d : ℂ) else 0)‖ ≤
      (d : ℝ)^k * 𝒱        (-(pmin / ((k : ℝ) * (d : ℝ)^2)) * M / 2) := by
  classical
  let a : Fin k := ⟨0, hk⟩
  let F : (Fin k → ZMod d) → ℂ := fun θ =>
    charPhase d θ b * (∑ i, (p i : ℂ) * 𝒜               (θ i))^M
  have he : (∑ θ, F θ) - (if d ∣ (∑ i, b i) + M then (d : ℂ) else 0) =
      ∑ θ, if ∀ i, θ i = θ a then 0 else F θ := by
    rw [← sum_constant_character_summands (C := Fin k) a d b p hs M, ← 𝒿                     ]
    apply 𝒢                rfl
    intro θ hθ
    split_ifs <;> simp_all [F]
  rw [he]
  calc
    _ ≤ ∑ θ : Fin k → ZMod d, ‖if ∀ i, θ i = θ a then 0 else F θ‖ := norm_sum_le _ _
    _ ≤ ∑ _θ : Fin k → ZMod d,
        𝒱        (-(pmin / ((k : ℝ) * (d : ℝ)^2)) * M / 2) := by
      apply 𝒩                
      intro θ hθ
      split_ifs with hc
      · simp only [norm_zero]
        exact (𝓱            _).le
      · have hr : ∃ i j, θ i ≠ θ j := by
          obtain ⟨i, hi⟩ := not_forall.mp hc
          exact ⟨i, a, hi⟩
        change ‖charPhase d θ b * (∑ i, (p i : ℂ) * 𝒜               (θ i))^M‖ ≤ _
        rw [norm_mul, charPhase_norm, one_mul]
        exact categorical_character_bound hk d p hp hs θ hr pmin hm hmin M
    _ = _ := by simp [𝔏        ]

lemma iid_small_mod_error {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (hk : 0 < k)
    (d : ℕ) [NeZero d] (b : Fin k → ℕ) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i) :
    |(∑ c : I → Fin k, iidWeight p c *
        (if ∀ a, d ∣ b a + tally c a then 1 else 0)) -
        (if d ∣ (∑ a, b a) + 𝒥            I then 1 else 0) / (d : ℝ)^(k - 1)| ≤
      𝒱        (-(pmin / ((k : ℝ) * (d : ℝ)^2)) * 𝒥            I / 2) := by
  classical
  let P : ℝ := ∑ c : I → Fin k, iidWeight p c *
    (if ∀ a, d ∣ b a + tally c a then 1 else 0)
  let A : ℝ := (if d ∣ (∑ a, b a) + 𝒥            I then 1 else 0) / (d : ℝ)^(k - 1)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hP : (∑ c : I → Fin k, (iidWeight p c : ℂ) *
      (if ∀ a, d ∣ b a + tally c a then 1 else 0)) = (P : ℂ) := by
    dsimp [P]
    push_cast
    apply 𝒢                rfl
    intro c hc
    split_ifs <;> simp
  have hA : (if d ∣ (∑ a, b a) + 𝒥            I then (d : ℂ) else 0) =
      (d : ℂ)^k * (A : ℂ) := by
    have he : (d : ℂ)^k = (d : ℂ)^(k - 1) * (d : ℂ) := by
      conv_lhs => rw [← 𝓐                  (show 1 ≤ k from hk), pow_succ]
    by_cases hdiv : d ∣ (∑ a, b a) + 𝒥            I
    · simp only [A, hdiv, ite_true, 𝕃                 , 𝕁                 ,
        𝕀                 , 𝕂                     , he]
      field_simp
    · simp [A, hdiv]
  have h := fourier_remainder_bound hk d b p hp hs pmin hm hmin (𝒥            I)
  rw [← iid_divisibility_fourier (I := I) (C := Fin k) d b p] at h
  simp only [𝒹               ] at h
  have h' : ‖(d : ℂ)^k * (P : ℂ) - (d : ℂ)^k * (A : ℂ)‖ ≤
      (d : ℝ)^k * 𝒱        (-(pmin / ((k : ℝ) * (d : ℝ)^2)) * 𝒥            I / 2) := by
    rw [← hP, ← hA]
    convert h using 1 <;> congr!
  rw [← mul_sub, norm_mul] at h'
  have hdp : ‖(d : ℂ)^k‖ = (d : ℝ)^k := by simp
  have herr : ‖(P : ℂ) - (A : ℂ)‖ = |P - A| := by
    rw [← 𝔹                 ]
    simp only [𝔂                , 𝓥               ]
  rw [hdp, herr] at h'
  have hfinal := (mul_le_mul_iff_right₀ (pow_pos hdR k)).mp h'
  convert hfinal using 1 <;> congr!

end AXPolya

-- SOURCE PolyaBinomial.lean

/-! One-coordinate characteristic functions for the large-divisor tail. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma binomial_normSq (p : ℝ) (z : ℂ) (hz : 𝒴              z = 1) :
    𝒴              ((p : ℂ) * z + ((1 - p : ℝ) : ℂ)) =
      1 - p * (1 - p) * 𝒴              (z - 1) := by
  simp only [𝓩                   , 𝕎             , 𝕏             , 𝔍             ,
    𝔎             , 𝓯                , 𝔁                , 𝔉             , 𝔊             ,
    𝔷             , 𝔸             , zero_mul, sub_zero, add_zero] at hz ⊢
  linear_combination p * hz

lemma binomial_norm_le_one (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖(p : ℂ) * z + ((1 - p : ℝ) : ℂ)‖ ≤ 1 := by
  calc
    _ ≤ ‖(p : ℂ) * z‖ + ‖((1 - p : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = p + (1 - p) := by
      simp only [norm_mul, hz, mul_one, 𝔂                , 𝓥               ,
        abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1)]
    _ = 1 := by ring

lemma binomial_far_character_bound (d : ℕ) [NeZero d]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (r : ZMod d)
    (t : ℝ) (ht : 0 ≤ t) (hfar : t ≤ residueDistance d r) (M : ℕ) :
    ‖((p : ℂ) * 𝒜               r + ((1 - p : ℝ) : ℂ))^M‖ ≤
      𝒱        (-(16 * p * (1 - p) * t^2) * M / 2) := by
  have hg := character_distance_gap d r
  have ht2 : t^2 ≤ (residueDistance d r)^2 :=
    (sq_le_sq₀ ht (residueDistance_nonneg d r)).mpr hfar
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hp1)
  apply norm_pow_le_exp_of_sq
  rw [← 𝓌                        , binomial_normSq p _ (zmod_character_norm d r)]
  have h := mul_le_mul_of_nonneg_left (show 16 * t^2 ≤
    𝒴              (𝒜               r - 1) by linarith) hpp
  nlinarith

lemma categorical_indicator_character {k : ℕ} (d : ℕ) [NeZero d]
    (p : Fin k → ℝ) (hs : ∑ j, p j = 1) (a : Fin k) (r : ZMod d) :
    (∑ j, (p j : ℂ) * 𝒜               (if j = a then r else 0)) =
      (p a : ℂ) * 𝒜               r + ((1 - p a : ℝ) : ℂ) := by
  classical
  have hsc : (∑ j, (p j : ℂ)) = 1 := by exact_mod_cast hs
  have he (j : Fin k) : (p j : ℂ) * 𝒜               (if j = a then r else 0) =
      (p j : ℂ) + (if j = a then (p a : ℂ) * (𝒜               r - 1) else 0) := by
    by_cases hj : j = a
    · subst j
      simp
      ring
    · simp [hj]
  simp_rw [he, 𝒯                     ]
  simp only [hsc, 𝕖                 , 𝒪              , ite_true]
  push_cast
  ring

lemma iid_single_coordinate_characteristic {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (d : ℕ) [NeZero d] (p : Fin k → ℝ) (hs : ∑ j, p j = 1)
    (a : Fin k) (r : ZMod d) (b : ℕ) :
    (∑ c : I → Fin k, (iidWeight p c : ℂ) *
      𝒜               (r * ((b + tally c a : ℕ) : ZMod d))) =
        𝒜               (r * (b : ZMod d)) *
          ((p a : ℂ) * 𝒜               r + ((1 - p a : ℝ) : ℂ))^𝒥            I := by
  classical
  have he (c : I → Fin k) :
      𝒜               (r * ((b + tally c a : ℕ) : ZMod d)) =
        𝒜               (r * (b : ZMod d)) *
          ∏ i, 𝒜               (if c i = a then r else 0) := by
    simp only [tally, 𝓒           , 𝓦           , 𝓾           , 𝓽           , 𝓹            ,
      mul_add, 𝒦             , mul_ite, mul_one, mul_zero,
      AddChar.map_add_eq_mul, char_sum]
  simp_rw [he]
  calc
    _ = 𝒜               (r * (b : ZMod d)) *
        ∑ c : I → Fin k, (iidWeight p c : ℂ) *
          ∏ i, 𝒜               (if c i = a then r else 0) := by
      rw [𝒦             ]
      exact 𝒢                rfl fun c _ => by ring
    _ = _ := by
      rw [iid_characteristic (I := I) (C := Fin k) p (fun j => 𝒜               (if j = a then r else 0)),
        categorical_indicator_character d p hs a r]

end AXPolya

-- SOURCE PolyaLargeMod.lean

/-! Uniform one-coordinate modular estimate from finite frequency counting. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma iid_single_coordinate_fourier {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (d : ℕ) [NeZero d] (p : Fin k → ℝ) (hs : ∑ j, p j = 1) (a : Fin k) (b : ℕ) :
    (d : ℂ) * (∑ c : I → Fin k, (iidWeight p c : ℂ) *
      (if d ∣ b + tally c a then 1 else 0)) =
      ∑ r : ZMod d, 𝒜               (r * (b : ZMod d)) *
        ((p a : ℂ) * 𝒜               r + ((1 - p a : ℝ) : ℂ))^𝒥            I := by
  classical
  have he (c : I → Fin k) : (d : ℂ) * (if d ∣ b + tally c a then 1 else 0) =
      ∑ r : ZMod d, 𝒜               (r * ((b + tally c a : ℕ) : ZMod d)) := by
    have h := zmod_character_orthogonality d (((b + tally c a : ℕ) : ZMod d))
    have hh : (∑ r : ZMod d,
        𝒜               (r * ((b + tally c a : ℕ) : ZMod d))) =
          if d ∣ b + tally c a then (d : ℂ) else 0 := by
      simpa only [mul_comm, 𝓜                       ] using h
    rw [hh]
    split_ifs <;> simp
  calc
    _ = ∑ c : I → Fin k, (iidWeight p c : ℂ) *
        ∑ r : ZMod d, 𝒜               (r * ((b + tally c a : ℕ) : ZMod d)) := by
      rw [𝒦             ]
      apply 𝒢                rfl
      intro c hc
      rw [← he c]
      ring
    _ = ∑ r : ZMod d, ∑ c : I → Fin k, (iidWeight p c : ℂ) *
        𝒜               (r * ((b + tally c a : ℕ) : ZMod d)) := by
      simp_rw [𝒦             ]
      exact 𝒶              
    _ = _ := by simp_rw [iid_single_coordinate_characteristic d p hs a]

lemma frequency_sum_bound (d : ℕ) [NeZero d] (t B : ℝ) (ht : 0 < t) (hB : 0 ≤ B)
    (F : ZMod d → ℂ) (hF : ∀ r, ‖F r‖ ≤ 1)
    (hfar : ∀ r, t ≤ residueDistance d r → ‖F r‖ ≤ B) :
    ‖∑ r, F r‖ ≤ 2 * ((d : ℝ) * t + 1) + (d : ℝ) * B := by
  classical
  have hp (r : ZMod d) : ‖F r‖ ≤ (if residueDistance d r < t then 1 else 0) + B := by
    split_ifs with h
    · exact (hF r).trans (by linarith)
    · simpa using hfar r (le_of_not_gt h)
  calc
    _ ≤ ∑ r, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ r : ZMod d, ((if residueDistance d r < t then 1 else 0) + B) :=
      𝒩                 fun r _ => hp r
    _ = ((𝒬.filter           fun r : ZMod d => residueDistance d r < t).card : ℝ) +
        (d : ℝ) * B := by simp [𝒯                     , 𝔏        ]
    _ ≤ _ := add_le_add (near_frequency_card d t ht) le_rfl

lemma iid_single_coordinate_modular_bound {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (d : ℕ) [NeZero d] (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hs : ∑ j, p j = 1) (a : Fin k) (b : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ c : I → Fin k, iidWeight p c * (if d ∣ b + tally c a then 1 else 0)) ≤
      2 * t + 2 / (d : ℝ) +
        𝒱        (-(16 * p a * (1 - p a) * t^2) * 𝒥            I / 2) := by
  classical
  let P : ℝ := ∑ c : I → Fin k, iidWeight p c * (if d ∣ b + tally c a then 1 else 0)
  let B := 𝒱        (-(16 * p a * (1 - p a) * t^2) * 𝒥            I / 2)
  let F : ZMod d → ℂ := fun r => 𝒜               (r * (b : ZMod d)) *
    ((p a : ℂ) * 𝒜               r + ((1 - p a : ℝ) : ℂ))^𝒥            I
  have hd : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  (NeZero.ne d)
  have hpa : p a ≤ 1 := by
    rw [← hs]
    exact 𝓅                    (fun j _ => hp j) (𝒪               a)
  have hn (r : ZMod d) : ‖𝒜               r‖ = 1 := by
    rw [𝓀                    ]
    exact Circle.norm_coe _
  have hF (r : ZMod d) : ‖F r‖ ≤ 1 := by
    dsimp [F]
    rw [norm_mul, hn, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _)
      (binomial_norm_le_one (p a) (hp a) hpa _ (hn r))
  have hfar (r : ZMod d) (hr : t ≤ residueDistance d r) : ‖F r‖ ≤ B := by
    dsimp [F]
    rw [norm_mul, hn, one_mul]
    exact binomial_far_character_bound d (p a) (hp a) hpa r t ht.le hr _
  have hsum := frequency_sum_bound d t B ht (𝓱            _).le F hF hfar
  have hP0 : 0 ≤ P := by
    exact 𝒾                 fun c _ =>
      mul_nonneg (iidWeight_nonneg p hp c) (by split_ifs <;> norm_num)
  have hPc : (∑ c : I → Fin k, (iidWeight p c : ℂ) *
      (if d ∣ b + tally c a then 1 else 0)) = (P : ℂ) := by
    dsimp [P]
    push_cast
    apply 𝒢                rfl
    intro c hc
    split_ifs <;> simp
  have he : (d : ℂ) * (P : ℂ) = ∑ r, F r := by
    simpa only [hPc, F] using iid_single_coordinate_fourier (I := I) d p hs a b
  rw [← he, norm_mul] at hsum
  have hPr : ‖(P : ℂ)‖ = P := by simp [abs_of_nonneg hP0]
  have hdr : ‖(d : ℂ)‖ = (d : ℝ) := by simp
  rw [hPr, hdr] at hsum
  change P ≤ 2 * t + 2 / (d : ℝ) + B
  calc
    P ≤ (2 * ((d : ℝ) * t + 1) + (d : ℝ) * B) / (d : ℝ) :=
      (le_div_iff₀ hd).mpr (by simpa [mul_comm] using hsum)
    _ = _ := by field_simp

end AXPolya

-- SOURCE PolyaExpectation.lean

/-! Quantitative finite-mixture bridges, not conditional-measure assumptions. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma abs_weighted_center_le {I : Type*} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (a : ℝ) :
    |(∑ i, w i * x i) - a| ≤ ∑ i, w i * |x i - a| := by
  have he : (∑ i, w i * x i) - a = ∑ i, w i * (x i - a) := by
    simp only [mul_sub, 𝒿                     , ← 𝒷             , hs, one_mul]
  rw [he]
  calc
    _ ≤ ∑ i, |w i * (x i - a)| := 𝓎                         _ _
    _ = _ := by simp_rw [abs_mul, abs_of_nonneg (hw _)]

lemma abs_weighted_average_le {I : Type*} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (B : ℝ)
    (hx : ∀ i, |x i| ≤ B) : |∑ i, w i * x i| ≤ B := by
  have h := abs_weighted_center_le w x hw hs 0
  simp only [sub_zero] at h
  calc
    _ ≤ ∑ i, w i * |x i| := h
    _ ≤ ∑ i, w i * B := 𝒩                 fun i _ =>
      mul_le_mul_of_nonneg_left (hx i) (hw i)
    _ = B := by rw [← 𝒷             , hs, one_mul]

lemma nonLeafCoefficient_nonneg {L : ℕ} {C : Type*} [Nonempty C]
    (p : Parent L) (old : C → ℝ) (γ : C → C → ℝ)
    (ho : ∀ a, 0 ≤ old a) (hγ : ∀ a b, 0 ≤ γ a b) (σ : NonLeaf p → C) :
    0 ≤ nonLeafCoefficient p old γ σ := by
  unfold nonLeafCoefficient nonLeafWeight
  apply 𝓏                 
  intro i hi
  unfold labelFactor
  cases p i <;> simp [ho, hγ]

lemma forest_error_of_leaf_error {L : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    (p : Parent L) (hp : validParent p) (old : C → ℝ) (γ : C → C → ℝ)
    (ho : ∀ a, 0 ≤ old a) (hγ : ∀ a b, 0 ≤ γ a b)
    (hs : ∑ a, old a = 1) (hcol : ∀ b, ∑ a, γ a b = 1)
    (F : (Fin L → C) → ℝ) (a ε : ℝ)
    (hF : ∀ σ : NonLeaf p → C,
      |(∑ τ : Leaf p → C, iidLeafWeight p old τ * F (joinLabels p σ τ)) - a| ≤ ε) :
    |(∑ c, forestWeight p old γ c * F c) - a| ≤ ε := by
  rw [forest_mixture]
  have h := abs_weighted_center_le (nonLeafCoefficient p old γ)
    (fun σ => ∑ τ : Leaf p → C, iidLeafWeight p old τ * F (joinLabels p σ τ))
    (nonLeafCoefficient_nonneg p old γ ho hγ)
    (sum_nonLeafCoefficient p hp old γ hs hcol) a
  calc
    _ ≤ ∑ σ : NonLeaf p → C, nonLeafCoefficient p old γ σ *
        |(∑ τ : Leaf p → C, iidLeafWeight p old τ * F (joinLabels p σ τ)) - a| := h
    _ ≤ ∑ σ : NonLeaf p → C, nonLeafCoefficient p old γ σ * ε :=
      𝒩                 fun σ _ => mul_le_mul_of_nonneg_left (hF σ)
        (nonLeafCoefficient_nonneg p old γ ho hγ σ)
    _ = ε := by rw [← 𝒷             , sum_nonLeafCoefficient p hp old γ hs hcol, one_mul]

lemma urn_forest_expectation {k L : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (F : (Fin L → Fin k) → ℝ) :
    (∑ c, urnWeight γ q c * F c) =
      ∑ p : ParentCategories L, categoryWeight (mass (fun j => (q j : ℝ))) p *
        ∑ c, forestWeight (liftParent p) (fun a => prob γ (fun j => (q j : ℝ)) a) γ c * F c := by
  simp_rw [urnWeight_parent_expansion hk γ q hq, 𝒷             ]
  rw [𝒶              ]
  apply 𝒢                rfl
  intro p hp
  rw [𝒦             ]
  exact 𝒢                rfl fun c _ => by ring

lemma urn_error_of_good_forests {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (F : (Fin L → Fin k) → ℝ) (a ε B A : ℝ)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hF : ∀ c, |F c| ≤ B) (ha : |a| ≤ A)
    (hgood : ∀ p : ParentCategories L, L ≤ 2 * (goodLeaves (liftParent p)).card →
      |(∑ c, forestWeight (liftParent p)
        (fun i => prob γ (fun j => (q j : ℝ)) i) γ c * F c) - a| ≤ ε) :
    |(∑ c, urnWeight γ q c * F c) - a| ≤
      ε + (B + A) * (4 * (L : ℝ) / mass (fun j => (q j : ℝ))) := by
  classical
  let s := mass (fun j => (q j : ℝ))
  let old := prob γ (fun j => (q j : ℝ))
  have hqR : ∀ j, 1 ≤ (q j : ℝ) := by
    intro j; exact_mod_cast 𝒲                 (hq j)
  have hs : 0 < s := mass_pos hk _ hqR
  have ho : ∀ i, 0 ≤ old i := prob_nonneg hk γ _ hγ hqR
  have hos : ∑ i, old i = 1 := sum_prob hk γ _ hcol hqR
  let X : ParentCategories L → ℝ := fun p =>
    ∑ c, forestWeight (liftParent p) old γ c * F c
  have hb (p : ParentCategories L) : |X p - a| ≤ B + A := by
    have hx : |X p| ≤ B := abs_weighted_average_le
      (forestWeight (liftParent p) old γ) F
      (fun c => forestWeight_nonneg _ _ _ c ho hγ)
      (sum_forestWeight _ (liftParent_valid p) old γ hos hcol) B hF
    calc
      _ ≤ |X p| + |a| := by simpa [sub_eq_add_neg] using abs_add_le (X p) (-a)
      _ ≤ B + A := add_le_add hx ha
  have he (p : ParentCategories L) : |X p - a| ≤ ε + (B + A) *
      (if 2 * (goodLeaves (liftParent p)).card < L then 1 else 0) := by
    split_ifs with hp
    · simpa using (hb p).trans (by linarith)
    · simpa only [mul_zero, add_zero] using hgood p (Nat.le_of_not_gt hp)
  rw [urn_forest_expectation hk γ q hq F]
  change |(∑ p, categoryWeight s p * X p) - a| ≤ _
  calc
    _ ≤ ∑ p : ParentCategories L, categoryWeight s p * |X p - a| :=
      abs_weighted_center_le (categoryWeight s) X (categoryWeight_nonneg s hs)
        (sum_categoryWeight s hs L) a
    _ ≤ ∑ p : ParentCategories L, categoryWeight s p * (ε + (B + A) *
        (if 2 * (goodLeaves (liftParent p)).card < L then 1 else 0)) :=
      𝒩                 fun p _ => mul_le_mul_of_nonneg_left (he p)
        (categoryWeight_nonneg s hs p)
    _ = ε + (B + A) * ∑ p : ParentCategories L, categoryWeight s p *
        (if 2 * (goodLeaves (liftParent p)).card < L then 1 else 0) := by
      simp_rw [mul_add, 𝒯                     , ← 𝒷             ,
        sum_categoryWeight s hs L, one_mul]
      congr 1
      rw [𝒦             ]
      exact 𝒢                rfl fun p _ => by ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (bad_leaf_mass_le s hs L hL) (by positivity))

end AXPolya

-- SOURCE PolyaHistorySplit.lean

/-! Exact finite prefix/suffix factorization of the urn law. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def wordAppendEquiv (C : Type*) (m n : ℕ) :
    ((Fin m → C) × (Fin n → C)) ≃ (Fin (m + n) → C) where
  toFun u := Fin.append u.1 u.2
  invFun c := (fun i => c (Fin.castAdd n i), fun j => c (Fin.natAdd m j))
  left_inv u := by
    apply Prod.ext <;> funext i <;> simp
  right_inv c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma histogram_append {k m n : ℕ} (u : Fin m → Fin k) (v : Fin n → Fin k) (a : Fin k) :
    histogram (Fin.append u v) a = histogram u a + histogram v a := by
  unfold histogram
  rw [Fin.sum_univ_add]
  simp

lemma state_append {k m n : ℕ} (q : Fin k → ℕ)
    (u : Fin m → Fin k) (v : Fin n → Fin k) :
    state q (Fin.append u v) = state (state q u) v := by
  funext a
  simp [state, histogram_append, 𝓢            ]

lemma urnWeight_append {k m n : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (u : Fin m → Fin k) (v : Fin n → Fin k) :
    urnWeight γ q (Fin.append u v) = urnWeight γ q u * urnWeight γ (state q u) v := by
  induction n with
  | zero =>
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      simp [urnWeight, chainWeight]
  | succ n ih =>
      obtain ⟨v₀, a, rfl⟩ : ∃ v₀ a, v = Fin.snoc v₀ a :=
        ⟨Fin.init v, v (Fin.last n), (Fin.snoc_init_self v).symm⟩
      rw [Fin.append_snoc, urnWeight_snoc, urnWeight_snoc, ih, state_append]
      ring

lemma sum_urn_split {k m n : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (F : (Fin (m + n) → Fin k) → ℝ) :
    (∑ c, urnWeight γ q c * F c) = ∑ u : Fin m → Fin k, urnWeight γ q u *
      ∑ v : Fin n → Fin k, urnWeight γ (state q u) v * F (Fin.append u v) := by
  classical
  rw [← (wordAppendEquiv (Fin k) m n).sum_comp (fun c => urnWeight γ q c * F c)]
  simp only [wordAppendEquiv, Equiv.coe_fn_mk, 𝓑                    , urnWeight_append]
  apply 𝒢                rfl
  intro u hu
  rw [𝒦             ]
  exact 𝒢                rfl fun v _ => by ring

lemma histPrefix_histogram_card {k n : ℕ} (c : Fin n → Fin k) (i : Fin n) (a : Fin k) :
    histogram (histPrefix c i) a =
      (𝒬.filter           fun h : Fin n => h < i ∧ c h = a).card := by
  classical
  rw [histogram_eq_card]
  apply 𝔈               (fun h _ => (⟨h.val, lt_trans h.isLt i.isLt⟩ : Fin n))
  · intro h hh
    refine 𝒳.mpr                 ⟨𝒪               _, ?_⟩
    exact ⟨h.isLt, (𝒳.mp                 hh).2⟩
  · intro h₁ hh₁ h₂ hh₂ he
    exact Fin.ext (congrArg (fun z : Fin n => z.val) he)
  · intro h hh
    obtain ⟨_, hhi, hca⟩ := 𝒳.mp                 hh
    refine ⟨⟨h.val, hhi⟩, 𝒳.mpr                 ⟨𝒪               _, ?_⟩, ?_⟩
    · exact hca
    · exact Fin.ext rfl

end AXPolya

-- SOURCE PolyaPrefixMarginal.lean

/-! Finite marginal and covariance identities; no conditional expectations. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def takeWord {C : Type*} {N : ℕ} (c : Fin N → C) (m : ℕ) (hm : m ≤ N) : Fin m → C :=
  fun i => c ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

lemma takeWord_append {C : Type*} {m n : ℕ} (u : Fin m → C) (v : Fin n → C) :
    takeWord (Fin.append u v) m (𝒻                m n) = u := by
  funext i
  change Fin.append u v (Fin.castAdd n i) = u i
  exact Fin.append_left u v i

lemma takeWord_takeWord {C : Type*} {N n m : ℕ} (c : Fin N → C)
    (hn : n ≤ N) (hm : m ≤ n) :
    takeWord (takeWord c n hn) m hm = takeWord c m (hm.trans hn) := rfl

lemma sum_urn_prefix_marginal {k N m : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ j, 0 < q j)
    (hcol : ∀ j, ∑ i, γ i j = 1) (hm : m ≤ N) (F : (Fin m → Fin k) → ℝ) :
    (∑ c : Fin N → Fin k, urnWeight γ q c * F (takeWord c m hm)) =
      ∑ u : Fin m → Fin k, urnWeight γ q u * F u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_urn_split]
  simp_rw [takeWord_append, ← 𝒷             ,
    sum_urnWeight hk γ _ (state_pos q _ hq) hcol, one_mul]

lemma abs_weighted_product_le {I : Type*} [Fintype I] (w f g : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (B e : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) (he : (∑ i, w i * |g i|) ≤ e) :
    |∑ i, w i * f i * g i| ≤ B * e := by
  calc
    _ ≤ ∑ i, |w i * f i * g i| := 𝓎                         _ _
    _ = ∑ i, w i * |f i| * |g i| := by simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ i, w i * B * |g i| := by
      exact 𝒩                 fun i _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf i) (hw i)) (abs_nonneg _)
    _ = B * ∑ i, w i * |g i| := by
      rw [𝒦             ]
      exact 𝒢                rfl fun i _ => by ring
    _ ≤ B * e := mul_le_mul_of_nonneg_left he hB

lemma urn_prefix_covariance_le {k m n : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (hγ : ∀ i j, 0 ≤ γ i j)
    (F : (Fin m → Fin k) → ℝ) (G : (Fin (m + n) → Fin k) → ℝ)
    (B e : ℝ) (hB : 0 ≤ B) (hF : ∀ u, |F u| ≤ B)
    (he : (∑ u : Fin m → Fin k, urnWeight γ q u *
      |∑ v : Fin n → Fin k, urnWeight γ (state q u) v * G (Fin.append u v)|) ≤ e) :
    |∑ c : Fin (m + n) → Fin k, urnWeight γ q c *
      F (takeWord c m (𝒻                m n)) * G c| ≤ B * e := by
  have hid : (∑ c : Fin (m + n) → Fin k, urnWeight γ q c *
      F (takeWord c m (𝒻                m n)) * G c) =
      ∑ u : Fin m → Fin k, urnWeight γ q u * F u *
        ∑ v : Fin n → Fin k, urnWeight γ (state q u) v * G (Fin.append u v) := by
    have h := sum_urn_split γ q (fun c => F (takeWord c m (𝒻                m n)) * G c)
    simp_rw [takeWord_append] at h
    calc
      _ = ∑ c : Fin (m + n) → Fin k, urnWeight γ q c *
          (F (takeWord c m (𝒻                m n)) * G c) := by
        exact 𝒢                rfl fun c _ => by ring
      _ = _ := by
        rw [h]
        apply 𝒢                rfl
        intro u hu
        rw [𝒦             , 𝒦             ]
        exact 𝒢                rfl fun v _ => by ring
  rw [hid]
  exact abs_weighted_product_le (urnWeight γ q) F
    (fun u => ∑ v : Fin n → Fin k, urnWeight γ (state q u) v * G (Fin.append u v))
    (urnWeight_nonneg hk γ q hq hγ) B e hB hF he

end AXPolya

-- SOURCE PolyaFiniteVariance.lean

/-! Elementary finite covariance summation at a common block scale. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma fin_early_card_le (N T : ℕ) :
    (𝒬.filter           fun i : Fin N => i.val < T).card ≤ T := by
  classical
  let S := 𝒬.filter           fun i : Fin N => i.val < T
  have hsub : S.image Fin.val ⊆ 𝒵            T := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := 𝓛.mp                hn
    exact 𝓃.mpr                (𝒳.mp                 hi).2
  calc
    S.card = (S.image Fin.val).card :=
      (𝓇                              S Fin.val_injective).symm
    _ ≤ (𝒵            T).card := 𝓔                   hsub
    _ = T := 𝔅                 T

lemma fin_close_card_le (N L : ℕ) (i : Fin N) :
    (𝒬.filter           fun j : Fin N =>
      i.val ≤ j.val + L ∧ j.val ≤ i.val + L).card ≤ 2 * L + 1 := by
  classical
  let S := 𝒬.filter           fun j : Fin N =>
    i.val ≤ j.val + L ∧ j.val ≤ i.val + L
  have hsub : S.image Fin.val ⊆ 𝓳          (i.val - L) (i.val + L) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := 𝓛.mp                hn
    have h := (𝒳.mp                 hj).2
    exact 𝓶.mpr              ⟨by omega, h.2⟩
  calc
    S.card = (S.image Fin.val).card :=
      (𝓇                              S Fin.val_injective).symm
    _ ≤ (𝓳          (i.val - L) (i.val + L)).card := 𝓔                   hsub
    _ ≤ 2 * L + 1 := by simp only [Nat.card_Icc]; omega

lemma fin_early_sum_le (N T : ℕ) :
    (∑ i : Fin N, if i.val < T then (1 : ℝ) else 0) ≤ T := by
  have h : ((𝒬.filter           fun i : Fin N => i.val < T).card : ℝ) ≤ T := by
    exact_mod_cast fin_early_card_le N T
  simpa [𝓴             ] using h

lemma fin_close_sum_le (N L : ℕ) (i : Fin N) :
    (∑ j : Fin N, if i.val ≤ j.val + L ∧ j.val ≤ i.val + L then (1 : ℝ) else 0) ≤
      2 * L + 1 := by
  have h : ((𝒬.filter           fun j : Fin N =>
      i.val ≤ j.val + L ∧ j.val ≤ i.val + L).card : ℝ) ≤ 2 * L + 1 := by
    exact_mod_cast fin_close_card_le N L i
  simpa [𝓴             ] using h

lemma finite_second_moment_bound {I : Type*} [Fintype I]
    (N T L : ℕ) (w : I → ℝ) (X : I → Fin N → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hs : ∑ c, w c = 1)
    (B : ℝ) (hB : 0 ≤ B) (hX : ∀ c i, |X c i| ≤ B)
    (e : Fin N → ℝ) (he : ∀ i, 0 ≤ e i)
    (hfar : ∀ i j : Fin N, T ≤ i.val → T ≤ j.val →
      (i.val + L < j.val ∨ j.val + L < i.val) →
      |∑ c, w c * X c i * X c j| ≤ B * (e i + e j)) :
    (∑ c, w c * (∑ i, X c i)^2) ≤
      B^2 * (2 * (N : ℝ) * T + (N : ℝ) * (2 * L + 1)) +
        2 * B * (N : ℝ) * ∑ i, e i := by
  classical
  let A : Fin N → ℝ := fun i => if i.val < T then 1 else 0
  let C : Fin N → Fin N → ℝ := fun i j =>
    if i.val ≤ j.val + L ∧ j.val ≤ i.val + L then 1 else 0
  let K : Fin N → Fin N → ℝ := fun i j => ∑ c, w c * X c i * X c j
  have hA (i : Fin N) : 0 ≤ A i := by dsimp [A]; split_ifs <;> norm_num
  have hC (i j : Fin N) : 0 ≤ C i j := by dsimp [C]; split_ifs <;> norm_num
  have hK (i j : Fin N) : |K i j| ≤ B^2 := by
    have h := abs_weighted_average_le w (fun c => X c i * X c j) hw hs (B^2) (fun c => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hX c i) (hX c j) (abs_nonneg _) hB)
    simpa [K, mul_assoc] using h
  have hp (i j : Fin N) : K i j ≤
      B^2 * (A i + A j + C i j) + B * (e i + e j) := by
    by_cases hb : i.val < T ∨ j.val < T ∨
        (i.val ≤ j.val + L ∧ j.val ≤ i.val + L)
    · have hsum : 1 ≤ A i + A j + C i j := by
        rcases hb with hi | hj | hc
        · have hAi : A i = 1 := by simp [A, hi]
          linarith [hA j, hC i j]
        · have hAj : A j = 1 := by simp [A, hj]
          linarith [hA i, hC i j]
        · have hCij : C i j = 1 := by simp [C, hc]
          linarith [hA i, hA j]
      have ht := mul_le_mul_of_nonneg_left hsum (sq_nonneg B)
      have ht' : 0 ≤ B * (e i + e j) := mul_nonneg hB (add_nonneg (he i) (he j))
      exact (le_abs_self _).trans ((hK i j).trans (by nlinarith))
    · have hi : ¬ i.val < T := by tauto
      have hj : ¬ j.val < T := by tauto
      have hc : ¬(i.val ≤ j.val + L ∧ j.val ≤ i.val + L) := by tauto
      have hf := hfar i j (by omega) (by omega) (by omega)
      exact (le_abs_self _).trans (by simpa [A, C, hi, hj, hc, K] using hf)
  have hclose : (∑ i : Fin N, ∑ j : Fin N, C i j) ≤ (N : ℝ) * (2 * L + 1) := by
    calc
      _ ≤ ∑ _i : Fin N, (2 * L + 1 : ℝ) :=
        𝒩                 fun i _ => fin_close_sum_le N L i
      _ = _ := by simp only [𝓋               , 𝓓               , 𝒹               , nsmul_eq_mul]
  have hcounts : (∑ i : Fin N, ∑ j : Fin N, (A i + A j + C i j)) ≤
      2 * (N : ℝ) * T + (N : ℝ) * (2 * L + 1) := by
    have hsumA : (∑ i : Fin N, A i) ≤ T := fin_early_sum_le N T
    calc
      _ = 2 * (N : ℝ) * (∑ i, A i) + ∑ i, ∑ j, C i j := by
        simp only [𝒯                     , 𝓋               , 𝓓               ,
          𝒹               , nsmul_eq_mul, ← 𝒦             ]
        ring
      _ ≤ _ := by gcongr
  have hexpand (c : I) : (∑ i, X c i)^2 = ∑ i, ∑ j, X c i * X c j := by
    simp only [pow_two, 𝒷             , 𝒦             ]
    exact 𝒶              
  have hid : (∑ c, w c * (∑ i, X c i)^2) = ∑ i, ∑ j, K i j := by
    simp_rw [hexpand, 𝒦             ]
    rw [𝒶              ]
    apply 𝒢                rfl
    intro i hi
    rw [𝒶              ]
    apply 𝒢                rfl
    intro j hj
    exact 𝒢                rfl fun c _ => by ring
  rw [hid]
  calc
    _ ≤ ∑ i : Fin N, ∑ j : Fin N,
        (B^2 * (A i + A j + C i j) + B * (e i + e j)) :=
      𝒩                 fun i _ => 𝒩                 fun j _ => hp i j
    _ = B^2 * (∑ i : Fin N, ∑ j : Fin N, (A i + A j + C i j)) +
        2 * B * (N : ℝ) * ∑ i, e i := by
      simp only [𝒯                     , ← 𝒦             , 𝓋               ,
        𝓓               , 𝒹               , nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcounts (sq_nonneg B)) le_rfl

end AXPolya

-- SOURCE PolyaSieve.lean

/-! Exact fixed-total sieve and its finite quantitative error. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def divProbability {I : Type*} [Fintype I] {k : ℕ}
    (w : I → ℝ) (Q : I → Fin k → ℕ) (d : ℕ) : ℝ :=
  ∑ i, w i * (if ∀ a, d ∣ Q i a then 1 else 0)

lemma divProbability_nonneg {I : Type*} [Fintype I] {k : ℕ}
    (w : I → ℝ) (Q : I → Fin k → ℕ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    0 ≤ divProbability w Q d := by
  exact 𝒾                 fun i _ => mul_nonneg (hw i) (by split_ifs <;> norm_num)

lemma weighted_visibility_moebius {I : Type*} [Fintype I] {k : ℕ}
    (w : I → ℝ) (Q : I → Fin k → ℕ) (H : ℕ) (hH : 0 < H)
    (htotal : ∀ i, ∑ a, Q i a = H) :
    (∑ i, w i * (if 𝒬.gcd           (Q i) = 1 then 1 else 0)) =
      ∑ d ∈ H.divisors, (𝒞                          d : ℝ) * divProbability w Q d := by
  classical
  have hv (i : I) : (if 𝒬.gcd           (Q i) = 1 then (1 : ℝ) else 0) =
      ∑ d ∈ H.divisors, (𝒞                          d : ℝ) *
        (if ∀ a, d ∣ Q i a then 1 else 0) := by
    simpa only [htotal i] using visibility_moebius (Q i) (by rwa [htotal i])
  simp_rw [hv, 𝒦             ]
  rw [𝒶              ]
  apply 𝒢                rfl
  intro d hd
  unfold divProbability
  rw [𝒦             ]
  exact 𝒢                rfl fun i _ => by ring

lemma visibility_sieve_error {I : Type*} [Fintype I] {k : ℕ}
    (hk : 2 ≤ k) (w : I → ℝ) (Q : I → Fin k → ℕ)
    (hw : ∀ i, 0 ≤ w i) (H : ℕ) (hH : 0 < H) (htotal : ∀ i, ∑ a, Q i a = H)
    (D : ℕ) (hD : 0 < D) (es el : ℝ) (hes : 0 ≤ es) (hel : 0 ≤ el)
    (hsmall : ∀ d ∈ H.divisors, d ≤ D →
      |divProbability w Q d - 1 / (d : ℝ)^(k - 1)| ≤ es)
    (hlarge : ∀ d ∈ H.divisors, D < d → divProbability w Q d ≤ el) :
    |(∑ i, w i * (if 𝒬.gcd           (Q i) = 1 then 1 else 0)) - arithWeight k H| ≤
      (H.divisors.card : ℝ) * (es + el + 1 / (D : ℝ)) := by
  classical
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have he (d : ℕ) (hd : d ∈ H.divisors) :
      |divProbability w Q d - 1 / (d : ℝ)^(k - 1)| ≤ es + el + 1 / (D : ℝ) := by
    by_cases hdD : d ≤ D
    · exact (hsmall d hd hdD).trans (by
        have hpos : 0 ≤ 1 / (D : ℝ) := by positivity
        linarith)
    · have hDd : D < d := Nat.lt_of_not_ge hdD
      have hdr : 0 < (d : ℝ) := by exact_mod_cast 𝒽                       hd
      have hd1 : 1 ≤ (d : ℝ) := by
        exact_mod_cast 𝒲                 (𝒽                       hd)
      have hpow : (d : ℝ) ≤ (d : ℝ)^(k - 1) := by
        simpa using pow_le_pow_right₀ hd1 (show 1 ≤ k - 1 by omega)
      have hmain : 1 / (d : ℝ)^(k - 1) ≤ 1 / (D : ℝ) := by
        exact one_div_le_one_div_of_le hDr
          ((by exact_mod_cast hDd.le : (D : ℝ) ≤ d).trans hpow)
      have hprob := divProbability_nonneg w Q hw d
      calc
        _ ≤ |divProbability w Q d| + |1 / (d : ℝ)^(k - 1)| := by
          simpa [sub_eq_add_neg] using
            abs_add_le (divProbability w Q d) (-(1 / (d : ℝ)^(k - 1)))
        _ = divProbability w Q d + 1 / (d : ℝ)^(k - 1) := by
          rw [abs_of_nonneg hprob, abs_of_nonneg (by positivity)]
        _ ≤ el + 1 / (D : ℝ) := add_le_add (hlarge d hd hDd) hmain
        _ ≤ _ := by linarith
  rw [weighted_visibility_moebius w Q H hH htotal]
  unfold arithWeight
  rw [← 𝒿                     ]
  calc
    _ = |∑ d ∈ H.divisors, (𝒞                          d : ℝ) *
        (divProbability w Q d - 1 / (d : ℝ)^(k - 1))| := by
      congr 1
      exact 𝒢                rfl fun d _ => by ring
    _ ≤ ∑ d ∈ H.divisors, |(𝒞                          d : ℝ) *
        (divProbability w Q d - 1 / (d : ℝ)^(k - 1))| := 𝓎                         _ _
    _ ≤ ∑ d ∈ H.divisors, |divProbability w Q d - 1 / (d : ℝ)^(k - 1)| := by
      apply 𝒩                
      intro d hd
      have hm : |(𝒞                          d : ℝ)| ≤ 1 := by
        exact_mod_cast (𝓙                                     (n := d))
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ ≤ ∑ _d ∈ H.divisors, (es + el + 1 / (D : ℝ)) :=
      𝒩                 fun d hd => he d hd
    _ = _ := by simp only [𝓋               , nsmul_eq_mul]

end AXPolya

-- SOURCE PolyaIidSieve.lean

/-! Complete finite multinomial sieve estimate used inside each leaf mixture. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma categorical_variance_lower {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i) :
    pmin / 2 ≤ p ⟨0, by omega⟩ * (1 - p ⟨0, by omega⟩) := by
  classical
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hsum : p a + p b ≤ 1 := by
    have h := 𝓍                                    
      (show ({a, b} : Finset (Fin k)) ⊆ 𝒬           from 𝕘                  _)
      (fun i hi hi' => hp i)
    simpa [hs, hab] using h
  have hcomp : pmin ≤ 1 - p a := by linarith [hmin b]
  by_cases hpa : p a ≤ 1 / 2
  · have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - p a by linarith) (hp a)
    nlinarith [hmin a]
  · have h := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ p a by linarith)
      (show 0 ≤ 1 - p a by linarith)
    nlinarith

lemma iid_visibility_sieve_bound {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i)
    (b : Fin k → ℕ) (hH : 0 < (∑ i, b i) + 𝒥            I)
    (D : ℕ) (hD : 0 < D) (t : ℝ) (ht : 0 < t) :
    |(∑ c : I → Fin k, iidWeight p c *
        (if 𝒬.gcd           (fun i => b i + tally c i) = 1 then 1 else 0)) -
        arithWeight k ((∑ i, b i) + 𝒥            I)| ≤
      (((∑ i, b i) + 𝒥            I).divisors.card : ℝ) *
        (𝒱        (-(pmin / ((k : ℝ) * (D : ℝ)^2)) * 𝒥            I / 2) +
          2 * t + 3 / (D : ℝ) + 𝒱        (-(4 * pmin * t^2) * 𝒥            I)) := by
  classical
  let H := (∑ i, b i) + 𝒥            I
  let Q : (I → Fin k) → Fin k → ℕ := fun c i => b i + tally c i
  let es := 𝒱        (-(pmin / ((k : ℝ) * (D : ℝ)^2)) * 𝒥            I / 2)
  let el := 2 * t + 2 / (D : ℝ) + 𝒱        (-(4 * pmin * t^2) * 𝒥            I)
  let a : Fin k := ⟨0, by omega⟩
  have hk0 : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have htotal (c : I → Fin k) : ∑ i, Q c i = H := by
    simp only [Q, H, 𝒯                     , sum_tally]
  have hsmall (d : ℕ) (hd : d ∈ H.divisors) (hdD : d ≤ D) :
      |divProbability (iidWeight p) Q d - 1 / (d : ℝ)^(k - 1)| ≤ es := by
    have hdp : 0 < d := 𝒽                       hd
    letI : NeZero d := ⟨𝓗            hdp⟩
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hdp
    have h := iid_small_mod_error hk0 d b p hp hs pmin hm hmin (I := I)
    have hdH : d ∣ (∑ i, b i) + 𝒥            I := (𝔟.mp                hd).1
    simp only [hdH, ite_true] at h
    have hden : (k : ℝ) * (d : ℝ)^2 ≤ (k : ℝ) * (D : ℝ)^2 := by
      gcongr
    have hfrac : pmin / ((k : ℝ) * (D : ℝ)^2) ≤
        pmin / ((k : ℝ) * (d : ℝ)^2) :=
      div_le_div_of_nonneg_left hm (by positivity) hden
    have hmM : 0 ≤ (𝒥            I : ℝ) := 𝒰               _
    apply h.trans
    apply 𝓖.mpr              
    have hmul := mul_le_mul_of_nonneg_right hfrac hmM
    nlinarith
  have hlarge (d : ℕ) (hd : d ∈ H.divisors) (hDd : D < d) :
      divProbability (iidWeight p) Q d ≤ el := by
    have hdp : 0 < d := 𝒽                       hd
    letI : NeZero d := ⟨𝓗            hdp⟩
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hdp
    have hsingle : divProbability (iidWeight p) Q d ≤
        ∑ c : I → Fin k, iidWeight p c * (if d ∣ b a + tally c a then 1 else 0) := by
      apply 𝒩                
      intro c hc
      apply mul_le_mul_of_nonneg_left _ (iidWeight_nonneg p hp c)
      change (if ∀ i, d ∣ Q c i then (1 : ℝ) else 0) ≤
        if d ∣ Q c a then 1 else 0
      split_ifs <;> simp_all
    have hbin := iid_single_coordinate_modular_bound d p hp hs a (b a) t ht (I := I)
    have hvar := categorical_variance_lower hk p hp hs pmin hm hmin
    have hM : 0 ≤ t^2 * (𝒥            I : ℝ) := by positivity
    have hexp : 𝒱        (-(16 * p a * (1 - p a) * t^2) * 𝒥            I / 2) ≤
        𝒱        (-(4 * pmin * t^2) * 𝒥            I) := by
      apply 𝓖.mpr              
      have h := mul_le_mul_of_nonneg_right hvar hM
      nlinarith
    have hdiv : 2 / (d : ℝ) ≤ 2 / (D : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hDr
      exact_mod_cast hDd.le
    exact hsingle.trans (hbin.trans (by dsimp [el]; linarith))
  have h := visibility_sieve_error hk (iidWeight p) Q (iidWeight_nonneg p hp)
    H hH htotal D hD es el (𝓱            _).le (by dsimp [el]; positivity) hsmall hlarge
  convert h using 1 <;> dsimp [Q, H, es, el]
  congr 1
  ring

lemma iid_visibility_bound_of_variance {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (hk : 2 ≤ k) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ p i)
    (b : Fin k → ℕ) (hH : 0 < (∑ i, b i) + 𝒥            I)
    (D : ℕ) (hD : 0 < D) (t : ℝ) (ht : 0 < t) (v : ℝ)
    (hv : v ≤ pmin * (𝒥            I : ℝ)) :
    |(∑ c : I → Fin k, iidWeight p c *
        (if 𝒬.gcd           (fun i => b i + tally c i) = 1 then 1 else 0)) -
        arithWeight k ((∑ i, b i) + 𝒥            I)| ≤
      (((∑ i, b i) + 𝒥            I).divisors.card : ℝ) *
        (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
          𝒱        (-(4 * v * t^2))) := by
  have h := iid_visibility_sieve_bound (I := I) hk p hp hs pmin hm hmin b hH D hD t ht
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (𝒰               _)
  have hd : 0 < (k : ℝ) * (D : ℝ)^2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hv hd.le
  have hsml : 𝒱        (-(pmin / ((k : ℝ) * (D : ℝ)^2)) * 𝒥            I / 2) ≤
      𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) := by
    apply 𝓖.mpr              
    have he : (pmin * (𝒥            I : ℝ)) / ((k : ℝ) * (D : ℝ)^2) =
        (pmin / ((k : ℝ) * (D : ℝ)^2)) * 𝒥            I := by ring
    rw [he] at hdiv
    linarith
  have hlrg : 𝒱        (-(4 * pmin * t^2) * 𝒥            I) ≤ 𝒱        (-(4 * v * t^2)) := by
    apply 𝓖.mpr              
    have hmul := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
    nlinarith
  linarith

end AXPolya

-- SOURCE PolyaLeafVisibility.lean

/-! Apply the finite multinomial sieve to the actual independent leaves. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma leaf_card {L : ℕ} (p : Parent L) : 𝒥            (Leaf p) = (goodLeaves p).card :=
  𝔰                _

lemma nonleaf_leaf_card {L : ℕ} (p : Parent L) :
    𝒥            (NonLeaf p) + 𝒥            (Leaf p) = L := by
  classical
  change 𝒥            {i : Fin L // ¬i ∈ goodLeaves p} +
    𝒥            {i : Fin L // i ∈ goodLeaves p} = L
  rw [𝔯                         ]
  simp only [𝒹               ]
  have h := 𝓿                   (goodLeaves p)
  rw [𝒹               ] at h
  rw [leaf_card] at *
  omega

lemma state_joinLabels {k L : ℕ} (q : Fin k → ℕ) (p : Parent L)
    (σ : NonLeaf p → Fin k) (τ : Leaf p → Fin k) :
    state q (joinLabels p σ τ) = fun i => q i + tally σ i + tally τ i := by
  funext i
  simp only [state, histogram_eq_tally, tally_joinLabels, 𝓢            ]

lemma leaf_offset_total {k L : ℕ} (q : Fin k → ℕ) (p : Parent L)
    (σ : NonLeaf p → Fin k) :
    (∑ i, (q i + tally σ i)) + 𝒥            (Leaf p) = (∑ i, q i) + L := by
  rw [𝒯                     , sum_tally]
  have h := nonleaf_leaf_card p
  omega

lemma forest_visibility_error {k L : ℕ} (hk : 2 ≤ k)
    (q : Fin k → ℕ) (hq : ∀ i, 0 < q i) (p : Parent L) (hp : validParent p)
    (old : Fin k → ℝ) (ho : ∀ i, 0 ≤ old i) (hos : ∑ i, old i = 1)
    (γ : Fin k → Fin k → ℝ) (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ old i)
    (D : ℕ) (_hD : 0 < D) (t : ℝ) (_ht : 0 < t) (v : ℝ)
    (_hv : v ≤ pmin * (𝒥            (Leaf p) : ℝ)) :
    |(∑ c : Fin L → Fin k, forestWeight p old γ c *
        (if 𝒬.gcd           (state q c) = 1 then 1 else 0)) - arithWeight k ((∑ i, q i) + L)| ≤
      (((∑ i, q i) + L).divisors.card : ℝ) *
        (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
          𝒱        (-(4 * v * t^2))) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hH : 0 < (∑ i, q i) + L := by
    have hsum : 0 < ∑ i, q i :=
      𝔒              (fun i _ => hq i) ⟨⟨0, by omega⟩, 𝒪               _⟩
    omega
  apply forest_error_of_leaf_error p hp old γ ho hγ hos hcol
  intro σ
  have h := iid_visibility_bound_of_variance (I := Leaf p) hk old ho hos pmin hm hmin
    (fun i => q i + tally σ i) (by rwa [leaf_offset_total]) D _hD t _ht v _hv
  simpa only [leaf_offset_total, state_joinLabels, iidLeafWeight, iidWeight] using h

end AXPolya

-- SOURCE PolyaUrnVisibility.lean

/-! Quantitative visibility estimate for an actual twisted-urn block. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def urnVisibleMean {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (L : ℕ) : ℝ :=
  ∑ c : Fin L → Fin k, urnWeight γ q c *
    (if 𝒬.gcd           (state q c) = 1 then 1 else 0)

lemma urnVisibleMean_nonneg {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (hq : ∀ i, 0 < q i) (hγ : ∀ i j, 0 ≤ γ i j) (L : ℕ) :
    0 ≤ urnVisibleMean γ q L := by
  exact 𝒾                 fun c _ =>
    mul_nonneg (urnWeight_nonneg hk γ q hq hγ c) (by split_ifs <;> norm_num)

lemma urnVisibleMean_le_one {k : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (hq : ∀ i, 0 < q i) (hγ : ∀ i j, 0 ≤ γ i j)
    (hcol : ∀ j, ∑ i, γ i j = 1) (L : ℕ) :
    urnVisibleMean γ q L ≤ 1 := by
  calc
    _ ≤ ∑ c : Fin L → Fin k, urnWeight γ q c := by
      apply 𝒩                
      intro c hc
      have hw := urnWeight_nonneg hk γ q hq hγ c
      split_ifs <;> simp_all
    _ = 1 := sum_urnWeight hk γ q hq hcol L

lemma urn_visibility_block_error {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (pmin : ℝ) (hm : 0 ≤ pmin) (hmin : ∀ i, pmin ≤ prob γ (fun j => (q j : ℝ)) i)
    (D : ℕ) (hD : 0 < D) (t : ℝ) (ht : 0 < t) (v : ℝ)
    (hv : v ≤ pmin * (L : ℝ) / 2) :
    |urnVisibleMean γ q L - arithWeight k ((∑ i, q i) + L)| ≤
      (((∑ i, q i) + L).divisors.card : ℝ) *
        (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
          𝒱        (-(4 * v * t^2))) +
        (1 + (harmonic ((∑ i, q i) + L) : ℝ)) *
          (4 * (L : ℝ) / mass (fun j => (q j : ℝ))) := by
  have hk0 : 0 < k := by omega
  have hqR : ∀ j, 1 ≤ (q j : ℝ) := by
    intro j
    exact_mod_cast 𝒲                 (hq j)
  have ho := prob_nonneg hk0 γ (fun j => (q j : ℝ)) hγ hqR
  have hos := sum_prob hk0 γ (fun j => (q j : ℝ)) hcol hqR
  apply urn_error_of_good_forests hk0 hL γ q hq hγ hcol
    (fun c => if 𝒬.gcd           (state q c) = 1 then 1 else 0)
    (arithWeight k ((∑ i, q i) + L)) _ 1 (harmonic ((∑ i, q i) + L) : ℝ)
  · positivity
  · norm_num
  · exact_mod_cast harmonic_nonneg ((∑ i, q i) + L)
  · intro c
    split_ifs <;> norm_num
  · exact abs_arithWeight_le_harmonic k _ hk
  · intro p hp
    have hMc : (L : ℝ) ≤ 2 * (𝒥            (Leaf (liftParent p)) : ℝ) := by
      rw [leaf_card]
      exact_mod_cast hp
    have hvM : v ≤ pmin * (𝒥            (Leaf (liftParent p)) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hMc hm
      linarith
    exact forest_visibility_error hk q hq (liftParent p) (liftParent_valid p)
      (prob γ (fun j => (q j : ℝ))) ho hos γ hγ hcol pmin hm hmin D hD t ht v hvM

end AXPolya

-- SOURCE PolyaAveragedBlock.lean

/-! Averaged actual-prefix error, including both exceptional events. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma sum_state {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) :
    (∑ i, state q c i) = (∑ i, q i) + n := by
  simp only [state, 𝒯                     , sum_histogram]

lemma weighted_exception_split {I : Type*} [Fintype I]
    (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (bad : I → Prop) [DecidablePred bad] (e B : ℝ) (he : 0 ≤ e)
    (hbound : ∀ i, f i ≤ B) (hgood : ∀ i, ¬bad i → f i ≤ e) :
    (∑ i, w i * f i) ≤ e + B * ∑ i, w i * (if bad i then 1 else 0) := by
  classical
  have hp (i : I) : f i ≤ e + B * (if bad i then 1 else 0) := by
    split_ifs with hi
    · simpa only [mul_one] using (hbound i).trans (by linarith)
    · simpa only [mul_zero, add_zero] using hgood i hi
  calc
    _ ≤ ∑ i, w i * (e + B * (if bad i then 1 else 0)) :=
      𝒩                 fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i)
    _ = _ := by
      simp_rw [mul_add, 𝒯                     , ← 𝒷             , hs, one_mul]
      congr 1
      rw [𝒦             ]
      exact 𝒢                rfl fun i _ => by ring

lemma averaged_visibility_block_error {k m L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hrow : ∀ i, ρ ≤ ∑ j, γ i j)
    (Q : ℝ) (hQ : 0 < Q) (pmin : ℝ)
    (hpmin : pmin = ρ * Q / (mass (fun i => (q i : ℝ)) + m))
    (D : ℕ) (hD : 0 < D) (t : ℝ) (ht : 0 < t) (v : ℝ)
    (hv : v ≤ pmin * (L : ℝ) / 2) :
    let H := (∑ i, q i) + m + L
    (∑ u : Fin m → Fin k, urnWeight γ q u *
      |urnVisibleMean γ (state q u) L - arithWeight k H|) ≤
        (H.divisors.card : ℝ) *
          (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
            𝒱        (-(4 * v * t^2))) +
          (1 + (harmonic H : ℝ)) *
            (4 * (L : ℝ) / (mass (fun i => (q i : ℝ)) + m) +
              Q * averagePotential γ q m) := by
  dsimp only
  let H := (∑ i, q i) + m + L
  let S := mass (fun i => (q i : ℝ)) + m
  let B := 1 + (harmonic H : ℝ)
  let es := (H.divisors.card : ℝ) *
    (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
      𝒱        (-(4 * v * t^2)))
  let E := es + B * (4 * (L : ℝ) / S)
  let bad : (Fin m → Fin k) → Prop := fun u => ∃ i, (state q u i : ℝ) < Q
  let F : (Fin m → Fin k) → ℝ := fun u =>
    |urnVisibleMean γ (state q u) L - arithWeight k H|
  have hk0 : 0 < k := by omega
  have hqR : ∀ i, 1 ≤ (q i : ℝ) := by
    intro i; exact_mod_cast 𝒲                 (hq i)
  have hS : 0 < S := add_pos_of_pos_of_nonneg (mass_pos hk0 _ hqR) (𝒰               _)
  have hB : 0 ≤ B := by dsimp [B]; exact add_nonneg zero_le_one (by exact_mod_cast harmonic_nonneg H)
  have hm : 0 ≤ pmin := by rw [hpmin]; exact div_nonneg (mul_nonneg hρ hQ.le) hS.le
  have hE : 0 ≤ E := by dsimp [E, es]; positivity
  have hbound (u : Fin m → Fin k) : F u ≤ B := by
    have hpos := state_pos q u hq
    have h0 := urnVisibleMean_nonneg hk0 γ (state q u) hpos hγ L
    have h1 := urnVisibleMean_le_one hk0 γ (state q u) hpos hγ hcol L
    have ha := abs_arithWeight_le_harmonic k H hk
    calc
      _ ≤ |urnVisibleMean γ (state q u) L| + |arithWeight k H| := by
        simpa only [F, sub_eq_add_neg, abs_neg] using
          abs_add_le (urnVisibleMean γ (state q u) L) (-arithWeight k H)
      _ ≤ B := by rw [abs_of_nonneg h0]; dsimp [B]; linarith
  have hgood (u : Fin m → Fin k) (hu : ¬bad u) : F u ≤ E := by
    have hcounts : ∀ i, Q ≤ (state q u i : ℝ) := by
      intro i
      exact le_of_not_gt (fun hi => hu ⟨i, hi⟩)
    have hprob (i : Fin k) : pmin ≤ prob γ (fun j => (state q u j : ℝ)) i := by
      have h := prob_lower hk0 γ (fun j => (state q u j : ℝ)) ρ Q hγ hrow
        (state_cast_one_le q u hq) hQ.le hcounts i
      rw [mass_state] at h
      simpa only [hpmin] using h
    have h := urn_visibility_block_error hk hL γ (state q u) (state_pos q u hq)
      hγ hcol pmin hm hprob D hD t ht v hv
    simpa only [sum_state, mass_state, F, E, es, B, H, S] using h
  have hsplit := weighted_exception_split (urnWeight γ q) F
    (urnWeight_nonneg hk0 γ q hq hγ) (sum_urnWeight hk0 γ q hq hcol m)
    bad E B hE hbound hgood
  have hmass := small_coordinate_mass_le hk0 γ q hq hγ Q hQ m
  have hmul := mul_le_mul_of_nonneg_left hmass hB
  change (∑ u, urnWeight γ q u * F u) ≤ es + B * (4 * (L : ℝ) / S + Q * averagePotential γ q m)
  have he : E + B * (Q * averagePotential γ q m) =
      es + B * (4 * (L : ℝ) / S + Q * averagePotential γ q m) := by dsimp [E]; ring
  rw [← he]
  exact hsplit.trans (add_le_add le_rfl hmul)

end AXPolya

-- SOURCE PolyaZeta.lean

/-! Identification of the limiting arithmetic constant using Mathlib's
absolutely convergent Möbius L-series identity. -/

noncomputable section

namespace AXPolya

lemma moebius_series_hasSum (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => (𝒞                          n : ℝ) / (n : ℝ)^k)
      ((riemannZeta (k : ℂ))⁻¹).re := by
  have hkre : 1 < (k : ℂ).re := by
    simp only [𝕊                 ]
    exact_mod_cast (show 1 < k by omega)
  have hz : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hkre
  have hprod := LSeries_one_mul_Lseries_moebius hkre
  rw [LSeries_one_eq_riemannZeta hkre] at hprod
  have heq : LSeries (fun n => (𝒞                          n : ℂ)) (k : ℂ) =
      (riemannZeta (k : ℂ))⁻¹ := by
    calc
      _ = (riemannZeta (k : ℂ) *
          LSeries (fun n => (𝒞                          n : ℂ)) (k : ℂ)) /
            riemannZeta (k : ℂ) := by field_simp
      _ = _ := by rw [hprod, one_div]
  have hc : HasSum
      (LSeries.term (fun n => (𝒞                          n : ℂ)) (k : ℂ))
      ((riemannZeta (k : ℂ))⁻¹) := by
    rw [← heq]
    exact (𝔛.mpr                                              hkre).hasSum
  have ht (n : ℕ) :
      LSeries.term (fun n => (𝒞                          n : ℂ)) (k : ℂ) n =
        (((𝒞                          n : ℝ) / (n : ℝ)^k : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.term_of_ne_zero hn, 𝕍                   ]
      push_cast
      rfl
  have hr := 𝔶.hasSum             hc
  simpa only [ht, 𝔵                  , 𝓯                ] using hr

end AXPolya

-- SOURCE PolyaArithmeticMean.lean

/-! Arithmetic Cesàro limit by dominated convergence of the divisor sum. -/

open Filter
open scoped BigOperators Topology

noncomputable section

namespace AXPolya

lemma quotient_ratio_error (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
    exact_mod_cast (by simpa [add_comm] using Nat.mod_add_div N d)
  have hm : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hx : ((N / d : ℕ) : ℝ) / N - 1 / (d : ℝ) =
      -(((N % d : ℕ) : ℝ) / ((N : ℝ) * d)) := by
    field_simp
    nlinarith
  rw [hx, abs_neg, abs_div, abs_of_nonneg (𝒰               _),
    abs_of_nonneg (mul_nonneg hNr.le hdr.le)]
  calc
    _ ≤ (d : ℝ) / ((N : ℝ) * d) := div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp

lemma tendsto_quotient_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (nhds (1 / (d : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := (tendsto_one_div_atTop_nhds_zero_nat :
    Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (nhds 0))
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < ε :=
    (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hNε hN
  simpa only [𝔣           ] using
    (quotient_ratio_error N d (by omega) hd).trans_lt hNε

lemma mobius_coefficient_div (k d : ℕ) (hk : 0 < k) :
    ((𝒞                          d : ℝ) / (d : ℝ)^(k - 1)) * (1 / (d : ℝ)) =
      (𝒞                          d : ℝ) / (d : ℝ)^k := by
  rw [div_mul_div_comm, mul_one]
  congr 1
  conv_rhs => rw [← 𝓐                  hk, pow_succ]

lemma tendsto_arithWeight_mean (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => (∑ n ∈ 𝓂          0 N, arithWeight k n) / (N : ℝ))
      atTop (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  let g : ℕ → ℝ := fun d => (𝒞                          d : ℝ) / (d : ℝ)^k
  let F : ℕ → ℕ → ℝ := fun N d =>
    ((𝒞                          d : ℝ) / (d : ℝ)^(k - 1)) *
      (((N / d : ℕ) : ℝ) / (N : ℝ))
  have hs : HasSum g ((riemannZeta (k : ℂ))⁻¹).re := moebius_series_hasSum k hk
  have hpoint (d : ℕ) : Tendsto (fun N : ℕ => F N d) atTop (nhds (g d)) := by
    by_cases hd : d = 0
    · subst d
      simp [F, g]
    · have h := (tendsto_const_nhds (x :=
        (𝒞                          d : ℝ) / (d : ℝ)^(k - 1))).mul
          (tendsto_quotient_ratio d (𝒸                  hd))
      simpa only [F, g, mobius_coefficient_div k d (by omega)] using h
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d, ‖F N d‖ ≤ ‖g d‖ := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    by_cases hd : d = 0
    · subst d
      simp [F, g]
    · have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hdr : 0 < (d : ℝ) := by exact_mod_cast 𝒸                  hd
      have hq : ((N / d : ℕ) : ℝ) / N ≤ 1 / (d : ℝ) := by
        apply (div_le_iff₀ hNr).mpr
        calc
          ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := 𝔡              
          _ = 1 / (d : ℝ) * N := by ring
      dsimp [F, g]
      simp only [abs_mul,
        abs_of_nonneg (div_nonneg (𝒰               _) hNr.le)]
      calc
        _ ≤ |(𝒞                          d : ℝ) / (d : ℝ)^(k - 1)| * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        _ = _ := by
          rw [← abs_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ)), ← abs_mul,
            mobius_coefficient_div k d (by omega)]
  have ht := tendsto_tsum_of_dominated_convergence hs.summable.norm hpoint hbound
  have hfinite (N : ℕ) : (∑' d, F N d) =
      (∑ n ∈ 𝓂          0 N, arithWeight k n) / (N : ℝ) := by
    rw [tsum_eq_sum (s := 𝓂          0 N)]
    · rw [sum_arithWeight, 𝓪             ]
      apply 𝒢                rfl
      intro d hd
      dsimp [F]
      ring
    · intro d hd
      simp only [𝓆             , not_and_or, not_lt, not_le] at hd
      rcases hd with hd | hd
      · have hd0 : d = 0 := by omega
        simp [F, hd0]
      · simp [F, Nat.div_eq_of_lt hd]
  simpa only [hfinite, hs.tsum_eq] using ht

lemma sum_Ioc_zero_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ 𝓂          0 N, f n) = ∑ i ∈ 𝒵            N, f (i + 1) := by
  symm
  apply 𝓵              (fun i _ => i + 1)
  · intro i hi
    simp only [𝓃               ] at hi
    exact 𝓆.mpr              ⟨by omega, by omega⟩
  · intro i hi j hj hij
    omega
  · intro n hn
    obtain ⟨hn0, hnN⟩ := 𝓆.mp              hn
    exact ⟨n - 1, 𝓃.mpr                (by omega), by omega⟩
  · intro i hi
    rfl

lemma tendsto_shifted_cesaro (f : ℕ → ℝ) (l : ℝ)
    (hf : Tendsto (fun N : ℕ => (∑ i ∈ 𝒵            N, f i) / (N : ℝ)) atTop (nhds l))
    (s : ℕ) :
    Tendsto (fun N : ℕ => (∑ i ∈ 𝒵            N, f (s + i)) / (N : ℝ)) atTop (nhds l) := by
  let A : ℕ → ℝ := fun N => ∑ i ∈ 𝒵            N, f i
  have hN : Tendsto (fun N : ℕ => s + N) atTop atTop := by
    simpa [𝔧           ] using tendsto_add_atTop_nat s
  have hr : Tendsto (fun N : ℕ => ((s + N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (s : ℝ))).mul
      (tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (nhds 0))).add
          (tendsto_const_nhds (x := (1 : ℝ)))
    apply Tendsto.congr' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop 1] with N hN
    push_cast
    field_simp
  have hleft := (hf.comp hN).mul hr
  have hright := (tendsto_const_nhds (x := A s)).mul
    (tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (nhds 0))
  have h := hleft.sub hright
  apply Tendsto.congr' ?_ (by simpa only [mul_one, mul_zero, sub_zero] using h)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsN : ((s + N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show s + N ≠ 0 by omega)
  have he : A (s + N) = A s + ∑ i ∈ 𝒵            N, f (s + i) :=
    𝕕                    f s N
  change (A (s + N) / ((s + N : ℕ) : ℝ)) *
    (((s + N : ℕ) : ℝ) / (N : ℝ)) - A s * (1 / (N : ℝ)) = _
  rw [he]
  field_simp; ring

lemma tendsto_shifted_arithWeight_mean (k : ℕ) (hk : 2 ≤ k) (s : ℕ) :
    Tendsto (fun N : ℕ => (∑ i ∈ 𝒵            N, arithWeight k (s + i + 1)) / (N : ℝ))
      atTop (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  have h := tendsto_arithWeight_mean k hk
  simp_rw [sum_Ioc_zero_eq_sum_range] at h
  exact tendsto_shifted_cesaro (fun i => arithWeight k (i + 1)) _ h s

end AXPolya

-- SOURCE PolyaAlmostSure.lean

/-! Countable Borel--Cantelli and monotone interpolation for finite counts. -/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace AXPolya

lemma ae_tendsto_zero_of_summable_tails {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ)
    (htail : ∀ m : ℕ, (∑' n : ℕ,
      μ {x | 1 / (m + 1 : ℝ) ≤ |f n x|}) ≠ ⊤) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds 0) := by
  have h : ∀ᵐ x ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬(1 / (m + 1 : ℝ) ≤ |f n x|) :=
    ae_all_iff.mpr fun m => ae_eventually_notMem (htail m)
  filter_upwards [h] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx m] with n hn
  simpa only [𝔣           , sub_zero] using (lt_of_not_ge hn).trans hm

lemma tendsto_count_of_power_subsequence (u : ℕ → ℝ) (l : ℝ)
    (hmono : Monotone u) (R : ℕ) (hR : 0 < R)
    (hsub : Tendsto (fun j : ℕ => u (j^R) / (j^R : ℕ)) atTop (nhds l)) :
    Tendsto (fun N : ℕ => u N / N) atTop (nhds l) := by
  apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div u l hmono
  intro a ha
  refine ⟨fun j : ℕ => j^R, ?_, tendsto_pow_atTop (𝓗            hR), hsub⟩
  have hbase : Tendsto (fun j : ℕ => 1 + 1 / (j : ℝ)) atTop (nhds (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1 / (j : ℝ)) atTop (nhds 0))
  have hratio : Tendsto (fun j : ℕ => (((j + 1)^R : ℕ) : ℝ) / ((j^R : ℕ) : ℝ))
      atTop (nhds (1 : ℝ)) := by
    apply Tendsto.congr' ?_ (by simpa using hbase.pow R)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    push_cast
    rw [← div_pow]
    congr 1
    field_simp
  have hsmall := (tendsto_order.mp hratio).2 a ha
  filter_upwards [hsmall, eventually_ge_atTop 1] with j hj hj1
  have hjpos : 0 < (((j^R : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos (show 0 < j by omega) R
  exact (div_le_iff₀ hjpos).mp hj.le

end AXPolya

-- SOURCE PolyaInitialWord.lean

/-! Initial finite words and measurable cylinder fibers. -/

open MeasureTheory

noncomputable section

namespace AXPolya

def initialWord {k : ℕ} (path : ℕ → Fin k) (n : ℕ) : Fin n → Fin k :=
  fun i => path i.val

lemma initialWord_measurable {k : ℕ} (n : ℕ) :
    Measurable (fun path : ℕ → Fin k => initialWord path n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply i.val

lemma initialWord_fiber_measurable {k : ℕ} (n : ℕ) (c : Fin n → Fin k) :
    MeasurableSet {path : ℕ → Fin k | initialWord path n = c} :=
  (measurableSet_singleton c).preimage (initialWord_measurable n)


end AXPolya

-- SOURCE PolyaVisibilityCount.lean

/-! Actual finite visibility observables and their path interpretation. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

def visibleWord {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) : ℝ :=
  if 𝒬.gcd           (state q c) = 1 then 1 else 0

lemma visibleWord_nonneg {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) :
    0 ≤ visibleWord q c := by unfold visibleWord; split_ifs <;> norm_num

lemma visibleWord_le_one {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) :
    visibleWord q c ≤ 1 := by unfold visibleWord; split_ifs <;> norm_num

lemma visibleWord_takeWord_congr {k N m n : ℕ} (q : Fin k → ℕ)
    (c : Fin N → Fin k) (hm : m ≤ N) (hn : n ≤ N) (h : m = n) :
    visibleWord q (takeWord c m hm) = visibleWord q (takeWord c n hn) := by
  subst n
  rfl

def wordVisibleCount {k n : ℕ} (q : Fin k → ℕ) (c : Fin n → Fin k) : ℝ :=
  ∑ i : Fin n, visibleWord q (takeWord c (i.val + 1) (𝒲                 i.isLt))

def pathVisibleCount {k : ℕ} (q : Fin k → ℕ) (path : ℕ → Fin k) (n : ℕ) : ℝ :=
  ∑ i : Fin n, visibleWord q (initialWord path (i.val + 1))

lemma takeWord_initialWord {k N m : ℕ} (path : ℕ → Fin k) (hm : m ≤ N) :
    takeWord (initialWord path N) m hm = initialWord path m := rfl

lemma wordVisibleCount_initialWord {k : ℕ} (q : Fin k → ℕ)
    (path : ℕ → Fin k) (n : ℕ) :
    wordVisibleCount q (initialWord path n) = pathVisibleCount q path n := by
  simp only [wordVisibleCount, pathVisibleCount, takeWord_initialWord]

lemma pathVisibleCount_succ {k : ℕ} (q : Fin k → ℕ) (path : ℕ → Fin k) (n : ℕ) :
    pathVisibleCount q path (n + 1) =
      pathVisibleCount q path n + visibleWord q (initialWord path (n + 1)) := by
  unfold pathVisibleCount
  rw [Fin.sum_univ_castSucc]
  simp

lemma pathVisibleCount_monotone {k : ℕ} (q : Fin k → ℕ) (path : ℕ → Fin k) :
    Monotone (pathVisibleCount q path) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pathVisibleCount_succ]
  exact le_add_of_nonneg_right (visibleWord_nonneg _ _)

lemma histogram_initialWord {k n : ℕ} (path : ℕ → Fin k) (a : Fin k) :
    histogram (initialWord path n) a =
      ((𝒵            n).filter fun i => path i = a).card := by
  classical
  rw [histogram_eq_card]
  apply 𝔈               (fun i _ => i.val)
  · intro i hi
    exact 𝒳.mpr                 ⟨𝓃.mpr                i.isLt, (𝒳.mp                 hi).2⟩
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro i hi
    obtain ⟨hiN, hia⟩ := 𝒳.mp                 hi
    exact ⟨⟨i, 𝓃.mp                hiN⟩,
      𝒳.mpr                 ⟨𝒪               _, hia⟩, rfl⟩

lemma state_initialWord {k : ℕ} (q : Fin k → ℕ) (path : ℕ → Fin k) (n : ℕ) :
    state q (initialWord path n) = fun a =>
      q a + ((𝒵            n).filter fun i => path i = a).card := by
  funext a
  simp only [state, histogram_initialWord]

lemma pathVisibleCount_eq_card {k : ℕ} (q : Fin k → ℕ) (path : ℕ → Fin k) (n : ℕ) :
    pathVisibleCount q path n =
      (((𝒵            n).filter fun i => 𝒬.gcd          
        (fun a => q a + ((𝒵            (i + 1)).filter fun j => path j = a).card) = 1).card : ℝ) := by
  classical
  unfold pathVisibleCount
  simp only [visibleWord, state_initialWord]
  calc
    _ = ∑ i ∈ 𝒵            n, (if 𝒬.gcd          
        (fun a => q a + ((𝒵            (i + 1)).filter fun j => path j = a).card) = 1
          then (1 : ℝ) else 0) := Fin.sum_univ_eq_sum_range _ _
    _ = _ := by simp

def arithmeticMean (k s n : ℕ) : ℝ :=
  (∑ i ∈ 𝒵            n, arithWeight k (s + i + 1)) / (n : ℝ)

def centeredVisibleAt {k N : ℕ} (q : Fin k → ℕ) (c : Fin N → Fin k) (i : Fin N) : ℝ :=
  visibleWord q (takeWord c (i.val + 1) (𝒲                 i.isLt)) -
    arithWeight k ((∑ a, q a) + i.val + 1)

def centeredWordMean {k N : ℕ} (q : Fin k → ℕ) (c : Fin N → Fin k) : ℝ :=
  (∑ i, centeredVisibleAt q c i) / (N : ℝ)

lemma centeredWordMean_eq {k N : ℕ} (q : Fin k → ℕ) (c : Fin N → Fin k) :
    centeredWordMean q c = wordVisibleCount q c / (N : ℝ) - arithmeticMean k (∑ a, q a) N := by
  have hs : (∑ i : Fin N, arithWeight k ((∑ a, q a) + i.val + 1)) =
      ∑ i ∈ 𝒵            N, arithWeight k ((∑ a, q a) + i + 1) :=
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ => arithWeight k ((∑ a, q a) + i + 1)) N
  unfold centeredWordMean centeredVisibleAt wordVisibleCount arithmeticMean
  rw [𝒿                     , sub_div, hs]

lemma centeredVisibleAt_bound {k N : ℕ} (hk : 2 ≤ k) (q : Fin k → ℕ)
    (_hq : ∀ a, 0 < q a) (c : Fin N → Fin k) (i : Fin N) :
    |centeredVisibleAt q c i| ≤ 2 + 𝓁        ((∑ a, q a) + N : ℕ) := by
  have h0 := visibleWord_nonneg q (takeWord c (i.val + 1) (𝒲                 i.isLt))
  have h1 := visibleWord_le_one q (takeWord c (i.val + 1) (𝒲                 i.isLt))
  have hpos : 0 < ((∑ a, q a) + i.val + 1 : ℝ) := by positivity
  have hle : ((∑ a, q a) + i.val + 1 : ℝ) ≤ ((∑ a, q a) + N : ℕ) := by
    exact_mod_cast (show (∑ a, q a) + i.val + 1 ≤ (∑ a, q a) + N by omega)
  have hl := 𝓨               hpos hle
  have ha := abs_arithWeight_le_log k ((∑ a, q a) + i.val + 1) hk
  calc
    _ ≤ |visibleWord q (takeWord c (i.val + 1) (𝒲                 i.isLt))| +
        |arithWeight k ((∑ a, q a) + i.val + 1)| := by
      simpa only [centeredVisibleAt, sub_eq_add_neg, abs_neg] using
        abs_add_le (visibleWord q (takeWord c (i.val + 1) (𝒲                 i.isLt)))
          (-arithWeight k ((∑ a, q a) + i.val + 1))
    _ ≤ 2 + 𝓁        ((∑ a, q a) + N : ℕ) := by
      rw [abs_of_nonneg h0]
      push_cast at ha hl ⊢
      linarith

end AXPolya

-- SOURCE PolyaScales.lean

/-! Elementary constants and integer-scale bounds for the summable variance. -/

noncomputable section

namespace AXPolya

lemma mass_ge_card {k : ℕ} (q : Fin k → ℝ) (hq : ∀ i, 1 ≤ q i) :
    (k : ℝ) ≤ mass q := by
  calc
    (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
    _ ≤ mass q := 𝒩                 fun i _ => hq i

lemma exists_scale_exponent (c : ℝ) (hc : 0 < c) :
    ∃ R : ℕ, 25 ≤ R ∧ 24 ≤ c * ((R : ℝ) - 4) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max (25 : ℝ) (24 / c + 4))
  have hR25 : (25 : ℝ) < R := (le_max_left _ _).trans_lt hR
  have hRc : 24 / c + 4 < (R : ℝ) := (le_max_right _ _).trans_lt hR
  have h := mul_lt_mul_of_pos_left (show 24 / c < (R : ℝ) - 4 by linarith) hc
  have he : c * (24 / c) = 24 := by field_simp
  refine ⟨R, ?_, ?_⟩
  · exact_mod_cast hR25.le
  · rw [he] at h
    exact h.le

lemma exp_neg_le_inv (x : ℝ) (hx : 0 < x) : 𝒱        (-x) ≤ 1 / x := by
  have h : x ≤ 𝒱        x := by linarith [𝓭                   x]
  rw [𝕷           ]
  simpa only [one_div] using one_div_le_one_div_of_le hx h

lemma scaled_rpow_decay (j A c : ℝ) (hj : 1 ≤ j) (hA : 0 ≤ A)
    (U V E : ℕ) (hE : (U + V : ℕ) ≤ (E : ℝ) * c) :
    j^U * (A / j^E)^c ≤ A^c / j^V := by
  have hj0 : 0 < j := by linarith
  have hden : 0 < (j^E)^c := 𝕭                    (pow_pos hj0 E) c
  have hpow : j^(U + V) ≤ (j^E)^c := by
    rw [← 𝕮                     hj0.le E c]
    simpa only [𝕯                ] using 𝕰                                hj hE
  rw [𝕸             hA (pow_nonneg hj0.le E)]
  have he : j^U * (A^c / (j^E)^c) = (j^U * A^c) / (j^E)^c := by ring
  rw [he]
  apply (div_le_div_iff₀ hden (pow_pos hj0 V)).mpr
  rw [pow_add] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (𝔐                hA c)
  nlinarith

lemma log_integer_scale_bound (s P : ℕ) (j : ℝ) (hj : 1 ≤ j) :
    2 + 𝓁        ((s : ℝ) + j^P) ≤ ((s : ℝ) + P + 2) * j := by
  have hj0 : 0 < j := by linarith
  have hpow : 1 ≤ j^P := one_le_pow₀ hj
  have hpos : 0 < (s : ℝ) + j^P := by positivity
  have hsp : 0 < (s : ℝ) + 1 := by positivity
  have hupper : (s : ℝ) + j^P ≤ ((s : ℝ) + 1) * j^P := by
    nlinarith [mul_nonneg (𝒰               (α := ℝ) s) (sub_nonneg.mpr hpow)]
  have hlog := 𝓨               hpos hupper
  rw [𝕶            hsp.ne' (pow_pos hj0 P).ne', 𝕴           ] at hlog
  have hls := 𝓚                          hsp
  have hlj := 𝓚                          hj0
  have hmul := mul_le_mul_of_nonneg_left hlj (𝒰               (α := ℝ) P)
  have hslope := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ (s : ℝ) + 2 by positivity)
  nlinarith

end AXPolya

-- SOURCE PolyaVisibilityCovariance.lean

/-! Covariance of actual visibility indicators via finite prefix marginals. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma visibility_covariance_le {k N m L r : ℕ} (hk : 0 < k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (hr : r ≤ m) (hN : m + L ≤ N) (B e : ℝ) (hB : 0 ≤ B)
    (ha : 1 + |arithWeight k ((∑ i, q i) + r)| ≤ B)
    (he : (∑ u : Fin m → Fin k, urnWeight γ q u *
      |urnVisibleMean γ (state q u) L - arithWeight k ((∑ i, q i) + m + L)|) ≤ e) :
    |∑ c : Fin N → Fin k, urnWeight γ q c *
      (visibleWord q (takeWord c r (hr.trans ((𝒻                m L).trans hN))) -
        arithWeight k ((∑ i, q i) + r)) *
      (visibleWord q (takeWord c (m + L) hN) -
        arithWeight k ((∑ i, q i) + m + L))| ≤ B * e := by
  let A := arithWeight k ((∑ i, q i) + r)
  let C := arithWeight k ((∑ i, q i) + m + L)
  let F : (Fin m → Fin k) → ℝ := fun u => visibleWord q (takeWord u r hr) - A
  let G : (Fin (m + L) → Fin k) → ℝ := fun c => visibleWord q c - C
  have hF (u : Fin m → Fin k) : |F u| ≤ B := by
    have h0 := visibleWord_nonneg q (takeWord u r hr)
    have h1 := visibleWord_le_one q (takeWord u r hr)
    calc
      _ ≤ |visibleWord q (takeWord u r hr)| + |A| := by
        simpa [F, sub_eq_add_neg] using abs_add_le (visibleWord q (takeWord u r hr)) (-A)
      _ ≤ B := by rw [abs_of_nonneg h0]; dsimp [A]; linarith
  have hkernel (u : Fin m → Fin k) :
      (∑ v : Fin L → Fin k, urnWeight γ (state q u) v * G (Fin.append u v)) =
        urnVisibleMean γ (state q u) L - C := by
    have hv (v : Fin L → Fin k) : G (Fin.append u v) =
        visibleWord (state q u) v - C := by simp only [G, visibleWord, state_append]
    simp_rw [hv, mul_sub, 𝒿                     ]
    rw [← 𝒷             , sum_urnWeight hk γ _ (state_pos q u hq) hcol, one_mul]
    rfl
  have he' : (∑ u : Fin m → Fin k, urnWeight γ q u *
      |∑ v : Fin L → Fin k, urnWeight γ (state q u) v * G (Fin.append u v)|) ≤ e := by
    simpa only [hkernel, C] using he
  have hcov := urn_prefix_covariance_le hk γ q hq hγ F G B e hB hF he'
  have hmarg := sum_urn_prefix_marginal hk γ q hq hcol hN
    (fun c : Fin (m + L) → Fin k => F (takeWord c m (𝒻                m L)) * G c)
  have heq : (∑ c : Fin N → Fin k, urnWeight γ q c *
      (visibleWord q (takeWord c r (hr.trans ((𝒻                m L).trans hN))) - A) *
      (visibleWord q (takeWord c (m + L) hN) - C)) =
      ∑ c : Fin (m + L) → Fin k, urnWeight γ q c *
        F (takeWord c m (𝒻                m L)) * G c := by
    simpa only [F, G, takeWord_takeWord, mul_assoc] using hmarg
  change |∑ c : Fin N → Fin k, urnWeight γ q c *
    (visibleWord q (takeWord c r (hr.trans ((𝒻                m L).trans hN))) - A) *
      (visibleWord q (takeWord c (m + L) hN) - C)| ≤ _
  rw [heq]
  exact hcov

end AXPolya

-- SOURCE PolyaActualVariance.lean

/-! Assemble actual visibility covariances into the finite second moment. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma arithmetic_center_bound (k s N r : ℕ) (hk : 2 ≤ k) (hr : 0 < r) (hrN : r ≤ N) :
    1 + |arithWeight k (s + r)| ≤ 2 + 𝓁        (s + N : ℕ) := by
  have hpos : 0 < ((s + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < s + r by omega)
  have hle : ((s + r : ℕ) : ℝ) ≤ ((s + N : ℕ) : ℝ) := by exact_mod_cast 𝓮                   hrN s
  have hl := 𝓨               hpos hle
  have ha := abs_arithWeight_le_log k (s + r) hk
  linarith

lemma centered_second_moment_of_block_bounds {k N T L : ℕ}
    (hk : 2 ≤ k) (_hN : 0 < N) (_hL : 0 < L) (hLT : L ≤ T)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (hcol : ∀ j, ∑ i, γ i j = 1)
    (B : ℝ) (hB : 0 ≤ B) (hlog : 2 + 𝓁        ((∑ i, q i) + N : ℕ) ≤ B)
    (e : Fin N → ℝ) (he : ∀ i, 0 ≤ e i)
    (hblock : ∀ (n : ℕ) (hn0 : 0 < n) (hnN : n ≤ N), T ≤ n →
      (∑ u : Fin (n - L) → Fin k, urnWeight γ q u *
        |urnVisibleMean γ (state q u) L - arithWeight k ((∑ i, q i) + n)|) ≤
          e ⟨n - 1, by omega⟩) :
    (∑ c : Fin N → Fin k, urnWeight γ q c * (centeredWordMean q c)^2) ≤
      (B^2 * (2 * (N : ℝ) * T + (N : ℝ) * (2 * L + 1)) +
        2 * B * (N : ℝ) * ∑ i, e i) / (N : ℝ)^2 := by
  have hk0 : 0 < k := by omega
  have hX (c : Fin N → Fin k) (i : Fin N) : |centeredVisibleAt q c i| ≤ B :=
    (centeredVisibleAt_bound hk q hq c i).trans hlog
  have hordered (i j : Fin N) (hjT : T ≤ j.val) (hij : i.val + L < j.val) :
      |∑ c : Fin N → Fin k, urnWeight γ q c * centeredVisibleAt q c i *
        centeredVisibleAt q c j| ≤ B * e j := by
    let n := j.val + 1
    let m := n - L
    have hn0 : 0 < n := by dsimp [n]; omega
    have hnN : n ≤ N := by dsimp [n]; exact 𝒲                 j.isLt
    have hLn : L ≤ n := by dsimp [n]; omega
    have hmL : m + L = n := 𝓐                  hLn
    have hr : i.val + 1 ≤ m := by dsimp [m, n]; omega
    have hmN : m + L ≤ N := by rwa [hmL]
    have hA : 1 + |arithWeight k ((∑ a, q a) + (i.val + 1))| ≤ B :=
      (arithmetic_center_bound k (∑ a, q a) N (i.val + 1) hk (by omega)
        (𝒲                 i.isLt)).trans hlog
    have hb := hblock n hn0 hnN (by dsimp [n]; omega)
    have hidx : (⟨n - 1, by omega⟩ : Fin N) = j := by
      apply Fin.ext
      dsimp [n]
    rw [hidx] at hb
    have he' : (∑ u : Fin m → Fin k, urnWeight γ q u *
        |urnVisibleMean γ (state q u) L - arithWeight k ((∑ a, q a) + m + L)|) ≤ e j := by
      simpa only [𝓢            , hmL] using hb
    have h := visibility_covariance_le hk0 γ q hq hγ hcol hr hmN B (e j) hB hA he'
    have hlen : m + L = j.val + 1 := by simpa only [n] using hmL
    have htake (c : Fin N → Fin k) : visibleWord q (takeWord c (m + L) hmN) =
        visibleWord q (takeWord c (j.val + 1) (𝒲                 j.isLt)) :=
      visibleWord_takeWord_congr q c hmN _ hlen
    have htotal : (∑ a, q a) + m + L = (∑ a, q a) + j.val + 1 := by omega
    simp only [htake, htotal] at h
    simpa only [centeredVisibleAt, 𝓢            ] using h
  have hfar (i j : Fin N) (hiT : T ≤ i.val) (hjT : T ≤ j.val)
      (hij : i.val + L < j.val ∨ j.val + L < i.val) :
      |∑ c : Fin N → Fin k, urnWeight γ q c * centeredVisibleAt q c i *
        centeredVisibleAt q c j| ≤ B * (e i + e j) := by
    rcases hij with hij | hji
    · exact (hordered i j hjT hij).trans (by nlinarith [mul_nonneg hB (he i)])
    · have hs : (∑ c : Fin N → Fin k, urnWeight γ q c * centeredVisibleAt q c i *
          centeredVisibleAt q c j) =
          ∑ c : Fin N → Fin k, urnWeight γ q c * centeredVisibleAt q c j *
            centeredVisibleAt q c i := by
        exact 𝒢                rfl fun c _ => by ring
      rw [hs]
      exact (hordered j i hiT hji).trans (by nlinarith [mul_nonneg hB (he j)])
  have hv := finite_second_moment_bound N T L (urnWeight γ q) (centeredVisibleAt q)
    (urnWeight_nonneg hk0 γ q hq hγ) (sum_urnWeight hk0 γ q hq hcol N) B hB hX e he hfar
  have hNr : 0 ≤ (N : ℝ)^2 := sq_nonneg _
  have h := div_le_div_of_nonneg_right hv hNr
  have heq : (∑ c : Fin N → Fin k, urnWeight γ q c * (centeredWordMean q c)^2) =
      (∑ c : Fin N → Fin k, urnWeight γ q c * (∑ i, centeredVisibleAt q c i)^2) /
        (N : ℝ)^2 := by
    rw [𝓪             ]
    exact 𝒢                rfl fun c _ => by
      simp only [centeredWordMean, div_pow, mul_div_assoc]
  rw [heq]
  exact h

end AXPolya

-- SOURCE PolyaIntegerScale.lean

/-! Literal natural-power bookkeeping for the common square scale. -/

noncomputable section

namespace AXPolya

lemma scale_prefix_mass_lower (s P j m n : ℕ) (hP : 16 ≤ P) (hj : 2 ≤ j)
    (hn : j^(P - 8) ≤ n) (hm : m + j^(P - 16) = n) :
    ((j : ℝ)^(P - 8)) / 2 ≤ (s : ℝ) + m := by
  have hj8 : 2 ≤ j^8 := by
    have h : j ≤ j^8 := le_self_pow₀ (show 1 ≤ j by omega) (by norm_num)
    omega
  have hmul := Nat.mul_le_mul_right (j^(P - 16)) hj8
  have he : j^8 * j^(P - 16) = j^(P - 8) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he] at hmul
  have hm2 : j^(P - 8) ≤ 2 * m := by omega
  have hmR : (j : ℝ)^(P - 8) ≤ 2 * (m : ℝ) := by exact_mod_cast hm2
  nlinarith [𝒰               (α := ℝ) s]

lemma scale_prefix_mass_upper (s P j m : ℕ) (hj : 1 ≤ j) (hm : m ≤ j^P) :
    (s : ℝ) + m ≤ ((s : ℝ) + 1) * (j : ℝ)^P := by
  have hpow : 1 ≤ (j : ℝ)^P := one_le_pow₀ (by exact_mod_cast hj)
  have hmR : (m : ℝ) ≤ (j : ℝ)^P := by exact_mod_cast hm
  have hs := mul_nonneg (𝒰               (α := ℝ) s) (sub_nonneg.mpr hpow)
  nlinarith

lemma scale_variance_lower (s P j : ℕ) (hP : 16 ≤ P) (hj : 1 ≤ j)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ρ / (2 * ((s : ℝ) + 1))) * (j : ℝ)^24 ≤
      (ρ * (j : ℝ)^40 * (j : ℝ)^(P - 16)) /
        (2 * ((s : ℝ) + (j : ℝ)^P)) := by
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hs1 : 0 < (s : ℝ) + 1 := by positivity
  have hden : 0 < 2 * ((s : ℝ) + (j : ℝ)^P) := by positivity
  have hu := scale_prefix_mass_upper s P j (j^P) hj le_rfl
  push_cast at hu
  have hp : (j : ℝ)^40 * (j : ℝ)^(P - 16) = (j : ℝ)^P * (j : ℝ)^24 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    _ = (ρ * (j : ℝ)^40 * (j : ℝ)^(P - 16)) /
        (2 * ((s : ℝ) + 1) * (j : ℝ)^P) := by
      rw [mul_assoc ρ, hp]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden (by nlinarith)

lemma scaled_potential_exception (j c s V : ℝ) (hj : 1 ≤ j) (hc : 0 ≤ c)
    (hs : 0 < s) (hV : 0 ≤ V) (P : ℕ) (_hP : 8 ≤ P)
    (hPc : 48 ≤ ((P - 8 : ℕ) : ℝ) * c)
    (E S : ℝ) (hS : (j^(P - 8)) / 2 ≤ S)
    (hE : E ≤ V * (s / S)^c) :
    j^40 * E ≤ (V * (2 * s)^c) / j^8 := by
  have hj0 : 0 < j := by linarith
  have hpow : 0 < j^(P - 8) := pow_pos hj0 _
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity : 0 < (j^(P - 8)) / 2) hS
  have hfrac : s / S ≤ (2 * s) / j^(P - 8) := by
    apply (div_le_div_iff₀ hS0 hpow).mpr
    nlinarith
  have hrpow := 𝕱                 (div_nonneg hs.le hS0.le) hfrac hc
  have hg := scaled_rpow_decay j (2 * s) c hj (by positivity) 40 8 (P - 8) (by simpa using hPc)
  calc
    j^40 * E ≤ j^40 * (V * (s / S)^c) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ j^40 * (V * ((2 * s) / j^(P - 8))^c) := by gcongr
    _ = V * (j^40 * ((2 * s) / j^(P - 8))^c) := by ring
    _ ≤ V * ((2 * s)^c / j^8) := mul_le_mul_of_nonneg_left hg hV
    _ = _ := by ring

end AXPolya

-- SOURCE PolyaUniformScale.lean

/-! Elementary error bounds at the common integer square scale. -/

noncomputable section

namespace AXPolya

lemma offset_power_ratio (j : ℝ) (hj : 0 < j) (P a : ℕ) (ha : a ≤ P) :
    j^(P - a) / j^P = 1 / j^a := by
  apply (div_eq_div_iff (pow_ne_zero P hj.ne') (pow_ne_zero a hj.ne')).mpr
  rw [one_mul, ← pow_add]
  congr 1
  omega

lemma reciprocal_power_le (j : ℝ) (hj : 1 ≤ j) (a b : ℕ) (hab : a ≤ b) :
    1 / j^b ≤ 1 / j^a := by
  have hj0 : 0 < j := by linarith
  exact one_div_le_one_div_of_le (pow_pos hj0 a) (pow_le_pow_right₀ hj hab)

lemma scale_parent_error (P : ℕ) (hP : 16 ≤ P) (j S : ℝ) (hj : 1 ≤ j)
    (hS : j^(P - 8) / 2 ≤ S) :
    4 * j^(P - 16) / S ≤ 8 / j^8 := by
  have hj0 : 0 < j := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hp : j^(P - 16) * j^8 = j^(P - 8) := by
    rw [← pow_add]
    congr 1
    omega
  apply (div_le_div_iff₀ hS0 (pow_pos hj0 8)).mpr
  rw [mul_assoc, hp]
  linarith

lemma sieve_square_scale_bound (j A k v : ℝ) (hj : 1 ≤ j) (hA : 0 < A)
    (hk : 0 < k) (hv : A * j^24 ≤ v) :
    (𝒱        (-(v / (k * (j^4)^2)) / 2) + 2 * (1 / j^6) + 3 / j^4 +
      𝒱        (-(4 * v * (1 / j^6)^2))) ≤
        (5 + 2 * k / A + 1 / (4 * A)) / j^4 := by
  have hj0 : 0 < j := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (mul_pos hA (pow_pos hj0 24)) hv
  let a := A / (2 * k)
  let b := 4 * A
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hsmall : a * j^4 ≤ (v / (k * (j^4)^2)) / 2 := by
    have hp : A * j^12 ≤ v :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by norm_num : 12 ≤ 24)) hA.le).trans hv
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
    apply (le_div_iff₀ (by positivity : 0 < k * (j^4)^2)).mpr
    field_simp
    nlinarith
  have hlarge : b * j^4 ≤ 4 * v * (1 / j^6)^2 := by
    have hp : A * j^16 ≤ v :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by norm_num : 16 ≤ 24)) hA.le).trans hv
    dsimp [b]
    rw [div_pow]
    have he : 4 * v * (1^2 / (j^6)^2) = (4 * v) / j^12 := by
      rw [← pow_mul]
      norm_num
      ring
    rw [he]
    apply (le_div_iff₀ (pow_pos hj0 12)).mpr
    nlinarith
  have hs : 𝒱        (-(v / (k * (j^4)^2)) / 2) ≤ 1 / (a * j^4) := by
    have hx : 0 < (v / (k * (j^4)^2)) / 2 := by positivity
    have h := exp_neg_le_inv _ hx
    have hi := one_div_le_one_div_of_le (mul_pos ha (pow_pos hj0 4)) hsmall
    have he : -(v / (k * (j^4)^2)) / 2 = -((v / (k * (j^4)^2)) / 2) := by ring
    rw [he]
    exact h.trans hi
  have hl : 𝒱        (-(4 * v * (1 / j^6)^2)) ≤ 1 / (b * j^4) := by
    exact (exp_neg_le_inv _ (lt_of_lt_of_le (mul_pos hb (pow_pos hj0 4)) hlarge)).trans
      (one_div_le_one_div_of_le (mul_pos hb (pow_pos hj0 4)) hlarge)
  have ht := reciprocal_power_le j hj 4 6 (by norm_num)
  calc
    _ ≤ 1 / (a * j^4) + 2 * (1 / j^4) + 3 / j^4 + 1 / (b * j^4) := by linarith
    _ = _ := by dsimp [a, b]; field_simp; ring

end AXPolya

-- SOURCE PolyaShiftedSums.lean

/-! Averaged divisor counts on the actual deterministic totals. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma sum_shifted_range_eq_Ioc (f : ℕ → ℝ) (s N : ℕ) :
    (∑ i ∈ 𝒵            N, f (s + i + 1)) = ∑ n ∈ 𝓂          s (s + N), f n := by
  apply 𝓵              (fun i _ => s + i + 1)
  · intro i hi
    have hiN := 𝓃.mp                hi
    exact 𝓆.mpr              ⟨by omega, by omega⟩
  · intro i hi j hj hij
    omega
  · intro n hn
    obtain ⟨hsn, hnN⟩ := 𝓆.mp              hn
    exact ⟨n - s - 1, 𝓃.mpr                (by omega), by omega⟩
  · intro i hi
    rfl

lemma shifted_sum_le_total (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (s N : ℕ) :
    (∑ i ∈ 𝒵            N, f (s + i + 1)) ≤ ∑ n ∈ 𝓂          0 (s + N), f n := by
  rw [sum_shifted_range_eq_Ioc]
  apply 𝓍                                    
  · intro n hn
    obtain ⟨hsn, hnN⟩ := 𝓆.mp              hn
    exact 𝓆.mpr              ⟨by omega, hnN⟩
  · intro n hn hn'
    exact hf n

lemma sum_shifted_divisor_count (s N : ℕ) :
    (∑ i : Fin N, ((s + i.val + 1).divisors.card : ℝ)) ≤
      ((s + N : ℕ) : ℝ) * (1 + 𝓁        (s + N : ℕ)) := by
  calc
    _ = ∑ n ∈ 𝒵            N, ((s + n + 1).divisors.card : ℝ) :=
      Fin.sum_univ_eq_sum_range _ _
    _ ≤ _ := (shifted_sum_le_total (fun n => (n.divisors.card : ℝ))
      (fun _ => 𝒰               _) s N).trans (sum_divisor_count_le_log (s + N))

lemma sum_conditional_divisor_error (s N T : ℕ) (a b B : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) :
    (∑ i : Fin N, if T ≤ i.val + 1 then
      a * ((s + i.val + 1).divisors.card : ℝ) + B * b else 0) ≤
        a * (((s + N : ℕ) : ℝ) * (1 + 𝓁        (s + N : ℕ))) + (N : ℝ) * B * b := by
  classical
  calc
    _ ≤ ∑ i : Fin N, (a * ((s + i.val + 1).divisors.card : ℝ) + B * b) := by
      apply 𝒩                
      intro i hi
      by_cases hiT : T ≤ i.val + 1
      · simp only [if_pos hiT]
        exact le_rfl
      · simp only [if_neg hiT]
        positivity
    _ = a * (∑ i : Fin N, ((s + i.val + 1).divisors.card : ℝ)) + (N : ℝ) * B * b := by
      simp [𝒯                     , ← 𝒦             , mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sum_shifted_divisor_count s N) ha) le_rfl

end AXPolya

-- SOURCE PolyaVarianceTemplate.lean

/-! Scalar normalization and summability of the finite variance estimate. -/

noncomputable section

namespace AXPolya

lemma normalize_variance_template (N T L B a b s j K : ℝ)
    (hN : 0 < N) (_hT : 0 ≤ T) (_hL : 0 ≤ L) (hB : 0 ≤ B)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hs : 0 ≤ s) (hj : 1 ≤ j)
    (hK : 0 ≤ K) (hBK : B ≤ K * j)
    (hTn : T / N ≤ 1 / j^8) (hLn : L / N ≤ 1 / j^8)
    (hNn : 1 / N ≤ 1 / j^8) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (haA : a ≤ A / j^4) (hbC : b ≤ C / j^8)
    (E V : ℝ)
    (hE : E ≤ N * B * ((s + 1) * a + b))
    (hV : V ≤ (B^2 * (2 * N * T + N * (2 * L + 1)) + 2 * B * N * E) / N^2) :
    V ≤ (K^2 * (5 + 2 * (s + 1) * A + 2 * C)) / j^2 := by
  have hj0 : 0 < j := by linarith
  have hrat : (2 * T + 2 * L + 1) / N ≤ 5 / j^8 := by
    have he : (2 * T + 2 * L + 1) / N = 2 * (T / N) + 2 * (L / N) + 1 / N := by ring
    rw [he]
    calc
      _ ≤ 2 * (1 / j^8) + 2 * (1 / j^8) + 1 / j^8 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTn (by norm_num))
          (mul_le_mul_of_nonneg_left hLn (by norm_num))) hNn
      _ = _ := by ring
  have hnorm : V ≤ B^2 * ((2 * T + 2 * L + 1) / N + 2 * ((s + 1) * a + b)) := by
    apply hV.trans
    have hm := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 2 * B * N by positivity)
    apply (div_le_iff₀ (sq_pos_of_pos hN)).mpr
    field_simp
    nlinarith
  have htail : (2 * T + 2 * L + 1) / N + 2 * ((s + 1) * a + b) ≤
      (5 + 2 * (s + 1) * A + 2 * C) / j^4 := by
    have hpow := reciprocal_power_le j hj 4 8 (by norm_num)
    have hmain := mul_le_mul_of_nonneg_left haA (show 0 ≤ s + 1 by positivity)
    have hcb : C / j^8 ≤ C / j^4 := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hpow hC
    have h5 : 5 / j^8 ≤ 5 / j^4 := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hpow (show 0 ≤ (5 : ℝ) by norm_num)
    calc
      _ ≤ 5 / j^4 + 2 * ((s + 1) * (A / j^4) + C / j^4) :=
        add_le_add (hrat.trans h5)
          (mul_le_mul_of_nonneg_left (add_le_add hmain (hbC.trans hcb)) (by norm_num))
      _ = _ := by ring
  have hcoef : 0 ≤ 5 + 2 * (s + 1) * A + 2 * C := by positivity
  calc
    V ≤ B^2 * ((2 * T + 2 * L + 1) / N + 2 * ((s + 1) * a + b)) := hnorm
    _ ≤ B^2 * ((5 + 2 * (s + 1) * A + 2 * C) / j^4) :=
      mul_le_mul_of_nonneg_left htail (sq_nonneg B)
    _ ≤ (K * j)^2 * ((5 + 2 * (s + 1) * A + 2 * C) / j^4) :=
      mul_le_mul_of_nonneg_right ((sq_le_sq₀ hB (by positivity)).mpr hBK) (by positivity)
    _ = _ := by field_simp

lemma summable_of_nonneg_le_inverse_square (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (C : ℝ)
    (hbound : ∀ j : ℕ, 2 ≤ j → f j ≤ C / (j : ℝ)^2) : Summable f := by
  have hg : Summable (fun j : ℕ => C * ((j : ℝ)^2)⁻¹) :=
    (𝕪.mpr                         (by norm_num : 1 < (2 : ℕ))).mul_left C
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_ge_atTop 2] with j hj
  rw [𝓥               , abs_of_nonneg (hf j)]
  simpa only [div_eq_mul_inv] using hbound j hj

end AXPolya

-- SOURCE PolyaControl.lean

/-! Only the actual stochastic-matrix assumptions are stored here. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

structure Control (k : ℕ) where
  γ : Fin k → Fin k → ℝ
  q : Fin k → ℕ
  hk : 2 ≤ k
  hq : ∀ i, 0 < q i
  hγ : ∀ i j, 0 ≤ γ i j
  hcol : ∀ j, ∑ i, γ i j = 1
  ρ : ℝ
  hρ : 0 < ρ
  hρ1 : ρ ≤ 1
  hrow : ∀ i, ρ ≤ ∑ j, γ i j

namespace Control

def s {k : ℕ} (U : Control k) : ℕ := ∑ i, U.q i
def c {k : ℕ} (U : Control k) : ℝ := U.ρ / (2 * (k : ℝ))
def V0 {k : ℕ} (U : Control k) : ℝ := potential (fun i => (U.q i : ℝ))
def growthConstant {k : ℕ} (U : Control k) : ℝ := U.V0 * (2 * (U.s : ℝ))^U.c
def varianceConstant {k : ℕ} (U : Control k) : ℝ := U.ρ / (2 * ((U.s : ℝ) + 1))
def sieveConstant {k : ℕ} (U : Control k) : ℝ :=
  5 + 2 * (k : ℝ) / U.varianceConstant + 1 / (4 * U.varianceConstant)
def exceptionConstant {k : ℕ} (U : Control k) : ℝ := 8 + U.growthConstant

lemma hk0 {k : ℕ} (U : Control k) : 0 < k := by have := U.hk; omega

lemma q_one_le {k : ℕ} (U : Control k) : ∀ i, 1 ≤ (U.q i : ℝ) := by
  intro i
  exact_mod_cast 𝒲                 (U.hq i)

lemma mass_eq {k : ℕ} (U : Control k) : mass (fun i => (U.q i : ℝ)) = (U.s : ℝ) := by
  simp only [mass, s, 𝓦           ]

lemma s_ge_k {k : ℕ} (U : Control k) : k ≤ U.s := by
  have h := mass_ge_card (fun i => (U.q i : ℝ)) U.q_one_le
  rw [U.mass_eq] at h
  exact_mod_cast h

lemma s_pos {k : ℕ} (U : Control k) : 0 < (U.s : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le U.hk0 U.s_ge_k)

lemma c_pos {k : ℕ} (U : Control k) : 0 < U.c := by
  dsimp [c]
  exact div_pos U.hρ (mul_pos (by norm_num) (by exact_mod_cast U.hk0))

lemma c_le_mass {k : ℕ} (U : Control k) : U.c ≤ mass (fun i => (U.q i : ℝ)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast U.hk
  have hk0R : 0 < (k : ℝ) := by linarith
  have hm := mass_ge_card (fun i => (U.q i : ℝ)) U.q_one_le
  have hc1 : U.c ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * (k : ℝ))).mpr
    linarith [U.hρ1]
  linarith

lemma V0_nonneg {k : ℕ} (U : Control k) : 0 ≤ U.V0 :=
  potential_nonneg _ fun _ => 𝒰               _

lemma growthConstant_nonneg {k : ℕ} (U : Control k) : 0 ≤ U.growthConstant := by
  exact mul_nonneg U.V0_nonneg (𝔐                (by linarith [U.s_pos]) _)

lemma varianceConstant_pos {k : ℕ} (U : Control k) : 0 < U.varianceConstant := by
  dsimp [varianceConstant]
  exact div_pos U.hρ (by positivity)

lemma sieveConstant_nonneg {k : ℕ} (U : Control k) : 0 ≤ U.sieveConstant := by
  dsimp [sieveConstant]
  have h := U.varianceConstant_pos
  positivity

lemma exceptionConstant_nonneg {k : ℕ} (U : Control k) : 0 ≤ U.exceptionConstant := by
  dsimp [exceptionConstant]
  linarith [U.growthConstant_nonneg]

end Control
end AXPolya

-- SOURCE PolyaUniformBlock.lean

/-! The common square-scale averaged error follows from the actual urn estimates. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma uniform_square_block_error {k : ℕ} (U : Control k) (P j n : ℕ)
    (hP : 50 ≤ P) (hPc : 48 ≤ ((P - 8 : ℕ) : ℝ) * U.c) (hj : 2 ≤ j)
    (hn : j^(P - 8) ≤ n) (hnN : n ≤ j^P) :
    (∑ u : Fin (n - j^(P - 16)) → Fin k, urnWeight U.γ U.q u *
      |urnVisibleMean U.γ (state U.q u) (j^(P - 16)) - arithWeight k (U.s + n)|) ≤
        U.sieveConstant * ((U.s + n).divisors.card : ℝ) / (j : ℝ)^4 +
          (2 + 𝓁        (U.s + j^P : ℕ)) * U.exceptionConstant / (j : ℝ)^8 := by
  let N := j^P
  let L := j^(P - 16)
  let m := n - L
  let Q : ℝ := (j : ℝ)^40
  let S : ℝ := (U.s : ℝ) + m
  let pmin : ℝ := U.ρ * Q / S
  let v : ℝ := (U.ρ * (j : ℝ)^40 * (j : ℝ)^(P - 16)) /
    (2 * ((U.s : ℝ) + (j : ℝ)^P))
  let D := j^4
  let t : ℝ := 1 / (j : ℝ)^6
  let B : ℝ := 2 + 𝓁        (U.s + N : ℕ)
  have hj1 : 1 ≤ j := by omega
  have hj0 : 0 < j := by omega
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjR0 : 0 < (j : ℝ) := by exact_mod_cast hj0
  have hρ : 0 < U.ρ := U.hρ
  have hP16 : 16 ≤ P := by omega
  have hL0 : 0 < L := pow_pos hj0 _
  have hD0 : 0 < D := pow_pos hj0 _
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hLT : L ≤ j^(P - 8) := pow_le_pow_right₀ hj1 (by omega)
  have hLn : L ≤ n := hLT.trans hn
  have hmL : m + L = n := 𝓐                  hLn
  have hmN : m ≤ N := (Nat.sub_le n L).trans hnN
  have hS : 0 < S := add_pos_of_pos_of_nonneg U.s_pos (𝒰               _)
  have hSlo : (j : ℝ)^(P - 8) / 2 ≤ S :=
    scale_prefix_mass_lower U.s P j m n hP16 hj hn hmL
  have hSup : S ≤ (U.s : ℝ) + (j : ℝ)^P := by
    dsimp [S]
    exact_mod_cast 𝓮                   hmN U.s
  have hvsmall : v ≤ pmin * (L : ℝ) / 2 := by
    have hnum : 0 ≤ U.ρ * (j : ℝ)^40 * (j : ℝ)^(P - 16) := by positivity
    have hden : 0 < 2 * S := by positivity
    have h := div_le_div_of_nonneg_left hnum hden (show 2 * S ≤
      2 * ((U.s : ℝ) + (j : ℝ)^P) by linarith)
    calc
      v ≤ (U.ρ * (j : ℝ)^40 * (j : ℝ)^(P - 16)) / (2 * S) := h
      _ = pmin * (L : ℝ) / 2 := by
        dsimp [pmin, Q, L]
        push_cast
        field_simp
  have hvlarge : U.varianceConstant * (j : ℝ)^24 ≤ v :=
    scale_variance_lower U.s P j hP16 hj1 U.ρ U.hρ.le
  have hsieve := sieve_square_scale_bound (j : ℝ) U.varianceConstant (k : ℝ) v
    hjR U.varianceConstant_pos (by exact_mod_cast U.hk0) hvlarge
  have hsieve' : (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) +
      2 * t + 3 / (D : ℝ) + 𝒱        (-(4 * v * t^2))) ≤
        U.sieveConstant / (j : ℝ)^4 := by
    simpa only [D, t, 𝓧           , Control.sieveConstant] using hsieve
  have hpotential : averagePotential U.γ U.q m ≤ U.V0 * ((U.s : ℝ) / S)^U.c := by
    have h := averagePotential_power_bound U.hk0 U.γ U.q U.hq U.ρ U.hρ.le U.hγ
      U.hrow U.hcol U.c_le_mass m
    simpa only [U.mass_eq, Control.c, Control.V0, S] using h
  have hgrowth : Q * averagePotential U.γ U.q m ≤ U.growthConstant / (j : ℝ)^8 := by
    exact scaled_potential_exception (j : ℝ) U.c (U.s : ℝ) U.V0 hjR U.c_pos.le
      U.s_pos U.V0_nonneg P (by omega) hPc _ S hSlo hpotential
  have hparent : 4 * (L : ℝ) / S ≤ 8 / (j : ℝ)^8 := by
    simpa only [L, 𝓧           ] using scale_parent_error P hP16 (j : ℝ) S hjR hSlo
  have hexc : 4 * (L : ℝ) / S + Q * averagePotential U.γ U.q m ≤
      U.exceptionConstant / (j : ℝ)^8 := by
    have he : U.exceptionConstant / (j : ℝ)^8 =
        8 / (j : ℝ)^8 + U.growthConstant / (j : ℝ)^8 := by
      dsimp [Control.exceptionConstant]
      ring
    rw [he]
    exact add_le_add hparent hgrowth
  have hHpos : 0 < ((U.s + n : ℕ) : ℝ) := by
    simpa only [𝓒           ] using
      add_pos_of_pos_of_nonneg U.s_pos (𝒰               n)
  have hHle : ((U.s + n : ℕ) : ℝ) ≤ ((U.s + N : ℕ) : ℝ) := by
    exact_mod_cast 𝓮                   hnN U.s
  have hcoef : 1 + (harmonic (U.s + n) : ℝ) ≤ B := by
    have h := harmonic_le_one_add_log (U.s + n)
    have hl := 𝓨               hHpos hHle
    dsimp [B]
    linarith
  have hcoef0 : 0 ≤ 1 + (harmonic (U.s + n) : ℝ) := by
    exact add_nonneg zero_le_one (by exact_mod_cast harmonic_nonneg (U.s + n))
  have hpmin : pmin = U.ρ * Q / (mass (fun i => (U.q i : ℝ)) + m) := by
    rw [U.mass_eq]
  have h := averaged_visibility_block_error U.hk hL0 U.γ U.q U.hq U.hγ U.hcol
    U.ρ U.hρ.le U.hrow Q hQ pmin hpmin D hD0 t ht v hvsmall
  have h' : (∑ u : Fin m → Fin k, urnWeight U.γ U.q u *
      |urnVisibleMean U.γ (state U.q u) L - arithWeight k (U.s + n)|) ≤
        ((U.s + n).divisors.card : ℝ) *
          (𝒱        (-(v / ((k : ℝ) * (D : ℝ)^2)) / 2) + 2 * t + 3 / (D : ℝ) +
            𝒱        (-(4 * v * t^2))) +
          (1 + (harmonic (U.s + n) : ℝ)) * (4 * (L : ℝ) / S + Q * averagePotential U.γ U.q m) := by
    simpa only [Control.s, U.mass_eq, 𝓢            , hmL, S] using h
  apply h'.trans
  calc
    _ ≤ ((U.s + n).divisors.card : ℝ) * (U.sieveConstant / (j : ℝ)^4) +
        (1 + (harmonic (U.s + n) : ℝ)) * (U.exceptionConstant / (j : ℝ)^8) :=
      add_le_add (mul_le_mul_of_nonneg_left hsieve' (𝒰               _))
        (mul_le_mul_of_nonneg_left hexc hcoef0)
    _ ≤ ((U.s + n).divisors.card : ℝ) * (U.sieveConstant / (j : ℝ)^4) +
        B * (U.exceptionConstant / (j : ℝ)^8) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (by
        exact div_nonneg U.exceptionConstant_nonneg (pow_nonneg hjR0.le 8)))
    _ = _ := by dsimp [B, N]; ring

end AXPolya

-- SOURCE PolyaRootMoment.lean

/-! Concrete summability of the actual centered visibility second moments. -/

open scoped BigOperators

noncomputable section

namespace AXPolya

lemma square_scale_second_moment_bound {k : ℕ} (U : Control k) (P : ℕ)
    (hP : 50 ≤ P) (hPc : 48 ≤ ((P - 8 : ℕ) : ℝ) * U.c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 2 ≤ j →
      (∑ c : Fin (j^P) → Fin k, urnWeight U.γ U.q c * (centeredWordMean U.q c)^2) ≤
        C / (j : ℝ)^2 := by
  let K : ℝ := (U.s : ℝ) + P + 2
  let C : ℝ := K^2 * (5 + 2 * ((U.s : ℝ) + 1) * U.sieveConstant + 2 * U.exceptionConstant)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    have h1 := U.sieveConstant_nonneg
    have h2 := U.exceptionConstant_nonneg
    positivity
  refine ⟨C, hC, ?_⟩
  intro j hj
  let N := j^P
  let T := j^(P - 8)
  let L := j^(P - 16)
  let B : ℝ := 2 + 𝓁        (U.s + N : ℕ)
  let a : ℝ := U.sieveConstant / (j : ℝ)^4
  let b : ℝ := U.exceptionConstant / (j : ℝ)^8
  let e : Fin N → ℝ := fun i => if T ≤ i.val + 1 then
    a * ((U.s + i.val + 1).divisors.card : ℝ) + B * b else 0
  have hj0 : 0 < j := by omega
  have hj1 : 1 ≤ j := by omega
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjR0 : 0 < (j : ℝ) := by exact_mod_cast hj0
  have hN0 : 0 < N := pow_pos hj0 _
  have hL0 : 0 < L := pow_pos hj0 _
  have hLT : L ≤ T := pow_le_pow_right₀ hj1 (by omega)
  have hH1 : (1 : ℝ) ≤ ((U.s + N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ U.s + N by omega)
  have hlog0 : 0 ≤ 𝓁        (U.s + N : ℕ) := 𝕵               hH1
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have ha : 0 ≤ a := div_nonneg U.sieveConstant_nonneg (pow_nonneg hjR0.le _)
  have hb : 0 ≤ b := div_nonneg U.exceptionConstant_nonneg (pow_nonneg hjR0.le _)
  have he (i : Fin N) : 0 ≤ e i := by
    dsimp [e]
    split_ifs <;> positivity
  have hblock (n : ℕ) (hn0 : 0 < n) (hnN : n ≤ N) (hTn : T ≤ n) :
      (∑ u : Fin (n - L) → Fin k, urnWeight U.γ U.q u *
        |urnVisibleMean U.γ (state U.q u) L - arithWeight k ((∑ i, U.q i) + n)|) ≤
          e ⟨n - 1, by omega⟩ := by
    have h := uniform_square_block_error U P j n hP hPc hj hTn hnN
    have hnsub : n - 1 + 1 = n := 𝓐                  (show 1 ≤ n by omega)
    have hs : U.s + (n - 1) + 1 = U.s + n := by omega
    change _ ≤ if T ≤ n - 1 + 1 then a * ((U.s + (n - 1) + 1).divisors.card : ℝ) + B * b else 0
    rw [hnsub, if_pos hTn, hs]
    have heq : U.sieveConstant * ((U.s + n).divisors.card : ℝ) / (j : ℝ)^4 +
        (2 + 𝓁        (U.s + j^P : ℕ)) * U.exceptionConstant / (j : ℝ)^8 =
          a * ((U.s + n).divisors.card : ℝ) + B * b := by dsimp [a, b, B, N]; ring
    have h' := h.trans_eq heq
    simpa only [Control.s, L] using h'
  have hfinite := centered_second_moment_of_block_bounds U.hk hN0 hL0 hLT U.γ U.q U.hq
    U.hγ U.hcol B hB le_rfl e he hblock
  have hsum := sum_conditional_divisor_error U.s N T a b B ha hb hB
  have hNu : ((U.s + N : ℕ) : ℝ) ≤ ((U.s : ℝ) + 1) * (N : ℝ) := by
    simpa only [N, 𝓒           , 𝓧           ] using
      scale_prefix_mass_upper U.s P j N hj1 le_rfl
  have hlogB : 1 + 𝓁        (U.s + N : ℕ) ≤ B := by dsimp [B]; linarith
  have hsum' : (∑ i, e i) ≤ (N : ℝ) * B * (((U.s : ℝ) + 1) * a + b) := by
    have hm : ((U.s + N : ℕ) : ℝ) * (1 + 𝓁        (U.s + N : ℕ)) ≤
        (((U.s : ℝ) + 1) * (N : ℝ)) * B :=
      (mul_le_mul_of_nonneg_left hlogB (𝒰               _)).trans
        (mul_le_mul_of_nonneg_right hNu hB)
    have ha' := mul_le_mul_of_nonneg_left hm ha
    calc
      _ ≤ a * (((U.s + N : ℕ) : ℝ) * (1 + 𝓁        (U.s + N : ℕ))) +
          (N : ℝ) * B * b := hsum
      _ ≤ a * ((((U.s : ℝ) + 1) * (N : ℝ)) * B) + (N : ℝ) * B * b :=
        add_le_add ha' le_rfl
      _ = _ := by ring
  have hTN : (T : ℝ) / (N : ℝ) ≤ 1 / (j : ℝ)^8 := by
    dsimp [T, N]
    push_cast
    exact (offset_power_ratio (j : ℝ) hjR0 P 8 (by omega)).le
  have hLN : (L : ℝ) / (N : ℝ) ≤ 1 / (j : ℝ)^8 := by
    dsimp [L, N]
    push_cast
    rw [offset_power_ratio (j : ℝ) hjR0 P 16 (by omega)]
    exact reciprocal_power_le (j : ℝ) hjR 8 16 (by norm_num)
  have hNN : 1 / (N : ℝ) ≤ 1 / (j : ℝ)^8 := by
    simpa only [N, 𝓧           ] using reciprocal_power_le (j : ℝ) hjR 8 P (by omega)
  have hBK : B ≤ K * (j : ℝ) := by
    simpa only [B, N, K, 𝓒           , 𝓧           ] using log_integer_scale_bound U.s P (j : ℝ) hjR
  have h := normalize_variance_template (N : ℝ) (T : ℝ) (L : ℝ) B a b (U.s : ℝ) (j : ℝ) K
    (by exact_mod_cast hN0) (𝒰               _) (𝒰               _) hB ha hb
    (𝒰               _) hjR hK hBK hTN hLN hNN U.sieveConstant U.exceptionConstant
    U.sieveConstant_nonneg U.exceptionConstant_nonneg le_rfl le_rfl
    (∑ i, e i) (∑ c : Fin N → Fin k, urnWeight U.γ U.q c * (centeredWordMean U.q c)^2)
    hsum' hfinite
  exact h

lemma summable_centered_power_moments {k : ℕ} (U : Control k) :
    ∃ P : ℕ, 0 < P ∧ Summable (fun j : ℕ =>
      ∑ c : Fin (j^P) → Fin k, urnWeight U.γ U.q c * (centeredWordMean U.q c)^2) := by
  obtain ⟨R, hR, hcR⟩ := exists_scale_exponent U.c U.c_pos
  have hP : 50 ≤ 2 * R := by omega
  have hPc : 48 ≤ ((2 * R - 8 : ℕ) : ℝ) * U.c := by
    have he : ((2 * R - 8 : ℕ) : ℝ) = 2 * ((R : ℝ) - 4) := by
      rw [𝔦            (by omega : 8 ≤ 2 * R), Nat.cast_mul]
      norm_num
      ring
    rw [he]
    nlinarith
  obtain ⟨C, hC, hbound⟩ := square_scale_second_moment_bound U (2 * R) hP hPc
  refine ⟨2 * R, by omega, ?_⟩
  apply summable_of_nonneg_le_inverse_square _ _ C hbound
  intro j
  exact 𝒾                 fun c _ =>
    mul_nonneg (urnWeight_nonneg U.hk0 U.γ U.q U.hq U.hγ c) (sq_nonneg _)

end AXPolya

-- SOURCE PolyaMeasureTransfer.lean

/-! Transfer finite prefix events to the supplied measure and use finite
Chebyshev plus Borel--Cantelli. Assemble after PolyaAlmostSure. -/

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace AXPolya

lemma finite_fiber_measure {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : X → I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, MeasurableSet {x | f x = i})
    (hμ : ∀ i, μ {x | f x = i} = 𝓉              (w i)) (P : I → Prop)
    [DecidablePred P] :
    μ {x | P (f x)} = 𝓉              (∑ i, w i * (if P i then 1 else 0)) := by
  classical
  let S := 𝒬.filter           P
  have he : {x | P (f x)} = f ⁻¹' (S : Set I) := by ext x; simp [S]
  rw [he, ← sum_measure_preimage_singleton S (fun i _ => hf i)]
  have hfib (i : I) : μ (f ⁻¹' {i}) = 𝓉              (w i) := hμ i
  simp_rw [hfib]
  rw [← 𝔲                            (fun i _ => hw i)]
  congr 1
  dsimp [S]
  rw [𝓰                ]
  exact 𝒢                rfl fun i _ => by split_ifs <;> simp

lemma finite_chebyshev {I : Type*} [Fintype I] (w F : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ε : ℝ) (hε : 0 < ε) :
    (∑ i, w i * (if ε ≤ |F i| then 1 else 0)) ≤
      (∑ i, w i * (F i)^2) / ε^2 := by
  classical
  have hp (i : I) : (if ε ≤ |F i| then (1 : ℝ) else 0) ≤ (F i)^2 / ε^2 := by
    split_ifs with hi
    · have hs := (sq_le_sq₀ hε.le (abs_nonneg (F i))).mpr hi
      rw [sq_abs] at hs
      exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa using hs)
    · positivity
  calc
    _ ≤ ∑ i, w i * ((F i)^2 / ε^2) :=
      𝒩                 fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i)
    _ = _ := by simp only [mul_div_assoc, 𝓪             ]

lemma finite_fiber_chebyshev {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : X → I) (w F : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, MeasurableSet {x | f x = i})
    (hμ : ∀ i, μ {x | f x = i} = 𝓉              (w i)) (ε : ℝ) (hε : 0 < ε) :
    μ {x | ε ≤ |F (f x)|} ≤ 𝓉              ((∑ i, w i * (F i)^2) / ε^2) := by
  rw [finite_fiber_measure μ f w hw hf hμ (fun i => ε ≤ |F i|)]
  exact 𝔳                        (finite_chebyshev w F hw ε hε)

lemma ae_tendsto_of_finite_second_moments {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : ℕ → Type*) [∀ n, Fintype (C n)]
    (f : (n : ℕ) → X → C n) (w F : (n : ℕ) → C n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i)
    (hf : ∀ n i, MeasurableSet {x | f n x = i})
    (hμ : ∀ n i, μ {x | f n x = i} = 𝓉              (w n i))
    (hs : Summable (fun n => ∑ i, w n i * (F n i)^2)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n (f n x)) atTop (nhds 0) := by
  exact ae_tendsto_zero_of_summable_tails μ (fun n x => F n (f n x)) (fun m =>
    ne_top_of_le_ne_top
      (hs.div_const ((1 / (m + 1 : ℝ))^2)).tsum_ofReal_ne_top
      (𝔱                    fun n =>
        finite_fiber_chebyshev μ (f n) (w n) (F n) (hw n) (hf n) (hμ n)
          (1 / (m + 1 : ℝ)) (by positivity)))


end AXPolya

-- SOURCE PolyaEndpoint.lean

/-! Exact semantic endpoint. The remaining finite second-moment estimate is
an explicit lemma obligation in this local development, not a submitted reduction. -/

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

namespace AXPolya

def HasUrnLaw {k : ℕ} (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ)
    (μ : Measure (ℕ → Fin k)) : Prop :=
  ∀ n (c : Fin n → Fin k),
    μ {path | initialWord path n = c} = 𝓉              (urnWeight γ q c)

lemma urnWeight_prefix_card_formula {k n : ℕ} (γ : Fin k → Fin k → ℝ)
    (q : Fin k → ℕ) (c : Fin n → Fin k) :
    urnWeight γ q c = ∏ i : Fin n,
      (∑ j, γ (c i) j * ((q j + (𝒬.filter          
        (fun h : Fin n => h < i ∧ c h = j)).card : ℕ) : ℝ)) /
        (∑ j, ((q j + (𝒬.filter          
          (fun h : Fin n => h < i ∧ c h = j)).card : ℕ) : ℝ)) := by
  unfold urnWeight chainWeight urnKernel prob mass state
  simp_rw [histPrefix_histogram_card]

lemma initialWord_eq_iff {k n : ℕ} (path : ℕ → Fin k) (c : Fin n → Fin k) :
    initialWord path n = c ↔ ∀ i : Fin n, path i.val = c i := by
  exact funext_iff

lemma ae_visibility_of_summable_second_moments {k : ℕ} (hk : 2 ≤ k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (μ : Measure (ℕ → Fin k))
    (hlaw : HasUrnLaw γ q μ) (R : ℕ) (hR : 0 < R)
    (hsecond : Summable (fun j : ℕ =>
      ∑ c : Fin (j^R) → Fin k, urnWeight γ q c * (centeredWordMean q c)^2)) :
    ∀ᵐ path ∂μ, Tendsto (fun N : ℕ => pathVisibleCount q path N / N)
      atTop (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  have hk0 : 0 < k := by omega
  have hzero := ae_tendsto_of_finite_second_moments μ
    (fun j : ℕ => Fin (j^R) → Fin k)
    (fun j path => initialWord path (j^R))
    (fun _ => urnWeight γ q) (fun _ => centeredWordMean q)
    (fun _ c => urnWeight_nonneg hk0 γ q hq hγ c)
    (fun j c => initialWord_fiber_measurable (j^R) c)
    (fun j c => hlaw (j^R) c) hsecond
  have hmean : Tendsto (arithmeticMean k (∑ i, q i)) atTop
      (nhds ((riemannZeta (k : ℂ))⁻¹).re) := tendsto_shifted_arithWeight_mean k hk _
  have hpow : Tendsto (fun j : ℕ => j^R) atTop atTop := tendsto_pow_atTop (𝓗            hR)
  filter_upwards [hzero] with path hpath
  have hsub := hpath.add (hmean.comp hpow)
  apply tendsto_count_of_power_subsequence (pathVisibleCount q path) _
    (pathVisibleCount_monotone q path) R hR
  simpa only [𝔫                  , centeredWordMean_eq, wordVisibleCount_initialWord,
    sub_add_cancel, zero_add] using hsub

end AXPolya

-- SOURCE PolyaRoot.lean

/-! Whole-root assembly from the finite-moment proof attempt.
All declarations in this draft still require a complete kernel check. -/

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace AXPolya

lemma control_visibility_limit {k : ℕ} (U : Control k) (μ : Measure (ℕ → Fin k))
    (hlaw : HasUrnLaw U.γ U.q μ) :
    ∀ᵐ path ∂μ, Tendsto (fun N : ℕ => pathVisibleCount U.q path N / N)
      atTop (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  obtain ⟨P, hP, hs⟩ := summable_centered_power_moments U
  exact ae_visibility_of_summable_second_moments U.hk U.γ U.q U.hq U.hγ μ hlaw P hP hs

lemma twisted_visibility_limit {k : ℕ} (hk : 2 ≤ k)
    (γ : Fin k → Fin k → ℝ) (q : Fin k → ℕ) (hq : ∀ i, 0 < q i)
    (hγ : ∀ i j, 0 ≤ γ i j) (hrow : ∀ i, ∃ j, 0 < γ i j)
    (hcol : ∀ j, ∑ i, γ i j = 1) (μ : Measure (ℕ → Fin k))
    (hlaw : HasUrnLaw γ q μ) :
    ∀ᵐ path ∂μ, Tendsto (fun N : ℕ => pathVisibleCount q path N / N)
      atTop (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  obtain ⟨ρ, hρ, hρ1, hrowρ⟩ := exists_row_lower_bound (by omega : 0 < k) γ hγ hrow
  let U : Control k := ⟨γ, q, hk, hq, hγ, hcol, ρ, hρ, hρ1, hrowρ⟩
  exact control_visibility_limit U μ hlaw

end AXPolya

-- SOURCE PolyaSiteWrapper.lean

/-! Exact site-format wrapper. Assemble after the complete owned argument. -/

open Filter MeasureTheory OMA.S_arxiv_2307_16583
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16583.main := by
  intro k hk γ q hq hγ hrow hcol μ hprob hlaw
  have hγ0 : ∀ i j, 0 ≤ γ i j := fun i j => (hγ i j).1
  have hlaw' : AXPolya.HasUrnLaw γ q μ := by
    intro n c
    have h := hlaw n c
    have hset : {path : Path k | AXPolya.initialWord path n = c} =
        {path : Path k | ∀ i : Fin n, path i.val = c i} := by
      ext path
      exact AXPolya.initialWord_eq_iff path c
    rw [hset, AXPolya.urnWeight_prefix_card_formula]
    simpa only [transition] using h
  have h := AXPolya.twisted_visibility_limit hk γ q hq hγ0 hrow hcol μ hlaw'
  filter_upwards [h] with path hpath
  have heq : (fun N : ℕ => AXPolya.pathVisibleCount q path N / N) =
      visibleFraction q path := by
    funext N
    rw [AXPolya.pathVisibleCount_eq_card]
    rfl
  rw [heq] at hpath
  exact hpath
