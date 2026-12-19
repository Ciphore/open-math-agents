import FormalConjectures.ErdosProblems.«442»
import Mathlib
open Finset renaming mem_powersetCard → 𝒢,mem_filter → 𝒦,sum_nonneg → 𝒪,range → 𝒬,sum_congr → 𝒰,Icc → 𝒲,mem_product → 𝒵,mul_sum → 𝒷,sum_le_sum → 𝒸,inter_subset_right → 𝒻,mem_sigma → 𝒿,sum_range_succ → 𝓀,mem_Icc → 𝓁,mem_sdiff → 𝓂,erase_insert → 𝓉,inter_subset_inter_right → 𝓍,mem_range → 𝓐,disjoint_left → 𝓑,sum_mul → 𝓓,sum_product → 𝓔,sum_filter → 𝓘,mem_insert → 𝓙,sum_image → 𝓛,mem_image → 𝓜,mem_insert_self → 𝓠,sum_le_sum_of_subset_of_nonneg → 𝓥,mem_powerset → 𝓦,card_le_card → 𝓧,Ioc → 𝓩,prod_insert → 𝓪,sum_const → 𝓮,mem_inter → 𝓯,prod_inv_distrib → 𝓴,prod_le_prod → 𝓺,sum_sigma → 𝓾,sum_sdiff → 𝓿,sum_comm → 𝔄,mem_Ioc → 𝔈,sum_union → 𝔓,sum_nbij' → 𝔔,sum_map → 𝔖,sum_insert → 𝔗,sum_fiberwise_of_maps_to → 𝔘,sum_eq_zero → 𝔙,sum_biUnion → 𝔚,sum_attach → 𝔛,squarefree_prod_of_pairwise_isCoprime → 𝔜,single_le_sum → 𝔞,sdiff_subset → 𝔟,prod_union → 𝔡,prod_pos → 𝔢,prod_nonneg → 𝔣,powersetCard_succ_insert → 𝔤,powersetCard_eq_empty → 𝔥,notMem_erase → 𝔦,mem_union_right → 𝔧,mem_union_left → 𝔨,mem_singleton → 𝔩,mem_image_of_mem → 𝔪,mem_biUnion → 𝔫,inter_union_distrib_left → 𝔬,inter_subset_left → 𝔭,inter_eq_left → 𝔮,insert_subset_iff → 𝔯,insert_erase → 𝔰,induction_on → 𝔱,erase_subset → 𝔲,eq_empty_iff_forall_notMem → 𝔳,card_sdiff_of_subset → 𝔴,card_insert_of_notMem → 𝔵,card_filter_add_card_filter_not → 𝔶,card_erase_of_mem → 𝔷
open Nat renaming primesLE → 𝒥,mem_primesLE → 𝒶,primeCounting → 𝒹,cast_le → 𝓅,lt_floor_add_one → 𝓆,prod_primeFactors_of_squarefree → 𝓌,cast_mul → 𝓎,le_floor_iff' → 𝓏,lt_of_lt_of_le → 𝓖,factorial_succ → 𝓗,lt_succ_of_le → 𝓚,zero_lt_one → 𝓣,mem_primeFactors → 𝓨,sub_add_cancel → 𝓫,div_mul_cancel → 𝓬,succ_le_of_lt → 𝓰,prime_of_mem_primesBelow → 𝓳,cast_prod → 𝓶,Prime → 𝓸,floor_le → 𝓹,primeFactors_mono → 𝓻,sub_le_sub_right → 𝓽,sub_le → 𝔀,pos_of_ne_zero → 𝔂,add_sub_cancel → 𝔃,le_of_succ_le → 𝔅,le_of_lt_succ → 𝔇,le_of_dvd → 𝔍,find_spec → 𝔎,find_min → 𝔏,cast_sub → 𝔐,cast_one → 𝔑,find → 𝔒
open Real renaming log → 𝒜,exp → 𝒞,log_le_log → 𝒩,exp_pos → 𝒯,log_pos → 𝒱,add_one_le_exp → 𝒳,exp_le_exp → 𝒴,log_exp → 𝒽,log_nonneg → 𝒾,log_le_sub_one_of_pos → 𝓃,log_pow → 𝓇,exp_log → 𝓈,exp_strictMono → 𝓊,exp_lt_exp → 𝓋,log_mul → 𝓒,log_div → 𝓭,norm_eq_abs → 𝓱,exp_nat_mul → 𝓲,exp_zero → 𝓵,norm_of_nonneg → 𝓼,sqrt_le_sqrt → 𝔁,sqrt_sq → 𝔉,exp_sub → 𝔊,sum_le_exp_of_nonneg → 𝔸,sqrt_pos_of_pos → 𝔹,sqrt_nonneg → 𝔾,pi_gt_three → 𝕀,one_le_exp → 𝕁,log_inv → 𝕂,isLittleO_log_id_atTop → 𝕃,exp_sum → 𝕄,continuousOn_log → 𝕆
open Set renaming mem_toFinset → 𝓢,InjOn → 𝓷


section R1Section
/- Separate the logarithmic growth of Tao's explicit set from its weighted
divisor estimate, using the construction for parameter one in
https://arxiv.org/abs/2407.04226v1. -/

-- Reduction Erdos442.erdos_442.variants.tao.R1 of Erdős Problem 442 — tao
-- Credit: @dk8827
-- Each H becomes its own step once this file is accepted.

namespace OMA.Erdos442R1

open Filter Asymptotics
open scoped BigOperators

/-- The logarithmic mass asymptotic for the squarefree numbers in Tao's construction. -/
def H1 : Prop :=
  ∀ (t : ℕ → ℝ) (A : Set ℕ),
    (∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2))) →
    (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →
    ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧
      ∀ᶠ x : ℝ in atTop,
        let L := Erdos442.Real.maxLogOne
        ∑ n ∈ (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n =
          𝒞        ((1 / 2 + f x) * √(L (L x)) * L (L (L x)))

/-- The separate divisor-mass estimate for the same explicit set.
The divisor weight can be its value rather than Euler's totient. -/
def H2 : Prop :=
  ∀ (t : ℕ → ℝ) (A : Set ℕ),
    (∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2))) →
    (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
      ∑ d ∈ 𝒲          1 ⌊x⌋₊, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2 ≤
        C * (∑ n ∈ S, (1 : ℝ) / n) ^ 2

lemma finite_lcm_le_divisor {N : ℕ} (S : Finset ℕ)
    (hS : S ⊆ 𝒲          1 N) :
    ∑ nm ∈ S ×ˢ S, (1 : ℝ) / nm.1.lcm nm.2 ≤
      ∑ d ∈ 𝒲          1 N, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2 := by
  classical
  let D := 𝒲          1 N
  let w (d n : ℕ) : ℝ := if d ∣ n then (1 : ℝ) / n else 0
  have hw (d n : ℕ) : 0 ≤ w d n := by
    dsimp [w]
    split <;> positivity
  rw [𝓔                 ]
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, ∑ d ∈ D, (d : ℝ) * w d n * w d m := by
      apply 𝒸                
      intro n hn
      apply 𝒸                
      intro m hm
      have hnpos : 0 < n := (𝓁.mp              (hS hn)).1
      have hmpos : 0 < m := (𝓁.mp              (hS hm)).1
      have hg : n.gcd m ∈ D := 𝓁.mpr             
        ⟨Nat.gcd_pos_of_pos_left m hnpos, (Nat.gcd_le_left m hnpos).trans (𝓁.mp              (hS hn)).2⟩
      have hmul : (n.gcd m : ℝ) * (n.lcm m : ℝ) = n * m := by exact_mod_cast Nat.gcd_mul_lcm n m
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hl0 : (n.lcm m : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hnpos hmpos).ne'
      calc
        _ = (n.gcd m : ℝ) * ((1 : ℝ) / n) * ((1 : ℝ) / m) := by
          field_simp
          nlinarith only [hmul]
        _ = (n.gcd m : ℝ) * w (n.gcd m) n * w (n.gcd m) m := by
          simp [w, Nat.gcd_dvd_left, Nat.gcd_dvd_right]
        _ ≤ _ := 𝔞                    (f := fun d : ℕ => (d : ℝ) * w d n * w d m)
          (fun d _ => mul_nonneg (mul_nonneg (by positivity) (hw d n)) (hw d m)) hg
    _ = ∑ n ∈ S, ∑ d ∈ D, ∑ m ∈ S, (d : ℝ) * w d n * w d m :=
      𝒰                rfl (fun _ _ => 𝔄              )
    _ = ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ S, (d : ℝ) * w d n * w d m := 𝔄              
    _ = _ := by
      apply 𝒰                rfl
      intro d hd
      have hsum : (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) = ∑ n ∈ S, w d n := by
        rw [𝓘                ]
      rw [hsum]
      calc
        _ = ∑ n ∈ S, ((d : ℝ) * w d n) * (∑ m ∈ S, w d m) :=
          𝒰                rfl (fun _ _ => (𝒷              _ _ _).symm)
        _ = (∑ n ∈ S, (d : ℝ) * w d n) * (∑ m ∈ S, w d m) := (𝓓              _ _ _).symm
        _ = _ := by rw [← 𝒷             , mul_assoc, pow_two]

theorem main : H1 → H2 → type_of% @Erdos442.erdos_442.variants.tao := by
  intro hmass hdiv
  classical
  let t (k : ℕ) := 𝒞        (𝒞        ((k : ℝ) ^ 2))
  let A : Set ℕ := {n | Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
    t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
    (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
    (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1}
  obtain ⟨f, hf, hfMass⟩ := hmass t A (fun _ => rfl) (fun _ => Iff.rfl)
  obtain ⟨C, hC, hbound⟩ := hdiv t A (fun _ => rfl) (fun _ => Iff.rfl)
  refine ⟨A, f, C, hC, hf, ?_⟩
  filter_upwards [hfMass, hbound] with x hx hxbound
  refine ⟨hx, ?_⟩
  rw [Set.toFinset_prod, abs_of_nonneg (𝒪                 (fun _ _ => by positivity))]
  apply (finite_lcm_le_divisor _ ?_).trans hxbound
  intro n hn
  have hmem := (𝓢.mp                hn).2
  exact 𝓁.mpr              hmem

end OMA.Erdos442R1
end R1Section

section H2R1Section
-- Reduction Erdos442.erdos_442.variants.tao.R1.H2.R1 of step Erdos442.erdos_442.variants.tao.R1.H2
-- Credit: @dk8827

/- Separate the analytic mass estimates from the finite divisor calculation.
The construction follows https://arxiv.org/abs/2407.04226v1. -/

namespace OMA.Erdos442H2R1

open Filter
open scoped BigOperators

/-- A cutoff block whose small primes have reciprocal mass bounded below by
a fixed positive multiple of the square of the block index. -/
def H1 : Prop :=
  ∀ t : ℕ → ℝ, (∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2))) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      ∃ k : ℕ, 1 ≤ k ∧ t k < x ∧ x ≤ t (k + 1) ∧
        let a := ∑ p ∈ 𝒥            ⌊t k⌋₊, (1 : ℝ) / p
        2 * (k : ℝ) ≤ a ∧ c * (k : ℝ) ^ 2 ≤ a

/-- The lower reciprocal-mass estimate for Tao's explicit set, in terms of the
small-prime reciprocal mass and the additional contribution of one large prime. -/
def H2 : Prop :=
  ∀ (t : ℕ → ℝ) (A : Set ℕ),
    (∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2))) →
    (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ k : ℕ, 1 ≤ k → t k < x → x ≤ t (k + 1) →
        let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
        let a := ∑ p ∈ 𝒥            ⌊t k⌋₊, (1 : ℝ) / p
        let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
        let q := ∑ p ∈ Q, (1 : ℝ) / p
        δ * (1 + q) * (a ^ k / (k.factorial : ℝ)) ≤ ∑ n ∈ S, (1 : ℝ) / n

theorem weighted_subsets_factorial_le {α : Type} (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (S : Finset α) (k : ℕ) :
    (k.factorial : ℝ) * (∑ T ∈ S.powersetCard k, ∏ a ∈ T, w a) ≤ (∑ a ∈ S, w a) ^ k := by
  classical
  induction S using 𝔱                   generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      have h : (∅ : Finset α).powersetCard (k + 1) = ∅ :=
        𝔥.mpr                            (by simp)
      simp [h]
  | @insert a S ha ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hnot (T : Finset α) (hT : T ∈ S.powersetCard k) : a ∉ T :=
        fun ha' => ha ((𝒢.mp                       hT).1 ha')
      have hi : 𝓷         (insert a) (↑(S.powersetCard k) : Set (Finset α)) := by
        intro T hT U hU he
        have he' := congrArg (fun t : Finset α => t.erase a) he
        rw [𝓉                   (hnot T hT), 𝓉                   (hnot U hU)] at he'
        exact he'
      have hd : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert a)) := by
        apply 𝓑.mpr                   
        intro T hT hTa
        obtain ⟨U, hu, hEq⟩ := 𝓜.mp                hTa
        subst T
        exact ha ((𝒢.mp                       hT).1 (𝓠                      _ _))
      have hsplit :
          (∑ T ∈ (insert a S).powersetCard (k + 1), ∏ b ∈ T, w b) =
            (∑ T ∈ S.powersetCard (k + 1), ∏ b ∈ T, w b) +
              w a * (∑ T ∈ S.powersetCard k, ∏ b ∈ T, w b) := by
        rw [𝔤                               ha, 𝔓                hd, 𝓛                hi,
          𝒷             ]
        congr 1
        exact 𝒰                rfl (fun T hT => 𝓪                  (hnot T hT))
      let z := ∑ b ∈ S, w b
      have hz : 0 ≤ z := 𝒪                 (fun b _ => hw b)
      rw [hsplit, 𝔗                 ha, add_comm (w a)]
      calc
        _ = ((k + 1).factorial : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ b ∈ T, w b) +
              (((k + 1 : ℕ) : ℝ) * w a) *
                ((k.factorial : ℝ) * (∑ T ∈ S.powersetCard k, ∏ b ∈ T, w b)) := by
          rw [𝓗                 , 𝓎           ]
          ring
        _ ≤ z ^ (k + 1) + (((k + 1 : ℕ) : ℝ) * w a) * z ^ k :=
          add_le_add (ih (k + 1)) (mul_le_mul_of_nonneg_left (ih k) (mul_nonneg (by positivity) (hw a)))
        _ = z ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * z ^ ((k + 1) - 1) * w a := by
          rw [𝔃                 ]
          ring
        _ ≤ _ := pow_add_mul_le_add_pow hz (by linarith [hw a]) (k + 1)

lemma reciprocal_sum_le_factor_families (S P Q : Finset ℕ) (hPQ : Disjoint P Q)
    (F G : Finset (Finset ℕ)) (hS : ∀ n ∈ S, Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
        n.primeFactors ∩ P ∈ F ∧ n.primeFactors ∩ Q ∈ G) :
    ∑ n ∈ S, (1 : ℝ) / n ≤
      (∑ T ∈ F, ∏ p ∈ T, (1 : ℝ) / p) * (∑ U ∈ G, ∏ p ∈ U, (1 : ℝ) / p) := by
  classical
  let f (n : ℕ) := (n.primeFactors ∩ P, n.primeFactors ∩ Q)
  let w (r : Finset ℕ × Finset ℕ) : ℝ := (∏ p ∈ r.1, (1 : ℝ) / p) * (∏ p ∈ r.2, (1 : ℝ) / p)
  have parts_union (n : ℕ) (hn : n ∈ S) : (f n).1 ∪ (f n).2 = n.primeFactors := by
    change (n.primeFactors ∩ P) ∪ (n.primeFactors ∩ Q) = n.primeFactors
    rw [← 𝔬                              , 𝔮.mpr                    (hS n hn).2.1]
  have hf : 𝓷         f ↑S := by
    intro n hn m hm hnm
    have h := congrArg (fun r : Finset ℕ × Finset ℕ => r.1 ∪ r.2) hnm
    change (f n).1 ∪ (f n).2 = (f m).1 ∪ (f m).2 at h
    rw [parts_union n hn, parts_union m hm] at h
    exact (𝓌                                   (hS n hn).1).symm.trans
      (h ▸ 𝓌                                   (hS m hm).1)
  have hsub : S.image f ⊆ F ×ˢ G := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := 𝓜.mp                ha
    exact 𝒵.mpr                  (hS n hn).2.2
  have hweight (n : ℕ) (hn : n ∈ S) : w (f n) = (1 : ℝ) / n := by
    have hdis : Disjoint (f n).1 (f n).2 :=
      hPQ.mono 𝒻                         𝒻                        
    dsimp [w]
    rw [← 𝔡                 hdis, parts_union n hn]
    have hp : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
      rw [← 𝓶             (fun p : ℕ => p) n.primeFactors, 𝓌                                   (hS n hn).1]
    simp only [one_div, 𝓴                      , hp]
  calc
    _ = ∑ n ∈ S, w (f n) := 𝒰                rfl (fun n hn => (hweight n hn).symm)
    _ = ∑ a ∈ S.image f, w a := (𝓛                hf).symm
    _ ≤ ∑ a ∈ F ×ˢ G, w a := 𝓥                                     hsub (fun a _ _ => by
      dsimp [w]
      positivity)
    _ = _ := by
      rw [𝓔                 ]
      simp only [w, ← 𝒷             , ← 𝓓             ]

lemma powerset_le_eq_biUnion (P : Finset ℕ) (k : ℕ) :
    (P.powerset.filter (fun T => T.card ≤ k)) =
      (𝒬            (k + 1)).biUnion (fun j => P.powersetCard j) := by
  ext T
  rw [𝒦                , 𝓦                  , 𝔫                 ]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact ⟨T.card, 𝓐.mpr                (𝓚                 hcard),
      𝒢.mpr                       ⟨hsub, rfl⟩⟩
  · rintro ⟨j, hj, hT⟩
    obtain ⟨hsub, hc⟩ := 𝒢.mp                       hT
    exact ⟨hsub, hc ▸ 𝔇                 (𝓐.mp                hj)⟩

lemma prime_weights_sum_le {P : Finset ℕ} (j : ℕ) :
    ∑ T ∈ P.powersetCard j, ∏ p ∈ T, (1 : ℝ) / p ≤
      (∑ p ∈ P, (1 : ℝ) / p) ^ j / (j.factorial : ℝ) := by
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  apply (le_div_iff₀ hf).mpr
  rw [mul_comm]
  exact weighted_subsets_factorial_le (fun p : ℕ => (1 : ℝ) / p) (fun _ => by positivity) P j

lemma prime_weights_sum_at_most {P : Finset ℕ} (k : ℕ) :
    ∑ T ∈ P.powerset.filter (fun T => T.card ≤ k), ∏ p ∈ T, (1 : ℝ) / p ≤
      ∑ j ∈ 𝒬            (k + 1), (∑ p ∈ P, (1 : ℝ) / p) ^ j / (j.factorial : ℝ) := by
  classical
  rw [powerset_le_eq_biUnion]
  have hd : (↑(𝒬            (k + 1)) : Set ℕ).PairwiseDisjoint (fun j => P.powersetCard j) := by
    intro i hi j hj hij
    apply 𝓑.mpr                   
    intro T hTi hTj
    exact hij ((𝒢.mp                       hTi).2.symm.trans (𝒢.mp                       hTj).2)
  rw [𝔚                  hd]
  exact 𝒸                 (fun j _ => prime_weights_sum_le j)

lemma reciprocal_exact_profile_bound (S P Q : Finset ℕ) (hPQ : Disjoint P Q)
    (j b : ℕ)
    (hS : ∀ n ∈ S, Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
      (n.primeFactors ∩ P).card = j ∧ (n.primeFactors ∩ Q).card = b) :
    ∑ n ∈ S, (1 : ℝ) / n ≤
      ((∑ p ∈ P, (1 : ℝ) / p) ^ j / (j.factorial : ℝ)) *
        ((∑ p ∈ Q, (1 : ℝ) / p) ^ b / (b.factorial : ℝ)) := by
  classical
  calc
    _ ≤ (∑ T ∈ P.powersetCard j, ∏ p ∈ T, (1 : ℝ) / p) *
        (∑ U ∈ Q.powersetCard b, ∏ p ∈ U, (1 : ℝ) / p) := by
      apply reciprocal_sum_le_factor_families S P Q hPQ
      intro n hn
      obtain ⟨hsf, hsub, hP, hQ⟩ := hS n hn
      exact ⟨hsf, hsub, 𝒢.mpr                       ⟨𝒻                        , hP⟩,
        𝒢.mpr                       ⟨𝒻                        , hQ⟩⟩
    _ ≤ _ := mul_le_mul (prime_weights_sum_le j) (prime_weights_sum_le b)
      (𝒪                 (fun _ _ => by positivity)) (by positivity)

lemma reciprocal_bounded_profile (S P Q : Finset ℕ) (hPQ : Disjoint P Q)
    (j b : ℕ)
    (hS : ∀ n ∈ S, Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
      (n.primeFactors ∩ P).card ≤ j ∧ (n.primeFactors ∩ Q).card ≤ b) :
    ∑ n ∈ S, (1 : ℝ) / n ≤
      (∑ l ∈ 𝒬            (j + 1), (∑ p ∈ P, (1 : ℝ) / p) ^ l / (l.factorial : ℝ)) *
        (∑ l ∈ 𝒬            (b + 1), (∑ p ∈ Q, (1 : ℝ) / p) ^ l / (l.factorial : ℝ)) := by
  classical
  calc
    _ ≤ (∑ T ∈ P.powerset.filter (fun T => T.card ≤ j), ∏ p ∈ T, (1 : ℝ) / p) *
        (∑ U ∈ Q.powerset.filter (fun U => U.card ≤ b), ∏ p ∈ U, (1 : ℝ) / p) := by
      apply reciprocal_sum_le_factor_families S P Q hPQ
      intro n hn
      obtain ⟨hsf, hsub, hP, hQ⟩ := hS n hn
      exact ⟨hsf, hsub,
        𝒦.mpr                 ⟨𝓦.mpr                   𝒻                        , hP⟩,
        𝒦.mpr                 ⟨𝓦.mpr                   𝒻                        , hQ⟩⟩
    _ ≤ _ := mul_le_mul (prime_weights_sum_at_most j) (prime_weights_sum_at_most b)
      (𝒪                 (fun _ _ => by positivity)) (by positivity)

lemma divisor_profile_of_support (P Q : Finset ℕ) {n d k : ℕ}
    (hn : Squarefree n) (hd : d ∣ n) (hsub : n.primeFactors ⊆ P ∪ Q)
    (hP : (n.primeFactors ∩ P).card ≤ k) (hQ : (n.primeFactors ∩ Q).card ≤ 1) :
    Squarefree d ∧ d.primeFactors ⊆ P ∪ Q ∧
      (d.primeFactors ∩ P).card ≤ k ∧ (d.primeFactors ∩ Q).card ≤ 1 := by
  have hm := 𝓻                     hd hn.ne_zero
  exact ⟨hn.squarefree_of_dvd hd, hm.trans hsub,
    (𝓧                   (𝓍                               hm)).trans hP,
    (𝓧                   (𝓍                               hm)).trans hQ⟩

lemma quotient_profile_of_support (P Q : Finset ℕ) {n d k : ℕ}
    (hn : Squarefree n) (hd : d ∣ n) (hsub : n.primeFactors ⊆ P ∪ Q)
    (hP : (n.primeFactors ∩ P).card ≤ k) (hQ : (n.primeFactors ∩ Q).card ≤ 1) :
    Squarefree (n / d) ∧ (n / d).primeFactors ⊆ P ∪ Q ∧
      ((n / d).primeFactors ∩ P).card ≤ k - (d.primeFactors ∩ P).card ∧
      ((n / d).primeFactors ∩ Q).card ≤ 1 - (d.primeFactors ∩ Q).card := by
  have hd0 : d ≠ 0 := by
    intro he
    subst d
    exact hn.ne_zero (zero_dvd_iff.mp hd)
  have hdiff : (n / d).primeFactors = n.primeFactors \ d.primeFactors := by
    simpa only [Nat.gcd_eq_right_iff_dvd.mpr hd] using Nat.primeFactors_div_gcd hn hd0
  have hcount (T : Finset ℕ) : ((n / d).primeFactors ∩ T).card =
      (n.primeFactors ∩ T).card - (d.primeFactors ∩ T).card := by
    have hm : d.primeFactors ∩ T ⊆ n.primeFactors ∩ T :=
      𝓍                               (𝓻                     hd hn.ne_zero)
    have he : (n / d).primeFactors ∩ T = (n.primeFactors ∩ T) \ (d.primeFactors ∩ T) := by
      ext x
      rw [hdiff]
      simp only [𝓯               , 𝓂               ]
      tauto
    rw [he, 𝔴                           hm]
  refine ⟨hn.squarefree_of_dvd (Nat.div_dvd_of_dvd hd), ?_, ?_, ?_⟩
  · rw [hdiff]
    exact 𝔟.trans                   hsub
  · rw [hcount]
    exact 𝓽                    hP _
  · rw [hcount]
    exact 𝓽                    hQ _

lemma truncated_exponential_le {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : 2 * (k : ℝ) ≤ a) :
    ∑ j ∈ 𝒬            (k + 1), a ^ j / (j.factorial : ℝ) ≤ 2 * (a ^ k / (k.factorial : ℝ)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk' : 2 * (k : ℝ) ≤ a := by
      rw [Nat.cast_succ] at hk
      linarith
    have hstep : 2 * (a ^ k / (k.factorial : ℝ)) ≤ a ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have hfactorial : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
      have hfactorial' : 0 < ((k + 1).factorial : ℝ) := by exact_mod_cast (k + 1).factorial_pos
      apply (le_div_iff₀ hfactorial').mpr
      rw [𝓗                 , 𝓎           , pow_succ]
      have heq : 2 * (a ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
          a ^ k * (2 * ((k + 1 : ℕ) : ℝ)) := by field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    rw [𝓀                    ]
    linarith [ih hk']

lemma factorial_convolution_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∑ j ∈ 𝒬            (k + 1),
      (a ^ j / (j.factorial : ℝ)) * (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 ≤
    (a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        ((k : ℝ) ^ 2 / a) := by
  let y := a ^ k / (k.factorial : ℝ)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hterm (j : ℕ) (hj : j ∈ 𝒬            (k + 1)) :
      a ^ j / (j.factorial : ℝ) * (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 ≤
        y ^ 2 * (((k : ℝ) ^ 2 / a) ^ j / (j.factorial : ℝ)) := by
    have hjk : j ≤ k := 𝔇                 (𝓐.mp                hj)
    have hkw : (k.descFactorial j : ℝ) ≤ (k : ℝ) ^ j := by exact_mod_cast k.descFactorial_le_pow j
    have hf : ((k - j).factorial : ℝ) * (k.descFactorial j : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hjk
    have hp : a ^ j * a ^ (k - j) = a ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
    have hf0 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (k - j).factorial_pos.ne'
    have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_pos.ne'
    have hr : a ^ (k - j) / ((k - j).factorial : ℝ) =
        y * ((k.descFactorial j : ℝ) / a ^ j) := by
      dsimp [y]
      field_simp
      rw [← hp, ← hf]
      ring
    have hpos : 0 ≤ a ^ (k - j) / ((k - j).factorial : ℝ) := by positivity
    calc
      _ ≤ a ^ j / (j.factorial : ℝ) * (y * ((k : ℝ) ^ j / a ^ j)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ hpos
        rw [hr]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkw (by positivity)) hy
      _ = _ := by
        have hpow : ((k : ℝ) ^ 2 / a) ^ j = ((k : ℝ) ^ j) ^ 2 / a ^ j := by
          rw [div_pow, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
        have hj0 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_pos.ne'
        rw [hpow, mul_pow, div_pow]
        field_simp
  calc
    _ ≤ ∑ j ∈ 𝒬            (k + 1), y ^ 2 * (((k : ℝ) ^ 2 / a) ^ j / (j.factorial : ℝ)) :=
      𝒸                 hterm
    _ ≤ _ := by
      rw [← 𝒷             ]
      exact mul_le_mul_of_nonneg_left (𝔸                         (by positivity) _) (by positivity)

lemma finite_divisor_energy (S D P Q : Finset ℕ) (k : ℕ)
    (hPQ : Disjoint P Q)
    (hS : ∀ n ∈ S, Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
      (n.primeFactors ∩ P).card ≤ k ∧ (n.primeFactors ∩ Q).card ≤ 1)
    (ha : 0 < ∑ p ∈ P, (1 : ℝ) / p)
    (hk : 2 * (k : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    let a := ∑ p ∈ P, (1 : ℝ) / p
    let q := ∑ p ∈ Q, (1 : ℝ) / p
    ∑ d ∈ D, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2 ≤
      8 * (1 + q) ^ 2 * (a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        ((k : ℝ) ^ 2 / a) := by
  classical
  dsimp
  let a := ∑ p ∈ P, (1 : ℝ) / p
  let q := ∑ p ∈ Q, (1 : ℝ) / p
  let w (d : ℕ) := ∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n
  let live := D.filter (fun d => ∃ n ∈ S, d ∣ n)
  let cls (d : ℕ) := ((d.primeFactors ∩ P).card, (d.primeFactors ∩ Q).card)
  let B := 𝒬            (k + 1) ×ˢ 𝒬            2
  let K (j b : ℕ) : ℝ := 2 * (a ^ (k - j) / ((k - j).factorial : ℝ)) *
    (1 + ((1 - b : ℕ) : ℝ) * q)
  have hq : 0 ≤ q := 𝒪                 (fun _ _ => by positivity)
  have live_profile (d : ℕ) (hd : d ∈ live) : Squarefree d ∧ d.primeFactors ⊆ P ∪ Q ∧
      (cls d).1 ≤ k ∧ (cls d).2 ≤ 1 := by
    obtain ⟨n, hn, hdiv⟩ := (𝒦.mp                 hd).2
    obtain ⟨hnf, hsub, hP, hQ⟩ := hS n hn
    exact divisor_profile_of_support P Q hnf hdiv hsub hP hQ
  have hcls (d : ℕ) (hd : d ∈ live) : cls d ∈ B := by
    obtain ⟨_, _, hj, hb⟩ := live_profile d hd
    exact 𝒵.mpr                 
      ⟨𝓐.mpr                (𝓚                 hj), 𝓐.mpr                (𝓚                 hb)⟩
  have hpoint (d : ℕ) (hd : d ∈ live) :
      (d : ℝ) * w d ^ 2 ≤ (1 : ℝ) / d * K (cls d).1 (cls d).2 ^ 2 := by
    obtain ⟨hsf, _, hj, hb⟩ := live_profile d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hsf.ne_zero
    let A := S.filter (fun n => d ∣ n)
    let T := A.image (fun n => n / d)
    have hT (m : ℕ) (hm : m ∈ T) :
        Squarefree m ∧ m.primeFactors ⊆ P ∪ Q ∧
        (m.primeFactors ∩ P).card ≤ k - (cls d).1 ∧
        (m.primeFactors ∩ Q).card ≤ 1 - (cls d).2 := by
      obtain ⟨n, hn, rfl⟩ := 𝓜.mp                hm
      obtain ⟨hn, hdiv⟩ := 𝒦.mp                 hn
      obtain ⟨hnf, hsub, hP, hQ⟩ := hS n hn
      exact quotient_profile_of_support P Q hnf hdiv hsub hP hQ
    have hmass : w d = (1 : ℝ) / d * (∑ m ∈ T, (1 : ℝ) / m) := by
      have hinj : 𝓷         (fun n : ℕ => n / d) (↑A : Set ℕ) := by
        intro n hn m hm h
        calc
          n = n / d * d := (𝓬                  (𝒦.mp                 hn).2).symm
          _ = m / d * d := congrArg (fun a : ℕ => a * d) h
          _ = m := 𝓬                  (𝒦.mp                 hm).2
      dsimp [w, T]
      rw [𝓛                hinj, 𝒷             ]
      apply 𝒰                rfl
      intro n hn
      have he : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
        exact_mod_cast 𝓬                  (𝒦.mp                 hn).2
      have hq0 : ((n / d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (hT (n / d) (𝔪                       _ hn)).1.ne_zero
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hS n (𝒦.mp                 hn).1).1.ne_zero
      field_simp
      nlinarith only [he]
    have hTmass := reciprocal_bounded_profile T P Q hPQ (k - (cls d).1) (1 - (cls d).2) hT
    have hsmall : 2 * ((k - (cls d).1 : ℕ) : ℝ) ≤ a := by
      have hle : ((k - (cls d).1 : ℕ) : ℝ) ≤ k := by exact_mod_cast 𝔀          k (cls d).1
      linarith
    have hsumQ :
        (∑ l ∈ 𝒬            (1 - (cls d).2 + 1), q ^ l / (l.factorial : ℝ)) =
          1 + ((1 - (cls d).2 : ℕ) : ℝ) * q := by
      obtain h | h : (cls d).2 = 0 ∨ (cls d).2 = 1 := by omega
      · rw [h]
        norm_num [𝓀                    , add_comm]
      · rw [h]
        norm_num [𝓀                    ]
    have hbound : (∑ m ∈ T, (1 : ℝ) / m) ≤ K (cls d).1 (cls d).2 := by
      change _ ≤ (∑ l ∈ 𝒬            (k - (cls d).1 + 1), a ^ l / (l.factorial : ℝ)) *
        (∑ l ∈ 𝒬            (1 - (cls d).2 + 1), q ^ l / (l.factorial : ℝ)) at hTmass
      rw [hsumQ] at hTmass
      exact hTmass.trans (mul_le_mul_of_nonneg_right
        (truncated_exponential_le ha _ hsmall) (by positivity))
    rw [hmass, mul_pow]
    calc
      _ = (1 : ℝ) / d * (∑ m ∈ T, (1 : ℝ) / m) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (𝒪                 (fun _ _ => by positivity)) hbound _) (by positivity)
  have hcut : ∑ d ∈ D, (d : ℝ) * w d ^ 2 = ∑ d ∈ live, (d : ℝ) * w d ^ 2 := by
    rw [𝓘                ]
    apply 𝒰                rfl
    intro d hd
    split
    · rfl
    · rename_i h
      have hz : w d = 0 := 𝔙                  (fun n hn => by
        obtain ⟨hn, hdiv⟩ := 𝒦.mp                 hn
        exact (h ⟨n, hn, hdiv⟩).elim)
      simp [hz]
  have hprofile (z : ℕ × ℕ) (hz : z ∈ B) :
      ∑ d ∈ live.filter (fun d => cls d = z), (1 : ℝ) / d ≤
        (a ^ z.1 / (z.1.factorial : ℝ)) * (q ^ z.2 / (z.2.factorial : ℝ)) := by
    apply reciprocal_exact_profile_bound _ P Q hPQ z.1 z.2
    intro d hd
    obtain ⟨hl, hc⟩ := 𝒦.mp                 hd
    obtain ⟨hsf, hsub, h1, h2⟩ := live_profile d hl
    exact ⟨hsf, hsub, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  change (∑ d ∈ D, (d : ℝ) * w d ^ 2) ≤
    8 * (1 + q) ^ 2 * (a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        ((k : ℝ) ^ 2 / a)
  rw [hcut]
  have hsum :
      ∑ d ∈ live, (d : ℝ) * w d ^ 2 ≤
        ∑ z ∈ B, (a ^ z.1 / (z.1.factorial : ℝ)) * (q ^ z.2 / (z.2.factorial : ℝ)) * K z.1 z.2 ^ 2 := by
    rw [← 𝔘                               hcls]
    apply 𝒸                
    intro z hz
    calc
      _ ≤ ∑ d ∈ live.filter (fun d => cls d = z), (1 : ℝ) / d * K z.1 z.2 ^ 2 := by
        apply 𝒸                
        intro d hd
        obtain ⟨hd, he⟩ := 𝒦.mp                 hd
        simpa only [he] using hpoint d hd
      _ ≤ _ := by
        rw [← 𝓓             ]
        exact mul_le_mul_of_nonneg_right (hprofile z hz) (sq_nonneg _)
  apply hsum.trans
  rw [𝓔                 ]
  calc
    _ ≤ ∑ j ∈ 𝒬            (k + 1),
        (8 * (1 + q) ^ 2) * ((a ^ j / (j.factorial : ℝ)) *
          (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2) := by
      apply 𝒸                
      intro j hj
      have hq' : q ≤ (1 + q) ^ 2 := by nlinarith only [hq, sq_nonneg q]
      have hscale : 0 ≤ 4 * (a ^ j / (j.factorial : ℝ)) *
          (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 := by positivity
      have hp : 4 * (a ^ j / (j.factorial : ℝ)) * (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 *
          ((1 + q) ^ 2 + q) ≤ 4 * (a ^ j / (j.factorial : ℝ)) *
          (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 * (2 * (1 + q) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hq']) hscale
      calc
        _ = 4 * (a ^ j / (j.factorial : ℝ)) *
            (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 * ((1 + q) ^ 2 + q) := by
          norm_num [𝓀                    , K]
          ring
        _ ≤ 4 * (a ^ j / (j.factorial : ℝ)) *
            (a ^ (k - j) / ((k - j).factorial : ℝ)) ^ 2 * (2 * (1 + q) ^ 2) := hp
        _ = _ := by ring
    _ ≤ _ := by
      rw [← 𝒷             ]
      calc
        _ ≤ (8 * (1 + q) ^ 2) * ((a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        ((k : ℝ) ^ 2 / a)) :=
          mul_le_mul_of_nonneg_left (factorial_convolution_bound ha k) (by positivity)
        _ = _ := by ring

lemma tao_support_at_cutoff (t : ℕ → ℝ) (ht : StrictMono t) (A : Set ℕ)
    (hA : ∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1)
    (x : ℝ) (k : ℕ) (hx : x ≤ t (k + 1)) (hx0 : 0 ≤ x)
    (n : ℕ) (hn : n ∈ (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ)) :
    let P := 𝒥            ⌊t k⌋₊
    let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
    Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
      (n.primeFactors ∩ P).card ≤ k ∧ (n.primeFactors ∩ Q).card ≤ 1 := by
  classical
  dsimp
  let P := 𝒥            ⌊t k⌋₊
  let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
  obtain ⟨hsf, i, hi, hil, hiu, hiP, hiQ⟩ := (hA n).mp hn.1
  have hntop : (n : ℝ) ≤ x := (𝓅.mpr           hn.2.2).trans (𝓹            hx0)
  have hi_le : i ≤ k := by
    by_contra! h
    exact (not_lt_of_ge (hntop.trans (hx.trans (ht.monotone (by omega))))) hil
  have Pmem (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ P ↔ (p : ℝ) ≤ t k := by
    have hp' := (𝓨.mp                    hp).1
    rw [𝒶               , and_iff_left hp', 𝓏                 hp'.ne_zero]
  have Qmem (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ Q ↔ t k < (p : ℝ) := by
    obtain ⟨hp', hdvd, _⟩ := 𝓨.mp                    hp
    have hle := (𝔍             (𝔂                  hsf.ne_zero) hdvd).trans hn.2.2
    rw [𝒦                , 𝒶               , and_iff_right ⟨hle, hp'⟩]
  have hsub : n.primeFactors ⊆ P ∪ Q := by
    intro p hp
    rcases le_or_gt (p : ℝ) (t k) with h | h
    · exact 𝔨                     _ ((Pmem p hp).mpr h)
    · exact 𝔧                      _ ((Qmem p hp).mpr h)
  have hPf : n.primeFactors ∩ P = n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k) := by
    ext p
    rw [𝓯               , 𝒦                ]
    exact and_congr_right (Pmem p)
  have hQf : n.primeFactors ∩ Q = n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ)) := by
    ext p
    simpa only [𝓯               , 𝒦                ] using (and_congr_right (Qmem p))
  refine ⟨hsf, hsub, ?_⟩
  by_cases he : i = k
  · subst i
    exact ⟨by rw [hPf]; exact hiP, by rw [hQf]; exact hiQ⟩
  have hin : i + 1 ≤ k := by omega
  have hncut : (n : ℝ) ≤ t k := hiu.trans (ht.monotone hin)
  have hncard : n.primeFactors.card ≤ k := by
    have hsum := 𝔶                                     
      (s := n.primeFactors) (p := fun p : ℕ => (p : ℝ) ≤ t i)
    simp only [not_le] at hsum
    omega
  refine ⟨(𝓧                   𝔭                       ).trans hncard, ?_⟩
  rw [hQf]
  have hempty : n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ)) = ∅ := by
    apply 𝔳.mpr                                
    intro p hp
    obtain ⟨hp, hpgt⟩ := 𝒦.mp                 hp
    have hle := 𝔍             (𝔂                  hsf.ne_zero) (𝓨.mp                    hp).2.1
    exact (not_lt_of_ge ((𝓅.mpr           hle).trans hncut)) hpgt
  rw [hempty]
  decide

theorem main : H1 → H2 → OMA.Erdos442R1.H2 := by
  intro hprime hmass t A hT hA
  classical
  have ht : StrictMono t := by
    intro i j hij
    rw [hT i, hT j]
    apply 𝓋.mpr              
    apply 𝓋.mpr              
    exact pow_lt_pow_left₀ (by exact_mod_cast hij) (by positivity) (by decide)
  have htpos (k : ℕ) : 0 < t k := by
    rw [hT]
    positivity
  obtain ⟨c, hc, hblocks⟩ := hprime t hT
  obtain ⟨δ, hδ, hlower⟩ := hmass t A hT hA
  let C := 8 * 𝒞        (1 / c) / δ ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hblocks, hlower] with x hx hxmass
  obtain ⟨k, hk, hkx, hxk, hka, hca⟩ := hx
  let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
  let P := 𝒥            ⌊t k⌋₊
  let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
  let a := ∑ p ∈ P, (1 : ℝ) / p
  let q := ∑ p ∈ Q, (1 : ℝ) / p
  let y := (1 + q) * (a ^ k / (k.factorial : ℝ))
  have ha : 0 < a := by
    have h : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    change 2 * (k : ℝ) ≤ a at hka
    linarith
  have hq : 0 ≤ q := 𝒪                 (fun _ _ => by positivity)
  have hδy : δ * y ≤ ∑ n ∈ S, (1 : ℝ) / n := by
    simpa only [y, mul_assoc] using hxmass k hk hkx hxk
  have hPQ : Disjoint P Q := by
    apply 𝓑.mpr                   
    intro p hp hq'
    have hp' : p ≤ ⌊t k⌋₊ := (𝒶.mp                hp).1
    have hle : (p : ℝ) ≤ t k := (𝓅.mpr           hp').trans (𝓹            (htpos k).le)
    exact (not_lt_of_ge hle) (𝒦.mp                 hq').2
  have hS (n : ℕ) (hn : n ∈ S) : Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
      (n.primeFactors ∩ P).card ≤ k ∧ (n.primeFactors ∩ Q).card ≤ 1 :=
    tao_support_at_cutoff t ht A hA x k hxk ((htpos k).trans hkx).le n (𝓢.mp                hn)
  have he : 𝒞        ((k : ℝ) ^ 2 / a) ≤ 𝒞        (1 / c) := by
    apply 𝒴.mpr              
    apply (div_le_div_iff₀ ha hc).mpr
    simpa only [one_mul, mul_comm] using hca
  have hδy0 : 0 ≤ δ * y := by dsimp [y]; positivity
  have hscaled : (δ * y) ^ 2 ≤ (∑ n ∈ S, (1 : ℝ) / n) ^ 2 :=
    pow_le_pow_left₀ hδy0 hδy _
  change (∑ d ∈ 𝒲          1 ⌊x⌋₊, (d : ℝ) * (∑ n ∈ S.filter (fun n => d ∣ n), (1 : ℝ) / n) ^ 2) ≤
    C * (∑ n ∈ S, (1 : ℝ) / n) ^ 2
  calc
    _ ≤ 8 * (1 + q) ^ 2 * (a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        ((k : ℝ) ^ 2 / a) :=
      finite_divisor_energy S _ P Q k hPQ hS ha hka
    _ ≤ 8 * (1 + q) ^ 2 * (a ^ k / (k.factorial : ℝ)) ^ 2 * 𝒞        (1 / c) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = C * (δ * y) ^ 2 := by
      dsimp [C, y]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (by dsimp [C]; positivity)

end OMA.Erdos442H2R1
end H2R1Section

section H2R1H1Section
namespace OMA.TaoH2H1
/- A finite Euler product bounds the harmonic sum and gives the needed prime reciprocal mass. -/

-- Step Erdos442.erdos_442.variants.tao.R1.H2.R1.H1: hypothesis H1 of reduction Erdos442.erdos_442.variants.tao.R1.H2.R1
-- Credit: @dk8827
-- H1 := ∀ t : ℕ → ℝ, (∀ k, t k = Real.exp (Real.exp ((k : ℝ) ^ 2))) →     ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,       ∃ k : ℕ, 1 ≤ k ∧ t k < x ∧ x ≤ t (k + 1) ∧         let a := ∑ p ∈ Nat.primesLE ⌊t k⌋₊, (1 : ℝ) / p         2 * (k : ℝ) ≤ a ∧ c * (k : ℝ) ^ 2 ≤ a  /-- The lower reciprocal-mass estimate for Tao's explicit set, in terms of the small-prime reciprocal mass and the additional contribution of one large prime. -/

open Filter
open scoped BigOperators

lemma log_le_exp_prime_reciprocal_sum (N : ℕ) :
    𝒜        ((N + 1 : ℕ) : ℝ) ≤ 𝒞        (2 * (∑ p ∈ N.primesLE, (1 : ℝ) / p)) := by
  classical
  let f : ℕ →* ℝ := {
    toFun := fun n => (1 : ℝ) / n
    map_one' := by simp
    map_mul' := by intro n m; simp [𝓎           , one_div, mul_comm] }
  have hnorm {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(1 : ℝ) / p‖ < 1
    rw [𝓱               , abs_of_nonneg (by positivity)]
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    exact (div_lt_one hp').mpr (by exact_mod_cast hp.one_lt)
  obtain ⟨hs, hsum⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := f) hnorm (N + 1)
  let s := 𝒲          1 N
  let e : ↥s ↪ (N + 1).smoothNumbers :=
    ⟨fun n => ⟨n.val, Nat.mem_smoothNumbers_of_lt (𝓁.mp              n.property).1
      (𝓚                 (𝓁.mp              n.property).2)⟩,
    fun a b h => Subtype.ext (congrArg (fun n : (N + 1).smoothNumbers => n.val) h)⟩
  have hpart : (∑ n ∈ s, (1 : ℝ) / n) ≤ ∏ p ∈ (N + 1).primesBelow, (1 - f p)⁻¹ := by
    rw [← hsum.tsum_eq]
    have hle : (∑ n ∈ s.attach.map e, f n) ≤ ∑' n : (N + 1).smoothNumbers, f n :=
      hs.of_norm.sum_le_tsum _ (fun _ _ => by change 0 ≤ (1 : ℝ) / _; positivity)
    rw [𝔖             ] at hle
    change (∑ n ∈ s.attach, (1 : ℝ) / (n.val : ℝ)) ≤ _ at hle
    rw [𝔛                 s (fun n : ℕ => (1 : ℝ) / n)] at hle
    exact hle
  have hexp (p : ℕ) (hp : p ∈ (N + 1).primesBelow) :
      (1 - f p)⁻¹ ≤ 𝒞        (2 * ((1 : ℝ) / p)) := by
    let q := (1 : ℝ) / p
    have hp' := 𝓳                            hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have hq : q ≤ 1 / 2 := by
      apply (div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr
      linarith
    have hden : 0 < 1 - q := by linarith
    have hratio : q / (1 - q) ≤ 2 * q := by
      apply (div_le_iff₀ hden).mpr
      have h : 1 ≤ 2 * (1 - q) := by linarith
      calc
        q = q * 1 := by ring
        _ ≤ q * (2 * (1 - q)) := mul_le_mul_of_nonneg_left h hq0
        _ = _ := by ring
    change (1 - q)⁻¹ ≤ 𝒞        (2 * q)
    calc
      _ = q / (1 - q) + 1 := by field_simp; ring
      _ ≤ 𝒞        (q / (1 - q)) := 𝒳                   _
      _ ≤ _ := 𝒴.mpr               hratio
  calc
    _ ≤ (harmonic N : ℝ) := log_add_one_le_harmonic N
    _ = ∑ n ∈ s, (1 : ℝ) / n := by
      simp only [s, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ ∏ p ∈ (N + 1).primesBelow, (1 - f p)⁻¹ := hpart
    _ ≤ ∏ p ∈ (N + 1).primesBelow, 𝒞        (2 * ((1 : ℝ) / p)) := by
      apply 𝓺                  
      · intro p hp
        apply inv_nonneg.mpr
        have h := hnorm (𝓳                            hp)
        have habs : f p ≤ ‖f p‖ := by rw [𝓱               ]; exact le_abs_self _
        linarith
      · exact hexp
    _ = _ := by
      rw [← 𝕄           , ← 𝒷             ]
      rfl

theorem h2_h1 : OMA.Erdos442H2R1.H1 := by
  intro t hT
  have monoT : StrictMono t := by
    intro i j hij
    rw [hT i, hT j]
    exact 𝓋.mpr               (𝓋.mpr              
      (pow_lt_pow_left₀ (by exact_mod_cast hij) (by positivity) (by decide)))
  have grows (k : ℕ) : (k : ℝ) ≤ t k := by
    rw [hT]
    have h0 := 𝒳                   ((k : ℝ) ^ 2)
    have h1 := 𝒳                   (𝒞        ((k : ℝ) ^ 2))
    nlinarith only [h0, h1, sq_nonneg ((k : ℝ) - 1/2)]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (t 4)] with x hx
  have hex : ∃ j : ℕ, x ≤ t j := by
    obtain ⟨j, hj⟩ := exists_nat_gt x
    exact ⟨j, hj.le.trans (grows j)⟩
  let j := 𝔒        hex
  have hj : x ≤ t j := 𝔎             hex
  have hj4 : 4 < j := by
    by_contra! h
    exact (not_le_of_gt hx) (hj.trans (monoT.monotone h))
  let k := j - 1
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hkj : k < j := by dsimp [k]; omega
  have hkjs : k + 1 = j := by dsimp [k]; omega
  refine ⟨k, by omega, lt_of_not_ge (𝔏            hex hkj), hkjs.symm ▸ hj, ?_⟩
  let N := ⌊t k⌋₊
  have htk : 0 < t k := by rw [hT]; positivity
  have hfloor : t k < ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast 𝓆                    (a := t k)
  have hlog : 𝒞        ((k : ℝ) ^ 2) ≤ 𝒜        ((N + 1 : ℕ) : ℝ) := by
    have hle := 𝒩               htk hfloor.le
    simpa only [hT k, 𝒽           ] using hle
  have hbound := 𝒴.mp               (hlog.trans (log_le_exp_prime_reciprocal_sum N))
  have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hm : 0 ≤ (k : ℝ) * ((k : ℝ) - 4) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hk4')
  dsimp only
  constructor <;> nlinarith only [hbound, hm]
end OMA.TaoH2H1
end H2R1H1Section

section H2R1H2Section
/- Use the current and preceding prime intervals to bound the reciprocal mass below.
Prime counts come from Chebyshev bounds and Abel summation, and the products
of distinct primes are counted by a finite subset recurrence. -/

-- Step Erdos442.erdos_442.variants.tao.R1.H2.R1.H2: hypothesis H2 of reduction Erdos442.erdos_442.variants.tao.R1.H2.R1
-- Credit: @dk8827
-- H2 := ∀ (t : ℕ → ℝ) (A : Set ℕ),     (∀ k, t k = Real.exp (Real.exp ((k : ℝ) ^ 2))) →     (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧       t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧       (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧       (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →     ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,       ∀ k : ℕ, 1 ≤ k → t k < x → x ≤ t (k + 1) →         let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset         let a := ∑ p ∈ Nat.primesLE ⌊t k⌋₊, (1 : ℝ) / p         let Q := (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))         let q := ∑ p ∈ Q, (1 : ℝ) / p         δ * (1 + q) * (a ^ k / (k.factorial : ℝ)) ≤ ∑ n ∈ S, (1 : ℝ) / n

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.TaoMass
open OMA.TaoH2H1



lemma abel_reciprocal (c : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2) volume a b ∧
    ∑ n ∈ 𝓩          ⌊a⌋₊ ⌊b⌋₊, c n / (n : ℝ) =
      (∑ n ∈ 𝒲          0 ⌊b⌋₊, c n) / b - (∑ n ∈ 𝒲          0 ⌊a⌋₊, c n) / a +
        ∫ t in a..b, (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2 := by
  let f (t : ℝ) := t⁻¹
  have hne (t : ℝ) (ht : t ∈ Set.Icc a b) : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt f (-(t ^ 2)⁻¹) t :=
    hasDerivAt_inv (hne t ht)
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := by
    have h : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc a b) := by fun_prop
    exact h.inv₀ (fun t ht => pow_ne_zero _ (hne t ht))
  have hg : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc a b) := hc.integrableOn_Icc
  have hfd : IntegrableOn (deriv f) (Set.Icc a b) :=
    (hc.neg.congr (fun t ht => (hd t ht).deriv)).integrableOn_Icc
  have hi : IntervalIntegrable (fun t : ℝ => (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have he : (fun t : ℝ => (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2) =
        fun t : ℝ => (t ^ 2)⁻¹ * (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) := by
      funext t
      rw [div_eq_mul_inv, mul_comm]
    rw [he]
    exact integrableOn_mul_sum_Icc c ha.le hg
  refine ⟨hi, ?_⟩
  have hf := sum_mul_eq_sub_sub_integral_mul c (f := f) ha.le hab
    (fun t ht => (hd t ht).differentiableAt) hfd
  rw [← intervalIntegral.integral_of_le hab] at hf
  have hint :
      (∫ t in a..b, deriv f t * ∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) =
        -(∫ t in a..b, (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv f t * (∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) = -((∑ n ∈ 𝒲          0 ⌊t⌋₊, c n) / t ^ 2)
    rw [(hd t ht).deriv, neg_mul, div_eq_mul_inv, mul_comm ((t ^ 2)⁻¹)]
  rw [hint] at hf
  simpa only [f, div_eq_mul_inv, mul_comm, sub_neg_eq_add] using hf

lemma prime_reciprocal_abel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (𝒹                 ⌊t⌋₊ : ℝ) / t ^ 2) volume a b ∧
    ∑ p ∈ (𝓩          ⌊a⌋₊ ⌊b⌋₊).filter 𝓸        , (1 : ℝ) / p =
      (𝒹                 ⌊b⌋₊ : ℝ) / b - (𝒹                 ⌊a⌋₊ : ℝ) / a +
        ∫ t in a..b, (𝒹                 ⌊t⌋₊ : ℝ) / t ^ 2 := by
  classical
  let c (n : ℕ) : ℝ := if n.Prime then 1 else 0
  have hc (N : ℕ) : (∑ p ∈ 𝒲          0 N, c p) = (𝒹                 N : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    simp only [c, ← 𝓘                , 𝓮               , nsmul_eq_mul, mul_one,
      ← Nat.range_succ_eq_Icc_zero, 𝒥           , Nat.primesBelow]
  obtain ⟨hint, heq⟩ := abel_reciprocal c ha hab
  refine ⟨?_, ?_⟩
  · simpa only [hc] using hint
  simp only [hc] at heq
  rw [← heq, 𝓘                ]
  apply 𝒰                rfl
  intro p hp
  by_cases h : p.Prime <;> simp [h, c]

lemma eventual_chebyshev_pair :
    ∃ y : ℝ, 1 < y ∧ ∀ t ≥ y,
      𝒜        2 / 2 * t / 𝒜        t ≤ (𝒹                 ⌊t⌋₊ : ℝ) ∧
        (𝒹                 ⌊t⌋₊ : ℝ) ≤ (𝒜        4 + 1) * t / 𝒜        t := by
  have hl2 : 0 < 𝒜        2 := 𝒱            (by norm_num)
  have hl : ∀ᶠ t : ℝ in atTop,
      𝒜        2 / 2 * t / 𝒜        t ≤ (𝒹                 ⌊t⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop (8 : ℝ), 𝕃.bound                          
      (show 0 < 𝒜        2 / 4 by positivity)] with t ht h
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hlog := 𝒱            ht1
    change ‖𝒜        t‖ ≤ (𝒜        2 / 4) * ‖t‖ at h
    rw [𝓼                   hlog.le, 𝓼                   ht0.le] at h
    have hcomp := 𝒩               (show 0 < t + 2 by positivity) (show t + 2 ≤ 2 * t by linarith)
    rw [𝓒            (by norm_num) ht0.ne'] at hcomp
    apply le_trans ?_ (Chebyshev.pi_ge' ht1)
    apply div_le_div_of_nonneg_right _ hlog.le
    have he := mul_le_mul_of_nonneg_right ht hl2.le
    nlinarith only [h, hcomp, he]
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (hl.and (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)))
  exact ⟨max a 2, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right a 2),
    fun t ht => ha t ((le_max_left a 2).trans ht)⟩

theorem prime_reciprocal_interval_bounds :
    ∃ y : ℝ, 1 < y ∧ ∀ a b : ℝ, y ≤ a → a ≤ b →
      let w := ∑ p ∈ (𝓩          ⌊a⌋₊ ⌊b⌋₊).filter 𝓸        , (1 : ℝ) / p
      let z := 𝒜        (𝒜        b) - 𝒜        (𝒜        a)
      𝒜        2 / 2 * z - (𝒜        4 + 1) / 𝒜        a ≤ w ∧
        w ≤ (𝒜        4 + 1) * z + (𝒜        4 + 1) / 𝒜        a := by
  obtain ⟨y, hy, hY⟩ := eventual_chebyshev_pair
  refine ⟨y, hy, ?_⟩
  intro a b ha hab
  have ha1 : 1 < a := hy.trans_le ha
  have hb1 : 1 < b := ha1.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb0 : 0 < b := ha0.trans_le hab
  let c := 𝒜        2 / 2
  let C := 𝒜        4 + 1
  have hc0 : 0 < c := by dsimp [c]; exact div_pos (𝒱            (by norm_num)) (by norm_num)
  have hC0 : 0 < C := by dsimp [C]; linarith [𝒱            (show (1 : ℝ) < 4 by norm_num)]
  let T (t : ℝ) := (𝒹                 ⌊t⌋₊ : ℝ)
  let g (t : ℝ) := t⁻¹ / 𝒜        t
  obtain ⟨hi, heq⟩ := prime_reciprocal_abel ha0 hab
  have h1 (t : ℝ) (ht : t ∈ Set.Icc a b) : 1 < t := ha1.trans_le ht.1
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ContinuousOn.div
    · exact continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans (h1 t ht)).ne')
    · apply 𝕆.mono                    
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans (h1 t ht)).ne'
    · exact fun t ht => (𝒱            (h1 t ht)).ne'
  have hgi : IntervalIntegrable g volume a b := by
    apply hg.intervalIntegrable_of_Icc hab
  have hfac (d t : ℝ) (ht : 1 < t) : d * g t = (d * t / 𝒜        t) / t ^ 2 := by
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog := 𝒱            ht
    dsimp [g]
    field_simp
  have hIntL : c * (∫ t in a..b, g t) ≤ ∫ t in a..b, T t / t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hgi.const_mul c) hi
    intro t ht
    rw [hfac c t (h1 t ht)]
    exact div_le_div_of_nonneg_right (hY t (ha.trans ht.1)).1 (sq_nonneg _)
  have hIntU : (∫ t in a..b, T t / t ^ 2) ≤ C * ∫ t in a..b, g t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hi (hgi.const_mul C)
    intro t ht
    rw [hfac C t (h1 t ht)]
    exact div_le_div_of_nonneg_right (hY t (ha.trans ht.1)).2 (sq_nonneg _)
  have hgi_eq : (∫ t in a..b, g t) = 𝒜        (𝒜        b) - 𝒜        (𝒜        a) :=
    integral_inv_div_log ha1 hb1
  rw [hgi_eq] at hIntL hIntU
  have hTA : T a / a ≤ C / 𝒜        a := by
    apply (div_le_iff₀ ha0).mpr
    rw [div_mul_eq_mul_div]
    exact (hY a ha).2
  have hTB : T b / b ≤ C / 𝒜        a := by
    calc
      _ ≤ C / 𝒜        b := by
        apply (div_le_iff₀ hb0).mpr
        rw [div_mul_eq_mul_div]
        exact (hY b (ha.trans hab)).2
      _ ≤ _ := div_le_div_of_nonneg_left hC0.le (𝒱            ha1) (𝒩               ha0 hab)
  have hTA0 : 0 ≤ T a / a := by dsimp [T]; positivity
  have hTB0 : 0 ≤ T b / b := by dsimp [T]; positivity
  change _ ≤ _ ∧ _ ≤ _
  rw [heq]
  constructor
  · change c * (𝒜        (𝒜        b) - 𝒜        (𝒜        a)) - C / 𝒜        a ≤ _
    linarith only [hIntL, hTA, hTB0]
  · change _ ≤ C * (𝒜        (𝒜        b) - 𝒜        (𝒜        a)) + C / 𝒜        a
    linarith only [hIntU, hTB, hTA0]

noncomputable def primeMass (x : ℝ) : ℝ := ∑ p ∈ 𝒥            ⌊x⌋₊, (1 : ℝ) / p

lemma prime_mass_sub_eq {a b : ℝ} (hab : a ≤ b) :
    primeMass b - primeMass a =
      ∑ p ∈ (𝓩          ⌊a⌋₊ ⌊b⌋₊).filter 𝓸        , (1 : ℝ) / p := by
  classical
  have hsub : 𝒥            ⌊a⌋₊ ⊆ 𝒥            ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hle, hpp⟩ := 𝒶.mp                hp
    exact 𝒶.mpr                ⟨hle.trans (Nat.floor_le_floor hab), hpp⟩
  have he : 𝒥            ⌊b⌋₊ \ 𝒥            ⌊a⌋₊ =
      (𝓩          ⌊a⌋₊ ⌊b⌋₊).filter 𝓸         := by
    ext p
    simp only [𝓂               , 𝒦                , 𝔈             , 𝒶               ]
    by_cases h : p.Prime <;> simp [h, not_le, and_comm]
  rw [← he, primeMass, primeMass]
  exact (eq_sub_iff_add_eq.mpr (𝓿                hsub)).symm

lemma prime_mass_mono : Monotone primeMass := by
  intro a b hab
  have h := prime_mass_sub_eq hab
  exact sub_nonneg.mp (h ▸ 𝒪                 (fun _ _ => by positivity))

lemma prime_mass_nonneg (x : ℝ) : 0 ≤ primeMass x := 𝒪                 (fun _ _ => by positivity)

lemma prime_mass_between {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (𝒥            ⌊b⌋₊).filter (fun p : ℕ => a < (p : ℝ)), (1 : ℝ) / p) =
      primeMass b - primeMass a := by
  classical
  rw [prime_mass_sub_eq hab]
  congr 1
  ext p
  simp only [𝒦                , 𝔈             , 𝒶               ]
  by_cases h : p.Prime
  · have hp : ⌊a⌋₊ < p ↔ a < (p : ℝ) :=
      lt_iff_lt_of_le_iff_le (𝓏                 h.ne_zero)
    tauto
  · tauto

theorem prime_mass_log_log_comparison :
    ∃ y : ℝ, 𝒞        1 ≤ y ∧ ∀ a b : ℝ, y ≤ a → a ≤ b →
      let z := 𝒜        (𝒜        b) - 𝒜        (𝒜        a)
      𝒜        2 / 2 * z - (𝒜        4 + 1) ≤ primeMass b - primeMass a ∧
        primeMass b - primeMass a ≤ (𝒜        4 + 1) * z + (𝒜        4 + 1) := by
  obtain ⟨y, hy, h⟩ := prime_reciprocal_interval_bounds
  refine ⟨max y (𝒞        1), le_max_right _ _, ?_⟩
  intro a b ha hab
  have hya := (le_max_left y (𝒞        1)).trans ha
  have hloga : 1 ≤ 𝒜        a := by
    have hle : 𝒞        1 ≤ a := (le_max_right y (𝒞        1)).trans ha
    simpa only [𝒽           ] using 𝒩               (𝒯            _) hle
  have hC : 0 ≤ 𝒜        4 + 1 := by linarith [𝒱            (show (1 : ℝ) < 4 by norm_num)]
  have hA : (𝒜        4 + 1) / 𝒜        a ≤ 𝒜        4 + 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 𝒜        a)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hloga hC
  rw [prime_mass_sub_eq hab]
  have hh := h a b hya hab
  exact ⟨(sub_le_sub_left hA _).trans hh.1, hh.2.trans (add_le_add_right hA _)⟩


lemma weighted_subsets_recurrence {α : Type} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ a ∈ T, w a) =
      ∑ T ∈ S.powersetCard k, (∏ a ∈ T, w a) * (∑ a ∈ S \ T, w a) := by
  classical
  let I := (S.powersetCard k).sigma (fun T => S \ T)
  let J := (S.powersetCard (k + 1)).sigma (fun T => T)
  let i (p : Σ _ : Finset α, α) : Σ _ : Finset α, α := ⟨insert p.2 p.1, p.2⟩
  let j (p : Σ _ : Finset α, α) : Σ _ : Finset α, α := ⟨p.1.erase p.2, p.2⟩
  have hi (p : Σ _ : Finset α, α) (hp : p ∈ I) : i p ∈ J := by
    obtain ⟨hP, hp⟩ := 𝒿.mp                hp
    obtain ⟨hsub, hc⟩ := 𝒢.mp                       hP
    obtain ⟨hpS, hpP⟩ := 𝓂.mp                hp
    refine 𝒿.mpr                ⟨𝒢.mpr                       ⟨?_, ?_⟩, 𝓠                      _ _⟩
    · exact 𝔯.mpr                        ⟨hpS, hsub⟩
    · rw [𝔵                            hpP, hc]
  have hj (p : Σ _ : Finset α, α) (hp : p ∈ J) : j p ∈ I := by
    obtain ⟨hP, hp⟩ := 𝒿.mp                hp
    obtain ⟨hsub, hc⟩ := 𝒢.mp                       hP
    refine 𝒿.mpr                ⟨𝒢.mpr                       ⟨(𝔲                   _ _).trans hsub, ?_⟩,
      𝓂.mpr                ⟨hsub hp, 𝔦                   _ _⟩⟩
    rw [𝔷                        hp, hc, 𝔃                 ]
  have hi' (p : Σ _ : Finset α, α) (hp : p ∈ I) : j (i p) = p := by
    have hnot := (𝓂.mp                (𝒿.mp                hp).2).2
    cases p with
    | mk T a =>
      change (⟨(insert a T).erase a, a⟩ : Σ _ : Finset α, α) = ⟨T, a⟩
      rw [𝓉                   hnot]
  have hj' (p : Σ _ : Finset α, α) (hp : p ∈ J) : i (j p) = p := by
    have hmem := (𝒿.mp                hp).2
    cases p with
    | mk T a =>
      change (⟨insert a (T.erase a), a⟩ : Σ _ : Finset α, α) = ⟨T, a⟩
      rw [𝔰                   hmem]
  symm
  calc
    _ = ∑ p ∈ I, (∏ a ∈ p.1, w a) * w p.2 := by
      simp only [I, 𝓾               ]
      apply 𝒰                rfl
      intro T hT
      rw [𝒷             ]
    _ = ∑ p ∈ J, ∏ a ∈ p.1, w a := by
      refine 𝔔                i j hi hj hi' hj' ?_
      intro p hp
      have hn := (𝓂.mp                (𝒿.mp                hp).2).2
      change _ = ∏ a ∈ insert p.2 p.1, w a
      rw [𝓪                  hn, mul_comm]
    _ = _ := by
      simp only [J, 𝓾               , 𝒷             ]
      apply 𝒰                rfl
      intro T hT
      rw [𝓮               , nsmul_eq_mul, (𝒢.mp                       hT).2]

theorem weighted_subsets_factorial_lower {α : Type} [DecidableEq α] (w : α → ℝ)
    (S : Finset α) (k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ M)
    (hL : 0 ≤ (∑ a ∈ S, w a) - (k : ℝ) * M) :
    ((∑ a ∈ S, w a) - (k : ℝ) * M) ^ k ≤
      (k.factorial : ℝ) * (∑ T ∈ S.powersetCard k, ∏ a ∈ T, w a) := by
  let r := (∑ a ∈ S, w a) - (k : ℝ) * M
  have hstep : ∀ j ≤ k, r ^ j ≤ (j.factorial : ℝ) * (∑ T ∈ S.powersetCard j, ∏ a ∈ T, w a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hrec := weighted_subsets_recurrence S w j
      rw [pow_succ, 𝓗                 , 𝓎           ]
      calc
        _ ≤ ((j.factorial : ℝ) * (∑ T ∈ S.powersetCard j, ∏ a ∈ T, w a)) * r :=
          mul_le_mul_of_nonneg_right (ih (𝔅                 hj)) hL
        _ = (j.factorial : ℝ) * (∑ T ∈ S.powersetCard j, (∏ a ∈ T, w a) * r) := by
          rw [mul_assoc, 𝓓             ]
        _ ≤ (j.factorial : ℝ) * (∑ T ∈ S.powersetCard j,
            (∏ a ∈ T, w a) * ∑ a ∈ S \ T, w a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply 𝒸                
          intro T hT
          obtain ⟨hsub, hc⟩ := 𝒢.mp                       hT
          apply mul_le_mul_of_nonneg_left _ (𝔣                  (fun a ha => (hW a (hsub ha)).1))
          have hSum : (∑ a ∈ T, w a) ≤ (j : ℝ) * M := by
            calc
              _ ≤ ∑ a ∈ T, M := 𝒸                 (fun a ha => (hW a (hsub ha)).2)
              _ = _ := by rw [𝓮               , nsmul_eq_mul, hc]
          have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (𝔅                 hj)
          have hM' := mul_le_mul_of_nonneg_right hjk hM
          have hsplit := 𝓿                hsub (f := w)
          dsimp [r]
          linarith only [hSum, hM', hsplit]
        _ = _ := by rw [← hrec]; ring
  exact hstep k le_rfl


noncomputable def doubleExp (x : ℝ) : ℝ := 𝒞        (𝒞        x)

lemma doubleExp_pos (x : ℝ) : 0 < doubleExp x := 𝒯            _

lemma doubleExp_mono : StrictMono doubleExp := 𝓊.comp                   𝓊                  

lemma log_log_doubleExp (x : ℝ) : 𝒜        (𝒜        (doubleExp x)) = x := by
  simp [doubleExp]

lemma le_doubleExp (x : ℝ) : x ≤ doubleExp x := by
  have h1 := 𝒳                   x
  have h2 := 𝒳                   (𝒞        x)
  dsimp [doubleExp]
  linarith

lemma doubleExp_to_pow_le (k : ℕ) :
    doubleExp ((k : ℝ) ^ 2 - k) ^ k ≤ doubleExp ((k : ℝ) ^ 2) := by
  rw [doubleExp, doubleExp, ← 𝓲               ]
  apply 𝒴.mpr              
  rw [𝔊           , ← mul_div_assoc]
  have hk : (k : ℝ) ≤ 𝒞        (k : ℝ) := by linarith [𝒳                   (k : ℝ)]
  apply (div_le_iff₀ (𝒯            _)).mpr
  exact mul_le_mul_of_nonneg_right hk (𝒯            _).le |>.trans_eq (mul_comm _ _)

lemma doubleExp_shift_sq (x : ℝ) : doubleExp (x - 1) ^ 2 ≤ doubleExp x := by
  rw [doubleExp, doubleExp, ← 𝓲               ]
  apply 𝒴.mpr              
  rw [Nat.cast_ofNat, 𝔊           , ← mul_div_assoc]
  apply (div_le_iff₀ (𝒯            _)).mpr
  have h : (2 : ℝ) ≤ 𝒞        1 := by linarith [𝒳                   (1 : ℝ)]
  exact (mul_le_mul_of_nonneg_right h (𝒯            _).le).trans_eq (mul_comm _ _)

lemma exp_neg_four_mul_le_degree_ratio {a r B : ℝ} {k j : ℕ}
    (hB : 0 ≤ B) (hk : 0 < k) (hj : j ≤ k)
    (ha : (k : ℝ) ^ 2 / 2 ≤ a) (hr : a - B * k ≤ r) (hbig : 4 * B ≤ (k : ℝ)) :
    𝒞        (-4 * B) * a ^ j ≤ r ^ j := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha0 : 0 < a := (by positivity : 0 < (k : ℝ) ^ 2 / 2).trans_le ha
  let d := B * (k : ℝ) / a
  have hd0 : 0 ≤ d := div_nonneg (mul_nonneg hB hk0.le) ha0.le
  have hd2 : d ≤ 1 / 2 := by
    apply (div_le_iff₀ ha0).mpr
    have hmul := mul_le_mul_of_nonneg_right hbig hk0.le
    nlinarith only [hmul, ha]
  have hdk : d * (k : ℝ) ≤ 2 * B := by
    dsimp [d]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ ha0).mpr
    have hmul := mul_le_mul_of_nonneg_left ha hB
    nlinarith only [hmul]
  have he : 𝒞        (-2 * d) ≤ 1 - d := by
    have hden : 0 < 1 - d := by linarith
    have hlog := 𝓃                          (inv_pos.mpr hden)
    rw [𝕂           ] at hlog
    have hq : (1 - d)⁻¹ - 1 ≤ 2 * d := by
      have hq' : (1 - d)⁻¹ - 1 = d / (1 - d) := by field_simp; ring
      rw [hq']
      apply (div_le_iff₀ hden).mpr
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - d) by linarith) hd0
      nlinarith only [hmul]
    rw [← 𝓈            hden]
    exact 𝒴.mpr               (by linarith only [hlog, hq])
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hdj := (mul_le_mul_of_nonneg_left hj' hd0).trans hdk
  have hbase : a * 𝒞        (-2 * d) ≤ r := by
    calc
      _ ≤ a * (1 - d) := mul_le_mul_of_nonneg_left he ha0.le
      _ = a - B * k := by dsimp [d]; field_simp
      _ ≤ _ := hr
  calc
    _ ≤ 𝒞        ((j : ℝ) * (-2 * d)) * a ^ j :=
      mul_le_mul_of_nonneg_right (𝒴.mpr               (by nlinarith only [hdj])) (by positivity)
    _ = (a * 𝒞        (-2 * d)) ^ j := by rw [mul_pow, 𝓲               , mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _


lemma squarefree_product_of_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine 𝔜                                            (fun p hp q hq hne => ?_)
    (fun p hp => (hs p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

lemma tao_mass_from_prime_products (t : ℕ → ℝ) (A : Set ℕ)
    (hA : ∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) {u v x : ℝ} (hu : u ≤ t k)
    (hcut : u ^ k * v ≤ t (k + 1)) (hx : u ^ k * v ≤ x) :
    let P := 𝒥            ⌊u⌋₊
    let Q := (𝒥            ⌊v⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
    let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
    (∑ T ∈ P.powersetCard k, ∏ p ∈ T, (1 : ℝ) / p) * (∑ p ∈ Q, (1 : ℝ) / p) ≤
      ∑ n ∈ S, (1 : ℝ) / n := by
  classical
  dsimp
  let P := 𝒥            ⌊u⌋₊
  let Q := (𝒥            ⌊v⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
  let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
  let F := P.powersetCard k ×ˢ Q
  let f (w : Finset ℕ × ℕ) := (∏ p ∈ w.1, p) * w.2
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ u := by
    obtain ⟨hle, hpr⟩ := 𝒶.mp                hp
    exact ⟨hpr, (𝓏                 hpr.ne_zero).mp hle⟩
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ t k < (p : ℝ) ∧ (p : ℝ) ≤ v := by
    obtain ⟨hP', hgt⟩ := 𝒦.mp                 hp
    obtain ⟨hle, hpr⟩ := 𝒶.mp                hP'
    exact ⟨hpr, hgt, (𝓏                 hpr.ne_zero).mp hle⟩
  have hnot (w : Finset ℕ × ℕ) (hw : w ∈ F) : w.2 ∉ w.1 := by
    intro h
    exact (not_lt_of_ge ((hP _ ((𝒢.mp                       (𝒵.mp                  hw).1).1 h)).2.trans hu))
      (hQ _ (𝒵.mp                  hw).2).2.1
  have hpr (w : Finset ℕ × ℕ) (hw : w ∈ F) (p : ℕ) (hp : p ∈ insert w.2 w.1) :
      p.Prime := by
    rcases 𝓙.mp                 hp with he | h
    · rw [he]
      exact (hQ _ (𝒵.mp                  hw).2).1
    · exact (hP _ ((𝒢.mp                       (𝒵.mp                  hw).1).1 h)).1
  have hProd (w : Finset ℕ × ℕ) (hw : w ∈ F) : (∏ p ∈ insert w.2 w.1, p) = f w := by
    rw [𝓪                  (hnot w hw)]
    exact mul_comm _ _
  have hfactor (w : Finset ℕ × ℕ) (hw : w ∈ F) : (f w).primeFactors = insert w.2 w.1 := by
    rw [← hProd w hw]
    exact Nat.primeFactors_prod (hpr w hw)
  have hsf (w : Finset ℕ × ℕ) (hw : w ∈ F) : Squarefree (f w) := by
    rw [← hProd w hw]
    exact squarefree_product_of_primes _ (hpr w hw)
  have hi : 𝓷         f (↑F : Set (Finset ℕ × ℕ)) := by
    intro w hw z hz h
    have he : insert w.2 w.1 = insert z.2 z.1 := by
      rw [← hfactor w hw, ← hfactor z hz, h]
    have hp : w.2 = z.2 := by
      rcases 𝓙.mp                 (he ▸ 𝓠                      w.2 w.1) with heq | heq
      · exact heq
      · have hle := (hP _ ((𝒢.mp                       (𝒵.mp                  hz).1).1 heq)).2
        exact (not_lt_of_ge (hle.trans hu) (hQ _ (𝒵.mp                  hw).2).2.1).elim
    have hT : w.1 = z.1 := by
      have hErase := congrArg (fun T : Finset ℕ => T.erase w.2) he
      rw [𝓉                   (hnot w hw), hp, 𝓉                   (hnot z hz)] at hErase
      exact hErase
    exact Prod.ext hT hp
  have hsubset : F.image f ⊆ S := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := 𝓜.mp                hn
    obtain ⟨hF, hq⟩ := 𝒵.mp                  hw
    obtain ⟨hsub, hcard⟩ := 𝒢.mp                       hF
    obtain ⟨hp, hp_lo, hp_hi⟩ := hQ _ hq
    have hm : 0 < ∏ p ∈ w.1, p := 𝔢               fun p hp => (hP p (hsub hp)).1.pos
    have hn0 := (hsf w hw).ne_zero
    have hLow : t k < (f w : ℝ) := by
      have hm1 : (1 : ℝ) ≤ ((∏ p ∈ w.1, p : ℕ) : ℝ) := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ (w.2 : ℝ))
      exact hp_lo.trans_le (by simpa only [f, 𝓎           , one_mul] using hmul)
    have hm_hi : ((∏ p ∈ w.1, p : ℕ) : ℝ) ≤ u ^ k := by
      rw [𝓶            ]
      calc
        _ ≤ ∏ _ ∈ w.1, u := 𝓺                   (fun _ _ => by positivity)
          (fun p hp => (hP p (hsub hp)).2)
        _ = _ := by simp [hcard]
    have hHi : (f w : ℝ) ≤ u ^ k * v := by
      dsimp [f]
      rw [𝓎           ]
      exact mul_le_mul hm_hi hp_hi (by positivity)
        ((by positivity : 0 ≤ ((∏ p ∈ w.1, p : ℕ) : ℝ)).trans hm_hi)
    have hlarge : ((f w).primeFactors.filter (fun p : ℕ => t k < (p : ℝ))) = {w.2} := by
      rw [hfactor w hw]
      ext p
      simp only [𝒦                , 𝓙                , 𝔩                   ]
      constructor
      · rintro ⟨he | h, hgt⟩
        · exact he
        · exact (not_lt_of_ge ((hP p (hsub h)).2.trans hu) hgt).elim
      · intro he
        rw [he]
        exact ⟨Or.inl rfl, hp_lo⟩
    have hsmall : ((f w).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)) = w.1 := by
      rw [hfactor w hw]
      ext p
      simp only [𝒦                , 𝓙                ]
      constructor
      · rintro ⟨he | h, hle⟩
        · exact (not_lt_of_ge (he ▸ hle) hp_lo).elim
        · exact h
      · intro h
        exact ⟨Or.inr h, (hP p (hsub h)).2.trans hu⟩
    refine 𝓢.mpr                ⟨(hA _).mpr ⟨hsf w hw, k, hk, hLow, hHi.trans hcut, ?_, ?_⟩, ?_⟩
    · rw [hsmall, hcard]
    · simp [hlarge]
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, (𝓏                 hn0).mpr (hHi.trans hx)⟩
  have hweight (w : Finset ℕ × ℕ) :
      (∏ p ∈ w.1, (1 : ℝ) / p) * ((1 : ℝ) / w.2) = (1 : ℝ) / f w := by
    have he : (∏ p ∈ w.1, (1 : ℝ) / p) = 1 / ((∏ p ∈ w.1, p : ℕ) : ℝ) := by
      simp only [one_div, 𝓴                      ]
      rw [𝓶            ]
    rw [he, one_div_mul_one_div]
    simp only [f, 𝓎           ]
  change _ ≤ ∑ n ∈ S, (1 : ℝ) / n
  calc
    _ = ∑ w ∈ F, (1 : ℝ) / f w := by
      rw [𝓔                 , 𝓓             ]
      apply 𝒰                rfl
      intro T hT
      rw [𝒷             ]
      apply 𝒰                rfl
      intro p hp
      exact hweight (T, p)
    _ = ∑ n ∈ F.image f, (1 : ℝ) / n := by
      symm
      exact 𝓛                (f := fun n : ℕ => (1 : ℝ) / n) (g := f) hi
    _ ≤ _ := 𝓥                                     hsubset (fun _ _ _ => by positivity)


lemma small_prime_subsets_lower {a B z : ℝ} {j k : ℕ}
    (hB : 0 ≤ B) (hk : 0 < k) (hj : j ≤ k)
    (ha : (k : ℝ) ^ 2 / 2 ≤ a) (hbig : 4 * B ≤ (k : ℝ))
    (hz : a - B * k ≤ primeMass z - (j : ℝ) / 2) :
    𝒞        (-4 * B) * (a ^ j / (j.factorial : ℝ)) ≤
      ∑ T ∈ (𝒥            ⌊z⌋₊).powersetCard j, ∏ p ∈ T, (1 : ℝ) / p := by
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hBK := mul_le_mul_of_nonneg_right hbig hk0
  have hr0 : 0 ≤ primeMass z - (j : ℝ) / 2 := by nlinarith only [ha, hz, hBK, sq_nonneg (k : ℝ)]
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hf).mpr
  rw [mul_comm (∑ T ∈ (𝒥            ⌊z⌋₊).powersetCard j, ∏ p ∈ T, (1 : ℝ) / p)]
  apply (exp_neg_four_mul_le_degree_ratio hB hk hj ha hz hbig).trans
  change (primeMass z - (j : ℝ) / 2) ^ j ≤ _
  rw [div_eq_mul_inv]
  apply weighted_subsets_factorial_lower (fun p : ℕ => (1 : ℝ) / p) _ _ (by norm_num)
  · intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    refine ⟨by positivity, ?_⟩
    rw [← one_div (2 : ℝ)]
    apply (div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  · simpa only [primeMass, div_eq_mul_inv] using hr0

lemma previous_factorial_term {a C : ℝ} {k : ℕ} (hk : 0 < k) (ha : 0 ≤ a) (hC : 0 < C)
    (h : a ≤ C * (k : ℝ) ^ 2) :
    (a ^ k / (k.factorial : ℝ)) / C ≤ (k : ℝ) * (a ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
  have hkstep : (k - 1) + 1 = k := 𝓫                  hk
  have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have hf := 𝓗                  (k - 1)
    rw [hkstep] at hf
    exact_mod_cast hf
  have hpow : a ^ k = a ^ (k - 1) * a := by
    nth_rw 1 [← hkstep]
    rw [pow_succ]
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf : 0 < ((k - 1).factorial : ℝ) := by exact_mod_cast (k - 1).factorial_pos
  have heq : a ^ k / (k.factorial : ℝ) =
      (a / (k : ℝ)) * (a ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
    rw [hpow, hfact]
    field_simp
  have ha' : a / (k : ℝ) ≤ C * (k : ℝ) := by
    apply (div_le_iff₀ hk0).mpr
    simpa only [pow_two, mul_assoc] using h
  apply (div_le_iff₀ hC).mpr
  rw [heq]
  calc
    _ ≤ (C * (k : ℝ)) * (a ^ (k - 1) / ((k - 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right ha' (by positivity)
    _ = _ := by ring

lemma combine_tao_mass_lower {M y q b c D : ℝ} (hb : 0 < b) (hc : 0 < c) (hD : 0 ≤ D)
    (hbase : b * y ≤ M) (hcurr : c * y * (q - D) ≤ M) :
    ((1 / c + (D + 1) / b)⁻¹) * (1 + q) * y ≤ M := by
  have htotal : 0 < 1 / c + (D + 1) / b :=
    add_pos (by positivity) (div_pos (by linarith) hb)
  have h1 : y ≤ M / b := (le_div_iff₀ hb).mpr (by linarith only [hbase])
  have h2 : y * (q - D) ≤ M / c := (le_div_iff₀ hc).mpr (by nlinarith only [hcurr])
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D + 1 by linarith)
  rw [mul_assoc, inv_mul_eq_div]
  apply (div_le_iff₀ htotal).mpr
  have heq : M * (1 / c + (D + 1) / b) = M / c + (D + 1) * (M / b) := by ring
  rw [heq]
  nlinarith only [h2, h3]
end OMA.TaoMass

open OMA.TaoMass
open OMA.TaoH2H1

theorem h2_h2 : OMA.Erdos442H2R1.H2 := by
  intro t A hT hA
  classical
  obtain ⟨Y, hY, hcomp⟩ := prime_mass_log_log_comparison
  let c := 𝒜        2 / 2
  let C := 𝒜        4 + 1
  let B := 4 * C + 1
  let U := primeMass Y + 2 * C + 1
  let η := 𝒞        (-4 * B)
  let b := η * c / U
  let D := 2 * C
  have hc : 0 < c := by dsimp [c]; exact div_pos (𝒱            (by norm_num)) (by norm_num)
  have hC : 0 < C := by dsimp [C]; linarith [𝒱            (show (1 : ℝ) < 4 by norm_num)]
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 < U := by dsimp [U]; linarith [prime_mass_nonneg Y]
  have hη : 0 < η := 𝒯            _
  have hb : 0 < b := div_pos (mul_pos hη hc) hU
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hY0 : 0 < Y := (𝒯            _).trans_le hY
  have hY1 : 1 < Y :=
    (show (1 : ℝ) < 𝒞        1 by
      have h : 𝒞        0 < 𝒞        1 := 𝓊                   zero_lt_one
      simpa only [𝓵            ] using h).trans_le hY
  have hlogY : 1 ≤ 𝒜        Y := by
    simpa only [𝒽           ] using 𝒩               (𝒯            _) hY
  have hlY : 0 ≤ 𝒜        (𝒜        Y) := 𝒾               hlogY
  have tCut (n : ℕ) : t n = doubleExp ((n : ℝ) ^ 2) := hT n
  have tPos (n : ℕ) : 0 < t n := tCut n ▸ doubleExp_pos _
  have tMono : StrictMono t := by
    intro i j h
    rw [tCut i, tCut j]
    exact doubleExp_mono (pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide))
  have tLog (n : ℕ) : 𝒜        (𝒜        (t n)) = (n : ℝ) ^ 2 := by rw [tCut, log_log_doubleExp]
  let s (n : ℕ) := doubleExp ((n : ℝ) ^ 2 - n)
  have sPos (n : ℕ) : 0 < s n := doubleExp_pos _
  have sLe (n : ℕ) : s n ≤ t n := by
    rw [tCut]
    exact doubleExp_mono.monotone (sub_le_self _ (by positivity))
  have sPow (n : ℕ) : s n ^ n ≤ t n := by rw [tCut]; exact doubleExp_to_pow_le n
  have sLog (n : ℕ) : 𝒜        (𝒜        (s n)) = (n : ℝ) ^ 2 - n := log_log_doubleExp _
  obtain ⟨K, hK⟩ := exists_nat_gt (Y + 4 * B + C / c + 10)
  refine ⟨(1 / η + (D + 1) / b)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (t K)] with x hx
  intro k hk hkx hxk
  have hkK : K ≤ k := by
    by_contra! h
    exact (not_le_of_gt hx) (hxk.trans (tMono.monotone (𝓰                 h)))
  have hkbig : Y + 4 * B + C / c + 10 < (k : ℝ) := hK.trans_le (𝓅.mpr           hkK)
  have hk0 : 0 < k := 𝓖                  𝓣               hk
  have hkr0 : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hkB : 4 * B ≤ (k : ℝ) := by linarith [div_nonneg hC.le hc.le]
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by linarith [div_nonneg hC.le hc.le]
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  let j := k - 1
  have hjk : j ≤ k := 𝔀          _ _
  have hjstep : j + 1 = k := 𝓫                  hk
  have hjr : (j : ℝ) = (k : ℝ) - 1 := by
    simpa only [𝔑           ] using (𝔐            (R := ℝ) hk)
  have hj1 : 1 ≤ j := by
    have h : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by linarith)
    dsimp [j]
    omega
  have hYj : Y ≤ (j : ℝ) := by
    rw [hjr]
    linarith [div_nonneg hC.le hc.le]
  have hYs (i : ℕ) (hi : j ≤ i) : Y ≤ s i := by
    have hir : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by rw [hjr] at hir; linarith
    have hprod := mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) by positivity) (sub_nonneg.mpr hi2)
    have hinum : (i : ℝ) ≤ (i : ℝ) ^ 2 - i := by nlinarith only [hprod]
    exact (hYj.trans (hir.trans hinum)).trans (le_doubleExp _)
  have hYtk : Y ≤ t k := (hYs k hjk).trans (sLe k)
  have hYtj : Y ≤ t j := (hYs j le_rfl).trans (sLe j)
  let a := primeMass (t k)
  let q := primeMass x - a
  let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
  let m := ∑ n ∈ S, (1 : ℝ) / n
  let y := a ^ k / (k.factorial : ℝ)
  have hm0 : 0 ≤ m := 𝒪                 (fun _ _ => by positivity)
  have haL : (k : ℝ) ^ 2 / 2 ≤ a := by
    have hfloor : t k < ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast 𝓆                    (a := t k)
    have hlog : 𝒞        ((k : ℝ) ^ 2) ≤ 𝒜        ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
      simpa only [hT k, 𝒽           ] using 𝒩               (tPos k) hfloor.le
    have he := 𝒴.mp               (hlog.trans (log_le_exp_prime_reciprocal_sum ⌊t k⌋₊))
    change (k : ℝ) ^ 2 ≤ 2 * a at he
    linarith
  have ha0 : 0 ≤ a := prime_mass_nonneg _
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have haU : a ≤ U * (k : ℝ) ^ 2 := by
    have he := (hcomp Y (t k) le_rfl hYtk).2
    rw [tLog k] at he
    change a - primeMass Y ≤ C * ((k : ℝ) ^ 2 - 𝒜        (𝒜        Y)) + C at he
    have hprod := mul_nonneg hC.le hlY
    have hcoef : 0 ≤ primeMass Y + C + 1 := by linarith [prime_mass_nonneg Y]
    have hscale := mul_le_mul_of_nonneg_left hk2 hcoef
    dsimp [U]
    nlinarith only [he, hprod, hscale]
  have hsubset (i : ℕ) (hi : j ≤ i) (hik : i ≤ k) :
      η * (a ^ i / (i.factorial : ℝ)) ≤
        ∑ T ∈ (𝒥            ⌊s i⌋₊).powersetCard i, ∏ p ∈ T, (1 : ℝ) / p := by
    have hle : s i ≤ t k := (sLe i).trans (tMono.monotone hik)
    have hs := (hcomp (s i) (t k) (hYs i hi) hle).2
    rw [tLog k, sLog i] at hs
    change a - primeMass (s i) ≤ C * ((k : ℝ) ^ 2 - ((i : ℝ) ^ 2 - i)) + C at hs
    have hir : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have hil : (k : ℝ) - 1 ≤ (i : ℝ) := hjr ▸ 𝓅.mpr           hi
    have hpw := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) - 1 by linarith) hil 2
    have hd : (k : ℝ) ^ 2 - ((i : ℝ) ^ 2 - i) ≤ 3 * k := by nlinarith only [hpw, hir]
    have hdc := mul_le_mul_of_nonneg_left hd hC.le
    have hCk := mul_le_mul_of_nonneg_left hkone hC.le
    have hbnd : a - B * k ≤ primeMass (s i) - (i : ℝ) / 2 := by
      dsimp [B]
      nlinarith only [hs, hdc, hCk, hir, hkr0]
    exact small_prime_subsets_lower hB.le hk0 hik haL hkB hbnd
  let v := doubleExp ((k : ℝ) ^ 2 - 1)
  have hvj : t j ≤ v := by
    rw [tCut j]
    apply doubleExp_mono.monotone
    rw [hjr]
    nlinarith only [hk10]
  have hvSq : v ^ 2 ≤ t k := by rw [tCut]; exact doubleExp_shift_sq _
  have hprev : c * (k : ℝ) ≤ primeMass v - primeMass (t j) := by
    have he := (hcomp (t j) v hYtj hvj).1
    rw [tLog j, log_log_doubleExp] at he
    change c * ((k : ℝ) ^ 2 - 1 - (j : ℝ) ^ 2) - C ≤ _ at he
    have hCk : C ≤ ((k : ℝ) - 2) * c := (div_le_iff₀ hc).mp (by linarith)
    rw [hjr] at he
    have heq : (k : ℝ) ^ 2 - 1 - ((k : ℝ) - 1) ^ 2 = 2 * k - 2 := by ring
    rw [heq] at he
    nlinarith only [he, hCk]
  have hcut_prev : s j ^ j * v ≤ t (j + 1) := by
    rw [hjstep]
    have hv0 : 0 ≤ v := (doubleExp_pos _).le
    exact (mul_le_mul_of_nonneg_right ((sPow j).trans hvj) hv0).trans
      (by simpa only [pow_two] using hvSq)
  have hprevProduct := tao_mass_from_prime_products t A hA j hj1 (sLe j) hcut_prev
    ((hjstep ▸ hcut_prev : s j ^ j * v ≤ t k).trans hkx.le)
  dsimp only at hprevProduct
  rw [prime_mass_between hvj] at hprevProduct
  have hbase : b * y ≤ m := by
    have hp := previous_factorial_term hk0 ha0 hU haU
    change y / U ≤ (k : ℝ) * (a ^ j / (j.factorial : ℝ)) at hp
    calc
      _ = (η * c) * (y / U) := by dsimp [b]; ring
      _ ≤ (η * c) * ((k : ℝ) * (a ^ j / (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (η * (a ^ j / (j.factorial : ℝ))) * (c * (k : ℝ)) := by ring
      _ ≤ (∑ T ∈ (𝒥            ⌊s j⌋₊).powersetCard j, ∏ p ∈ T, (1 : ℝ) / p) *
          (primeMass v - primeMass (t j)) := by
        exact mul_le_mul (hsubset j le_rfl hjk) hprev (by positivity)
          (𝒪                 (fun _ _ => by positivity))
      _ ≤ _ := hprevProduct
  have hcurr : η * y * (q - D) ≤ m := by
    by_cases hq : q ≤ D
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le hy0) (sub_nonpos.mpr hq)).trans hm0
    let ell := 𝒜        (𝒜        x)
    let u := doubleExp (ell - 1)
    have hx0 : 0 < x := hY0.trans_le (hYtk.trans hkx.le)
    have hx1 : 1 < x := hY1.trans_le (hYtk.trans hkx.le)
    have hxe : doubleExp ell = x := by
      dsimp [doubleExp, ell]
      rw [𝓈            (𝒱            hx1), 𝓈            hx0]
    have htu : t k ≤ u := by
      by_contra! h
      have hell : ell - 1 < (k : ℝ) ^ 2 := by
        apply doubleExp_mono.lt_iff_lt.mp
        rw [← tCut]
        exact h
      have hupper := (hcomp (t k) x hYtk hkx.le).2
      change q ≤ C * (ell - 𝒜        (𝒜        (t k))) + C at hupper
      rw [tLog] at hupper
      have hbnd := mul_le_mul_of_nonneg_left (show ell - (k : ℝ) ^ 2 ≤ 1 by linarith) hC.le
      exact hq (by dsimp [D]; linarith only [hupper, hbnd])
    have hux : u ≤ x := by
      rw [← hxe]
      exact doubleExp_mono.monotone (by linarith)
    have huSq : u ^ 2 ≤ x := hxe ▸ doubleExp_shift_sq ell
    have hu0 : 0 ≤ u := (doubleExp_pos _).le
    have huProd : s k ^ k * u ≤ x :=
      (mul_le_mul_of_nonneg_right ((sPow k).trans htu) hu0).trans
        (by simpa only [pow_two] using huSq)
    have hcurrProduct := tao_mass_from_prime_products t A hA k hk (sLe k)
      (huProd.trans hxk) huProd
    dsimp only at hcurrProduct
    rw [prime_mass_between htu] at hcurrProduct
    have hgap := (hcomp u x (hYtk.trans htu) hux).2
    have hlu : 𝒜        (𝒜        u) = ell - 1 := log_log_doubleExp _
    rw [hlu] at hgap
    have hgap' : q - D ≤ primeMass u - a := by
      change primeMass x - primeMass u ≤ C * (ell - (ell - 1)) + C at hgap
      dsimp [q, D]
      linarith only [hgap]
    calc
      _ ≤ (∑ T ∈ (𝒥            ⌊s k⌋₊).powersetCard k, ∏ p ∈ T, (1 : ℝ) / p) *
          (primeMass u - a) := by
        exact mul_le_mul (hsubset k hjk le_rfl) hgap' (sub_nonneg.mpr (le_of_not_ge hq))
          (𝒪                 (fun _ _ => by positivity))
      _ ≤ _ := hcurrProduct
  have hq : (∑ p ∈ (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ)), (1 : ℝ) / p) =
      q := prime_mass_between hkx.le
  dsimp only
  rw [hq]
  exact combine_tao_mass_lower hb hη hD hbase hcurr
end H2R1H2Section

section H1Section
/- Derive the logarithmic growth of Tao’s squarefree set from matched reciprocal-mass bounds.
The auxiliary lower estimate uses the same argument as the divisor-sum step. -/

-- Step Erdos442.erdos_442.variants.tao.R1.H1: hypothesis H1 of reduction Erdos442.erdos_442.variants.tao.R1
-- Credit: @dk8827
-- H1 := ∀ (t : ℕ → ℝ) (A : Set ℕ),     (∀ k, t k = Real.exp (Real.exp ((k : ℝ) ^ 2))) →     (∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧       t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧       (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧       (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) →     ∃ f : ℝ → ℝ, f =o[atTop] (1 : ℝ → ℝ) ∧       ∀ᶠ x : ℝ in atTop,         let L := Erdos442.Real.maxLogOne         ∑ n ∈ (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ), (1 : ℝ) / n =           Real.exp ((1 / 2 + f x) * √(L (L x)) * L (L (L x)))  /-- The separate divisor-mass estimate for the same explicit set. The divisor weight can be its value rather than Euler's totient. -/

open Filter MeasureTheory Asymptotics
open scoped BigOperators Topology

namespace OMA.TaoAsymptotic
open OMA.Erdos442H2R1 OMA.TaoH2H1 OMA.TaoMass



theorem tao_reciprocal_mass_lower (t : ℕ → ℝ) (A : Set ℕ)
    (hT : ∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2)))
    (hA : ∀ n, n ∈ A ↔ Squarefree n ∧ ∃ k : ℕ, 1 ≤ k ∧
      t k < (n : ℝ) ∧ (n : ℝ) ≤ t (k + 1) ∧
      (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ t k)).card ≤ k ∧
      (n.primeFactors.filter (fun p : ℕ => t k < (p : ℝ))).card ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ k : ℕ, 1 ≤ k → t k < x → x ≤ t (k + 1) →
        let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
        let a := ∑ p ∈ 𝒥            ⌊t k⌋₊, (1 : ℝ) / p
        let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
        let q := ∑ p ∈ Q, (1 : ℝ) / p
        δ * (1 + q) * (a ^ k / (k.factorial : ℝ)) ≤ ∑ n ∈ S, (1 : ℝ) / n := by
  classical
  obtain ⟨Y, hY, hcomp⟩ := prime_mass_log_log_comparison
  let c := 𝒜        2 / 2
  let C := 𝒜        4 + 1
  let B := 4 * C + 1
  let U := primeMass Y + 2 * C + 1
  let η := 𝒞        (-4 * B)
  let b := η * c / U
  let D := 2 * C
  have hc : 0 < c := by dsimp [c]; exact div_pos (𝒱            (by norm_num)) (by norm_num)
  have hC : 0 < C := by dsimp [C]; linarith [𝒱            (show (1 : ℝ) < 4 by norm_num)]
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 < U := by dsimp [U]; linarith [prime_mass_nonneg Y]
  have hη : 0 < η := 𝒯            _
  have hb : 0 < b := div_pos (mul_pos hη hc) hU
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hY0 : 0 < Y := (𝒯            _).trans_le hY
  have hY1 : 1 < Y :=
    (show (1 : ℝ) < 𝒞        1 by
      have h : 𝒞        0 < 𝒞        1 := 𝓊                   zero_lt_one
      simpa only [𝓵            ] using h).trans_le hY
  have hlogY : 1 ≤ 𝒜        Y := by
    simpa only [𝒽           ] using 𝒩               (𝒯            _) hY
  have hlY : 0 ≤ 𝒜        (𝒜        Y) := 𝒾               hlogY
  have tCut (n : ℕ) : t n = doubleExp ((n : ℝ) ^ 2) := hT n
  have tPos (n : ℕ) : 0 < t n := tCut n ▸ doubleExp_pos _
  have tMono : StrictMono t := by
    intro i j h
    rw [tCut i, tCut j]
    exact doubleExp_mono (pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide))
  have tLog (n : ℕ) : 𝒜        (𝒜        (t n)) = (n : ℝ) ^ 2 := by rw [tCut, log_log_doubleExp]
  let s (n : ℕ) := doubleExp ((n : ℝ) ^ 2 - n)
  have sPos (n : ℕ) : 0 < s n := doubleExp_pos _
  have sLe (n : ℕ) : s n ≤ t n := by
    rw [tCut]
    exact doubleExp_mono.monotone (sub_le_self _ (by positivity))
  have sPow (n : ℕ) : s n ^ n ≤ t n := by rw [tCut]; exact doubleExp_to_pow_le n
  have sLog (n : ℕ) : 𝒜        (𝒜        (s n)) = (n : ℝ) ^ 2 - n := log_log_doubleExp _
  obtain ⟨K, hK⟩ := exists_nat_gt (Y + 4 * B + C / c + 10)
  refine ⟨(1 / η + (D + 1) / b)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  filter_upwards [eventually_gt_atTop (t K)] with x hx
  intro k hk hkx hxk
  have hkK : K ≤ k := by
    by_contra! h
    exact (not_le_of_gt hx) (hxk.trans (tMono.monotone (𝓰                 h)))
  have hkbig : Y + 4 * B + C / c + 10 < (k : ℝ) := hK.trans_le (𝓅.mpr           hkK)
  have hk0 : 0 < k := 𝓖                  𝓣               hk
  have hkr0 : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hkB : 4 * B ≤ (k : ℝ) := by linarith [div_nonneg hC.le hc.le]
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by linarith [div_nonneg hC.le hc.le]
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  let j := k - 1
  have hjk : j ≤ k := 𝔀          _ _
  have hjstep : j + 1 = k := 𝓫                  hk
  have hjr : (j : ℝ) = (k : ℝ) - 1 := by
    simpa only [𝔑           ] using (𝔐            (R := ℝ) hk)
  have hj1 : 1 ≤ j := by
    have h : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by linarith)
    dsimp [j]
    omega
  have hYj : Y ≤ (j : ℝ) := by
    rw [hjr]
    linarith [div_nonneg hC.le hc.le]
  have hYs (i : ℕ) (hi : j ≤ i) : Y ≤ s i := by
    have hir : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by rw [hjr] at hir; linarith
    have hprod := mul_nonneg (show (0 : ℝ) ≤ (i : ℝ) by positivity) (sub_nonneg.mpr hi2)
    have hinum : (i : ℝ) ≤ (i : ℝ) ^ 2 - i := by nlinarith only [hprod]
    exact (hYj.trans (hir.trans hinum)).trans (le_doubleExp _)
  have hYtk : Y ≤ t k := (hYs k hjk).trans (sLe k)
  have hYtj : Y ≤ t j := (hYs j le_rfl).trans (sLe j)
  let a := primeMass (t k)
  let q := primeMass x - a
  let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
  let m := ∑ n ∈ S, (1 : ℝ) / n
  let y := a ^ k / (k.factorial : ℝ)
  have hm0 : 0 ≤ m := 𝒪                 (fun _ _ => by positivity)
  have haL : (k : ℝ) ^ 2 / 2 ≤ a := by
    have hfloor : t k < ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast 𝓆                    (a := t k)
    have hlog : 𝒞        ((k : ℝ) ^ 2) ≤ 𝒜        ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
      simpa only [hT k, 𝒽           ] using 𝒩               (tPos k) hfloor.le
    have he := 𝒴.mp               (hlog.trans (log_le_exp_prime_reciprocal_sum ⌊t k⌋₊))
    change (k : ℝ) ^ 2 ≤ 2 * a at he
    linarith
  have ha0 : 0 ≤ a := prime_mass_nonneg _
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have haU : a ≤ U * (k : ℝ) ^ 2 := by
    have he := (hcomp Y (t k) le_rfl hYtk).2
    rw [tLog k] at he
    change a - primeMass Y ≤ C * ((k : ℝ) ^ 2 - 𝒜        (𝒜        Y)) + C at he
    have hprod := mul_nonneg hC.le hlY
    have hcoef : 0 ≤ primeMass Y + C + 1 := by linarith [prime_mass_nonneg Y]
    have hscale := mul_le_mul_of_nonneg_left hk2 hcoef
    dsimp [U]
    nlinarith only [he, hprod, hscale]
  have hsubset (i : ℕ) (hi : j ≤ i) (hik : i ≤ k) :
      η * (a ^ i / (i.factorial : ℝ)) ≤
        ∑ T ∈ (𝒥            ⌊s i⌋₊).powersetCard i, ∏ p ∈ T, (1 : ℝ) / p := by
    have hle : s i ≤ t k := (sLe i).trans (tMono.monotone hik)
    have hs := (hcomp (s i) (t k) (hYs i hi) hle).2
    rw [tLog k, sLog i] at hs
    change a - primeMass (s i) ≤ C * ((k : ℝ) ^ 2 - ((i : ℝ) ^ 2 - i)) + C at hs
    have hir : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have hil : (k : ℝ) - 1 ≤ (i : ℝ) := hjr ▸ 𝓅.mpr           hi
    have hpw := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) - 1 by linarith) hil 2
    have hd : (k : ℝ) ^ 2 - ((i : ℝ) ^ 2 - i) ≤ 3 * k := by nlinarith only [hpw, hir]
    have hdc := mul_le_mul_of_nonneg_left hd hC.le
    have hCk := mul_le_mul_of_nonneg_left hkone hC.le
    have hbnd : a - B * k ≤ primeMass (s i) - (i : ℝ) / 2 := by
      dsimp [B]
      nlinarith only [hs, hdc, hCk, hir, hkr0]
    exact small_prime_subsets_lower hB.le hk0 hik haL hkB hbnd
  let v := doubleExp ((k : ℝ) ^ 2 - 1)
  have hvj : t j ≤ v := by
    rw [tCut j]
    apply doubleExp_mono.monotone
    rw [hjr]
    nlinarith only [hk10]
  have hvSq : v ^ 2 ≤ t k := by rw [tCut]; exact doubleExp_shift_sq _
  have hprev : c * (k : ℝ) ≤ primeMass v - primeMass (t j) := by
    have he := (hcomp (t j) v hYtj hvj).1
    rw [tLog j, log_log_doubleExp] at he
    change c * ((k : ℝ) ^ 2 - 1 - (j : ℝ) ^ 2) - C ≤ _ at he
    have hCk : C ≤ ((k : ℝ) - 2) * c := (div_le_iff₀ hc).mp (by linarith)
    rw [hjr] at he
    have heq : (k : ℝ) ^ 2 - 1 - ((k : ℝ) - 1) ^ 2 = 2 * k - 2 := by ring
    rw [heq] at he
    nlinarith only [he, hCk]
  have hcut_prev : s j ^ j * v ≤ t (j + 1) := by
    rw [hjstep]
    have hv0 : 0 ≤ v := (doubleExp_pos _).le
    exact (mul_le_mul_of_nonneg_right ((sPow j).trans hvj) hv0).trans
      (by simpa only [pow_two] using hvSq)
  have hprevProduct := tao_mass_from_prime_products t A hA j hj1 (sLe j) hcut_prev
    ((hjstep ▸ hcut_prev : s j ^ j * v ≤ t k).trans hkx.le)
  dsimp only at hprevProduct
  rw [prime_mass_between hvj] at hprevProduct
  have hbase : b * y ≤ m := by
    have hp := previous_factorial_term hk0 ha0 hU haU
    change y / U ≤ (k : ℝ) * (a ^ j / (j.factorial : ℝ)) at hp
    calc
      _ = (η * c) * (y / U) := by dsimp [b]; ring
      _ ≤ (η * c) * ((k : ℝ) * (a ^ j / (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (η * (a ^ j / (j.factorial : ℝ))) * (c * (k : ℝ)) := by ring
      _ ≤ (∑ T ∈ (𝒥            ⌊s j⌋₊).powersetCard j, ∏ p ∈ T, (1 : ℝ) / p) *
          (primeMass v - primeMass (t j)) := by
        exact mul_le_mul (hsubset j le_rfl hjk) hprev (by positivity)
          (𝒪                 (fun _ _ => by positivity))
      _ ≤ _ := hprevProduct
  have hcurr : η * y * (q - D) ≤ m := by
    by_cases hq : q ≤ D
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le hy0) (sub_nonpos.mpr hq)).trans hm0
    let ell := 𝒜        (𝒜        x)
    let u := doubleExp (ell - 1)
    have hx0 : 0 < x := hY0.trans_le (hYtk.trans hkx.le)
    have hx1 : 1 < x := hY1.trans_le (hYtk.trans hkx.le)
    have hxe : doubleExp ell = x := by
      dsimp [doubleExp, ell]
      rw [𝓈            (𝒱            hx1), 𝓈            hx0]
    have htu : t k ≤ u := by
      by_contra! h
      have hell : ell - 1 < (k : ℝ) ^ 2 := by
        apply doubleExp_mono.lt_iff_lt.mp
        rw [← tCut]
        exact h
      have hupper := (hcomp (t k) x hYtk hkx.le).2
      change q ≤ C * (ell - 𝒜        (𝒜        (t k))) + C at hupper
      rw [tLog] at hupper
      have hbnd := mul_le_mul_of_nonneg_left (show ell - (k : ℝ) ^ 2 ≤ 1 by linarith) hC.le
      exact hq (by dsimp [D]; linarith only [hupper, hbnd])
    have hux : u ≤ x := by
      rw [← hxe]
      exact doubleExp_mono.monotone (by linarith)
    have huSq : u ^ 2 ≤ x := hxe ▸ doubleExp_shift_sq ell
    have hu0 : 0 ≤ u := (doubleExp_pos _).le
    have huProd : s k ^ k * u ≤ x :=
      (mul_le_mul_of_nonneg_right ((sPow k).trans htu) hu0).trans
        (by simpa only [pow_two] using huSq)
    have hcurrProduct := tao_mass_from_prime_products t A hA k hk (sLe k)
      (huProd.trans hxk) huProd
    dsimp only at hcurrProduct
    rw [prime_mass_between htu] at hcurrProduct
    have hgap := (hcomp u x (hYtk.trans htu) hux).2
    have hlu : 𝒜        (𝒜        u) = ell - 1 := log_log_doubleExp _
    rw [hlu] at hgap
    have hgap' : q - D ≤ primeMass u - a := by
      change primeMass x - primeMass u ≤ C * (ell - (ell - 1)) + C at hgap
      dsimp [q, D]
      linarith only [hgap]
    calc
      _ ≤ (∑ T ∈ (𝒥            ⌊s k⌋₊).powersetCard k, ∏ p ∈ T, (1 : ℝ) / p) *
          (primeMass u - a) := by
        exact mul_le_mul (hsubset k hjk le_rfl) hgap' (sub_nonneg.mpr (le_of_not_ge hq))
          (𝒪                 (fun _ _ => by positivity))
      _ ≤ _ := hcurrProduct
  have hq : (∑ p ∈ (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ)), (1 : ℝ) / p) =
      q := prime_mass_between hkx.le
  dsimp only
  rw [hq]
  exact combine_tao_mass_lower hb hη hD hbase hcurr

open Asymptotics

theorem tao_block_reciprocal_lower (t : ℕ → ℝ)
    (hT : ∀ k, t k = 𝒞        (𝒞        ((k : ℝ) ^ 2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      ∃ k : ℕ, 1 ≤ k ∧ t k < x ∧ x ≤ t (k + 1) ∧
        let a := ∑ p ∈ 𝒥            ⌊t k⌋₊, (1 : ℝ) / p
        2 * (k : ℝ) ≤ a ∧ c * (k : ℝ) ^ 2 ≤ a := by
  have monoT : StrictMono t := by
    intro i j hij
    rw [hT i, hT j]
    exact 𝓋.mpr               (𝓋.mpr              
      (pow_lt_pow_left₀ (by exact_mod_cast hij) (by positivity) (by decide)))
  have grows (k : ℕ) : (k : ℝ) ≤ t k := by
    rw [hT]
    have h0 := 𝒳                   ((k : ℝ) ^ 2)
    have h1 := 𝒳                   (𝒞        ((k : ℝ) ^ 2))
    nlinarith only [h0, h1, sq_nonneg ((k : ℝ) - 1/2)]
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (t 4)] with x hx
  have hex : ∃ j : ℕ, x ≤ t j := by
    obtain ⟨j, hj⟩ := exists_nat_gt x
    exact ⟨j, hj.le.trans (grows j)⟩
  let j := 𝔒        hex
  have hj : x ≤ t j := 𝔎             hex
  have hj4 : 4 < j := by
    by_contra! h
    exact (not_le_of_gt hx) (hj.trans (monoT.monotone h))
  let k := j - 1
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hkj : k < j := by dsimp [k]; omega
  have hkjs : k + 1 = j := by dsimp [k]; omega
  refine ⟨k, by omega, lt_of_not_ge (𝔏            hex hkj), hkjs.symm ▸ hj, ?_⟩
  let N := ⌊t k⌋₊
  have htk : 0 < t k := by rw [hT]; positivity
  have hfloor : t k < ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast 𝓆                    (a := t k)
  have hlog : 𝒞        ((k : ℝ) ^ 2) ≤ 𝒜        ((N + 1 : ℕ) : ℝ) := by
    have hle := 𝒩               htk hfloor.le
    simpa only [hT k, 𝒽           ] using hle
  have hbound := 𝒴.mp               (hlog.trans (log_le_exp_prime_reciprocal_sum N))
  have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hm : 0 ≤ (k : ℝ) * ((k : ℝ) - 4) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hk4')
  dsimp only
  constructor <;> nlinarith only [hbound, hm]

lemma log_reciprocal_mass_close {k : ℕ} {a q M δ U C : ℝ}
    (hk : 1 ≤ k) (hδ : 0 < δ) (hU : 0 < U) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hqU : q ≤ 4 * C * (k : ℝ))
    (haL : (k : ℝ) ^ 2 / 2 ≤ a) (haU : a ≤ U * (k : ℝ) ^ 2)
    (hML : δ * (1 + q) * (a ^ k / (k.factorial : ℝ)) ≤ M)
    (hMU : M ≤ 2 * (1 + q) * (a ^ k / (k.factorial : ℝ))) :
    0 < M ∧
      |𝒜        M - (k : ℝ) * 𝒜        k| ≤
        (|𝒜        δ| + |𝒜        U| + 𝒜        2 + 4 * C + 1) * (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hk1
  have ha0 : 0 < a := (by positivity : 0 < (k : ℝ) ^ 2 / 2).trans_le haL
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hM : 0 < M := (by positivity : 0 < δ * (1 + q) * (a ^ k / (k.factorial : ℝ))).trans_le hML
  have hq1 : 0 < 1 + q := by linarith
  have hi : 0 ≤ 𝒜        (1 + q) := 𝒾               (by linarith)
  have hlogq : 𝒜        (1 + q) ≤ q := by linarith [𝓃                          hq1]
  have hlogk : 0 ≤ 𝒜        (k : ℝ) := 𝒾               hk1
  have hlog2 : 0 ≤ 𝒜        (2 : ℝ) := 𝒾               (by norm_num)
  have haLogL : 2 * 𝒜        (k : ℝ) - 𝒜        2 ≤ 𝒜        a := by
    have he := 𝒩               (by positivity : 0 < (k : ℝ) ^ 2 / 2) haL
    rw [𝓭            (pow_ne_zero _ hk0.ne') (by norm_num), 𝓇           ] at he
    exact_mod_cast he
  have haLogU : 𝒜        a ≤ 𝒜        U + 2 * 𝒜        (k : ℝ) := by
    have he := 𝒩               ha0 haU
    rw [𝓒            hU.ne' (pow_ne_zero _ hk0.ne'), 𝓇           ] at he
    exact_mod_cast he
  have hfU : 𝒜        (k.factorial : ℝ) ≤ (k : ℝ) * 𝒜        (k : ℝ) := by
    have he := 𝒩               hf (show (k.factorial : ℝ) ≤ (k : ℝ) ^ k by
      exact_mod_cast k.factorial_le_pow)
    simpa only [𝓇           ] using he
  have hfL : (k : ℝ) * 𝒜        (k : ℝ) - k ≤ 𝒜        (k.factorial : ℝ) := by
    have hkN : k ≠ 0 := Nat.ne_zero_of_lt (𝓖                  𝓣               hk)
    have h := Stirling.le_log_factorial_stirling hkN
    have hp : 0 ≤ 𝒜        (2 * Real.pi) :=
      𝒾               (by linarith [𝕀               ])
    linarith only [h, hp, hlogk]
  have hML' : 𝒜        δ + 𝒜        (1 + q) + (k : ℝ) * 𝒜        a -
      𝒜        (k.factorial : ℝ) ≤ 𝒜        M := by
    have h := 𝒩               (by positivity : 0 < δ * (1 + q) * (a ^ k / (k.factorial : ℝ))) hML
    rw [𝓒            (mul_ne_zero hδ.ne' hq1.ne') (div_ne_zero (pow_ne_zero _ ha0.ne') hf.ne'),
        𝓒            hδ.ne' hq1.ne', 𝓭            (pow_ne_zero _ ha0.ne') hf.ne', 𝓇           ] at h
    linarith only [h]
  have hMU' : 𝒜        M ≤ 𝒜        2 + 𝒜        (1 + q) + (k : ℝ) * 𝒜        a -
      𝒜        (k.factorial : ℝ) := by
    have h := 𝒩               hM hMU
    rw [𝓒            (mul_ne_zero (by norm_num) hq1.ne') (div_ne_zero (pow_ne_zero _ ha0.ne') hf.ne'),
        𝓒            (by norm_num) hq1.ne', 𝓭            (pow_ne_zero _ ha0.ne') hf.ne', 𝓇           ] at h
    linarith only [h]
  have hδlog : -(|𝒜        δ| * (k : ℝ)) ≤ 𝒜        δ := by
    have h := mul_le_mul_of_nonneg_left hk1 (abs_nonneg (𝒜        δ))
    nlinarith only [h, neg_abs_le (𝒜        δ)]
  have hUpperU := mul_le_mul_of_nonneg_right (le_abs_self (𝒜        U)) hk0.le
  have hUpper2 := mul_le_mul_of_nonneg_left hk1 hlog2
  have hLowerA := mul_le_mul_of_nonneg_left haLogL hk0.le
  have hUpperA := mul_le_mul_of_nonneg_left haLogU hk0.le
  have hEC : 0 ≤ (4 * C) * (k : ℝ) := by positivity
  have hEδ : 0 ≤ |𝒜        δ| * (k : ℝ) := by positivity
  have hEU : 0 ≤ |𝒜        U| * (k : ℝ) := by positivity
  refine ⟨hM, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hML', hLowerA, hfU, hi, hδlog, hEU, hEC, hk0.le]
  · nlinarith only [hMU', hUpperA, hfL, hlogq, hqU, hUpperU, hUpper2, hEδ]

lemma tao_scale_close {k : ℕ} {s : ℝ}
    (hk : 1 ≤ k) (hs : (k : ℝ) ^ 2 ≤ s) (hS : s ≤ ((k + 1 : ℕ) : ℝ) ^ 2) :
    (k : ℝ) * 𝒜        (k : ℝ) ≤ √s * 𝒜        s / 2 ∧
      √s * 𝒜        s / 2 - (k : ℝ) * 𝒜        (k : ℝ) ≤ 2 * (k : ℝ) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hkr
  have hs0 : 0 < s := (by positivity : 0 < (k : ℝ) ^ 2).trans_le hs
  have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsqL : (k : ℝ) ≤ √s := by
    have h := 𝔁                 hs
    rwa [𝔉            hk0.le] at h
  have hsqU : √s ≤ ((k + 1 : ℕ) : ℝ) := by
    have h := 𝔁                 hS
    rwa [𝔉            hk1.le] at h
  have hlogL : 2 * 𝒜        (k : ℝ) ≤ 𝒜        s := by
    have he := 𝒩               (by positivity : 0 < (k : ℝ) ^ 2) hs
    rw [𝓇           ] at he
    exact_mod_cast he
  have hlogU : 𝒜        s ≤ 2 * 𝒜        ((k + 1 : ℕ) : ℝ) := by
    have he := 𝒩               hs0 hS
    rw [𝓇           ] at he
    exact_mod_cast he
  have hLog0 : 0 ≤ 𝒜        (k : ℝ) := 𝒾               hkr
  have hLogS : 0 ≤ 𝒜        s := by linarith
  have hlo := mul_le_mul hsqL hlogL (by positivity : 0 ≤ 2 * 𝒜        (k : ℝ)) (𝔾                s)
  have hhi := mul_le_mul hsqU hlogU hLogS hk1.le
  have hstep : 𝒜        ((k + 1 : ℕ) : ℝ) - 𝒜        (k : ℝ) ≤ 1 / (k : ℝ) := by
    have h := 𝓃                          (div_pos hk1 hk0)
    rw [𝓭            hk1.ne' hk0.ne'] at h
    have he : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      push_cast
      field_simp
      ring
    rwa [he] at h
  have hstep' := mul_le_mul_of_nonneg_left hstep hk0.le
  have hlogK1 := 𝓃                          hk1
  rw [mul_one_div_cancel hk0.ne'] at hstep'
  push_cast at hhi hlogK1 hstep'
  constructor
  · nlinarith only [hlo]
  · nlinarith only [hhi, hstep', hlogK1, hkr]

end OMA.TaoAsymptotic

open OMA.TaoAsymptotic
open OMA.Erdos442H2R1 OMA.TaoH2H1 OMA.TaoMass

theorem h1_proof : OMA.Erdos442R1.H1 := by
  intro t A hT hA
  classical
  obtain ⟨δ, hδ, hlower⟩ := tao_reciprocal_mass_lower t A hT hA
  obtain ⟨_, _, hblocks⟩ := tao_block_reciprocal_lower t hT
  obtain ⟨Y, hY, hcomp⟩ := prime_mass_log_log_comparison
  let L := Erdos442.Real.maxLogOne
  let R (x : ℝ) := √(L (L x)) * L (L (L x))
  let M (x : ℝ) := ∑ n ∈ (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset, (1 : ℝ) / n
  let f (x : ℝ) := 𝒜        (M x) / R x - 1 / 2
  let C := 𝒜        4 + 1
  let U := primeMass Y + 2 * C + 1
  let E := |𝒜        δ| + |𝒜        U| + 𝒜        2 + 4 * C + 3
  have hC : 0 < C := by
    dsimp [C]
    linarith [𝒱            (show (1 : ℝ) < 4 by norm_num)]
  have hU : 0 < U := by dsimp [U]; linarith [prime_mass_nonneg Y]
  have hE : 0 < E := by dsimp [E]; positivity
  have hY0 : 0 < Y := (𝒯            _).trans_le hY
  have hlogY : 1 ≤ 𝒜        Y := by
    simpa only [𝒽           ] using 𝒩               (𝒯            _) hY
  have hloglogY : 0 ≤ 𝒜        (𝒜        Y) := 𝒾               hlogY
  have tCut (n : ℕ) : t n = doubleExp ((n : ℝ) ^ 2) := hT n
  have tPos (n : ℕ) : 0 < t n := tCut n ▸ doubleExp_pos _
  have tMono : StrictMono t := by
    intro i j h
    rw [tCut i, tCut j]
    exact doubleExp_mono (pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide))
  have tLog (n : ℕ) : 𝒜        (𝒜        (t n)) = (n : ℝ) ^ 2 := by rw [tCut, log_log_doubleExp]
  have data (r : ℝ) (hr : 1 ≤ r) :
      ∀ᶠ x : ℝ in atTop, ∃ k : ℕ, 1 ≤ k ∧ r ≤ 𝒜        (k : ℝ) ∧
        0 < M x ∧ 2 * (k : ℝ) * 𝒜        (k : ℝ) ≤ R x ∧
        |𝒜        (M x) - R x / 2| ≤ E * (k : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (Y + 𝒞        r + 2)
    filter_upwards [hblocks, hlower, eventually_gt_atTop (t K)] with x hxblocks hxmass hxK
    obtain ⟨k, hk, hkx, hxk, hka, hqA⟩ := hxblocks
    have hkN : K ≤ k := by
      by_contra! h
      exact (not_le_of_gt hxK) (hxk.trans (tMono.monotone (𝓰                 h)))
    have hkbig : Y + 𝒞        r + 2 < (k : ℝ) := hK.trans_le (𝓅.mpr           hkN)
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hkr
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      simpa only [one_pow] using (pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hkr 2)
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hkr)]
    have hYtk : Y ≤ t k := by
      rw [tCut]
      exact (show Y ≤ (k : ℝ) by linarith [𝒯            r]).trans (hpow.trans (le_doubleExp _))
    have hrk : r ≤ 𝒜        (k : ℝ) := by
      have he : 𝒞        r ≤ (k : ℝ) := by linarith [𝒯            r]
      simpa only [𝒽           ] using 𝒩               (𝒯            r) he
    let S := (A ∩ Set.Icc 1 ⌊x⌋₊ : Set ℕ).toFinset
    let P := 𝒥            ⌊t k⌋₊
    let Q := (𝒥            ⌊x⌋₊).filter (fun p : ℕ => t k < (p : ℝ))
    let a := primeMass (t k)
    let q := primeMass x - a
    have hqeq : ∑ p ∈ Q, (1 : ℝ) / p = q := prime_mass_between hkx.le
    have hq0 : 0 ≤ q := sub_nonneg.mpr (prime_mass_mono hkx.le)
    have ha0 : 0 < a := by
      change 2 * (k : ℝ) ≤ a at hka
      linarith
    have haL : (k : ℝ) ^ 2 / 2 ≤ a := by
      have hfloor : t k < ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast 𝓆                    (a := t k)
      have he : 𝒞        ((k : ℝ) ^ 2) ≤ 𝒜        ((⌊t k⌋₊ + 1 : ℕ) : ℝ) := by
        simpa only [hT k, 𝒽           ] using 𝒩               (tPos k) hfloor.le
      have hp := 𝒴.mp               (he.trans (log_le_exp_prime_reciprocal_sum ⌊t k⌋₊))
      change (k : ℝ) ^ 2 ≤ 2 * a at hp
      linarith
    have haU : a ≤ U * (k : ℝ) ^ 2 := by
      have he := (hcomp Y (t k) le_rfl hYtk).2
      rw [tLog k] at he
      change a - primeMass Y ≤ C * ((k : ℝ) ^ 2 - 𝒜        (𝒜        Y)) + C at he
      have hprod := mul_nonneg hC.le hloglogY
      have hcoef : 0 ≤ primeMass Y + C + 1 := by linarith [prime_mass_nonneg Y]
      have hscale := mul_le_mul_of_nonneg_left hk2 hcoef
      dsimp [U]
      nlinarith only [he, hprod, hscale]
    let s := 𝒜        (𝒜        x)
    have hx0 : 0 < x := (tPos k).trans hkx
    have hx1 : 1 < x := by
      have h1 : 1 < 𝒞        1 := by
        have h : 𝒞        0 < 𝒞        1 := 𝓊                   zero_lt_one
        simpa only [𝓵            ] using h
      exact h1.trans_le (hY.trans (hYtk.trans hkx.le))
    have hxe : doubleExp s = x := by
      dsimp [doubleExp, s]
      rw [𝓈            (𝒱            hx1), 𝓈            hx0]
    have hsL : (k : ℝ) ^ 2 ≤ s := by
      apply doubleExp_mono.le_iff_le.mp
      rw [← tCut, hxe]
      exact hkx.le
    have hsU : s ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      apply doubleExp_mono.le_iff_le.mp
      rw [← tCut, hxe]
      exact hxk
    have hqU : q ≤ 4 * C * (k : ℝ) := by
      have h := (hcomp (t k) x hYtk hkx.le).2
      rw [tLog k] at h
      change q ≤ C * (s - (k : ℝ) ^ 2) + C at h
      have hdiff : s - (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) + 1 := by
        push_cast at hsU
        nlinarith only [hsU]
      have he := mul_le_mul_of_nonneg_left hdiff hC.le
      have h1 := mul_le_mul_of_nonneg_left hkr hC.le
      nlinarith only [h, he, h1]
    have hML : δ * (1 + q) * (a ^ k / (k.factorial : ℝ)) ≤ M x := by
      have he := hxmass k hk hkx hxk
      dsimp only at he
      rw [hqeq] at he
      exact he
    have hMU : M x ≤ 2 * (1 + q) * (a ^ k / (k.factorial : ℝ)) := by
      have hPQ : Disjoint P Q := by
        apply 𝓑.mpr                   
        intro p hp hq'
        have hp' : p ≤ ⌊t k⌋₊ := (𝒶.mp                hp).1
        have hle : (p : ℝ) ≤ t k := (𝓅.mpr           hp').trans (𝓹            (tPos k).le)
        exact (not_lt_of_ge hle) (𝒦.mp                 hq').2
      have hS (n : ℕ) (hn : n ∈ S) : Squarefree n ∧ n.primeFactors ⊆ P ∪ Q ∧
          (n.primeFactors ∩ P).card ≤ k ∧ (n.primeFactors ∩ Q).card ≤ 1 :=
        tao_support_at_cutoff t tMono A hA x k hxk hx0.le n (𝓢.mp                hn)
      have he := reciprocal_bounded_profile S P Q hPQ k 1 hS
      rw [hqeq] at he
      have hterm : (∑ j ∈ 𝒬            (k + 1), a ^ j / (j.factorial : ℝ)) ≤
          2 * (a ^ k / (k.factorial : ℝ)) :=
        truncated_exponential_le ha0 k hka
      have hqterm : (∑ j ∈ 𝒬            (1 + 1), q ^ j / (j.factorial : ℝ)) = 1 + q := by
        norm_num [𝓀                    , add_comm]
      change M x ≤ (∑ j ∈ 𝒬            (k + 1), a ^ j / (j.factorial : ℝ)) *
        (∑ j ∈ 𝒬            (1 + 1), q ^ j / (j.factorial : ℝ)) at he
      rw [hqterm] at he
      exact he.trans ((mul_le_mul_of_nonneg_right hterm (by positivity)).trans_eq (by ring))
    have hR : R x = √s * 𝒜        s := by
      have hs0 : 0 ≤ s := (by positivity : 0 ≤ (k : ℝ) ^ 2).trans hsL
      have hs1 : 1 ≤ s := hk2.trans hsL
      have hXlog : 𝒜        x = 𝒞        s := by rw [← hxe, doubleExp, 𝒽           ]
      have hL1 : L x = 𝒜        x := max_eq_left (hXlog.symm ▸ 𝕁               hs0)
      have hL2 : L (L x) = s := by rw [hL1]; exact max_eq_left hs1
      have hlogS : 1 ≤ 𝒜        s := by
        have he := 𝒩               (by positivity : 0 < (k : ℝ) ^ 2) hsL
        rw [𝓇           ] at he
        norm_num at he
        linarith
      have hL3 : L (L (L x)) = 𝒜        s := by rw [hL2]; exact max_eq_left hlogS
      change √(L (L x)) * L (L (L x)) = _
      rw [hL3, hL2]
    obtain ⟨hmpos, hmass⟩ := log_reciprocal_mass_close hk hδ hU hC.le hq0 hqU haL haU hML hMU
    obtain ⟨hRL, hRU⟩ := tao_scale_close hk hsL hsU
    rw [← hR] at hRL hRU
    refine ⟨k, hk, hrk, hmpos, by nlinarith only [hRL], ?_⟩
    obtain ⟨hML, hMU⟩ := abs_le.mp hmass
    apply abs_le.mpr
    dsimp [E]
    constructor
    · nlinarith only [hML, hRU]
    · nlinarith only [hMU, hRL, hk0.le]
  have Rpos (x : ℝ) : 0 < R x := by
    have hL (y : ℝ) : 1 ≤ L y := le_max_right _ _
    exact mul_pos (𝔹                    (zero_lt_one.trans_le (hL _))) (zero_lt_one.trans_le (hL _))
  refine ⟨f, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hr : 1 ≤ 1 + E / ε := le_add_of_nonneg_right (div_nonneg hE.le hε.le)
    filter_upwards [data (1 + E / ε) hr] with x hx
    obtain ⟨k, hk, hlogk, hM, hR, hErr⟩ := hx
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast 𝓖                  𝓣               hk
    have heq : f x = (𝒜        (M x) - R x / 2) / R x := by
      dsimp [f]
      field_simp [(Rpos x).ne'] <;> ring
    rw [Pi.one_apply, norm_one, mul_one, 𝓱               , heq, abs_div, abs_of_pos (Rpos x)]
    apply (div_le_iff₀ (Rpos x)).mpr
    apply hErr.trans
    have hlogk1 : (1 : ℝ) ≤ 𝒜        (k : ℝ) := hr.trans hlogk
    have hEL : E ≤ ε * 𝒜        (k : ℝ) := by
      have he : E / ε ≤ 𝒜        (k : ℝ) := by linarith only [hlogk]
      nlinarith only [(div_le_iff₀ hε).mp he]
    have hklog : 0 ≤ (k : ℝ) * 𝒜        (k : ℝ) := mul_nonneg hk0.le (by linarith)
    calc
      _ ≤ (ε * 𝒜        (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_right hEL hk0.le
      _ ≤ ε * (2 * (k : ℝ) * 𝒜        (k : ℝ)) := by nlinarith only [mul_nonneg hε.le hklog]
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hε.le
  · filter_upwards [data 1 le_rfl] with x hx
    obtain ⟨_, _, _, hM, _, _⟩ := hx
    change M x = 𝒞        ((1 / 2 + f x) * √(L (L x)) * L (L (L x)))
    rw [← 𝓈            hM]
    congr 1
    change 𝒜        (M x) = (1 / 2 + f x) * √(L (L x)) * L (L (L x))
    rw [mul_assoc]
    change 𝒜        (M x) = (1 / 2 + f x) * R x
    dsimp only [f]
    field_simp [(Rpos x).ne'] <;> ring
end H1Section

theorem OMA.solution : type_of% @Erdos442.erdos_442.variants.tao :=
  OMA.Erdos442R1.main h1_proof (OMA.Erdos442H2R1.main OMA.TaoH2H1.h2_h1 h2_h2)

