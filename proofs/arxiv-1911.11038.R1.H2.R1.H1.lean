import OMAReductions.R_arxiv_1911_11038_R1_H2_R1
open Bool renaming and_eq_true_iff → 𝔎,or_eq_true → 𝕧
open Finset renaming Icc → 𝒜,mem_Icc → 𝒞,mem_filter → 𝒢,range → 𝒥,card_pos → 𝒦,not_nonempty_iff_eq_empty → 𝒩,mem_sdiff → 𝒬,mem_erase → 𝒯,mem_of_mem_erase → 𝒱,max'_mem → 𝒳,sum_le_sum → 𝒴,card_sdiff_add_card_eq_card → 𝒵,mem_range → 𝒶,sdiff_sdiff_eq_self → 𝒸,sdiff_subset → 𝒹,mem_powerset → 𝒻,card_le_card → 𝒽,le_max' → 𝓀,single_le_sum → 𝓁,card_eq_zero → 𝓅,sum_range_succ' → 𝓆,filter_true_of_mem → 𝓉,eq_empty_iff_forall_notMem → 𝓊,mul_sum → 𝓋,mem_insert → 𝓌,sum_add_distrib → 𝓍,sum_range_succ → 𝓏,eq_of_subset_of_card_le → 𝓐,mem_singleton → 𝓓,card_erase_of_mem → 𝓙,sum_sdiff → 𝓜,sum_erase_add → 𝓣,sum_le_sum_of_subset_of_nonneg → 𝓨,notMem_empty → 𝓪,max'_eq_sup' → 𝓫,empty_subset → 𝓬,sup'_eq_sup → 𝓮,sum_congr → 𝓱,mem_inter → 𝓲,mem_image → 𝓳,singleton_subset_iff → 𝓷,filter_subset_filter → 𝓸,card_sdiff_of_subset → 𝓹,card_image_of_injOn → 𝓻,le_sup → 𝓾,sum_range_reflect → 𝓿,inter_subset_left → 𝔀,mem_insert_self → 𝔃,card_powerset → 𝔅,insert_erase → 𝔉,erase_insert → 𝔊,card_eq_one → 𝔍,range_mono → 𝔑,card_empty → 𝔒,sup_mono → 𝔬,sum_range → 𝔭,sum_mul → 𝔮,sum_le_sum_of_subset → 𝔯,sum_image → 𝔰,sum_empty → 𝔱,sum_Icc_succ_top → 𝔲,ssubset_iff_subset_ne → 𝔳,singleton_nonempty → 𝔴,sdiff_singleton_eq_erase → 𝔵,sdiff_eq_empty_iff_subset → 𝔶,powerset_mono → 𝔷,powerset_insert → 𝔸,not_subset → 𝔹,notMem_erase → 𝔾,min'_mem → 𝕀,min'_le → 𝕁,mem_union → 𝕂,mem_powersetCard → 𝕃,mem_of_mem_filter → 𝕄,mem_biUnion → 𝕆,max'_singleton → 𝕊,inter_subset_right → 𝕌,inter_comm → 𝕍,filter_union → 𝕎,filter_insert → 𝕏,erase_subset → 𝕐,disjoint_left → 𝕒,card_union_of_disjoint → 𝕓,card_singleton → 𝕔,card_powersetCard → 𝕕,card_lt_card → 𝕖,card_le_card_of_injOn → 𝕗,card_insert_of_notMem → 𝕘,card_filter_add_card_filter_not → 𝕙,card_biUnion_le → 𝕚,card → 𝕛
open Function renaming iterate_succ_apply' → 𝒰,iterate_succ_apply → 𝒾,iterate_zero → 𝔁,iterate_add_apply → 𝔫
open List renaming all_eq_true → 𝓑,mem_range → 𝓩,range → 𝓽,finRange → 𝔂,getElem?_eq_none → 𝔈,range' → 𝕝,mem_range' → 𝕞,mem_map → 𝕟,mem_flatMap → 𝕠,getElem_map → 𝕡,getElem_finRange → 𝕢,getElem_cons_succ → 𝕣,getElem?_map → 𝕤,getElem?_eq_getElem → 𝕥,getElem?_cons_succ → 𝕦
open Nat renaming choose_succ_succ' → 𝒪,choose_one_right → 𝒲,sub_add_cancel → 𝒷,zero_le → 𝒿,add_comm → 𝓂,mul_le_mul_right → 𝓃,descFactorial_eq_factorial_mul_choose → 𝓇,choose_le_choose → 𝓈,le_div_iff_mul_le → 𝓒,pow_le_pow_right → 𝓔,fast_choose → 𝓖,mul_comm → 𝓗,choose_pos → 𝓘,add_sub_of_le → 𝓛,descFactorial_le_pow → 𝓠,choose_eq_descFactorial_div_factorial → 𝓥,choose_zero_right → 𝓦,choose_le_pow_div → 𝓧,cast_ofNat → 𝓭,mul_le_mul_left → 𝓯,add_succ → 𝓵,factorial_mul_descFactorial → 𝓶,mul_add → 𝓺,pow_sub_le_descFactorial → 𝓼,choose_eq_zero_of_lt → 𝔄,cast_pow → 𝔇,choose_two_right → 𝔐,pow_le_pow_left → 𝔓,div_mul_le_self → 𝔔,add_le_add_left → 𝔖,sub_le → 𝔗,pos_of_ne_zero → 𝔘,factorial_succ → 𝔙,succ_le_of_lt → 𝔚,lt_succ_self → 𝔛,le_induction → 𝔜,div_le_self → 𝔞,add_one_mul → 𝔟,cast_one → 𝔤,cast_add → 𝔥,add_zero → 𝔦,mul_one → 𝔨,add_mul → 𝔩
open Real renaming rpow_natCast → 𝓎,rpow_add → 𝓚,rpow_natCast_mul → 𝓢,rpow_le_rpow → 𝓰,rpow_le_rpow_of_exponent_le → 𝓴,rpow_one → 𝔡,rpow_neg → 𝔢,mul_rpow → 𝔣,rpow_le_rpow_of_nonpos → 𝕜
open Set renaming ncard_coe_finset → 𝔏,InjOn → 𝔪


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-1911.11038.lean (author @romechenko)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_arxiv_1911_11038), followed by this step's proof.


/-!
Nicklasson's Conjecture B.1 (https://arxiv.org/abs/1911.11038). For strict
partitions listed in decreasing order, componentwise containment is equivalent
to comparing the number of parts at least each threshold. Complementing both
partitions turns the comparison into a count of failed tail constraints. Adding a
new largest part gives a recurrence in the board size and the trimmed
shape. A finite certificate handles omitted sums through 104. For larger
omitted sums, binomial estimates compare every shape with the singleton
or the packed omission set.
-/

open Finset

namespace StrictSubpartitions

def tail (s : Finset ℕ) (x : ℕ) : ℕ := (s.filter (fun y => x ≤ y)).card

def Below (a b : Finset ℕ) : Prop := ∀ x ∈ a, tail a x ≤ tail b x

theorem below_iff_all_tails {a b : Finset ℕ} :
    Below a b ↔ ∀ x, tail a x ≤ tail b x := by
  constructor
  · intro h x
    by_cases hn : (a.filter fun y => x ≤ y).Nonempty
    · let y := (a.filter fun z => x ≤ z).min' hn
      have hy : y ∈ a.filter (fun z => x ≤ z) := 𝕀               _ _
      have hxy := (𝒢.mp                 hy).2
      have hYa : a.filter (fun z => x ≤ z) = a.filter (fun z => y ≤ z) := by
        ext z
        constructor
        · intro hz
          exact 𝒢.mpr                 ⟨(𝒢.mp                 hz).1, 𝕁              _ _ hz⟩
        · intro hz
          exact 𝒢.mpr                 ⟨(𝒢.mp                 hz).1,
            hxy.trans (𝒢.mp                 hz).2⟩
      calc
        tail a x = tail a y := congrArg 𝕛           hYa
        _ ≤ tail b y := h y (𝒢.mp                 hy).1
        _ ≤ tail b x := 𝒽                   fun z hz =>
          𝒢.mpr                 ⟨(𝒢.mp                 hz).1, hxy.trans (𝒢.mp                 hz).2⟩
    · unfold tail
      rw [𝒩.mp                                hn, 𝔒                ]
      exact 𝒿           _
  · exact fun h x _ => h x

private theorem tail_complement {base s : Finset ℕ} (hs : s ⊆ base) (x : ℕ) :
    tail (base \ s) x + tail s x = tail base x := by
  unfold tail
  have hdiff : (base \ s).filter (fun y => x ≤ y) =
      (base.filter fun y => x ≤ y) \ (s.filter fun y => x ≤ y) := by
    ext y
    simp only [𝒢                , 𝒬               ]
    tauto
  rw [hdiff]
  exact 𝒵                                  (𝓸                           _ hs)

theorem below_iff_complement {base a b : Finset ℕ} (ha : a ⊆ base) (hb : b ⊆ base) :
    Below a b ↔ Below (base \ b) (base \ a) := by
  rw [below_iff_all_tails, below_iff_all_tails]
  constructor <;> intro h x <;>
    have ha' := tail_complement ha x <;> have hb' := tail_complement hb x <;>
    have hx := h x <;> omega

noncomputable def belowCount (base b : Finset ℕ) : ℕ :=
  {a : Finset ℕ | a ⊆ base ∧ Below a b}.ncard

noncomputable def aboveCount (base a : Finset ℕ) : ℕ :=
  {b : Finset ℕ | b ⊆ base ∧ Below a b}.ncard

/-- Complementation carries the subpartitions to the upper tail ideal
generated by the omitted parts. -/
theorem belowCount_eq_aboveCount {base b : Finset ℕ} (hb : b ⊆ base) :
    belowCount base b = aboveCount base (base \ b) := by
  apply Set.ncard_congr'
  refine {
    toFun := fun x => ⟨base \ x.val, 𝒹                  ,
      (below_iff_complement x.property.1 hb).mp x.property.2⟩
    invFun := fun y => ⟨base \ y.val, 𝒹                  , ?_⟩
    left_inv := fun x => Subtype.ext (𝒸                          x.property.1)
    right_inv := fun y => Subtype.ext (𝒸                          y.property.1)
  }
  have hy := (below_iff_complement 𝒹                   y.property.1).mp y.property.2
  rwa [𝒸                          hb] at hy

theorem sum_interval_eq_choose (N : ℕ) :
    ∑ i ∈ 𝒜          1 N, i = (N+1).choose 2 := by
  induction N with
  | zero => decide
  | succ n ih =>
    rw [𝔲                       (by omega : 1 ≤ n+1), ih]
    rw [𝒪                     (n+1) 1, 𝒲                   ]
    exact 𝓂            _ _

theorem sum_of_missing_parts {N v : ℕ} {s : Finset ℕ} (hs₁ : s ⊆ 𝒜          1 N)
    (hs₂ : ∑ x ∈ s, x = v) (hv : v ≤ (N+1).choose 2) :
    ∑ x ∈ 𝒜          1 N \ s, x = (N+1).choose 2 - v := by
  have h := 𝓜                (f := id) hs₁
  simp only [id_eq, hs₂, sum_interval_eq_choose] at h
  omega

private theorem tail_insert_of_le {s : Finset ℕ} {v x : ℕ} (hv : v ∉ s) (hx : x ≤ v) :
    tail (insert v s) x = tail s x + 1 := by
  unfold tail
  rw [𝕏                   , if_pos hx, 𝕘                           ]
  exact fun h => hv (𝕄                        v h)

private theorem compare_insert_largest {D F : Finset ℕ} (hD : D.Nonempty) {v : ℕ}
    (hFD : v ∉ F) (hDv : D.max' hD ≤ v) :
    Below D (insert v F) ↔ Below (D.erase (D.max' hD)) F := by
  let d := D.max' hD
  have hd : d ∈ D := 𝒳               _ _
  have htail (x : ℕ) (hx : x ≤ d) : tail D x = tail (D.erase d) x + 1 := by
    conv_lhs => rw [← 𝔉                   hd]
    exact tail_insert_of_le (𝔾                   d D) hx
  have htop : tail (D.erase d) d = 0 := by
    unfold tail
    suffices (D.erase d).filter (fun y => d ≤ y) = ∅ by rw [this, 𝔒                ]
    apply 𝓊.mpr                                
    intro y hy
    have hge := (𝒢.mp                 hy).2
    have hne := (𝒯.mp                (𝒢.mp                 hy).1).1
    have hle : y ≤ d := 𝓀              _ _ (𝒱                       (𝒢.mp                 hy).1)
    exact hne (hle.antisymm hge)
  constructor
  · intro h x hx
    have hxD := 𝒱                       hx
    have hxd : x ≤ d := 𝓀              _ _ hxD
    have hxv := hxd.trans hDv
    have hh := h x hxD
    rw [htail x hxd, tail_insert_of_le hFD hxv] at hh
    change tail (D.erase d) x ≤ tail F x
    omega
  · intro h x hx
    have hxd : x ≤ d := 𝓀              _ _ hx
    have hxv := hxd.trans hDv
    rw [htail x hxd, tail_insert_of_le hFD hxv]
    by_cases he : x = d
    · rw [he,htop]
      exact Nat.succ_le_succ (𝒿           _)
    · exact Nat.add_le_add_right (h x (𝒯.mpr                ⟨he,hx⟩)) 1

noncomputable def fails (base D : Finset ℕ) : ℕ := by
  classical
  exact ((base.powerset).filter fun F => ¬ Below D F).card

theorem aboveCount_add_fails (base D : Finset ℕ) :
    aboveCount base D + fails base D = 2^base.card := by
  classical
  have hset : {F : Finset ℕ | F ⊆ base ∧ Below D F} =
      ((base.powerset.filter (fun F => Below D F) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    ext F
    simp [𝒻                  ]
  rw [aboveCount, hset, 𝔏                   , fails]
  rw [𝕙                                     , 𝔅                   ]

/-- Splitting on whether the new largest available part is used shows
that the forward difference deletes the largest required part. -/
theorem fails_insert_largest {base D : Finset ℕ} (hD : D.Nonempty) {v : ℕ}
    (hv : v ∉ base) (hDv : D.max' hD ≤ v) :
    fails (insert v base) D = fails base D + fails base (D.erase (D.max' hD)) := by
  classical
  let d := D.max' hD
  let P := base.powerset
  let Q := P.filter (fun F => ¬ Below (D.erase d) F)
  have hi (F : Finset ℕ) (hF : F ∈ P) : v ∉ F := by
    exact fun h => hv (𝒻.mp                   hF h)
  have hfilter : ((P.image (insert v)).filter fun F => ¬ Below D F) =
      Q.image (insert v) := by
    ext F
    simp only [Q, 𝒢                , 𝓳               ]
    constructor
    · rintro ⟨⟨S,hS,rfl⟩,hno⟩
      exact ⟨S,⟨hS,fun h => hno ((compare_insert_largest hD (hi S hS) hDv).mpr h)⟩,rfl⟩
    · rintro ⟨S,⟨hS,hno⟩,rfl⟩
      exact ⟨⟨S,hS,rfl⟩,fun h => hno ((compare_insert_largest hD (hi S hS) hDv).mp h)⟩
  have hdis : Disjoint (Q.image (insert v)) (P.filter (fun F => ¬ Below D F)) := by
    apply 𝕒.mpr                   
    intro F hf hg
    obtain ⟨G,_,rfl⟩ := 𝓳.mp                hf
    exact hi _ (𝒢.mp                 hg).1 (𝔃                      _ _)
  have hCard : (Q.image (insert v)).card = Q.card := by
    apply 𝓻                         
    intro F hF G hG heq
    have hf := hi F (𝒢.mp                 hF).1
    have hg := hi G (𝒢.mp                 hG).1
    have h := congrArg (fun s : Finset ℕ => s.erase v) heq
    simpa [𝔊                   hf, 𝔊                   hg] using h
  unfold fails
  rw [𝔸                     , 𝕎                  ]
  change ((P.filter fun F => ¬ Below D F) ∪
    ((P.image (insert v)).filter fun F => ¬ Below D F)).card = _
  rw [hfilter, 𝕓                             hdis.symm, hCard]

def trim (D : Finset ℕ) : Finset ℕ :=
  if h : D.Nonempty then D.erase (D.max' h) else ∅

private theorem trim_subset (D : Finset ℕ) : trim D ⊆ D := by
  unfold trim
  split
  · exact 𝕐                   _ _
  · exact 𝓬                   _

private theorem trim_iterate_subset (D : Finset ℕ) (i : ℕ) : (trim^[i]) D ⊆ D := by
  induction i with
  | zero => exact fun _ h => h
  | succ i ih => rw [𝒰                           ]; exact (trim_subset _).trans ih

private theorem fails_empty_right (base : Finset ℕ) : fails base ∅ = 0 := by
  classical
  unfold fails Below
  simp

theorem fails_interval_succ {N : ℕ} {D : Finset ℕ} (hD : D ⊆ 𝒜          1 (N+1)) :
    fails (𝒜          1 (N+1)) D =
      fails (𝒜          1 N) D + fails (𝒜          1 N) (trim D) := by
  classical
  by_cases hn : D.Nonempty
  · have hmax := (𝒞.mp              (hD (𝒳               _ hn))).2
    have hnot : N+1 ∉ 𝒜          1 N := by simp
    have he : 𝒜          1 (N+1) = insert (N+1) (𝒜          1 N) := by
      ext x
      simp only [𝒞             , 𝓌                ]
      omega
    rw [he, fails_insert_largest hn hnot hmax, trim, dif_pos hn]
  · rw [𝒩.mp                                hn, fails_empty_right]
    simp [trim, fails_empty_right]

/-- Check the finitely many trimmed shapes at one board size to propagate
a comparison to every larger board. Empty tails require no comparison. -/
theorem tail_comparison_propagates {K : ℕ} {D E : Finset ℕ}
    (hD : D ⊆ 𝒜          1 K) (hE : E ⊆ 𝒜          1 K)
    (hbase : ∀ i : ℕ, fails (𝒜          1 K) ((trim^[i]) D) ≤
      fails (𝒜          1 K) ((trim^[i]) E)) :
    ∀ N ≥ K, fails (𝒜          1 N) D ≤ fails (𝒜          1 N) E := by
  have step (n : ℕ) : ∀ i : ℕ, fails (𝒜          1 (K+n)) ((trim^[i]) D) ≤
      fails (𝒜          1 (K+n)) ((trim^[i]) E) := by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      intro i
      have hsub : 𝒜          1 K ⊆ 𝒜          1 (K+n+1) := by
        intro x hx
        obtain ⟨hl,hu⟩ := 𝒞.mp              hx
        exact 𝒞.mpr              ⟨hl,by omega⟩
      have hd := ((trim_iterate_subset D i).trans hD).trans hsub
      have he := ((trim_iterate_subset E i).trans hE).trans hsub
      rw [𝓵           , fails_interval_succ hd, fails_interval_succ he]
      exact add_le_add (ih i) (by simpa only [𝒰                           ] using ih (i+1))
  intro N hN
  have h := step (N-K) 0
  simpa [𝓛                 hN] using h

private theorem below_trans {D E F : Finset ℕ} (hDE : Below D E) (hEF : Below E F) :
    Below D F := below_iff_all_tails.mpr (fun x =>
      (below_iff_all_tails.mp hDE x).trans (below_iff_all_tails.mp hEF x))

theorem fails_strict_of_below {base D E : Finset ℕ} (hD : D ⊆ base)
    (hDE : Below D E) (hED : ¬ Below E D) : fails base D < fails base E := by
  classical
  unfold fails
  apply 𝕖                  
  apply 𝔳.mpr                           
  constructor
  · intro F hF
    rw [𝒢                ] at hF ⊢
    exact ⟨hF.1, fun hEF => hF.2 (below_trans hDE hEF)⟩
  · intro he
    have hd : D ∈ base.powerset.filter (fun F => ¬ Below E F) :=
      𝒢.mpr                 ⟨𝒻.mpr                   hD,hED⟩
    rw [← he] at hd
    exact (𝒢.mp                 hd).2 (fun _ _ => le_rfl)

private theorem sum_exchanges {D E : Finset ℕ} :
    (∑ a ∈ D \ E, a) + (∑ a ∈ D ∩ E, a) = ∑ a ∈ D, a := by
  have h := 𝓜                (f := id) (𝔀                        : D ∩ E ⊆ D)
  have he : D \ (D ∩ E) = D \ E := by
    ext a
    simp only [𝒬               , 𝓲               ]
    tauto
  simpa only [id_eq,he] using h

private theorem sum_strict_of_cutoff {D E : Finset ℕ} (heq : D.card = E.card)
    (hne : D ≠ E) (B : ℕ) (hE : ∀ a ∈ E \ D, a ≤ B) (hD : ∀ a ∈ D \ E, B < a) :
    (∑ a ∈ E, a) < ∑ a ∈ D, a := by
  have hcD := 𝒵                                  (𝔀                        : D ∩ E ⊆ D)
  have hcE := 𝒵                                  (𝕌                         : D ∩ E ⊆ E)
  have hD' : D \ (D ∩ E) = D \ E := by
    ext a
    simp only [𝒬               , 𝓲               ]
    tauto
  have hE' : E \ (D ∩ E) = E \ D := by
    ext a
    simp only [𝒬               , 𝓲               ]
    tauto
  rw [hD'] at hcD
  rw [hE'] at hcE
  have hc : (E \ D).card = (D \ E).card := by omega
  have hpos : 0 < (D \ E).card := by
    apply 𝒦.mpr              
    by_contra hno
    have hem := 𝒩.mp                                hno
    exact hne (𝓐                              (𝔶.mp                                hem) heq.ge)
  have hsmall : (∑ a ∈ E \ D, a) ≤ B * (E \ D).card := by
    calc
      (∑ a ∈ E \ D, a) ≤ ∑ _ ∈ E \ D, B := 𝒴                 hE
      _ = _ := by simp [𝓗           ]
  have hbig : (B+1) * (D \ E).card ≤ ∑ a ∈ D \ E, a := by
    calc
      (B+1) * (D \ E).card = ∑ _ ∈ D \ E, (B+1) := by simp [𝓗           ]
      _ ≤ _ := 𝒴                 hD
  have hm := Nat.mul_lt_mul_of_pos_right (𝔛                B) hpos
  change B * (D \ E).card < (B+1) * (D \ E).card at hm
  rw [hc] at hsmall
  have hiD := sum_exchanges (D := D) (E := E)
  have hiE := sum_exchanges (D := E) (E := D)
  rw [𝕍                 E D] at hiE
  omega

private theorem initial_interval_minimal (D : Finset ℕ) (hp : ∀ a ∈ D, 0 < a) :
    (D.card+1).choose 2 ≤ ∑ a ∈ D, a := by
  rw [← sum_interval_eq_choose]
  by_cases he : D = 𝒜          1 D.card
  · exact le_of_eq (congrArg (fun s : Finset ℕ => ∑ a ∈ s, a) he.symm)
  · apply le_of_lt
    apply sum_strict_of_cutoff (by simp) he D.card
    · intro a ha
      exact (𝒞.mp              (𝒬.mp                ha).1).2
    · intro a ha
      have ha' := 𝒬.mp                ha
      have hpos := hp a ha'.1
      simp only [𝒞             , not_and] at ha'
      exact lt_of_not_ge (ha'.2 (by omega))

def packed (s k : ℕ) : Finset ℕ := (𝒜          1 (s+1)).erase k

private theorem packed_card {s k : ℕ} (hk : 0 < k) (hks : k ≤ s+1) :
    (packed s k).card = s := by
  rw [packed, 𝓙                        (𝒞.mpr              ⟨hk,hks⟩)]
  simp

private theorem packed_sum {s k : ℕ} (hk : 0 < k) (hks : k ≤ s+1) :
    (∑ a ∈ packed s k, a) + k = (s+2).choose 2 := by
  unfold packed
  have h := 𝓣                    (f := fun x : ℕ => x)
    (𝒜          1 (s+1)) (𝒞.mpr              ⟨hk,hks⟩)
  exact h.trans (sum_interval_eq_choose (s+1))

private theorem packed_minimal {s m : ℕ} {D : Finset ℕ} (hm : 0 < m) (hms : m ≤ s+1)
    (hp : ∀ a ∈ D, 0 < a) (hc : D.card = s) (hmD : m ∉ D) (hne : D ≠ packed s m) :
    (∑ a ∈ packed s m, a) < ∑ a ∈ D, a := by
  apply sum_strict_of_cutoff (hc.trans (packed_card hm hms).symm) hne (s+1)
  · intro a ha
    exact (𝒞.mp              (𝒱                       (𝒬.mp                ha).1)).2
  · intro a ha
    obtain ⟨haD,haE⟩ := 𝒬.mp                ha
    by_contra! ha'
    have hne' : a ≠ m := fun h => hmD (h ▸ haD)
    exact haE (𝒯.mpr                ⟨hne',𝒞.mpr              ⟨hp a haD,ha'⟩⟩)

private theorem same_card_other_contains_prefix {s k : ℕ} {D : Finset ℕ}
    (hks : k ≤ s+1) (hp : ∀ a ∈ D, 0 < a) (hc : D.card = s)
    (hsum : (∑ a ∈ D, a) + k = (s+2).choose 2) (hne : D ≠ packed s k) :
    𝒜          1 k ⊆ D := by
  intro m hm
  obtain ⟨hm0,hmk⟩ := 𝒞.mp              hm
  by_contra hmD
  have hms := hmk.trans hks
  have hsum' := packed_sum hm0 hms
  by_cases he : D = packed s m
  · rw [he] at hsum
    have heq : m = k := by omega
    exact hne (heq ▸ he)
  · have hl := packed_minimal hm0 hms hp hc hmD he
    omega

private theorem trim_card (D : Finset ℕ) : (trim D).card = D.card - 1 := by
  unfold trim
  split
  next h => exact 𝓙                        (𝒳               _ h)
  next h => rw [𝒩.mp                                h]; simp

private theorem trim_iterate_card (D : Finset ℕ) (i : ℕ) :
    ((trim^[i]) D).card = D.card - i := by
  induction i with
  | zero => simp
  | succ i ih => rw [𝒰                           , trim_card, ih]; omega

private theorem fails_of_max_gt {N : ℕ} {D : Finset ℕ} (hD : D.Nonempty)
    (hgt : N < D.max' hD) : fails (𝒜          1 N) D = 2^N := by
  have hnone (F : Finset ℕ) (hF : F ∈ (𝒜          1 N).powerset) : ¬ Below D F := by
    intro h
    let m := D.max' hD
    have hm : m ∈ D := 𝒳               _ _
    have hpos : 0 < tail D m := 𝒦.mpr              
      ⟨m,𝒢.mpr                 ⟨hm,le_rfl⟩⟩
    have hnext := h m hm
    have hempty : F.filter (fun y => m ≤ y) = ∅ := by
      apply 𝓊.mpr                                
      intro a ha
      obtain ⟨hmem,hge⟩ := 𝒢.mp                 ha
      have hle := (𝒞.mp              (𝒻.mp                   hF hmem)).2
      omega
    rw [show tail F m = 0 by simp [tail,hempty]] at hnext
    omega
  classical
  unfold fails
  rw [𝓉                         hnone,𝔅                   ]
  simp

private theorem iterate_score_expansion (base n : ℕ) (D : Finset ℕ)
    (hD : D ⊆ 𝒜          1 (base+1)) :
    fails (𝒜          1 (base+n)) D =
      ∑ i ∈ 𝒥            D.card, n.choose i * fails (𝒜          1 base) ((trim^[i]) D) := by
  let coeff (E : Finset ℕ) (i : ℕ) := fails (𝒜          1 base) ((trim^[i]) E)
  have splitSum (k : ℕ) {E : Finset ℕ} (he : E.Nonempty) :
      (∑ i ∈ 𝒥            E.card, k.choose i * coeff E i) =
        fails (𝒜          1 base) E +
          ∑ i ∈ 𝒥            (trim E).card, k.choose (i+1) * coeff (trim E) i := by
    have hc := 𝒦.mpr               he
    have heq : E.card = (trim E).card+1 := by rw [trim_card]; omega
    rw [heq,𝓆                     ,add_comm]
    simp only [coeff,𝔁                    ,id_eq,𝓦                    ,one_mul,
      𝒾                          ]
  change _ = ∑ i ∈ 𝒥            D.card, n.choose i * coeff D i
  induction n generalizing D with
  | zero =>
    by_cases he : D.Nonempty
    · rw [𝔦           ,splitSum 0 he]
      simp
    · rw [𝒩.mp                                he,fails_empty_right]
      simp
  | succ n ih =>
    by_cases he : D.Nonempty
    · have hd : D ⊆ 𝒜          1 (base+n+1) := fun a ha =>
        let hs := 𝒞.mp              (hD ha)
        𝒞.mpr              ⟨hs.1,by omega⟩
      rw [𝓵           ,fails_interval_succ hd,ih D hD,ih (trim D) ((trim_subset _).trans hD),
        splitSum (n+1) he,splitSum n he]
      simp_rw [𝒪                    ,add_mul,𝓍                     ]
      omega
    · rw [𝒩.mp                                he,fails_empty_right]
      simp

private def compactRowStep (N : ℕ) : List ℕ → List ℕ → List ℕ
  | m::ms, x::xs => (if N < m then 2^N else x+xs.headD 0) :: compactRowStep N ms xs
  | _, _ => []

private theorem compactRowStep_length (N : ℕ) (ms xs : List ℕ) (h : ms.length = xs.length) :
    (compactRowStep N ms xs).length = ms.length := by
  induction ms generalizing xs with
  | nil => simp [compactRowStep]
  | cons m ms ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hEq : ms.length = xs.length := by simpa using h
      simp [compactRowStep,ih xs hEq]

private theorem compactRowStep_get (N : ℕ) (ms xs : List ℕ) (h : ms.length = xs.length)
    (i : ℕ) (hi : i < ms.length) :
    (compactRowStep N ms xs)[i]?.getD 0 =
      if N < ms[i] then 2^N else xs[i]?.getD 0 + xs[i+1]?.getD 0 := by
  induction ms generalizing xs i with
  | nil => simp at hi
  | cons m ms ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have hEq : ms.length = xs.length := by simpa using h
      cases i with
      | zero => cases xs <;> rfl
      | succ i =>
        have hi' : i < ms.length := by simpa using hi
        simpa only [compactRowStep,𝕦                      ,𝕣                     ,
          Nat.succ_add] using ih xs hEq i hi'

private def compactRow (ms : List ℕ) : ℕ → List ℕ
  | 0 => ms.map fun _ => 1
  | N+1 => compactRowStep (N+1) ms (compactRow ms N)

private theorem compactRow_length (ms : List ℕ) (N : ℕ) :
    (compactRow ms N).length = ms.length := by
  induction N with
  | zero => simp [compactRow]
  | succ N ih =>
    rw [compactRow,compactRowStep_length]
    exact ih.symm

private def descendingParts (D : Finset ℕ) : List ℕ :=
  (𝔂             D.card).map fun i => ((trim^[i.val]) D).sup id

private theorem descendingParts_length (D : Finset ℕ) : (descendingParts D).length = D.card := by
  simp [descendingParts]

private theorem descendingParts_get (D : Finset ℕ) (i : ℕ) (hi : i < (descendingParts D).length)
    (h : ((trim^[i]) D).Nonempty) :
    (descendingParts D)[i] = ((trim^[i]) D).max' h := by
  simp only [descendingParts,𝕡               ,𝕢                    ]
  rw [𝓫                  ,𝓮                 ]
  rfl

private theorem compactRow_eq (D : Finset ℕ) (hp : ∀ a ∈ D, 0 < a) (N j : ℕ) :
    (compactRow (descendingParts D) N)[j]?.getD 0 =
      fails (𝒜          1 N) ((trim^[j]) D) := by
  induction N generalizing j with
  | zero =>
    have hl := compactRow_length (descendingParts D) 0
    rw [descendingParts_length] at hl
    by_cases hj : j < D.card
    · have hE : ((trim^[j]) D).Nonempty := by
        apply 𝒦.mp              
        rw [trim_iterate_card]
        omega
      have hgt := hp _ (trim_iterate_subset D j (𝒳               _ hE))
      rw [fails_of_max_gt hE hgt, pow_zero,compactRow,𝕤                ]
      rw [𝕥                        (by rw [descendingParts_length]; exact hj)]
      rfl
    · have he : (trim^[j]) D = ∅ := 𝓅.mp                   (by rw [trim_iterate_card]; omega)
      rw [he,fails_empty_right,𝔈                     (by omega)]
      rfl
  | succ N ih =>
    have hl := compactRow_length (descendingParts D) (N+1)
    rw [descendingParts_length] at hl
    by_cases hj : j < D.card
    · let E := (trim^[j]) D
      have hE : E.Nonempty := by
        apply 𝒦.mp              
        change ((trim^[j]) D).card > 0
        rw [trim_iterate_card]
        omega
      rw [compactRow,compactRowStep_get _ _ _ (compactRow_length _ _).symm j
        (by rw [descendingParts_length]; exact hj)]
      rw [descendingParts_get D j _ hE]
      split
      next hgt => exact (fails_of_max_gt hE hgt).symm
      next hle =>
        have hsub : E ⊆ 𝒜          1 (N+1) := fun a ha =>
          𝒞.mpr              ⟨hp a (trim_iterate_subset D j ha),
            (𝓀              _ _ ha).trans (by exact Nat.le_of_not_lt hle)⟩
        rw [ih j,ih (j+1),𝒰                           ,fails_interval_succ hsub]
    · have he : (trim^[j]) D = ∅ := 𝓅.mp                   (by rw [trim_iterate_card]; omega)
      rw [he,fails_empty_right,𝔈                     (by omega)]
      rfl

/-- Evaluate scores on large boards via a small initial row and a
binomial sum, avoiding a number of steps proportional to board size. -/
def compactScore (N : ℕ) (D : Finset ℕ) : ℕ :=
  if h : D.Nonempty then
    if D.max' h > N then 2^N else
      let base := D.max' h-1
      let row := compactRow (descendingParts D) base
      ((𝔂             D.card).map fun i =>
        𝓖               (N-base) i.val * (row[i.val]?.getD 0)).sum
  else 0

theorem compactScore_eq_fails (N : ℕ) (D : Finset ℕ) (hpos : ∀ a ∈ D, 0 < a) :
    compactScore N D = fails (𝒜          1 N) D := by
  by_cases he : D.Nonempty
  · rw [compactScore,dif_pos he]
    split
    next hgt => exact (fails_of_max_gt he hgt).symm
    next hmax =>
      let base := D.max' he-1
      have hbase : base ≤ N := by dsimp [base]; omega
      have hd : D ⊆ 𝒜          1 (base+1) := by
        intro a ha
        have hle := 𝓀              _ _ ha
        refine 𝒞.mpr              ⟨hpos a ha,?_⟩
        dsimp [base]
        omega
      have hx := iterate_score_expansion base (N-base) D hd
      rw [𝓛                 hbase] at hx
      rw [hx]
      change ((𝔂             D.card).map (fun i : Fin D.card =>
        𝓖               (N-base) i.val * (compactRow (descendingParts D) base)[i.val]?.getD 0)).sum = _
      simp_rw [compactRow_eq D hpos,𝓖              ,← 𝓥                                        ]
      rw [𝔭               ]
      rfl
  · rw [compactScore,dif_neg he,𝒩.mp                                he,fails_empty_right]

private theorem one_le_fails (m : ℕ) {D : Finset ℕ} (hD : D.Nonempty) :
    1 ≤ fails (𝒜          1 m) D := by
  have h := fails_strict_of_below (𝓬                   (𝒜          1 m))
    (show Below ∅ D from fun x hx => (𝓪                   x hx).elim)
    (show ¬ Below D ∅ from by
      intro h
      obtain ⟨x,hx⟩ := hD
      have hpos : 0 < tail D x := 𝒦.mpr               ⟨x,𝒢.mpr                 ⟨hx,le_rfl⟩⟩
      have hbad := h x hx
      rw [show tail ∅ x = 0 by simp [tail]] at hbad
      omega)
  exact 𝔚                 (by simpa only [fails_empty_right] using h)

/-- A lower binomial bound obtained from the recurrence by always using
the last deadline. The maximum part may equal `base+1`. -/
theorem binomial_le_fails (base n : ℕ) {D : Finset ℕ} (hD : D.Nonempty)
    (hbound : D ⊆ 𝒜          1 (base+1)) :
    n.choose (D.card-1) ≤ fails (𝒜          1 (base+n)) D := by
  induction n generalizing D with
  | zero =>
    by_cases hc : D.card = 1
    · simpa [hc] using one_le_fails base hD
    · have hcard := 𝒦.mpr               hD
      simp [𝔄                        (by omega : 0 < D.card-1)]
  | succ n ih =>
    by_cases hc : D.card = 1
    · simpa [hc] using one_le_fails (base+(n+1)) hD
    have hcard := 𝒦.mpr               hD
    have htrim : (trim D).Nonempty := 𝒦.mp               (by rw [trim_card]; omega)
    have hsub : D ⊆ 𝒜          1 (base+n+1) := by
      intro a ha
      obtain ⟨hl,hu⟩ := 𝒞.mp              (hbound ha)
      exact 𝒞.mpr              ⟨hl,by omega⟩
    have hr := ih hD hbound
    have ht := ih htrim ((trim_subset _).trans hbound)
    rw [show base+n.succ = base+n+1 by omega, fails_interval_succ hsub]
    rw [show D.card-1 = (D.card-2)+1 by omega, 𝒪                     n (D.card-2)]
    have hC : (trim D).card-1 = D.card-2 := by rw [trim_card]; omega
    rw [hC] at ht
    rw [show D.card-2+1 = D.card-1 by omega]
    exact (add_le_add ht hr).trans_eq (𝓂            _ _)

private noncomputable def firstWeight (D : Finset ℕ) : ℕ := by
  classical
  exact if h : D.Nonempty then 2^(D.max' h-1) else 0

/-- The binomial upper polynomial has one term per part, in decreasing order. -/
noncomputable def upperPolynomial (N : ℕ) (D : Finset ℕ) : ℕ :=
  ∑ i ∈ 𝒥            D.card, firstWeight ((trim^[i]) D) * N.choose i

private theorem upperPolynomial_decompose (N : ℕ) {D : Finset ℕ} (hD : D.Nonempty) :
    upperPolynomial N D = firstWeight D +
      ∑ i ∈ 𝒥            (trim D).card, firstWeight ((trim^[i]) (trim D)) * N.choose (i+1) := by
  have hc := 𝒦.mpr               hD
  have he : D.card = (trim D).card+1 := by rw [trim_card]; omega
  unfold upperPolynomial
  rw [he, 𝓆                     , add_comm]
  simp only [𝔁                    , id_eq, 𝓦                    , mul_one,
    𝒾                          ]

private theorem upperPolynomial_succ (N : ℕ) {D : Finset ℕ} (hD : D.Nonempty) :
    upperPolynomial (N+1) D = upperPolynomial N D + upperPolynomial N (trim D) := by
  rw [upperPolynomial_decompose (N+1) hD, upperPolynomial_decompose N hD]
  simp_rw [𝒪                    , mul_add, 𝓍                     ]
  unfold upperPolynomial
  omega

theorem fails_le_upperPolynomial (N : ℕ) (D : Finset ℕ) (hpos : ∀ a ∈ D, 0 < a) :
    fails (𝒜          1 N) D ≤ upperPolynomial N D := by
  induction N generalizing D with
  | zero =>
    by_cases hD : D.Nonempty
    · rw [upperPolynomial_decompose 0 hD]
      have htotal := aboveCount_add_fails (𝒜          1 0) D
      have hone : 1 ≤ firstWeight D := by
        rw [firstWeight, dif_pos hD]
        exact 𝔚                 (by positivity)
      rw [show (𝒜          1 0 : Finset ℕ).card = 0 by simp, pow_zero] at htotal
      omega
    · rw [𝒩.mp                                hD, fails_empty_right]
      exact 𝒿           _
  | succ N ih =>
    by_cases hD : D.Nonempty
    · by_cases hmax : D.max' hD ≤ N+1
      · have hD' : D ⊆ 𝒜          1 (N+1) := by
          intro a ha
          exact 𝒞.mpr              ⟨hpos a ha,(𝓀              _ _ ha).trans hmax⟩
        rw [fails_interval_succ hD',upperPolynomial_succ N hD]
        exact add_le_add (ih D hpos) (ih (trim D) (fun a ha => hpos a (trim_subset _ ha)))
      · have htotal := aboveCount_add_fails (𝒜          1 (N+1)) D
        have hpow : 2^(N+1) ≤ firstWeight D := by
          rw [firstWeight, dif_pos hD]
          exact 𝓔                    (by decide : 0 < 2) (by omega)
        rw [upperPolynomial_decompose (N+1) hD]
        simp at htotal
        omega
    · rw [𝒩.mp                                hD, fails_empty_right]
      exact 𝒿           _

private theorem trim_mem_lt_removed {E : Finset ℕ} {a b : ℕ}
    (ha : a ∈ trim E) (hb : b ∈ E) (hb' : b ∉ trim E) : a < b := by
  have hE : E.Nonempty := ⟨b,hb⟩
  rw [trim,dif_pos hE] at ha hb'
  have he : b = E.max' hE := by
    by_contra hn
    exact hb' (𝒯.mpr                ⟨hn,hb⟩)
  obtain ⟨hne,haE⟩ := 𝒯.mp                ha
  rw [he]
  exact lt_of_le_of_ne (𝓀              _ _ haE) hne

private theorem trim_iterate_mem_lt_removed (D : Finset ℕ) (i : ℕ) {a b : ℕ}
    (ha : a ∈ (trim^[i]) D) (hb : b ∈ D) (hb' : b ∉ (trim^[i]) D) :
    a < b := by
  induction i with
  | zero => exact (hb' hb).elim
  | succ i ih =>
    rw [𝒰                           ] at ha hb'
    by_cases he : b ∈ (trim^[i]) D
    · exact trim_mem_lt_removed ha he hb'
    · exact ih (trim_subset _ ha) he

private theorem sum_lower_bound_with_floor (A : Finset ℕ) {m : ℕ}
    (hm : 0 < m) (hA : ∀ a ∈ A, m ≤ a) :
    A.card*m + A.card.choose 2 ≤ ∑ a ∈ A, a := by
  let B := A.image (fun a => a-(m-1))
  have hinj : 𝔪         (fun a : ℕ => a-(m-1)) A := by
    intro x hx y hy he
    have hx' := hA x hx
    have hy' := hA y hy
    change x-(m-1) = y-(m-1) at he
    omega
  have hc : B.card = A.card := 𝓻                          hinj
  have hp (b : ℕ) (hb : b ∈ B) : 0 < b := by
    obtain ⟨a,ha,rfl⟩ := 𝓳.mp                hb
    have := hA a ha
    omega
  have hb := initial_interval_minimal B hp
  rw [hc] at hb
  have hsum : (∑ a ∈ B, a) + A.card*(m-1) = ∑ a ∈ A, a := by
    dsimp only [B]
    rw [𝔰                hinj]
    have he : ∑ _ ∈ A, (m-1) = A.card*(m-1) := by simp
    rw [← he,← 𝓍                     ]
    exact 𝓱                rfl fun a ha => by
      have := hA a ha
      omega
  have hchoose := 𝒪                     A.card 1
  rw [𝒲                   ] at hchoose
  change (A.card+1).choose 2 = A.card + A.card.choose 2 at hchoose
  have hmul : A.card*(m-1) + A.card = A.card*m := by
    conv_rhs => rw [← 𝒷                  hm, 𝓺          , 𝔨          ]
  omega

/-- The (i+1)-st largest positive part is bounded using the sum of the
larger and smaller parts of the shape. -/
theorem trimmed_max_le_rank_cap {D : Finset ℕ} (hpos : ∀ a ∈ D, 0 < a)
    (i : ℕ) (hi : i < D.card) (hE : ((trim^[i]) D).Nonempty) :
    ((trim^[i]) D).max' hE ≤
      ((∑ a ∈ D, a) - (i+1).choose 2 - (D.card-i).choose 2) / (i+1) := by
  let E := (trim^[i]) D
  let m := E.max' hE
  let small := trim E
  let large := D \ small
  have hm : m ∈ E := 𝒳               _ _
  have hmp := hpos m (trim_iterate_subset D i hm)
  have hsmallD : small ⊆ D := (trim_subset E).trans (trim_iterate_subset D i)
  have hs : small.card = D.card-(i+1) := by
    change (trim ((trim^[i]) D)).card = _
    rw [← 𝒰                            trim i D,trim_iterate_card]
  have hl : large.card = i+1 := by
    have := 𝒵                                  hsmallD
    change large.card + small.card = D.card at this
    omega
  have hgeom (a : ℕ) (ha : a ∈ large) : m ≤ a := by
    obtain ⟨haD,haNot⟩ := 𝒬.mp                ha
    by_cases haE : a ∈ E
    · change a ∉ trim E at haNot
      rw [trim,dif_pos hE] at haNot
      by_contra! hlt
      exact haNot (𝒯.mpr                ⟨ne_of_lt hlt,haE⟩)
    · exact (trim_iterate_mem_lt_removed D i hm haD haE).le
  have hsum := 𝓜                (f := id) hsmallD
  change (∑ a ∈ large, a) + (∑ a ∈ small, a) = ∑ a ∈ D, a at hsum
  have hlarge := sum_lower_bound_with_floor large hmp hgeom
  rw [hl] at hlarge
  have hlower := initial_interval_minimal small (fun a ha => hpos a (hsmallD ha))
  rw [hs, show D.card-(i+1)+1 = D.card-i by omega] at hlower
  change m ≤ _
  rw [𝓒                     (by omega : 0 < i+1)]
  rw [𝓗           ]
  omega

private theorem choose_two_add (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [𝓵           ,𝒪                     (a+b) 1,𝒪                     b 1]
    simp only [𝒲                   ]
    rw [ih]
    ring

theorem trimmed_max_le_slack {D : Finset ℕ} (hpos : ∀ a ∈ D, 0 < a)
    {i h : ℕ} (he : ((trim^[i]) D).Nonempty)
    (hsum : (∑ a ∈ D, a) = (D.card+1).choose 2 + h) :
    ((trim^[i]) D).max' he ≤ D.card-i + h/(i+1) := by
  have hcard := 𝒦.mpr               he
  rw [trim_iterate_card] at hcard
  have hi : i < D.card := by omega
  have hx := trimmed_max_le_rank_cap hpos i hi he
  have hchoose := choose_two_add (i+1) (D.card-i)
  rw [show i+1+(D.card-i) = D.card+1 by omega] at hchoose
  rw [hsum,hchoose] at hx
  have hsub : ((i+1).choose 2 + (D.card-i).choose 2 + (i+1)*(D.card-i) + h -
        (i+1).choose 2 - (D.card-i).choose 2) = (i+1)*(D.card-i)+h := by omega
  rw [hsub] at hx
  have hm : 0 < i+1 := by omega
  calc
    _ ≤ ((i+1)*(D.card-i)+h)/(i+1) := hx
    _ = _ := by rw [𝓂           , Nat.add_mul_div_left _ _ hm, 𝓂           ]

theorem trimmed_max_add_index_le {D : Finset ℕ} {ceiling : ℕ}
    (hcap : ∀ a ∈ D, a ≤ ceiling) (i : ℕ) (he : ((trim^[i]) D).Nonempty) :
    ((trim^[i]) D).max' he + i ≤ ceiling := by
  let E := (trim^[i]) D
  let m := E.max' he
  have hm : m ∈ E := 𝒳               _ _
  have hm' := hcap m (trim_iterate_subset D i hm)
  have hR : D \ E ⊆ 𝒜          (m+1) ceiling := by
    intro a ha
    obtain ⟨haD,haE⟩ := 𝒬.mp                ha
    exact 𝒞.mpr              ⟨trim_iterate_mem_lt_removed D i hm haD haE,hcap a haD⟩
  have hc := 𝒽                   hR
  have hE : E.card = D.card-i := trim_iterate_card D i
  have hcard := 𝒦.mpr               he
  change 0 < E.card at hcard
  change m ≤ ceiling at hm'
  simp only [Nat.card_Icc] at hc
  rw [𝓹                           (trim_iterate_subset D i),← show E = (trim^[i]) D from rfl] at hc
  change m+i ≤ ceiling
  omega

def rankCap (d rank deleted N : ℕ) : ℕ :=
  ∑ i ∈ 𝒥            (rank-deleted),
    2^((d-(deleted+i+1).choose 2-(rank-(deleted+i)).choose 2)/(deleted+i+1)-1) * 𝓖               N i

theorem fails_trim_le_rankCap (D : Finset ℕ) (hpos : ∀ a ∈ D, 0 < a)
    (N deleted : ℕ) :
    fails (𝒜          1 N) ((trim^[deleted]) D) ≤ rankCap (∑ a ∈ D, a) D.card deleted N := by
  let E := (trim^[deleted]) D
  refine (fails_le_upperPolynomial N E (fun a ha => hpos a (trim_iterate_subset D deleted ha))).trans ?_
  unfold upperPolynomial rankCap
  rw [show E.card = D.card-deleted from trim_iterate_card D deleted]
  apply 𝒴                
  intro i hi
  have hi' : deleted+i < D.card := by
    have := 𝒶.mp                hi
    omega
  have he : (trim^[i]) E = (trim^[deleted+i]) D := by
    change (trim^[i]) ((trim^[deleted]) D) = _
    rw [𝓂            deleted i,𝔫                         ]
  have hnon : ((trim^[deleted+i]) D).Nonempty := by
    apply 𝒦.mp              
    rw [trim_iterate_card]
    omega
  rw [he,firstWeight,dif_pos hnon, 𝓖              , ← 𝓥                                        ]
  exact 𝓃                    _ (𝓔                    (by decide : 0 < 2)
    (Nat.sub_le_sub_right (trimmed_max_le_rank_cap hpos _ hi' hnon) 1))

theorem fails_interval_mono {M N : ℕ} (hle : M ≤ N) (D : Finset ℕ) :
    fails (𝒜          1 M) D ≤ fails (𝒜          1 N) D := by
  classical
  unfold fails
  apply 𝒽                  
  apply 𝓸                          
  apply 𝔷.mpr                   
  intro x hx
  obtain ⟨hp,hu⟩ := 𝒞.mp              hx
  exact 𝒞.mpr              ⟨hp,hu.trans hle⟩

theorem fails_singleton {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N+1) :
    fails (𝒜          1 N) {d} = 2^(d-1) := by
  have hm : ({d} : Finset ℕ).Nonempty := 𝔴                         d
  have hmax : ({d} : Finset ℕ).max' hm = d := 𝕊                     d
  have htrim : trim ({d} : Finset ℕ) = ∅ := by simp [trim,hm,hmax]
  have base : fails (𝒜          1 (d-1)) {d} = 2^(d-1) :=
    fails_of_max_gt hm (by omega)
  have aux (k : ℕ) : fails (𝒜          1 (d-1+k)) {d} = 2^(d-1) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      rw [𝓵           , fails_interval_succ
        (𝓷.mpr                           (𝒞.mpr              ⟨hd,by omega⟩))]
      rw [ih,htrim,fails_empty_right,𝔦           ]
  have h : d-1+(N-(d-1)) = N := by omega
  rw [← h]
  exact aux _

/-- A single lower check and one check for each nonempty trimmed
shape suffice for all board sizes of a fixed deficit. -/
theorem fixed_deficit_certificate {d K : ℕ} {D P : Finset ℕ}
    (hd : 0 < d) (hdK : d ≤ K) (hD : D ⊆ 𝒜          1 d) (hP : P ⊆ 𝒜          1 d)
    (hbelow : d < K → fails (𝒜          1 (K-1)) D ≤ 2^(d-1))
    (habove : ∀ j < D.card, fails (𝒜          1 K) ((trim^[j]) D) ≤
      fails (𝒜          1 K) ((trim^[j]) P)) :
    ∀ N ≥ d, fails (𝒜          1 N) D ≤ max (fails (𝒜          1 N) ({d} : Finset ℕ))
      (fails (𝒜          1 N) P) := by
  intro N hN
  by_cases hk : N < K
  · refine (fails_interval_mono (show N ≤ K-1 by omega) D).trans ?_
    rw [fails_singleton hd (by omega)]
    exact (hbelow (hN.trans_lt hk)).trans (le_max_left _ _)
  · have hsub : 𝒜          1 d ⊆ 𝒜          1 K := by
      intro a ha
      have h := 𝒞.mp              ha
      exact 𝒞.mpr              ⟨h.1, h.2.trans hdK⟩
    refine (tail_comparison_propagates (hD.trans hsub) (hP.trans hsub) ?_ N (by omega)).trans
      (le_max_right _ _)
    intro j
    by_cases hj : j < D.card
    · exact habove j hj
    · have he : (trim^[j]) D = ∅ := 𝓅.mp                   (by rw [trim_iterate_card]; omega)
      rw [he,fails_empty_right]
      exact 𝒿           _

/-- Enumerate finite sets of the given sum and rank under a ceiling. -/
def shapesOfRank (total ceiling : ℕ) : ℕ → List (Finset ℕ)
  | 0 => if total = 0 then [∅] else []
  | r+1 =>
    let upper := min ceiling (total-(r+1).choose 2)
    (𝕝           (r+1) (upper+1-(r+1))).flatMap fun part =>
      (shapesOfRank (total-part) (part-1) r).map (insert part)

theorem mem_shapesOfRank {D : Finset ℕ} (hpos : ∀ a ∈ D, 0 < a)
    {ceiling : ℕ} (hcap : ∀ a ∈ D, a ≤ ceiling) :
    D ∈ shapesOfRank (∑ a ∈ D, a) ceiling D.card := by
  generalize he : D.card = r
  induction r generalizing D ceiling with
  | zero =>
    rw [𝓅.mp                   he]
    simp [shapesOfRank]
  | succ r ih =>
    have hD := 𝒦.mp               (show 0 < D.card by omega)
    let m := D.max' hD
    have hm : m ∈ D := 𝒳               _ _
    have hc := hcap m hm
    let T := trim D
    have hT : T.card = r := by
      change (trim D).card = r
      rw [trim_card, he]
      omega
    have ht : ∀ a ∈ T, a ≤ m-1 := by
      intro a ha
      have h' : m ∉ T := by simp [T,trim,hD,m]
      have := trim_mem_lt_removed ha hm h'
      omega
    have hpp : ∀ a ∈ T, 0 < a := fun a ha => hpos a (trim_subset _ ha)
    have hmin := initial_interval_minimal T hpp
    rw [hT] at hmin
    have hs : (∑ a ∈ T, a) + m = ∑ a ∈ D, a := by
      simp only [T,trim,dif_pos hD]
      exact 𝓣                    (f := fun a : ℕ => a) D hm
    have hle : r+1 ≤ m := by
      have hsub : D ⊆ 𝒜          1 m := fun a ha =>
        𝒞.mpr              ⟨hpos a ha, 𝓀              _ _ ha⟩
      have h := 𝒽                   hsub
      simpa [he] using h
    have hupper : m ≤ min ceiling ((∑ a ∈ D, a)-(r+1).choose 2) :=
      le_min hc (by omega)
    rw [shapesOfRank]
    apply 𝕠.mpr               
    refine ⟨m,?_,?_⟩
    · rw [𝕞              ]
      refine ⟨m-(r+1),by omega,?_⟩
      simp
      omega
    apply 𝕟.mpr           
    refine ⟨T,?_,?_⟩
    · have h := ih hpp ht hT
      rwa [show (∑ a ∈ D, a)-m = ∑ a ∈ T, a by omega]
    · simp only [T,trim,dif_pos hD]
      exact 𝔉                   hm

private theorem trim_retains_initial {D I : Finset ℕ} (hI : I ⊆ D)
    (horder : ∀ a ∈ I, ∀ b ∈ D \ I, a < b)
    {j : ℕ} (hj : D.card = I.card+j) : (trim^[j]) D = I := by
  induction j generalizing D with
  | zero =>
    change D = I
    exact (𝓐                              hI (by omega)).symm
  | succ j ih =>
    have hn : D.Nonempty := 𝒦.mp               (by omega)
    have hmax : D.max' hn ∉ I := by
      intro hd
      have hni : ¬D ⊆ I := fun h => by
        have := 𝒽                   h
        omega
      obtain ⟨b,hb,hb'⟩ := 𝔹.mp                 hni
      exact (not_lt_of_ge (𝓀              _ b hb)) (horder _ hd b (𝒬.mpr                ⟨hb,hb'⟩))
    have hsub : I ⊆ trim D := by
      rw [trim, dif_pos hn]
      intro a ha
      exact 𝒯.mpr                ⟨fun he => hmax (he ▸ ha), hI ha⟩
    rw [𝒾                          ]
    refine ih hsub (fun a ha b hb => horder a ha b ?_) (by rw [trim_card]; omega)
    exact 𝒬.mpr                ⟨trim_subset _ (𝒬.mp                hb).1,(𝒬.mp                hb).2⟩

private theorem prefix_is_below_shifted {k : ℕ} (hk : 0 < k) :
    Below (𝒜          1 k) (packed k k) ∧ ¬ Below (packed k k) (𝒜          1 k) := by
  let I := 𝒜          1 (k-1)
  have hleft : 𝒜          1 k = insert k I := by
    ext a
    simp [I, 𝒞             ]
    omega
  have hright : packed k k = insert (k+1) I := by
    ext a
    simp [I, packed, 𝒞             ]
    omega
  have hno₁ : k ∉ I := by simp [I]; omega
  have hno₂ : k+1 ∉ I := by simp [I]
  refine ⟨?_,?_⟩
  · intro x hx
    have hle := (𝒞.mp              hx).2
    rw [hleft, hright, tail_insert_of_le hno₁ hle, tail_insert_of_le hno₂ (by omega)]
  · intro h
    have hm : k+1 ∈ packed k k := hright.symm ▸ 𝔃                      _ _
    have htail : tail (𝒜          1 k) (k+1) = 0 := by
      unfold tail
      apply 𝓅.mpr                  
      ext a
      simp only [𝒢                , 𝒞             , 𝓪                  , iff_false]
      omega
    have hbad := h (k+1) hm
    rw [htail, hright, tail_insert_of_le hno₂ le_rfl] at hbad
    omega

/-- A successful subset needs at least as many elements as the shape.
Bound the number of possible complements by a binomial sum. -/
theorem aboveCount_le_pow (N : ℕ) (D : Finset ℕ) (hpos : ∀ a ∈ D, 0 < a) :
    aboveCount (𝒜          1 N) D ≤ (N+1)^(N-D.card) := by
  classical
  let B := 𝒜          1 N
  let m := N-D.card
  let Good := B.powerset.filter (fun F => Below D F)
  let Small := (𝒥            (m+1)).biUnion (fun i => B.powersetCard i)
  have hc : B.card = N := by simp [B]
  have hGood : {F : Finset ℕ | F ⊆ B ∧ Below D F} = ↑Good := by
    ext F
    simp [Good,𝒻                  ]
  have hsub (F : Finset ℕ) (hF : F ∈ Good) : F ⊆ B :=
    𝒻.mp                   (𝒢.mp                 hF).1
  have hmap : Set.MapsTo (fun F => B \ F) (↑Good : Set (Finset ℕ)) ↑Small := by
    intro F hF
    have hFB := hsub F hF
    have hbelow := (𝒢.mp                 (show F ∈ Good from hF)).2
    have ht := (below_iff_all_tails.mp hbelow) 1
    have htD : tail D 1 = D.card := by
      unfold tail
      rw [𝓉                         (fun a ha => show 1 ≤ a from hpos a ha)]
    have htF : tail F 1 = F.card := by
      unfold tail
      rw [𝓉                         (fun a ha => (𝒞.mp              (hFB ha)).1)]
    rw [htD,htF] at ht
    have hsmall : (B \ F).card ≤ m := by
      rw [𝓹                           hFB,hc]
      exact Nat.sub_le_sub_left ht N
    exact 𝕆.mpr                  ⟨(B \ F).card,𝒶.mpr                (by omega),
      𝕃.mpr                       ⟨𝒹                  ,rfl⟩⟩
  have hinj : 𝔪         (fun F => B \ F) (↑Good : Set (Finset ℕ)) := by
    intro F hF G hG h
    have hg := congrArg (fun H : Finset ℕ => B \ H) h
    simpa only [𝒸                          (hsub F hF),
      𝒸                          (hsub G hG)] using hg
  change {F : Finset ℕ | F ⊆ B ∧ Below D F}.ncard ≤ (N+1)^m
  rw [hGood,𝔏                   ]
  calc
    Good.card ≤ Small.card := 𝕗                            _ hmap hinj
    _ ≤ ∑ i ∈ 𝒥            (m+1), (B.powersetCard i).card := 𝕚                     
    _ = ∑ i ∈ 𝒥            (m+1), N.choose i := by simp [𝕕                       ,hc]
    _ ≤ ∑ i ∈ 𝒥            (m+1), N^i * 1^(m-i) * m.choose i := by
      apply 𝒴                
      intro i hi
      have hi' : i ≤ m := by have := 𝒶.mp                hi; omega
      simpa only [one_pow,mul_one] using (Nat.choose_le_pow N i).trans
        (Nat.le_mul_of_pos_right _ (𝓘              hi'))
    _ = (N+1)^m := (add_pow N 1 m).symm

theorem fails_le_add_power (N : ℕ) (D P : Finset ℕ) (hpos : ∀ a ∈ P, 0 < a) :
    fails (𝒜          1 N) D ≤ fails (𝒜          1 N) P + (N+1)^(N-P.card) := by
  have hd := aboveCount_add_fails (𝒜          1 N) D
  have hp := aboveCount_add_fails (𝒜          1 N) P
  have hb := aboveCount_le_pow N P hpos
  omega

/-- Moving only the largest required part from k to k+1 creates
exactly one additional failure on any board containing the prefix. -/
theorem shifted_prefix_one_extra_failure {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    fails (𝒜          1 N) (packed k k) = fails (𝒜          1 N) (𝒜          1 k) + 1 := by
  classical
  let B := 𝒜          1 N
  let I := 𝒜          1 k
  let P := packed k k
  let low := B.powerset.filter (fun F => ¬ Below I F)
  let high := B.powerset.filter (fun F => ¬ Below P F)
  obtain ⟨hIP,hPI⟩ := prefix_is_below_shifted hk
  have hsub : low ⊆ high := by
    intro F hF
    obtain ⟨hb,hnot⟩ := 𝒢.mp                 hF
    exact 𝒢.mpr                 ⟨hb, fun h => hnot (below_trans hIP h)⟩
  have hsingle : high \ low = {I} := by
    ext F
    simp only [high,low,𝒬               ,𝒢                ,𝒻                  ,𝓓                   ]
    constructor
    · rintro ⟨⟨hFB,hnot⟩,hnot'⟩
      have hIF : Below I F := by by_contra h; exact hnot' ⟨hFB,h⟩
      let J := 𝒜          1 (k-1)
      have hI : I = insert k J := by
        ext a
        simp only [I,J,𝒞             ,𝓌                ]
        omega
      have hP : P = insert (k+1) J := by
        ext a
        simp only [P,J,packed,𝒞             ,𝓌                ,𝒯               ]
        omega
      have hkJ : k ∉ J := by simp [J]; omega
      have hkJ' : k+1 ∉ J := by simp [J]
      have hFmax : ∀ a ∈ F, a ≤ k := by
        intro a ha
        by_contra! hlarge
        apply hnot
        intro x hx
        rw [hP,𝓌                ] at hx
        rcases hx with rfl | hx
        · have h0 : tail J (k+1) = 0 := by
            unfold tail
            apply 𝓅.mpr                  
            ext y
            simp only [J,𝒢                ,𝒞             ,𝓪                  ,iff_false]
            omega
          rw [hP,tail_insert_of_le hkJ' le_rfl,h0]
          exact 𝒦.mpr               ⟨a,𝒢.mpr                 ⟨ha,by omega⟩⟩
        · have hpos := (𝒞.mp              hx).1
          have hle := (𝒞.mp              hx).2
          have hxI : x ∈ I := 𝒞.mpr              ⟨hpos,by omega⟩
          have ht := hIF x hxI
          rw [hI,tail_insert_of_le hkJ (by omega)] at ht
          rwa [hP,tail_insert_of_le hkJ' (by omega)]
      have hFI : F ⊆ I := fun a ha =>
        𝒞.mpr              ⟨(𝒞.mp              (hFB ha)).1,hFmax a ha⟩
      apply 𝓐                              hFI
      have ht := hIF 1 (𝒞.mpr              ⟨le_rfl,hk⟩)
      have htail {E : Finset ℕ} (hE : E ⊆ I) : tail E 1 = E.card := by
        unfold tail
        rw [𝓉                         (fun a ha => (𝒞.mp              (hE ha)).1)]
      rwa [htail (Finset.Subset.refl I),htail hFI] at ht
    · rintro rfl
      refine ⟨⟨?_,hPI⟩,fun h => h.2 (fun _ _ => le_rfl)⟩
      intro a ha
      obtain ⟨hlo,hhi⟩ := 𝒞.mp              ha
      exact 𝒞.mpr              ⟨hlo,hhi.trans hkN⟩
  have hc := 𝒵                                  hsub
  rw [hsingle,𝕔                    ] at hc
  change 1 + fails B I = fails B P at hc
  change fails B P = fails B I + 1
  omega

private theorem packed_complement {N s k : ℕ} (hk : 0 < k) (hks : k ≤ s+1)
    (hN : s+2 ≤ N) :
    𝒜          1 N \ packed s k = 𝒜          (s+2) N ∪ {k} := by
  ext a
  simp only [packed, 𝒬               , 𝒞             , 𝒯               ,
    𝕂               , 𝓓                   ]
  omega

private theorem exists_packed_parameters (d : ℕ) :
    ∃ s k : ℕ, 0 < k ∧ k ≤ s+1 ∧ d+k = (s+2).choose 2 := by
  have hx : ∃ r : ℕ, d < (r+1).choose 2 := by
    refine ⟨d+1, ?_⟩
    rw [← sum_interval_eq_choose]
    exact (𝔛                d).trans_le
      (𝓁                    (f := fun x : ℕ => x) (fun x _ => 𝒿           x)
        (𝒞.mpr              ⟨by omega,le_rfl⟩))
  let r := Nat.find hx
  have hr : d < (r+1).choose 2 := Nat.find_spec hx
  have hpos : 0 < r := by
    by_contra! hn
    have hz : r = 0 := by omega
    rw [hz] at hr
    norm_num at hr
  let s := r-1
  have hs : s+1 = r := by dsimp [s]; omega
  have hT : d < (s+2).choose 2 := by simpa only [show s+2 = r+1 by omega] using hr
  have hT' : (s+1).choose 2 ≤ d := by
    apply le_of_not_gt
    exact Nat.find_min hx (by dsimp [s,r]; omega)
  have hstep : (s+2).choose 2 = (s+1).choose 2 + (s+1) := by
    rw [show s+2 = (s+1)+1 by omega, 𝒪                     (s+1) 1,
      𝒲                   ]
    exact 𝓂            _ _
  exact ⟨s, (s+2).choose 2-d, by omega, by omega, by omega⟩

def ExtremalShape (N : ℕ) (large : Finset ℕ) : Prop :=
  (∃ i ≤ N, large = (𝒜          1 N).erase i) ∨
  (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧
    large = 𝒜          j N ∪ (if k = 0 then ∅ else {k}))

private theorem singleton_candidate {N d : ℕ} (hd : 0 < d) (hN : d ≤ N) :
    {d} ⊆ 𝒜          1 N ∧ ExtremalShape N (𝒜          1 N \ {d}) := by
  refine ⟨𝓷.mpr                           (𝒞.mpr              ⟨hd,hN⟩), Or.inl ⟨d,hN,?_⟩⟩
  exact 𝔵                               (s := 𝒜          1 N) (a := d)

private theorem packed_candidate {N s k d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (hdN : d ≤ N) (hdT : d < (N+1).choose 2)
    (hk : 0 < k) (hks : k ≤ s+1) (hparam : d+k = (s+2).choose 2) :
    packed s k ⊆ 𝒜          1 N ∧ ExtremalShape N (𝒜          1 N \ packed s k) := by
  have hTri : (s+1).choose 2 ≤ d := by
    have h := 𝒪                     (s+1) 1
    rw [𝒲                   ] at h
    change (s+2).choose 2 = (s+1) + (s+1).choose 2 at h
    omega
  have hcard : s+1 ≤ N := by
    by_contra! h
    have h' := 𝓈                    2 (show N+1 ≤ s+1 from by omega)
    omega
  have hsub : packed s k ⊆ 𝒜          1 N := by
    intro a ha
    have hab := 𝒞.mp              (𝒱                       ha)
    exact 𝒞.mpr              ⟨hab.1,hab.2.trans hcard⟩
  refine ⟨hsub,?_⟩
  by_cases hn : s+2 ≤ N
  · exact Or.inr ⟨s+2,k,by omega,hn,by omega,by simpa [hk.ne'] using packed_complement hk hks hn⟩
  have he : N = s+1 := by omega
  have hsingleton : 𝒜          1 N \ packed s k = {k} := by
    rw [he]
    ext a
    simp only [packed, 𝒬               , 𝒞             , 𝒯               , 𝓓                   ]
    omega
  have hs : s ≤ 2 := by
    by_contra! hn'
    have hlt : s+1 < (s+1).choose 2 := by
      rw [← sum_interval_eq_choose]
      have hbig : ({1,2,s} : Finset ℕ) ⊆ 𝒜          1 s := by
        intro a ha
        simp only [𝓌                , 𝓓                   ] at ha
        rcases ha with rfl | rfl | rfl <;> exact 𝒞.mpr              ⟨by omega,by omega⟩
      have hsum' : ∑ a ∈ ({1,2,s} : Finset ℕ), a = 1+2+s := by
        simp [show 1 ≠ s by omega, show 2 ≠ s by omega]
        omega
      have hle := 𝔯                           hbig (f := fun a : ℕ => a)
      rw [hsum'] at hle
      omega
    omega
  interval_cases s
  · norm_num at hparam
    omega
  · have hNd : N = 2 := by omega
    have hk' : k ≤ 2 := by omega
    interval_cases k
    · exact Or.inl ⟨2,by omega,by rw [hsingleton, hNd]; decide⟩
    · exact Or.inl ⟨1,by omega,by rw [hsingleton, hNd]; decide⟩
  · have hk' : k = 3 := by
      have hh : (2+2:ℕ).choose 2 = 6 := by decide
      change d+k = (2+2:ℕ).choose 2 at hparam
      rw [hh] at hparam
      omega
    exact Or.inr ⟨3,0,by decide,by omega,by decide,by
      rw [hsingleton, hk', show N = 3 by omega]; decide⟩

private def certificateCutoff (d : ℕ) : ℕ :=
  ([1, 2, 3, 6, 8, 8, 11, 15, 17, 15, 19, 23,
    29, 31, 26, 31, 36, 43, 50, 52, 43, 49, 56, 65,
    74, 84, 86, 70, 78, 87, 98, 109, 123, 137, 138, 111,
    122, 134, 148, 163, 180, 198, 218, 220, 173, 189, 206, 224,
    244, 266, 289, 315, 343, 345, 269, 290, 313, 338, 365, 394,
    425, 459, 495, 533, 535, 414, 443, 475, 509, 545, 584, 625,
    670, 718, 769, 823, 825, 633, 674, 717, 764, 813, 866, 922,
    981, 1045, 1112, 1185, 1260, 1262, 962, 1019, 1080, 1144, 1211, 1283,
    1359, 1439, 1525, 1615, 1711, 1812, 1919, 1921] : List ℕ)[d-1]?.getD d

private def verifiesBounds (d K rank : ℕ) (P : Finset ℕ) (score : ℕ → ℕ → ℕ) : Bool :=
  decide (K = d ∨ score (K-1) 0 ≤ 2^(d-1)) &&
    (𝓽          rank).all fun j => decide (score K j ≤ compactScore K ((trim^[j]) P))

private def verifiesRank (d K rank : ℕ) (P : Finset ℕ) : Bool :=
  verifiesBounds d K rank P (fun N j => rankCap d rank j N) ||
    (shapesOfRank d d rank).all fun D =>
      verifiesBounds d K rank P (fun N j => compactScore N ((trim^[j]) D))

def verifiesDeficit (d : ℕ) : Bool :=
  let K := certificateCutoff d
  decide (d ≤ K) &&
    (𝓽          14).all fun s => (𝓽          (s+2)).all fun k =>
      if 0 < k ∧ d+k = (s+2).choose 2 then
        (𝓽          (s+1)).all fun rank =>
          if 2 ≤ rank then verifiesRank d K rank (packed s k) else true
      else true

private theorem bounds_of_verification {d K : ℕ} {D P : Finset ℕ}
    (hp : ∀ a ∈ P, 0 < a) {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ N j, fails (𝒜          1 N) ((trim^[j]) D) ≤ bound N j)
    (h : verifiesBounds d K D.card P bound = true) :
      (d < K → fails (𝒜          1 (K-1)) D ≤ 2^(d-1)) ∧
      (∀ j < D.card, fails (𝒜          1 K) ((trim^[j]) D) ≤
        fails (𝒜          1 K) ((trim^[j]) P)) := by
  simp only [verifiesBounds,𝔎                   ,decide_eq_true_eq,𝓑               ,
    𝓩             ] at h
  refine ⟨fun hk => ?_,fun j hj => ?_⟩
  · rcases h.1 with rfl | hgood
    · omega
    · exact (hbound (K-1) 0).trans hgood
  · have hgood := h.2 j hj
    rw [compactScore_eq_fails _ _ (fun a ha => hp a (trim_iterate_subset P j ha))] at hgood
    exact (hbound K j).trans hgood

theorem score_bound_from_finite_check {d N s k : ℕ} {D : Finset ℕ}
    (hd : 0 < d) (hdN : d ≤ N) (hs : s < 14) (hk : 0 < k) (hks : k ≤ s+1)
    (hparam : d+k = (s+2).choose 2) (hpos : ∀ a ∈ D, 0 < a)
    (hsum : (∑ a ∈ D, a) = d) (hcheck : verifiesDeficit d = true) :
    fails (𝒜          1 N) D ≤ max (fails (𝒜          1 N) {d})
      (fails (𝒜          1 N) (packed s k)) := by
  have hcard : D.card ≤ s := by
    by_contra! h
    have h' := 𝓈                    2 (show s+2 ≤ D.card+1 by omega)
    have hmin := initial_interval_minimal D hpos
    omega
  by_cases hsmall : D.card < 2
  · have hnon : D.Nonempty := by
      by_contra hn
      rw [𝒩.mp                                hn] at hsum
      simp at hsum
      omega
    have hc := 𝒦.mpr               hnon
    obtain ⟨a,ha⟩ := 𝔍.mp                  (show D.card = 1 by omega)
    have hd' : d = a := by simpa [ha] using hsum.symm
    rw [ha,hd']
    exact le_max_left _ _
  let K := certificateCutoff d
  let P := packed s k
  have hPsum : (∑ a ∈ P, a) = d := by
    have h := packed_sum hk hks
    change (∑ a ∈ P, a) + k = _ at h
    omega
  have hPpos (a : ℕ) (ha : a ∈ P) : 0 < a :=
    (𝒞.mp              (𝒱                       ha)).1
  have cap {E : Finset ℕ} (hpos : ∀ a ∈ E, 0 < a) (he : (∑ a ∈ E, a)=d) :
      E ⊆ 𝒜          1 d := by
    intro a ha
    refine 𝒞.mpr              ⟨hpos a ha,?_⟩
    rw [← he]
    exact 𝓁                    (f := fun x : ℕ => x) (fun _ _ => 𝒿           _) ha
  have hDsub := cap hpos hsum
  have hPsub := cap hPpos hPsum
  simp only [verifiesDeficit,𝔎                   ,decide_eq_true_eq] at hcheck
  have hK : d ≤ K := hcheck.1
  have hgood := 𝓑.mp                (𝓑.mp                hcheck.2 s (𝓩.mpr              hs))
    k (𝓩.mpr              (by omega))
  simp only [if_pos (And.intro hk hparam)] at hgood
  have hrank := 𝓑.mp                hgood D.card (𝓩.mpr              (by omega))
  simp only [if_pos (show 2 ≤ D.card by omega),verifiesRank,𝕧              ] at hrank
  have hcheckShape :
      ∃ bound : ℕ → ℕ → ℕ, verifiesBounds d K D.card P bound = true ∧
      ∀ N j, fails (𝒜          1 N) ((trim^[j]) D) ≤ bound N j := by
    rcases hrank with hg | hg
    · refine ⟨fun N j => rankCap d D.card j N,hg,fun M j => ?_⟩
      simpa only [hsum] using fails_trim_le_rankCap D hpos M j
    · refine ⟨fun N j => compactScore N ((trim^[j]) D),?_,fun M j => ?_⟩
      · apply 𝓑.mp                hg D
        have hmem := mem_shapesOfRank hpos (fun a ha => (𝒞.mp              (hDsub ha)).2)
        simpa only [hsum] using hmem
      · change _ ≤ compactScore M ((trim^[j]) D)
        rw [compactScore_eq_fails _ _ (fun a ha => hpos a (trim_iterate_subset D j ha))]
  obtain ⟨b,hb,hb'⟩ := hcheckShape
  obtain ⟨hbelow,habove⟩ := bounds_of_verification hPpos hb' hb
  exact fixed_deficit_certificate hd hK hDsub hPsub hbelow habove N hdN

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit1 (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 20) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit21 (d : ℕ) (hl : 21 ≤ d) (hu : d ≤ 40) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit41 (d : ℕ) (hl : 41 ≤ d) (hu : d ≤ 60) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit61 (d : ℕ) (hl : 61 ≤ d) (hu : d ≤ 75) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit76 (d : ℕ) (hl : 76 ≤ d) (hu : d ≤ 85) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit86 (d : ℕ) (hl : 86 ≤ d) (hu : d ≤ 92) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit93 (d : ℕ) (hl : 93 ≤ d) (hu : d ≤ 99) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem verifyDeficit100 (d : ℕ) (hl : 100 ≤ d) (hu : d ≤ 104) :
    verifiesDeficit d = true := by
  interval_cases d <;> decide +kernel

private theorem verifiesDeficit_through_104 {d : ℕ} (hd : 0 < d) (hu : d ≤ 104) :
    verifiesDeficit d = true := by
  by_cases h20 : d ≤ 20
  · exact verifyDeficit1 d (by omega) h20
  by_cases h40 : d ≤ 40
  · exact verifyDeficit21 d (by omega) h40
  by_cases h60 : d ≤ 60
  · exact verifyDeficit41 d (by omega) h60
  by_cases h75 : d ≤ 75
  · exact verifyDeficit61 d (by omega) h75
  by_cases h85 : d ≤ 85
  · exact verifyDeficit76 d (by omega) h85
  by_cases h92 : d ≤ 92
  · exact verifyDeficit86 d (by omega) h92
  by_cases h99 : d ≤ 99
  · exact verifyDeficit93 d (by omega) h99
  exact verifyDeficit100 d (by omega) hu

/-- For every omitted sum through 104, the two candidates suffice on
all admissible boards, including arbitrarily large boards. -/
theorem score_bound_small_deficits {d N s k : ℕ} {D : Finset ℕ}
    (hd : 0 < d) (hu : d ≤ 104) (hdN : d ≤ N) (hk : 0 < k) (hks : k ≤ s+1)
    (hparam : d+k = (s+2).choose 2) (hpos : ∀ a ∈ D, 0 < a)
    (hsum : (∑ a ∈ D, a) = d) :
    fails (𝒜          1 N) D ≤ max (fails (𝒜          1 N) {d})
      (fails (𝒜          1 N) (packed s k)) := by
  have hchoose := 𝒪                     (s+1) 1
  rw [𝒲                   ] at hchoose
  change (s+2).choose 2 = (s+1) + (s+1).choose 2 at hchoose
  have hs : s < 14 := by
    by_contra! hh
    have hmono := 𝓈                    2 (show 15 ≤ s+1 by omega)
    rw [show (15:ℕ).choose 2 = 105 by decide] at hmono
    omega
  exact score_bound_from_finite_check hd hdN hs hk hks hparam hpos hsum
    (verifiesDeficit_through_104 hd hu)

private theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,𝔙                  (n+1)]
    calc
      2^n * 2 ≤ (n+1).factorial * 2 := 𝓃                    2 ih
      _ ≤ (n+2) * (n+1).factorial := by
        rw [𝓗            _ 2]
        exact 𝓃                    _ (by omega)

private theorem half_geometric (n : ℕ) :
    (∑ i ∈ 𝒥            n, (1/2:ℝ)^i) = 2*(1-(1/2:ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [𝓏                    ,ih,pow_succ]
    ring

/-- A rational upper bound for the binomial growth factor, avoiding
a limit or integration in the large-deficit estimates. -/
theorem one_add_inv_pow_le_three (n : ℕ) (hn : 0 < n) :
    (1+(n:ℝ)⁻¹)^n ≤ 3 := by
  have hnreal : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  have hterm (i : ℕ) : ((n:ℝ)⁻¹)^i * (n.choose i : ℝ) ≤ (i.factorial : ℝ)⁻¹ := by
    have h := 𝓧                     (α := ℝ) i n
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)⁻¹)^i by positivity)
    refine hmul.trans_eq ?_
    rw [div_eq_mul_inv,← mul_assoc,← mul_pow,inv_mul_cancel₀ hnreal.ne',one_pow,one_mul]
  calc
    _ ≤ ∑ i ∈ 𝒥            (n+1), (i.factorial : ℝ)⁻¹ := 𝒴                 (fun i _ => hterm i)
    _ = 1 + ∑ i ∈ 𝒥            n, ((i+1).factorial : ℝ)⁻¹ := by
      rw [𝓆                     ]
      norm_num [add_comm]
    _ ≤ 1 + ∑ i ∈ 𝒥            n, (1/2:ℝ)^i := by
      apply add_le_add_right
      apply 𝒴                
      intro i _
      rw [one_div,inv_pow]
      have h : (2:ℝ)^i ≤ ((i+1).factorial : ℝ) := by exact_mod_cast two_pow_le_factorial_succ i
      exact inv_anti₀ (by positivity) h
    _ ≤ 3 := by
      rw [half_geometric]
      have h : 0 ≤ (1/2:ℝ)^n := by positivity
      linarith

theorem power_le_triple_factorial (n : ℕ) : (n:ℝ)^n ≤ 3^n * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    have hnr : 0 < (n:ℝ) := by exact_mod_cast 𝔘                  hn
    have hs : ((n:ℝ)+1)^n ≤ 3*(n:ℝ)^n := by
      have h := mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three n (𝔘                  hn))
        (show 0 ≤ (n:ℝ)^n by positivity)
      rw [← mul_pow,add_mul,one_mul,inv_mul_cancel₀ hnr.ne'] at h
      exact h
    push_cast
    rw [pow_succ ((n:ℝ)+1),pow_succ (3:ℝ),𝔙                 ]
    push_cast
    calc
      ((n:ℝ)+1)^n * ((n:ℝ)+1) ≤ (3*(n:ℝ)^n)*((n:ℝ)+1) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ (3*(3^n * (n.factorial : ℝ)))*((n:ℝ)+1) := by gcongr
      _ = (3:ℝ)^n * 3 * (((n:ℝ)+1) * (n.factorial : ℝ)) := by ring

private def errorPolynomial (M r N : ℕ) : ℕ :=
  ∑ j ∈ 𝒥            r, M^(r-j) * N.choose j

private theorem errorPolynomial_succ (M r N : ℕ) :
    errorPolynomial M (r+1) (N+1) = errorPolynomial M (r+1) N + errorPolynomial M r N := by
  unfold errorPolynomial
  rw [𝓆                     ,𝓆                     ]
  simp only [𝓦                    ,mul_one,Nat.sub_zero]
  simp_rw [𝒪                    ,mul_add,𝓍                     ]
  have h : (∑ j ∈ 𝒥            r, M^(r+1-(j+1)) * N.choose j) =
      ∑ j ∈ 𝒥            r, M^(r-j) * N.choose j := by
    apply 𝓱                rfl
    intro j _
    rw [show r+1-(j+1) = r-j by omega]
  rw [h]
  omega

private theorem errorPolynomial_leading (M r N : ℕ) (hr : 0 < r) :
    M^r ≤ errorPolynomial M r N := by
  unfold errorPolynomial
  have := 𝓁                    (f := fun j : ℕ => M^(r-j) * N.choose j)
    (fun _ _ => 𝒿           _) (𝒶.mpr                hr)
  simpa using this

private theorem choose_sub_succ_le (B N r : ℕ) :
    (N+1-B).choose (r+1) ≤ (N-B).choose (r+1) + (N-B).choose r := by
  by_cases h : B ≤ N
  · rw [show N+1-B = (N-B)+1 by omega,𝒪                    ]
    omega
  · rw [show N+1-B = 0 by omega]
    simp

/-- Propagate a one-unit advantage from the last comparison through
the recurrence, allowing controlled negative values at the earlier baselines. -/
theorem compare_with_baseline_errors
    (f g : ℕ → ℕ → ℕ) (baseline : ℕ → ℕ) (q B M : ℕ)
    (hb : ∀ i ≤ q, baseline i ≤ B)
    (hbmono : ∀ i < q, baseline (i+1) ≤ baseline i)
    (hlast : ∀ N ≥ baseline q, g q N + 1 ≤ f q N)
    (hstart : ∀ i < q, g i (baseline i) ≤ f i (baseline i) + M^(q-i))
    (hstep : ∀ i < q, ∀ N ≥ baseline i,
      f i (N+1) = f i N + f (i+1) N ∧ g i (N+1) = g i N + g (i+1) N) :
    ∀ N i, i ≤ q → baseline i ≤ N →
      (N-B).choose (q-i) + g i N ≤ f i N + errorPolynomial M (q-i) N := by
  have initial {N i : ℕ} (hi : i < q) (hN : N = baseline i) :
      (N-B).choose (q-i) + g i N ≤ f i N + errorPolynomial M (q-i) N := by
    have hb' := hb i hi.le
    have hr : 0 < q-i := by omega
    rw [show N-B = 0 by omega,𝔄                        hr,zero_add]
    rw [hN]
    exact (hstart i hi).trans (𝔖                   (errorPolynomial_leading M _ _ hr) _)
  intro N
  induction N with
  | zero =>
    intro i hi hN
    rcases hi.eq_or_lt with rfl | hi
    · simpa [errorPolynomial, 𝓂           ] using hlast 0 hN
    · exact initial hi (by omega)
  | succ N ih =>
    intro i hi hN
    rcases hi.eq_or_lt with rfl | hi
    · simpa [errorPolynomial, 𝓂           ] using hlast (N+1) hN
    by_cases hcase : baseline i ≤ N
    · obtain ⟨hf,hg⟩ := hstep i hi N hcase
      have hfirst := ih i hi.le hcase
      have hnext := ih (i+1) (by omega) ((hbmono i hi).trans hcase)
      let r := q-(i+1)
      have hr : q-i = r+1 := by dsimp [r]; omega
      change (N+1-B).choose (q-i) + g i (N+1) ≤ f i (N+1) + errorPolynomial M (q-i) (N+1)
      rw [hf,hg,hr,errorPolynomial_succ]
      have hc := choose_sub_succ_le B N r
      rw [hr] at hfirst
      change (N-B).choose r + g (i+1) N ≤ f (i+1) N + errorPolynomial M r N at hnext
      omega
    · exact initial hi (by omega)

/-- The same-rank comparison reduces to one positive binomial term
against a polynomial of degree one less. -/
theorem same_rank_score_comparison {N s k : ℕ} {D : Finset ℕ}
    (hk : 0 < k) (hks : k ≤ s+1) (hN : 2*s ≤ N)
    (hc : D.card = s) (hp : ∀ a ∈ D, 0 < a) (hne : D ≠ packed s k)
    (hsum : (∑ a ∈ D, a)+k = (s+2).choose 2) :
    (N-2*s).choose (s-k) + fails (𝒜          1 N) D ≤
      fails (𝒜          1 N) (packed s k) + errorPolynomial (2*s) (s-k) N := by
  let P := packed s k
  have hcP : P.card = s := packed_card hk hks
  have hPpos (a : ℕ) (ha : a ∈ P) : 0 < a :=
    (𝒞.mp              (𝒱                       ha)).1
  have hPcap (a : ℕ) (ha : a ∈ P) : a ≤ s+1 :=
    (𝒞.mp              (𝒱                       ha)).2
  have hprefix := same_card_other_contains_prefix hks hp hc hsum hne
  have hkle : k ≤ s := by
    have hh := 𝒽                   hprefix
    simpa [hc] using hh
  let q := s-k
  let h := s+1-k
  let A (i : ℕ) := (trim^[i]) P
  let E (i : ℕ) := (trim^[i]) D
  let b (i : ℕ) := max ((A i).sup id) ((E i).sup id) - 1
  let F (i n : ℕ) := fails (𝒜          1 n) (A i)
  let G (i n : ℕ) := fails (𝒜          1 n) (E i)
  have hcalc := 𝒪                     (s+1) 1
  rw [𝒲                   ] at hcalc
  change (s+2).choose 2 = (s+1) + (s+1).choose 2 at hcalc
  have hsumD : (∑ a ∈ D, a) = (D.card+1).choose 2+h := by
    rw [hc]
    dsimp [h]
    omega
  have hcardA (i : ℕ) : (A i).card = s-i := by
    change ((trim^[i]) P).card = _
    rw [trim_iterate_card,hcP]
  have hcardE (i : ℕ) : (E i).card = s-i := by
    change ((trim^[i]) D).card = _
    rw [trim_iterate_card,hc]
  have hA (i : ℕ) (hi : i ≤ q) : (A i).sup id + i ≤ s+1 := by
    have hnon : (A i).Nonempty := 𝒦.mp               (by rw [hcardA]; dsimp [q] at hi; omega)
    have hm := trimmed_max_add_index_le hPcap i hnon
    simpa only [𝓫                  ,𝓮                 ] using hm
  have hE (i : ℕ) (hi : i ≤ q) : (E i).sup id ≤ s-i+h/(i+1) := by
    have hnon : (E i).Nonempty := 𝒦.mp               (by rw [hcardE]; dsimp [q] at hi; omega)
    have hm := trimmed_max_le_slack hp hnon hsumD
    simpa only [𝓫                  ,𝓮                 ,hc] using hm
  have hb (i : ℕ) (hi : i ≤ q) : b i ≤ 2*s := by
    have h1 := hA i hi
    have h2 := hE i hi
    have h3 := 𝔞               h (i+1)
    dsimp only [b,h] at *
    omega
  have hbmono (i : ℕ) (_hi : i < q) : b (i+1) ≤ b i := by
    have hm (Z : Finset ℕ) : ((trim^[i+1]) Z).sup id ≤ ((trim^[i]) Z).sup id := by
      rw [𝒰                           ]
      exact 𝔬               (trim_subset _)
    have h1 := hm P
    have h2 := hm D
    change max (((trim^[i+1]) P).sup id) (((trim^[i+1]) D).sup id)-1 ≤
      max (((trim^[i]) P).sup id) (((trim^[i]) D).sup id)-1
    omega
  have heTrim : E q = 𝒜          1 k :=
    trim_retains_initial hprefix (fun a ha c hc' => by
      have ha' := (𝒞.mp              ha).2
      obtain ⟨hcD,hcI⟩ := 𝒬.mp                hc'
      have hc' := hp c hcD
      simp only [𝒞             , not_and] at hcI
      exact lt_of_le_of_lt ha' (Nat.lt_of_not_ge (hcI hc'))) (by simp [hc,q,hkle])
  have hPsub : packed k k ⊆ P := by
    intro x hx
    obtain ⟨hn,hi⟩ := 𝒯.mp                hx
    obtain ⟨hl,hu⟩ := 𝒞.mp              hi
    exact 𝒯.mpr                ⟨hn,𝒞.mpr              ⟨hl,by omega⟩⟩
  have haTrim : A q = packed k k :=
    trim_retains_initial hPsub (fun a ha c hc' => by
      obtain ⟨haNe,haI⟩ := 𝒯.mp                ha
      have ha' := (𝒞.mp              haI).2
      obtain ⟨hcP,hcK⟩ := 𝒬.mp                hc'
      have hcNe := (𝒯.mp                hcP).1
      have hcPos := hPpos c hcP
      simp only [packed,𝒯               ,𝒞             ,not_and] at hcK
      have huc := hcK hcNe hcPos
      omega) (by rw [hcP,packed_card hk (by omega)]; dsimp [q]; omega)
  have hlast (n : ℕ) (hn : b q ≤ n) : G q n + 1 ≤ F q n := by
    have hm : k+1 ∈ packed k k := by simp [packed,𝒞             ]
    have hbq : k ≤ b q := by
      have hh := 𝓾             (f := id) hm
      change k+1 ≤ (packed k k).sup id at hh
      dsimp only [b]
      rw [haTrim]
      omega
    dsimp only [F,G]
    rw [heTrim,haTrim,shifted_prefix_one_extra_failure hk (hbq.trans hn)]
  have hstart (i : ℕ) (hi : i < q) : G i (b i) ≤ F i (b i)+(2*s)^(q-i) := by
    have hh := fails_le_add_power (b i) (E i) (A i)
      (fun a ha => hPpos a (trim_iterate_subset P i ha))
    change G i (b i) ≤ F i (b i) + (b i+1)^(b i-(A i).card) at hh
    have hmA := hA i hi.le
    have hmE := hE i hi.le
    have hquo₁ : 1 ≤ h/(i+1) := (𝓒                     (by omega)).mpr (by dsimp [h,q] at *; omega)
    have hmul := 𝓃                    i hquo₁
    have hquo₂ : h/(i+1)+i ≤ h := by
      have hdiv := 𝔔                   h (i+1)
      rw [𝓺          ,𝔨          ] at hdiv
      simp only [Nat.one_mul] at hmul
      omega
    have hdiv := 𝔞               h (i+1)
    have hb' : b i+1 ≤ 2*s := by dsimp [b,h] at *; omega
    have hpow : b i-(A i).card ≤ q-i := by
      rw [hcardA]
      dsimp [b,h,q] at *
      omega
    refine hh.trans (𝔖                   ?_ _)
    refine (𝔓                   hb' _).trans (𝓔                    (by omega) hpow)
  have hstep (i : ℕ) (_hi : i < q) (m : ℕ) (hm : b i ≤ m) :
      F i (m+1) = F i m + F (i+1) m ∧ G i (m+1) = G i m + G (i+1) m := by
    have ha : A i ⊆ 𝒜          1 (m+1) := fun x hx =>
      𝒞.mpr              ⟨hPpos x (trim_iterate_subset P i hx),by
        have h := 𝓾             (f := id) hx
        change x ≤ (A i).sup id at h
        dsimp [b] at hm
        omega⟩
    have he : E i ⊆ 𝒜          1 (m+1) := fun x hx =>
      𝒞.mpr              ⟨hp x (trim_iterate_subset D i hx),by
        have h := 𝓾             (f := id) hx
        change x ≤ (E i).sup id at h
        dsimp [b] at hm
        omega⟩
    simpa only [F,G,A,E,𝒰                           ] using
      And.intro (fails_interval_succ ha) (fails_interval_succ he)
  have hc' := compare_with_baseline_errors F G b q (2*s) (2*s) hb hbmono hlast hstart hstep
    N 0 (𝒿           _) ((hb 0 (𝒿           _)).trans hN)
  simpa [F,G,E,A,q] using hc'

private theorem power_after_subtraction {N t j : ℕ} (hN : 0 < N) (ht : t ≤ N) :
    (N:ℝ)^j * (1-(j:ℝ)*(t:ℝ)/(N:ℝ)) ≤ ((N:ℝ)-t)^j := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht' : (t:ℝ) ≤ (N:ℝ) := by exact_mod_cast ht
  have hneg : -2 ≤ -((t:ℝ)/(N:ℝ)) := by
    have hx := (div_le_iff₀ hn).2 (show (t:ℝ) ≤ 1*(N:ℝ) by simpa using ht')
    linarith
  have h := one_add_mul_le_pow hneg j
  have he : (N:ℝ)*(1+ -((t:ℝ)/(N:ℝ))) = (N:ℝ)-t := by
    field_simp
    ring
  calc
    _ = (N:ℝ)^j * (1+(j:ℝ)*(-((t:ℝ)/(N:ℝ)))) := by ring
    _ ≤ (N:ℝ)^j * (1+ -((t:ℝ)/(N:ℝ)))^j := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow,he]

private theorem factorial_mul_choose_le (N M q i : ℕ) (hi : i ≤ q) :
    q.factorial*(M^(q-i)*N.choose i) ≤ N^i*(M*q)^(q-i) := by
  have h := 𝓶                               (show q-i ≤ q by omega)
  rw [show q-(q-i) = i by omega] at h
  calc
    _ = N.descFactorial i * (M^(q-i)*q.descFactorial (q-i)) := by
      rw [← h,𝓇                                         N i]
      ring
    _ ≤ N^i*(M^(q-i)*q^(q-i)) := Nat.mul_le_mul (𝓠                        _ _)
      (𝓯                   _ (𝓠                        _ _))
    _ = _ := by rw [mul_pow]

private theorem reverse_third_sum_lt_half (q : ℕ) :
    (∑ i ∈ 𝒥            q, (1/3:ℝ)^(q-i)) < 1/2 := by
  rw [← 𝓿                        (fun i => (1/3:ℝ)^(q-i)) q]
  have h (i : ℕ) (hi : i ∈ 𝒥            q) :
      (1/3:ℝ)^(q-(q-1-i)) = (1/3:ℝ)^i * (1/3) := by
    rw [show q-(q-1-i) = i+1 by have := 𝒶.mp                hi; omega,pow_succ]
  have hsum (n : ℕ) : (∑ i ∈ 𝒥            n, (1/3:ℝ)^i) =
      (3/2)*(1-(1/3:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [𝓏                    ,ih,pow_succ]; ring
  calc
    _ = (∑ i ∈ 𝒥            q, (1/3:ℝ)^i)*(1/3) := by
      rw [𝔮             ]; exact 𝓱                rfl h
    _ < _ := by
      rw [hsum]
      have hp : 0 < (1/3:ℝ)^q := by positivity
      linarith

private theorem errorPolynomial_lt_choose {N s q : ℕ}
    (hs : 0 < s) (hq : q ≤ s) (hN : 6*s^2 ≤ N) :
    errorPolynomial (2*s) q N < (N-2*s).choose q := by
  have hn : 0 < N := by nlinarith
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hscale : 3*((2*s)*q) ≤ N := by nlinarith
  have hscale' : ((2*s*q:ℕ):ℝ) ≤ (N:ℝ)*(1/3) := by
    push_cast
    have hh : (3:ℝ)*(2*(s:ℝ)*q) ≤ N := by exact_mod_cast hscale
    linarith
  have hhi (i : ℕ) (hi : i ∈ 𝒥            q) :
      (q.factorial:ℝ)*(((2*s)^ (q-i)*N.choose i:ℕ):ℝ) ≤ (N:ℝ)^q*(1/3:ℝ)^(q-i) := by
    have h := 𝒶.mp                hi
    have ha : (q.factorial:ℝ)*(((2*s)^(q-i)*N.choose i:ℕ):ℝ) ≤
        (N:ℝ)^i*((2*s*q:ℕ):ℝ)^(q-i) := by exact_mod_cast factorial_mul_choose_le N (2*s) q i h.le
    refine ha.trans ?_
    calc
      _ ≤ (N:ℝ)^i*((N:ℝ)*(1/3))^(q-i) := by gcongr
      _ = _ := by rw [mul_pow,← mul_assoc,← pow_add,𝓛                 h.le]
  have hu : (q.factorial:ℝ)*(errorPolynomial (2*s) q N:ℝ) < (N:ℝ)^q*(1/2) := by
    unfold errorPolynomial
    rw [Nat.cast_sum,𝓋             ]
    refine (𝒴                 hhi).trans_lt ?_
    rw [← 𝓋             ]
    exact mul_lt_mul_of_pos_left (reverse_third_sum_lt_half q) (by positivity)
  let t := 2*s+q-1
  have ht : t ≤ 3*s := by dsimp [t]; omega
  have htN : t ≤ N := by nlinarith
  have htq : 2*q*t ≤ N := by nlinarith
  have htwo : 2*s ≤ N := by nlinarith
  have htcast : (q:ℝ)*(t:ℝ)/(N:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hn').2
    have hh : (2:ℝ)*(q:ℝ)*(t:ℝ) ≤ N := by exact_mod_cast htq
    linarith
  have hmin : (N:ℝ)^q*(1/2) ≤ ((N:ℝ)-t)^q :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (power_after_subtraction hn htN)
  have hlower : ((N:ℝ)-t)^q ≤ (q.factorial:ℝ)*((N-2*s).choose q:ℝ) := by
    have h := 𝓼                            (N-2*s) q
    rw [𝓇                                        ] at h
    by_cases hq0 : q = 0
    · simp [hq0]
    have he : N-2*s+1-q = N-t := by dsimp [t]; omega
    rw [he] at h
    exact_mod_cast (show (N-t)^q ≤ q.factorial*(N-2*s).choose q from h)
  exact_mod_cast (lt_of_mul_lt_mul_left (hu.trans_le (hmin.trans hlower)) (by positivity : 0 ≤ (q.factorial:ℝ)))

/-- For large boards the packed shape dominates every other shape
with the maximal number of omitted parts. -/
theorem score_bound_large_board_same_rank {N s k : ℕ} {D : Finset ℕ}
    (hk : 0 < k) (hks : k ≤ s+1) (hN : 6*s^2 ≤ N)
    (hc : D.card = s) (hp : ∀ a ∈ D, 0 < a)
    (hsum : (∑ a ∈ D, a)+k = (s+2).choose 2) :
    fails (𝒜          1 N) D ≤ fails (𝒜          1 N) (packed s k) := by
  by_cases he : D = packed s k
  · rw [he]
  have hprefix := same_card_other_contains_prefix hks hp hc hsum he
  have hkle : k ≤ s := by
    have hh := 𝒽                   hprefix
    simpa [hc] using hh
  have hs : 0 < s := by omega
  have hb := same_rank_score_comparison (N:=N) hk hks (by nlinarith) hc hp he hsum
  have he' := errorPolynomial_lt_choose hs (𝔗          s k) hN
  omega

private def smallBoardExponent (s j : ℕ) : ℕ :=
  (j*(s+1).choose 2+(j+1).choose 2)/(j+1)

private noncomputable def smallBoardTerm (s j : ℕ) : ℝ :=
  (6*(s:ℝ)^2)^j / ((j.factorial:ℝ)*2^(smallBoardExponent s j))

private theorem choose_two_next (s : ℕ) :
    (s+2).choose 2 = (s+1).choose 2 + (s+1) := by
  have h := 𝒪                     (s+1) 1
  rw [𝒲                   ] at h
  exact h.trans (𝓂            _ _)

private theorem small_board_exponent_grows {s j : ℕ} (hs : 14 ≤ s) (hj : 1 ≤ j) :
    smallBoardExponent s j + 7 ≤ smallBoardExponent (s+1) j := by
  have hn : 0 < j+1 := by omega
  change smallBoardExponent s j+7 ≤ (j*(s+1+1).choose 2+(j+1).choose 2)/(j+1)
  rw [𝓒                     hn,𝔩          ,show s+1+1 = s+2 by omega,choose_two_next,
    𝓺           j ((s+1).choose 2) (s+1)]
  have hdiv : smallBoardExponent s j*(j+1) ≤ j*(s+1).choose 2+(j+1).choose 2 :=
    𝔔                   _ _
  have h7 : 7*(j+1) ≤ j*(s+1) := by nlinarith
  omega

private theorem small_board_exponent_diagonal {s : ℕ} (hs : 2 ≤ s) :
    smallBoardExponent s (s-1) = (s+1).choose 2 - 1 := by
  unfold smallBoardExponent
  rw [𝒷                  (by omega : 1 ≤ s)]
  have h : (s+1).choose 2 = s.choose 2 + s := by
    obtain ⟨t,ht⟩ : ∃ t, s = t+1 := ⟨s-1,by omega⟩
    rw [ht]; exact choose_two_next t
  let T := (s+1).choose 2
  have ht : 0 < T := 𝓘              (by omega)
  change ((s-1)*T+s.choose 2)/s = T-1
  have h1 : (s-1)*T+T = s*T := by
    rw [← 𝔟              , 𝒷                  (by omega : 1 ≤ s)]
  have h2 : (T-1)*s+s = T*s := by
    rw [← 𝔟              , 𝒷                  ht]
  have he : (s-1)*T+s.choose 2 = (T-1)*s := by
    change T = s.choose 2 + s at h
    rw [𝓗            s T] at h1
    omega
  rw [he,Nat.mul_div_cancel _ (by omega : 0 < s)]

private theorem small_board_numerator_grows {s j : ℕ} (hs : 0 < s) (hj : j ≤ s) :
    (6*((s:ℝ)+1)^2)^j ≤ 9*(6*(s:ℝ)^2)^j := by
  have hr : 0 < (s:ℝ) := by exact_mod_cast hs
  have hx : 1 ≤ 1+(s:ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
  have h₁ := (pow_le_pow_right₀ hx hj).trans (one_add_inv_pow_le_three s hs)
  have he : 6*((s:ℝ)+1)^2 = (6*(s:ℝ)^2)*(1+(s:ℝ)⁻¹)^2 := by
    field_simp
  rw [he,mul_pow,pow_right_comm (1+(s:ℝ)⁻¹)]
  have h2 : ((1+(s:ℝ)⁻¹)^j)^2 ≤ 9 := by
    calc
      _ ≤ (3:ℝ)^2 := by gcongr
      _ = _ := by norm_num
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _)

private theorem small_board_term_step {s j : ℕ} (hs : 14 ≤ s) (hj : 1 ≤ j) (hjs : j ≤ s) :
    smallBoardTerm (s+1) j ≤ (1/2)*smallBoardTerm s j := by
  let a : ℝ := (6*(s:ℝ)^2)^j
  let v : ℝ := (j.factorial:ℝ)*2^(smallBoardExponent s j)
  let w : ℝ := (j.factorial:ℝ)*2^(smallBoardExponent (s+1) j)
  have hn := small_board_numerator_grows (show 0 < s by omega) hjs
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (small_board_exponent_grows hs hj)
  rw [pow_add] at he
  norm_num at he
  have hwv : 18*v ≤ w := by
    dsimp [v,w]
    calc
      _ ≤ (j.factorial:ℝ)*(2^(smallBoardExponent s j)*128) := by
        have h0 : 0 ≤ (j.factorial:ℝ)*(2^(smallBoardExponent s j)) := by positivity
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  simp only [smallBoardTerm,𝔥           ,𝔤           ]
  change (6*((s:ℝ)+1)^2)^j/w ≤ (1/2)*(a/v)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hw hv).2
  calc
    _ ≤ (9*a)*v := mul_le_mul_of_nonneg_right hn hv.le
    _ = ((1/2)*a)*(18*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwv (by positivity)

private theorem small_board_diagonal_factor {s : ℕ} (hs : 14 ≤ s) :
    54*(s+1)^2 ≤ 2^s := by
  induction s, hs using 𝔜                with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    change 54*(s+2)^2 ≤ 2^s*2
    calc
      _ ≤ (54*(s+1)^2)*2 := by nlinarith
      _ ≤ _ := 𝓃                    2 ih

private theorem small_board_term_diagonal {s : ℕ} (hs : 14 ≤ s) :
    smallBoardTerm (s+1) s ≤ (1/2)*smallBoardTerm s (s-1) := by
  let a : ℝ := (6*(s:ℝ)^2)^(s-1)
  let v : ℝ := ((s-1).factorial:ℝ)*2^(smallBoardExponent s (s-1))
  let w : ℝ := (s.factorial:ℝ)*2^(smallBoardExponent (s+1) s)
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h1 := small_board_numerator_grows (show 0 < s by omega) (𝔗          s 1)
  have hfactor : 54*((s:ℝ)+1)^2 ≤ (2:ℝ)^s := by
    exact_mod_cast small_board_diagonal_factor hs
  have hnum : (6*((s:ℝ)+1)^2)^s ≤ 2^s*a := by
    have hh := pow_succ (6*((s:ℝ)+1)^2) (s-1)
    rw [𝒷                  (by omega : 1 ≤ s)] at hh
    rw [hh]
    calc
      _ ≤ (9*a)*(6*((s:ℝ)+1)^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (54*((s:ℝ)+1)^2)*a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactor ha
  have hexp : smallBoardExponent (s+1) s = smallBoardExponent s (s-1)+(s+1) := by
    have h := small_board_exponent_diagonal (s:=s+1) (by omega)
    rw [show (s+1)-1 = s by omega] at h
    rw [h,small_board_exponent_diagonal (by omega : 2 ≤ s),
      show s+1+1 = s+2 by omega,choose_two_next]
    have ht : 0 < (s+1).choose 2 := 𝓘              (by omega)
    omega
  have hden : 2^(s+1)*v ≤ w := by
    have hf : (s-1).factorial ≤ s.factorial := Nat.factorial_le (𝔗          _ _)
    have hf' : ((s-1).factorial:ℝ) ≤ s.factorial := by exact_mod_cast hf
    dsimp [v,w]
    rw [hexp,pow_add (2:ℝ) (smallBoardExponent s (s-1)) (s+1)]
    calc
      _ = ((s-1).factorial:ℝ)*(2^(smallBoardExponent s (s-1))*2^(s+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hf' (by positivity)
  simp only [smallBoardTerm,𝔥           ,𝔤           ]
  change (6*((s:ℝ)+1)^2)^s/w ≤ (1/2)*(a/v)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hw hv).2
  calc
    _ ≤ (2^s*a)*v := mul_le_mul_of_nonneg_right hnum hv.le
    _ = ((1/2)*a)*(2^(s+1)*v) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private noncomputable def smallBoardSum (s : ℕ) : ℝ :=
  ∑ i ∈ 𝒥            (s-1), smallBoardTerm s (i+1)

private theorem small_board_sum_le_half {s : ℕ} (hs : 14 ≤ s) :
    smallBoardSum s ≤ 1/2 := by
  induction s, hs using 𝔜                with
  | base =>
    norm_num [smallBoardSum,smallBoardTerm,smallBoardExponent,𝔐                   ,
      𝓏                    ,Nat.factorial]
  | succ s hs ih =>
    have hold : smallBoardTerm s (s-1) ≤ smallBoardSum s := by
      unfold smallBoardSum
      have h := 𝓁                    (f:=fun i => smallBoardTerm s (i+1))
        (fun i _ => show 0 ≤ smallBoardTerm s (i+1) from by unfold smallBoardTerm; positivity)
        (𝒶.mpr                (by omega : s-2 < s-1))
      rwa [show s-2+1 = s-1 by omega] at h
    have hsum : (∑ i ∈ 𝒥            (s-1), smallBoardTerm (s+1) (i+1)) ≤ (1/2)*smallBoardSum s := by
      unfold smallBoardSum
      rw [𝓋             ]
      exact 𝒴                 (fun i hi => small_board_term_step hs (by omega)
        (by have := 𝒶.mp                hi; omega))
    have hdiag := (small_board_term_diagonal hs).trans (mul_le_mul_of_nonneg_left hold (by norm_num))
    unfold smallBoardSum
    rw [show s+1-1 = (s-1)+1 by omega,𝓏                    ,show (s-1)+1 = s by omega]
    linarith

private theorem trimmed_max_pair_bound {D : Finset ℕ} (hpos : ∀ a ∈ D, 0 < a)
    {j : ℕ} (hj : j < D.card) (hE : ((trim^[j]) D).Nonempty) :
    (j+1)*((trim^[j]) D).max' hE + (j+1).choose 2 ≤ ∑ a ∈ D, a := by
  have hm := hpos _ (trim_iterate_subset D j (𝒳               _ hE))
  have h := trimmed_max_le_rank_cap hpos j hj hE
  rw [𝓒                     (by omega : 0 < j+1), 𝓗            _ (j+1)] at h
  have hmul := Nat.mul_pos (by omega : 0 < j+1) hm
  omega

private theorem first_weight_le_half {D : Finset ℕ} {d : ℕ} (hc : 2 ≤ D.card)
    (hpos : ∀ a ∈ D, 0 < a) (hSum : ∑ a ∈ D, a = d) :
    (firstWeight D:ℝ) ≤ (2:ℝ)^(d-1)*(1/2) := by
  have hD : D.Nonempty := 𝒦.mp               (by omega)
  let m := D.max' hD
  have hm : m ∈ D := 𝒳               _ _
  have hposm := hpos m hm
  have hne : (D.erase m).Nonempty := 𝒦.mp               (by rw [𝓙                        hm]; omega)
  obtain ⟨b,hb⟩ := hne
  have hbpos := hpos b (𝒱                       hb)
  have hbsum : b ≤ ∑ a ∈ D.erase m, a :=
    𝓁                    (f:=fun x : ℕ => x) (fun _ _ => 𝒿           _) hb
  have hh := 𝓣                    (f:=fun x : ℕ => x) D hm
  rw [hSum] at hh
  have hmd : m < d := by omega
  have hpow : 2*2^(m-1) ≤ (2:ℕ)^(d-1) := by
    rw [← pow_succ',𝒷                  hposm]
    exact 𝓔                    (by decide) (by omega)
  have hp' : (2:ℝ)*2^(m-1) ≤ 2^(d-1) := by exact_mod_cast hpow
  rw [firstWeight,dif_pos hD,𝔇           ,𝓭             ]
  change (2:ℝ)^(m-1) ≤ 2^(d-1)*(1/2)
  linarith

private theorem small_board_individual_term {D : Finset ℕ} {N d s j : ℕ}
    (hpos : ∀ a ∈ D, 0 < a) (hSum : ∑ a ∈ D, a = d)
    (hT : (s+1).choose 2 ≤ d) (hN : N ≤ 6*s^2)
    (hj : j < D.card) :
    (firstWeight ((trim^[j]) D):ℝ)*(N.choose j:ℝ) ≤ (2:ℝ)^(d-1)*smallBoardTerm s j := by
  have hE : ((trim^[j]) D).Nonempty := 𝒦.mp               (by rw [trim_iterate_card]; omega)
  let m := ((trim^[j]) D).max' hE
  let e := smallBoardExponent s j
  have hm : 0 < m := hpos _ (trim_iterate_subset D j (𝒳               _ hE))
  have hmb := trimmed_max_pair_bound hpos hj hE
  change (j+1)*m + (j+1).choose 2 ≤ ∑ a ∈ D, a at hmb
  rw [hSum] at hmb
  have hmle : m ≤ d := by
    have hm0 := 𝓃                    m (show 1 ≤ j+1 by omega)
    rw [one_mul] at hm0
    omega
  have he : m+e ≤ d := by
    suffices e ≤ d-m by omega
    have hd := 𝒷                  hmle
    have hd' := congrArg ((j+1)*·) hd
    rw [𝓺          ] at hd'
    change (j*(s+1).choose 2+(j+1).choose 2)/(j+1) ≤ d-m
    apply Nat.div_le_of_le_mul
    have ht := 𝓯                   j hT
    rw [𝔩           j 1 d,one_mul] at hd'
    omega
  have hpow : (2:ℝ)^(m-1)*(2:ℝ)^e ≤ 2^(d-1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn' : (N:ℝ) ≤ 6*(s:ℝ)^2 := by exact_mod_cast hN
  have hchoose : (N.choose j:ℝ) ≤ (6*(s:ℝ)^2)^j/(j.factorial:ℝ) := by
    refine (𝓧                     (α:=ℝ) j N).trans ?_
    gcongr
  rw [firstWeight,dif_pos hE,𝔇           ,𝓭             ]
  change (2:ℝ)^(m-1)*(N.choose j:ℝ) ≤ (2:ℝ)^(d-1)*smallBoardTerm s j
  calc
    _ ≤ (2:ℝ)^(m-1)*((6*(s:ℝ)^2)^j/(j.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = ((2:ℝ)^(m-1)*2^e)*smallBoardTerm s j := by
      unfold smallBoardTerm
      change _ = _ * ((6*(s:ℝ)^2)^j / ((j.factorial:ℝ)*2^e))
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by unfold smallBoardTerm; positivity)

/-- On boards up to the quadratic cutoff, the singleton omitted part wins. -/
theorem score_bound_small_board {N d s : ℕ} {D : Finset ℕ}
    (hs : 14 ≤ s) (hT : (s+1).choose 2 ≤ d) (hN : N ≤ 6*s^2)
    (hpos : ∀ a ∈ D, 0 < a) (hSum : ∑ a ∈ D, a = d)
    (hc : 2 ≤ D.card) (hcs : D.card ≤ s) :
    fails (𝒜          1 N) D ≤ 2^(d-1) := by
  refine (fails_le_upperPolynomial N D hpos).trans ?_
  have hD : D.Nonempty := 𝒦.mp               (by omega)
  rw [upperPolynomial_decompose N hD,trim_card]
  have hf : (firstWeight D:ℝ) ≤ (2:ℝ)^(d-1)*(1/2) :=
    first_weight_le_half hc hpos hSum
  have hsum :
    (∑ i ∈ 𝒥            (D.card-1),
      (firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ)) ≤
        (2:ℝ)^(d-1)*(1/2) := by
    have hterm (i : ℕ) (hi : i ∈ 𝒥            (D.card-1)) :
        (firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ) ≤
          (2:ℝ)^(d-1)*smallBoardTerm s (i+1) := by
      simpa only [𝒾                          ] using
        small_board_individual_term hpos hSum hT hN (j:=i+1)
          (by have := 𝒶.mp                hi; omega)
    calc
      _ ≤ ∑ i ∈ 𝒥            (D.card-1), (2:ℝ)^(d-1)*smallBoardTerm s (i+1) :=
        𝒴                 hterm
      _ ≤ ∑ i ∈ 𝒥            (s-1), (2:ℝ)^(d-1)*smallBoardTerm s (i+1) :=
        𝓨                                     (𝔑                 (by omega))
          (fun i _ _ => by unfold smallBoardTerm; positivity)
      _ ≤ _ := by
        rw [← 𝓋             ]
        exact mul_le_mul_of_nonneg_left (small_board_sum_le_half hs) (by positivity)
  have hcast : (firstWeight D:ℝ) + (∑ i ∈ 𝒥            (D.card-1),
      (firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ)) ≤ (2:ℝ)^(d-1) := by
    linarith
  exact_mod_cast hcast

private theorem pow_rpow_div_nat {x : ℝ} (hx : 0 ≤ x) {m : ℕ}
    (hm : 0 < m) (a : ℝ) : (x^m)^(a/(m:ℝ)) = x^a := by
  rw [← 𝓢                     hx]
  congr 1
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private theorem factorial_rpow_ratio {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    ((m.factorial:ℝ)^((j:ℝ)/(m:ℝ))) ≤ (j.factorial:ℝ)*3^(m-j) := by
  let r := m-j
  let a : ℝ := m.factorial
  have ha : 0 < a := by dsimp [a]; positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpa : (m:ℝ)^r ≤ (3:ℝ)^r * a^((r:ℝ)/(m:ℝ)) := by
    have h := 𝓰                 (by positivity) (power_le_triple_factorial m)
      (show 0 ≤ (r:ℝ)/(m:ℝ) by positivity)
    change ((m:ℝ)^m)^((r:ℝ)/(m:ℝ)) ≤ ((3:ℝ)^m*a)^((r:ℝ)/(m:ℝ)) at h
    rwa [𝔣             (by positivity) ha.le, pow_rpow_div_nat (by positivity) hm,
      pow_rpow_div_nat (by norm_num) hm,𝓎                ,𝓎                ] at h
  have hf : a ≤ (j.factorial:ℝ)*(m:ℝ)^r := by
    have he := 𝓶                               (show r ≤ m by dsimp [r]; omega)
    rw [show m-r = j by dsimp [r]; omega] at he
    have hx : m.factorial ≤ j.factorial*m^r := by
      rw [← he]
      exact 𝓯                   _ (𝓠                        _ _)
    dsimp [a]
    exact_mod_cast hx
  have hsum : (j:ℝ)+(r:ℝ)=m := by exact_mod_cast (show j+r=m by dsimp [r]; omega)
  have hmul : a^((j:ℝ)/(m:ℝ))*a^((r:ℝ)/(m:ℝ)) = a := by
    rw [← 𝓚             ha,← add_div,hsum,div_self hm'.ne',𝔡            ]
  refine le_of_mul_le_mul_right (a := a^((r:ℝ)/(m:ℝ))) ?_ (by positivity)
  change a^((j:ℝ)/(m:ℝ))*a^((r:ℝ)/(m:ℝ)) ≤
    ((j.factorial:ℝ)*(3:ℝ)^r)*a^((r:ℝ)/(m:ℝ))
  rw [hmul,mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left hpa (by positivity))

private theorem triangle_cast (j : ℕ) :
    (((j+1).choose 2:ℕ):ℝ) = (j:ℝ)*((j:ℝ)+1)/2 := by
  have ht : 2*(j+1).choose 2 = (j+1)*j := by
    rw [𝔐                   , mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self (j+1)).two_dvd]
    simp
  have h : (2:ℝ)*(((j+1).choose 2:ℕ):ℝ) = ((j:ℝ)+1)*(j:ℝ) := by
    exact_mod_cast ht
  nlinarith

private theorem part_rpow_bound {L : ℝ} {d a j : ℕ}
    (hL : (2:ℝ)^d ≤ L) (ha : (j+1)*a+(j+1).choose 2 ≤ d) :
    (2:ℝ)^a ≤ L^((1:ℝ)/((j:ℝ)+1)) * (2:ℝ)^(-((j:ℝ)/2)) := by
  have hc : ((j:ℝ)+1)*(a:ℝ)+(((j+1).choose 2:ℕ):ℝ) ≤ d := by exact_mod_cast ha
  rw [triangle_cast] at hc
  have he : (a:ℝ)+(j:ℝ)/2 ≤ (d:ℝ)/((j:ℝ)+1) :=
    (le_div_iff₀ (by positivity)).2 (by linarith only [hc])
  rw [𝔢             (by norm_num : 0 ≤ (2:ℝ)),← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = (2:ℝ)^((a:ℝ)+(j:ℝ)/2) := by rw [𝓚             (by norm_num),𝓎                ]
    _ ≤ (2:ℝ)^((d:ℝ)/((j:ℝ)+1)) := 𝓴                                (by norm_num) he
    _ = ((2:ℝ)^d)^((1:ℝ)/((j:ℝ)+1)) := by
      rw [← 𝓢                     (by norm_num)]
      congr 1
      ring
    _ ≤ _ := 𝓰                 (by positivity) hL (by positivity)

private theorem board_power_le {s N j : ℕ} (hs : 0 < s) (hN : 6*s^2 ≤ N) (hj : j ≤ s) :
    (N:ℝ)^j ≤ (3/2)*((N:ℝ)-2*(s:ℝ))^j := by
  have hn : 0 < N := by nlinarith
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hx : 2*s ≤ N := by nlinarith
  have hbound : 3*(j*(2*s)) ≤ N := by nlinarith
  have hbound' : (j:ℝ)*((2*s:ℕ):ℝ)/(N:ℝ) ≤ 1/3 := by
    apply (div_le_iff₀ hn').2
    have h : (3:ℝ)*((j:ℝ)*((2*s:ℕ):ℝ)) ≤ (N:ℝ) := by exact_mod_cast hbound
    linarith
  have hh := (mul_le_mul_of_nonneg_left (show (2/3:ℝ) ≤
      1-(j:ℝ)*((2*s:ℕ):ℝ)/(N:ℝ) by linarith) (show 0 ≤ (N:ℝ)^j by positivity)).trans
      (power_after_subtraction hn hx (j:=j))
  push_cast at hh
  linarith

private theorem large_rank_remainder_exponent {s j : ℕ} (hs : 14 ≤ s)
    (hj : 1 ≤ j) (hjs : j+2 ≤ s) :
    let m := s-1
    let u := s-2-j
    let e : ℝ := 1-(1:ℝ)/((j:ℝ)+1)-(j:ℝ)/(m:ℝ)
    0 ≤ e ∧ (6:ℝ)+3*(u:ℝ) ≤ (j:ℝ)/2 + e*(((s+1).choose 2:ℕ):ℝ) := by
  dsimp only
  let m := s-1
  let u := s-2-j
  let e : ℝ := 1-(1:ℝ)/((j:ℝ)+1)-(j:ℝ)/(m:ℝ)
  let T : ℝ := ((s+1).choose 2:ℕ)
  change 0 ≤ e ∧ (6:ℝ)+3*(u:ℝ) ≤ (j:ℝ)/2 + e*T
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hs14 : 14 ≤ (s:ℝ) := by exact_mod_cast hs
  have hmu : (m:ℝ) = (j:ℝ)+1+(u:ℝ) := by
    exact_mod_cast (show m = j+1+u by dsimp [m,u]; omega)
  have hsm : (s:ℝ) = (m:ℝ)+1 := by exact_mod_cast (show s=m+1 by dsimp [m]; omega)
  have he : e = (j:ℝ)/((j:ℝ)+1)*(u:ℝ)/(m:ℝ) := by
    dsimp [e]
    field_simp
    nlinarith only [hmu,congrArg (fun x : ℝ => x*(j:ℝ)) hmu]
  constructor
  · rw [he]; positivity
  have hT : 7*(m:ℝ) ≤ T := by
    dsimp [T]
    rw [triangle_cast]
    have h := mul_le_mul_of_nonneg_right hs14 (show 0 ≤ (s:ℝ)+1 by positivity)
    linarith
  have hfrac : (1/2:ℝ) ≤ (j:ℝ)/((j:ℝ)+1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hlarge : (7/2:ℝ)*(u:ℝ) ≤ e*T := by
    calc
      _ ≤ (j:ℝ)/((j:ℝ)+1)*(u:ℝ)*7 := by
        have h := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ (u:ℝ) by positivity)
        linarith
      _ ≤ (j:ℝ)/((j:ℝ)+1)*(u:ℝ)*(T/(m:ℝ)) := by
        gcongr
        exact (le_div_iff₀ hm).2 hT
      _ = _ := by rw [he]; ring
  nlinarith only [hlarge,hmu,hsm,hs14]

private theorem binomial_tail_power_bound {N s : ℕ} {L : ℝ} (hN : 2*s ≤ N)
    (hs : 1 ≤ s) (hL : ((N-s).choose (s-1):ℝ) ≤ L) :
    ((N:ℝ)-2*(s:ℝ))^(s-1) ≤ L*((s-1).factorial:ℝ) := by
  have hn : s ≤ N := by omega
  have h := 𝓼                            (N-s) (s-1)
  rw [𝓇                                        ] at h
  have ht : N-2*s ≤ N-s+1-(s-1) := by omega
  have hp := (𝔓                   ht (s-1)).trans h
  have hp' : ((N:ℝ)-2*(s:ℝ))^(s-1) ≤
      ((s-1).factorial:ℝ)*((N-s).choose (s-1):ℝ) := by
    have hh : ((N-2*s:ℕ):ℝ)^(s-1) ≤ ((s-1).factorial:ℝ)*((N-s).choose (s-1):ℝ) := by
      exact_mod_cast hp
    simpa only [Nat.cast_sub hN,Nat.cast_mul,𝓭             ] using hh
  exact hp'.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (mul_comm _ _))

private theorem large_board_lower_rank_term {N s d a j : ℕ} {L : ℝ}
    (hs : 14 ≤ s) (hN : 6*s^2 ≤ N) (hj : 1 ≤ j) (hjs : j+2 ≤ s)
    (hT : (s+1).choose 2 ≤ d) (hLd : (2:ℝ)^d ≤ L)
    (hLB : ((N-s).choose (s-1):ℝ) ≤ L)
    (ha : (j+1)*a+(j+1).choose 2 ≤ d) :
    (2:ℝ)^a*(N.choose j:ℝ) ≤ L*(9/128)*(3/8:ℝ)^(s-2-j) := by
  let m := s-1
  let u := s-2-j
  let e : ℝ := 1-(1:ℝ)/((j:ℝ)+1)-(j:ℝ)/(m:ℝ)
  let X : ℝ := (N:ℝ)-2*(s:ℝ)
  let T := (s+1).choose 2
  have hN' : 2*s ≤ N := by nlinarith
  have hX : 0 ≤ X := by
    dsimp [X]
    have h : 2*(s:ℝ) ≤ N := by exact_mod_cast hN'
    linarith
  have hL : 0 < L := (by positivity : 0 < (2:ℝ)^d).trans_le hLd
  have hm : 0 < m := by dsimp [m]; omega
  have hjm : j ≤ m := by dsimp [m]; omega
  have hstyle : m-j = u+1 := by dsimp [m,u]; omega
  have hboard : X^m ≤ L*(m.factorial:ℝ) :=
    binomial_tail_power_bound hN' (by omega) hLB
  have hxpow : X^j ≤ L^((j:ℝ)/(m:ℝ))*((m.factorial:ℝ)^((j:ℝ)/(m:ℝ))) := by
    have h := 𝓰                 (pow_nonneg hX _) hboard
      (show 0 ≤ (j:ℝ)/(m:ℝ) by positivity)
    rwa [𝔣             hL.le (by positivity),pow_rpow_div_nat hX hm,𝓎                ] at h
  have hxratio : X^j/(j.factorial:ℝ) ≤ L^((j:ℝ)/(m:ℝ))*(3:ℝ)^(u+1) := by
    have h := factorial_rpow_ratio hm hjm
    rw [hstyle] at h
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ L^((j:ℝ)/(m:ℝ))*((m.factorial:ℝ)^((j:ℝ)/(m:ℝ))) := hxpow
      _ ≤ L^((j:ℝ)/(m:ℝ))*((j.factorial:ℝ)*(3:ℝ)^(u+1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hchoose : (N.choose j:ℝ) ≤ (3/2)*(L^((j:ℝ)/(m:ℝ))*(3:ℝ)^(u+1)) := by
    calc
      _ ≤ (N:ℝ)^j/(j.factorial:ℝ) := 𝓧                     (α:=ℝ) j N
      _ ≤ ((3/2)*X^j)/(j.factorial:ℝ) := by
        exact div_le_div_of_nonneg_right (board_power_le (by omega) hN (by omega)) (by positivity)
      _ = (3/2)*(X^j/(j.factorial:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxratio (by norm_num)
  have hpart := part_rpow_bound hLd ha
  have hcomb : L^((1:ℝ)/((j:ℝ)+1))*L^((j:ℝ)/(m:ℝ)) = L*L^(-e) := by
    have hx : (1:ℝ)/((j:ℝ)+1)+(j:ℝ)/(m:ℝ) = 1+ -e := by
      dsimp [e]
      ring
    calc
      _ = L^((1:ℝ)/((j:ℝ)+1)+(j:ℝ)/(m:ℝ)) := (𝓚             hL _ _).symm
      _ = _ := by rw [hx,𝓚             hL,𝔡            ]
  obtain ⟨he,hexp⟩ := large_rank_remainder_exponent hs hj hjs
  change 0 ≤ e at he
  change (6:ℝ)+3*(u:ℝ) ≤ (j:ℝ)/2+e*(T:ℝ) at hexp
  have hLT : (2:ℝ)^T ≤ L := (pow_le_pow_right₀ (by norm_num) hT).trans hLd
  have hdecay : (2:ℝ)^(-((j:ℝ)/2))*L^(-e) ≤ ((2:ℝ)^(6+3*u:ℕ))⁻¹ := by
    have h := 𝕜                           (by positivity : 0 < (2:ℝ)^T) hLT
      (show -e ≤ 0 by linarith)
    rw [← 𝓢                     (by norm_num)] at h
    calc
      _ ≤ (2:ℝ)^(-((j:ℝ)/2))*(2:ℝ)^((T:ℝ)*(-e)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2:ℝ)^(-((j:ℝ)/2+e*T)) := by
        rw [← 𝓚             (by norm_num)]
        congr 1
        ring
      _ ≤ (2:ℝ)^(-((6+3*u:ℕ):ℝ)) := by
        apply 𝓴                                (by norm_num)
        push_cast
        linarith
      _ = _ := by rw [𝔢             (by norm_num),𝓎                ]
  change (2:ℝ)^a*(N.choose j:ℝ) ≤ L*(9/128)*(3/8:ℝ)^u
  calc
    _ ≤ (L^((1:ℝ)/((j:ℝ)+1))*(2:ℝ)^(-((j:ℝ)/2))) *
        ((3/2)*(L^((j:ℝ)/(m:ℝ))*(3:ℝ)^(u+1))) :=
      mul_le_mul hpart hchoose (by positivity) (by positivity)
    _ = (L^((1:ℝ)/((j:ℝ)+1))*L^((j:ℝ)/(m:ℝ)))*
        ((3/2)*(3:ℝ)^(u+1)*(2:ℝ)^(-((j:ℝ)/2))) := by ring
    _ = (L*(3/2)*(3:ℝ)^(u+1))*((2:ℝ)^(-((j:ℝ)/2))*L^(-e)) := by
      rw [hcomb]
      ring
    _ ≤ (L*(3/2)*(3:ℝ)^(u+1))*((2:ℝ)^(6+3*u:ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by
      rw [pow_add (2:ℝ),pow_mul (2:ℝ),pow_succ (3:ℝ),div_pow]
      norm_num
      ring

private theorem reverse_three_eighths_sum (r : ℕ) :
    (∑ i ∈ 𝒥            r, (3/8:ℝ)^(r-1-i)) ≤ 8/5 := by
  rw [𝓿                       ]
  have h := geom_sum_mul (3/8:ℝ) r
  have hp : 0 ≤ (3/8:ℝ)^r := by positivity
  linarith

/-- On large boards the singleton and packed shapes bound all shapes
with strictly fewer omitted parts. -/
theorem score_bound_large_board_lower_rank {N d s k : ℕ} {D : Finset ℕ}
    (hs : 14 ≤ s) (hN : 6*s^2 ≤ N) (hk : 0 < k) (hks : k ≤ s+1)
    (hpos : ∀ a ∈ D, 0 < a) (hSum : ∑ a ∈ D, a = d)
    (hT : (s+1).choose 2 ≤ d) (hc : 2 ≤ D.card) (hcs : D.card < s) :
    fails (𝒜          1 N) D ≤ max (2^(d-1)) (fails (𝒜          1 N) (packed s k)) := by
  let P := packed s k
  let target : ℕ := max (2^(d-1)) (fails (𝒜          1 N) P)
  let L : ℝ := 2*(target:ℝ)
  have hD : D.Nonempty := 𝒦.mp               (by omega)
  have hd : 0 < d := (𝓘              (by omega : 2 ≤ s+1)).trans_le hT
  have hd' : (2:ℝ)^(d-1) ≤ (target:ℝ) := by
    dsimp only [target]
    exact_mod_cast (le_max_left (2^(d-1):ℕ) (fails (𝒜          1 N) P))
  have hLd : (2:ℝ)^d ≤ L := by
    have he := pow_succ' (2:ℝ) (d-1)
    rw [𝒷                  hd] at he
    rw [he]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hL : 0 < L := (by positivity : 0 < (2:ℝ)^d).trans_le hLd
  have hP : P.Nonempty := 𝒦.mp               (by
    change 0 < (packed s k).card
    rw [packed_card hk hks]
    omega)
  have hPs : P ⊆ 𝒜          1 (s+1) := by
    intro a ha
    exact 𝒱                       ha
  have hNs : s ≤ N := by nlinarith
  have hbin := binomial_le_fails s (N-s) hP hPs
  change _ ≤ fails (𝒜          1 (s+(N-s))) (packed s k) at hbin
  rw [packed_card hk hks,𝓛                 hNs] at hbin
  have hLB : ((N-s).choose (s-1):ℝ) ≤ L := by
    have h' : (N-s).choose (s-1) ≤ target := hbin.trans (le_max_right _ _)
    have ht : ((N-s).choose (s-1):ℝ) ≤ (target:ℝ) := by exact_mod_cast h'
    have hl : 0 ≤ (target:ℝ) := by positivity
    dsimp [L]
    linarith
  refine (fails_le_upperPolynomial N D hpos).trans ?_
  rw [upperPolynomial_decompose N hD,trim_card]
  have hf0 : (firstWeight D:ℝ) ≤ (2:ℝ)^(d-1)*(1/2) := first_weight_le_half hc hpos hSum
  have hf : 2*(firstWeight D:ℝ) ≤ L/2 := by
    dsimp [L]
    linarith
  have hterm (i : ℕ) (hi : i ∈ 𝒥            (D.card-1)) :
      2*((firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ)) ≤
        L*(9/128)*(3/8:ℝ)^(s-3-i) := by
    have hi' := 𝒶.mp                hi
    let j := i+1
    have hj : j < D.card := by dsimp [j]; omega
    have hE : ((trim^[j]) D).Nonempty := 𝒦.mp               (by rw [trim_iterate_card]; omega)
    let a := ((trim^[j]) D).max' hE
    have ha : (j+1)*a+(j+1).choose 2 ≤ d :=
      (trimmed_max_pair_bound hpos hj hE).trans_eq hSum
    have hapos := hpos _ (trim_iterate_subset D j (𝒳               _ hE))
    change 0 < a at hapos
    have hEq : (trim^[i]) (trim D) = (trim^[j]) D := by rw [𝒾                          ]
    rw [hEq,firstWeight,dif_pos hE,𝔇           ,𝓭             ]
    change 2*((2:ℝ)^(a-1)*(N.choose j:ℝ)) ≤ _
    rw [← mul_assoc, ← pow_succ', 𝒷                  hapos,show s-3-i = s-2-j by dsimp [j]; omega]
    exact large_board_lower_rank_term hs hN (by dsimp [j]; omega)
      (by omega) hT hLd hLB ha
  have hsum : 2*(∑ i ∈ 𝒥            (D.card-1),
      (firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ)) ≤ L*(9/80) := by
    rw [𝓋             ]
    calc
      _ ≤ ∑ i ∈ 𝒥            (D.card-1), L*(9/128)*(3/8:ℝ)^(s-3-i) :=
        𝒴                 hterm
      _ ≤ ∑ i ∈ 𝒥            (s-2), L*(9/128)*(3/8:ℝ)^(s-3-i) :=
        𝓨                                     (𝔑                 (by omega))
          (fun i _ _ => by positivity)
      _ ≤ L*(9/128)*(8/5) := by
        rw [← 𝓋             ]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show s-3 = (s-2)-1 by omega]
        exact reverse_three_eighths_sum (s-2)
      _ = _ := by ring
  have hcast : (firstWeight D:ℝ)+(∑ i ∈ 𝒥            (D.card-1),
      (firstWeight ((trim^[i]) (trim D)):ℝ)*(N.choose (i+1):ℝ)) ≤ (target:ℝ) := by
    dsimp [L] at *
    linarith
  exact_mod_cast hcast

theorem score_bound_large_deficits {N d s k : ℕ} {D : Finset ℕ}
    (hd : 104 < d) (hdN : d ≤ N) (hk : 0 < k) (hks : k ≤ s+1)
    (hparam : d+k = (s+2).choose 2)
    (hpos : ∀ a ∈ D, 0 < a) (hSum : (∑ a ∈ D, a) = d) :
    fails (𝒜          1 N) D ≤ max (fails (𝒜          1 N) {d})
      (fails (𝒜          1 N) (packed s k)) := by
  have hs : 14 ≤ s := by
    by_contra! h
    have hmono := 𝓈                    2 (show s+2 ≤ 15 by omega)
    rw [show (15:ℕ).choose 2 = 105 by decide] at hmono
    omega
  have hT : (s+1).choose 2 ≤ d := by
    rw [choose_two_next] at hparam
    omega
  have hcs : D.card ≤ s := by
    have h := initial_interval_minimal D hpos
    rw [hSum] at h
    by_contra! hcard
    have hmono := 𝓈                    2 (show s+2 ≤ D.card+1 by omega)
    omega
  have hD : D.Nonempty := by
    by_contra hn
    rw [𝒩.mp                                hn,𝔱               ] at hSum
    omega
  have hcard := 𝒦.mpr               hD
  by_cases hc1 : D.card = 1
  · obtain ⟨x,hx⟩ := 𝔍.mp                  hc1
    have hx' : x = d := by simpa [hx] using hSum
    rw [hx,hx']
    exact le_max_left _ _
  have hc : 2 ≤ D.card := by omega
  rw [fails_singleton (by omega : 0 < d) (by omega : d ≤ N+1)]
  by_cases hboard : N ≤ 6*s^2
  · exact (score_bound_small_board hs hT hboard hpos hSum hc hcs).trans (le_max_left _ _)
  rcases hcs.eq_or_lt with he | he
  · exact (score_bound_large_board_same_rank hk hks (by omega : 6*s^2 ≤ N)
      he hpos (by simpa [hSum] using hparam)).trans (le_max_right _ _)
  · exact score_bound_large_board_lower_rank hs (by omega : 6*s^2 ≤ N) hk hks hpos hSum hT hc he

/-- The maximal-score bound for the two explicit omitted sets suffices
for the repository's exact statement. -/
theorem canonical_from_score_bound
    (hbound : ∀ N d s k : ℕ, 0 < N → 0 < d → d ≤ N → d < (N+1).choose 2 →
      0 < k → k ≤ s+1 → d+k = (s+2).choose 2 →
      ∀ D : Finset ℕ, D ⊆ 𝒜          1 N → (∑ a ∈ D, a)=d →
        fails (𝒜          1 N) D ≤
          max (fails (𝒜          1 N) {d}) (fails (𝒜          1 N) (packed s k))) :
    type_of% @OMA.S_arxiv_1911_11038.main := by
  change ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N+1).choose 2 →
    ∃ L : Finset ℕ, (L ⊆ 𝒜          1 N ∧ (∑ a ∈ L, a)=v) ∧ ExtremalShape N L ∧
      ∀ M : Finset ℕ, (M ⊆ 𝒜          1 N ∧ (∑ a ∈ M, a)=v) →
        belowCount (𝒜          1 N) L ≤ belowCount (𝒜          1 N) M
  intro N v hN hv hlo hhi
  let B := 𝒜          1 N
  let d := (N+1).choose 2 - v
  have hdN : d ≤ N := by
    have ht := 𝒪                     N 1
    rw [𝒲                   ] at ht
    change (N+1).choose 2 = N + N.choose 2 at ht
    dsimp [d]
    omega
  have hdT : d < (N+1).choose 2 := by dsimp [d]; omega
  have hlift {D : Finset ℕ} (hD : D ⊆ B) (hdsum : (∑ a ∈ D, a) = d)
      (hshape : ExtremalShape N (B \ D))
      (hmaxD : ∀ E : Finset ℕ, E ⊆ B → (∑ a ∈ E, a)=d → fails B E ≤ fails B D) :
      ∃ L : Finset ℕ, (L ⊆ B ∧ (∑ a ∈ L, a)=v) ∧ ExtremalShape N L ∧
        ∀ M : Finset ℕ, (M ⊆ B ∧ (∑ a ∈ M, a)=v) → belowCount B L ≤ belowCount B M := by
    let L := B \ D
    have hl := 𝓜                (f := id) hD
    change (∑ a ∈ L, a) + (∑ a ∈ D, a) = ∑ a ∈ B, a at hl
    simp only [B,sum_interval_eq_choose,hdsum,d] at hl
    refine ⟨L,⟨𝒹                  ,by omega⟩,hshape,?_⟩
    intro M hM
    let E := B \ M
    have hEsum : (∑ a ∈ E, a) = d := sum_of_missing_parts hM.1 hM.2 hhi
    have hf := hmaxD E 𝒹                   hEsum
    rw [belowCount_eq_aboveCount 𝒹                  , belowCount_eq_aboveCount hM.1]
    change aboveCount B (B \ (B \ D)) ≤ aboveCount B E
    rw [𝒸                          hD]
    have hDtot := aboveCount_add_fails B D
    have hEtot := aboveCount_add_fails B E
    omega
  by_cases h0 : d = 0
  · apply hlift (𝓬                   B) (by simp [h0])
    · exact Or.inl ⟨0,by omega,by simp [B,𝒞             ]⟩
    · intro E hE hEave
      have he : E = ∅ := by
        apply 𝓊.mpr                                
        intro a ha
        have hp := (𝒞.mp              (hE ha)).1
        have hineq : a ≤ ∑ b ∈ E, b := 𝓁                    (f := fun b : ℕ => b) (fun _ _ => 𝒿           _) ha
        omega
      rw [he]
  obtain ⟨s,k,hk,hks,hparam⟩ := exists_packed_parameters d
  obtain ⟨hS,hshapeS⟩ := singleton_candidate (by omega : 0 < d) hdN
  obtain ⟨hP,hshapeP⟩ := packed_candidate hN (by omega : 0 < d) hdN hdT hk hks hparam
  have hPsum : (∑ a ∈ packed s k, a) = d := by
    have := packed_sum hk hks
    omega
  by_cases hc : fails B {d} ≤ fails B (packed s k)
  · exact hlift hP hPsum hshapeP (fun E he hesum => by
      have hb := hbound N d s k hN (by omega) hdN hdT hk hks hparam E he hesum
      change fails B E ≤ max (fails B {d}) (fails B (packed s k)) at hb
      exact hb.trans_eq (max_eq_right hc))
  · exact hlift hS (by simp) hshapeS (fun E he hesum => by
      have hb := hbound N d s k hN (by omega) hdN hdT hk hks hparam E he hesum
      change fails B E ≤ max (fails B {d}) (fails B (packed s k)) at hb
      exact hb.trans_eq (max_eq_left (le_of_not_ge hc)))

end StrictSubpartitions

theorem OMA.rootSolution_arxiv_1911_11038 : type_of% @OMA.S_arxiv_1911_11038.main := by
  apply StrictSubpartitions.canonical_from_score_bound
  intro N d s k _hN hd hdN _hdT hk hks hparam D hD hsum
  have hp (a : ℕ) (ha : a ∈ D) : 0 < a := (𝒞.mp              (hD ha)).1
  by_cases hsmall : d ≤ 104
  · exact StrictSubpartitions.score_bound_small_deficits hd hsmall hdN hk hks hparam hp hsum
  · exact StrictSubpartitions.score_bound_large_deficits (by omega) hdN hk hks hparam hp hsum

-- Step proof (proverF2s for @YevhenDiachenko0): the copied root theorem covers every deficit;
-- here v = C(N+1,2) - d with 26 <= d <= N, so 0 < N, 0 < v and C(N,2) <= v.
theorem OMA.solution : OMA.R_arxiv_1911_11038_R1_H2_R1.H1 := by
  intro N v d hd _ hdN hv hdef
  have hc : (N+1).choose 2 = N.choose 2 + N := by
    simpa only [𝒲                   , 𝓂           ] using (Nat.choose_succ_succ N 1)
  have hN : 0 < N := by omega
  have hpos : 0 < N.choose 2 := 𝓘              (by omega)
  exact OMA.rootSolution_arxiv_1911_11038 N v hN (by omega) (by omega) hv
