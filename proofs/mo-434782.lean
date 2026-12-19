import OMAStatements.S_mo_434782
open Bool renaming false_eq_true → 𝒳,true_eq_false → 𝓭
open Finset renaming mem_filter → 𝒜,univ → 𝒢,mem_univ → 𝒥,sum_eq_zero → 𝒩,sum_eq_single → 𝒪,sum_sub_distrib → 𝒬,sum_congr → 𝒯,Ioc → 𝒰,mem_insert → 𝒱,card_le_card_of_injOn → 𝒲,mem_singleton → 𝒴,mem_product → 𝒵,mem_coe → 𝒶,mem_image → 𝒷,mem_inter → 𝒸,sum_insert → 𝒽,mem_Icc → 𝒾,mem_erase → 𝒿,card_le_card → 𝓀,sum_le_sum → 𝓁,mem_insert_self → 𝓂,mem_singleton_self → 𝓅,mem_insert_of_mem → 𝓇,pair_comm → 𝓉,mem_sdiff → 𝓊,Icc → 𝓋,sum_pair → 𝓌,Ioc_eq_empty → 𝓎,subset_univ → 𝓑,card_eq_sum_card_fiberwise → 𝓓,card_pos → 𝓖,ssubset_iff_subset_ne → 𝓗,mem_Ioc → 𝓘,mem_image_of_mem → 𝓚,sum_add_distrib → 𝓜,card_image_le → 𝓢,induction_on → 𝓣,card_lt_card → 𝓥,sum_subset → 𝓩,sum_filter → 𝓪,sum_empty → 𝓫,card_univ → 𝓬,sum_nbij → 𝓮,sum_comm → 𝓯,sum_union_inter → 𝓹,sum_singleton → 𝓺,sum_le_sum_of_subset → 𝓻,sum_ite_eq → 𝓼,sum_image → 𝓽,sum_filter_add_sum_filter_not → 𝓾,sum_apply → 𝓿,mul_sum → 𝔀,mem_union_right → 𝔁,mem_union_left → 𝔂,mem_sigma → 𝔃,mem_biUnion → 𝔄,insert_eq_of_mem → 𝔅,filter_subset → 𝔇,exists_min_image → 𝔈,disjoint_left → 𝔉,card_union_le → 𝔊,card_sigma → 𝔍,card_product → 𝔎,card_pair → 𝔏,card_nsmul_le_card_nsmul → 𝔐,card_le_univ → 𝔑,card_le_two → 𝔒,card_fin → 𝔓,card_erase_of_mem → 𝔔,card_erase_add_one → 𝔖,card_eq_two → 𝔗,card_eq_one → 𝔘,card_biUnion → 𝔙,biUnion_insert → 𝔚
open Fintype renaming card → 𝒹,equivFinOfCardEq → 𝓆,card_prod → 𝓦,card_fin → 𝓨,ofFinite → 𝓴,card_subtype → 𝓵,card_option → 𝓶,card_coe → 𝓷
open Function renaming Injective → 𝓍,ne_iff → 𝓳
open Function.Embedding renaming refl → 𝓏
open List renaming mem_append_left → 𝓃,mem_singleton → 𝔜
open List.Nodup renaming of_append_left → 𝓔
open Nat renaming mul_le_mul_left → 𝓒,le_of_mul_le_mul_right → 𝓙,mul_le_mul_right → 𝓧,cast_one → 𝓱,cast_add → 𝓲
open Set renaming disjoint_left → 𝒞,mem_iUnion → 𝒦,mem_biUnion → 𝒻,subset_iUnion → 𝓈,range → 𝓐,subset_biUnion_of_mem → 𝓛,mem_setOf_eq → 𝓰


-- Problem: Classes of graphs that are minors of bounded degree graphs in the same class
-- Upstream: formal-conjectures statements/mo-434782.lean:0 (declaration OMA.S_mo_434782.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation via apex grids, discrete face-potential Euler bound, tree peeling, and Mader's theorem.

namespace MO434782Disproof

open Classical
open OMA.S_mo_434782

lemma induce_walk_mono {V : Type} {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hr : (G.induce s).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce t).Reachable ⟨x, hst hx⟩ ⟨y, hst hy⟩ := by
  rcases hr with ⟨p⟩
  exact ⟨p.map (⟨fun z => ⟨z.1, hst z.2⟩, fun h => h⟩ : (G.induce s) →g (G.induce t))⟩

lemma isMinor_of_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V ↪ W) (hf : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) : IsMinor G H := by
  refine ⟨fun v => {f v}, ?_, ?_, ?_⟩
  · intro v
    refine ⟨fun x y => ?_⟩
    have hx : x.1 = f v := x.2
    have hy : y.1 = f v := y.2
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    exact SimpleGraph.Reachable.refl _
  · intro u v huv
    exact Set.disjoint_singleton.mpr (f.injective.ne huv)
  · intro u v huv
    exact ⟨f u, rfl, f v, rfl, hf u v huv⟩

lemma isMinor_refl {V : Type} (G : SimpleGraph V) : IsMinor G G :=
  isMinor_of_embedding (𝓏                       V) (fun _ _ h => h)

lemma isMinor_of_le {V : Type} {G H : SimpleGraph V} (hle : G ≤ H) : IsMinor G H :=
  isMinor_of_embedding (𝓏                       V) (fun _ _ h => hle h)

lemma isMinor_of_equiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (he : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) : IsMinor G H :=
  isMinor_of_embedding e.toEmbedding he

lemma isMinor_trans {U V W : Type} {F : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
    (h1 : IsMinor F G) (h2 : IsMinor G H) : IsMinor F H := by
  rcases h1 with ⟨B₁, hB₁c, hB₁d, hB₁a⟩
  rcases h2 with ⟨B₂, hB₂c, hB₂d, hB₂a⟩
  refine ⟨fun u => ⋃ v ∈ B₁ u, B₂ v, ?_, ?_, ?_⟩
  · intro u
    have hne1 : Nonempty (B₁ u) := (hB₁c u).nonempty
    rcases hne1 with ⟨⟨v₀, hv₀⟩⟩
    have hne2 : Nonempty (B₂ v₀) := (hB₂c v₀).nonempty
    rcases hne2 with ⟨⟨w₀, hw₀⟩⟩
    haveI : Nonempty (⋃ v ∈ B₁ u, B₂ v : Set W) := ⟨⟨w₀, 𝒻               hv₀ hw₀⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨vx, hvx, hxw⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨vy, hvy, hyw⟩
    have hreach : (G.induce (B₁ u)).Reachable ⟨vx, hvx⟩ ⟨vy, hvy⟩ := (hB₁c u).preconnected _ _
    rcases hreach with ⟨p⟩
    have aux : ∀ {a b : B₁ u} (q : (G.induce (B₁ u)).Walk a b)
        {xa xb : W} (hxa : xa ∈ B₂ a.1) (hxb : xb ∈ B₂ b.1),
        (H.induce (⋃ v ∈ B₁ u, B₂ v)).Reachable
          ⟨xa, 𝒻               a.2 hxa⟩ ⟨xb, 𝒻               b.2 hxb⟩ := by
      intro a b q
      induction q with
      | @nil a =>
        intro xa xb hxa hxb
        have hsub : B₂ a.1 ⊆ ⋃ v ∈ B₁ u, B₂ v := 𝓛                         a.2
        exact induce_walk_mono hsub hxa hxb ((hB₂c a.1).preconnected ⟨xa, hxa⟩ ⟨xb, hxb⟩)
      | @cons a c b hadj q' ih =>
        intro xa xb hxa hxb
        rcases hB₂a a.1 c.1 hadj with ⟨x', hx', y', hy', hxy'⟩
        have hsub : B₂ a.1 ⊆ ⋃ v ∈ B₁ u, B₂ v := 𝓛                         a.2
        have r1 := induce_walk_mono hsub hxa hx' ((hB₂c a.1).preconnected ⟨xa, hxa⟩ ⟨x', hx'⟩)
        have r2 : (H.induce (⋃ v ∈ B₁ u, B₂ v)).Reachable
            ⟨x', 𝒻               a.2 hx'⟩ ⟨y', 𝒻               c.2 hy'⟩ :=
          SimpleGraph.Adj.reachable hxy'
        have r3 := ih hy' hxb
        exact r1.trans (r2.trans r3)
    exact aux p hxw hyw
  · intro u₁ u₂ hu
    rw [𝒞                ]
    intro w hw₁ hw₂
    rcases Set.mem_iUnion₂.mp hw₁ with ⟨v₁, hv₁, hwv₁⟩
    rcases Set.mem_iUnion₂.mp hw₂ with ⟨v₂, hv₂, hwv₂⟩
    have hv : v₁ ≠ v₂ := by
      intro heq
      subst heq
      exact 𝒞.mp                 (hB₁d u₁ u₂ hu) hv₁ hv₂
    exact 𝒞.mp                 (hB₂d v₁ v₂ hv) hwv₁ hwv₂
  · intro u₁ u₂ huv
    rcases hB₁a u₁ u₂ huv with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
    rcases hB₂a v₁ v₂ hv12 with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, 𝒻               hv₁ hx, y, 𝒻               hv₂ hy, hxy⟩

lemma isMinor_top_mono {a b : ℕ} (hab : a ≤ b) :
    IsMinor (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b)) :=
  isMinor_of_embedding (Fin.castLEEmb hab) (fun _ _ h => (Fin.castLEEmb hab).injective.ne h)

lemma mader_clique_minor (r : ℕ) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < n → 2 ^ r * n ≤ G.edgeFinset.card →
      IsMinor (⊤ : SimpleGraph (Fin (r + 1))) G := by
  induction r with
  | zero =>
    intro n G hn _
    refine isMinor_of_embedding ⟨fun _ => ⟨0, hn⟩, fun a b _ => Fin.ext (by omega)⟩ ?_
    intro u v huv
    exact absurd (Fin.ext (by omega)) huv
  | succ r ih =>
    intro n G hn hedges
    let P : ℕ → Prop := fun k =>
      0 < k ∧ ∃ H : SimpleGraph (Fin k), IsMinor H G ∧ 2 ^ (r + 1) * k ≤ H.edgeFinset.card
    have hPn : P n := ⟨hn, G, isMinor_refl G, hedges⟩
    let k := Nat.find (⟨n, hPn⟩ : ∃ k, P k)
    have hPk : P k := Nat.find_spec (⟨n, hPn⟩ : ∃ k, P k)
    have hmin : ∀ k' < k, ¬ P k' := fun k' hk' => Nat.find_min (⟨n, hPn⟩ : ∃ k, P k) hk'
    rcases hPk with ⟨hk_pos, H, hHG, hHedges⟩
    have hEpos : 0 < H.edgeFinset.card := by
      have : 0 < 2 ^ (r + 1) * k := Nat.mul_pos (by positivity) hk_pos
      omega
    rcases 𝓖.mp               hEpos with ⟨e₀, he₀⟩
    rcases Quot.exists_rep e₀ with ⟨⟨v, u₀⟩, rfl⟩
    have hvu₀ : H.Adj v u₀ := SimpleGraph.mem_edgeFinset.mp he₀
    let N : Finset (Fin k) := H.neighborFinset v
    have hNpos : 0 < N.card := 𝓖.mpr               ⟨u₀, (H.mem_neighborFinset v u₀).mpr hvu₀⟩
    have hdeg_in_N : ∀ u ∈ N, 2 ^ (r + 1) ≤ (N ∩ H.neighborFinset u).card := by
      intro u hu
      have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
      have hne : v ≠ u := H.ne_of_adj hvu
      have hk2 : 2 ≤ k := by
        have : ({v, u} : Finset (Fin k)).card ≤ 𝒹            (Fin k) := 𝔑                   _
        rw [𝔏                hne, 𝓨               ] at this
        exact this
      have hk1_pos : 0 < k - 1 := by omega
      have hk1_lt : k - 1 < k := by omega
      let S : Finset (Fin k) := 𝒢.erase           u
      have hScard : S.card = k - 1 := by
        rw [𝔔                        (𝒥               u), 𝔓              ]
      let eS : S ≃ Fin (k - 1) := 𝓆                        (by simp [hScard])
      let f : Fin k → Fin (k - 1) := fun x =>
        if hx : x = u then eS ⟨v, 𝒿.mpr                ⟨hne, 𝒥               v⟩⟩
        else eS ⟨x, 𝒿.mpr                ⟨hx, 𝒥               x⟩⟩
      have hf_eq : f u = f v := by
        simp only [f, ↓reduceDIte, hne, dite_false]
      have hf_inj_on : ∀ x y : Fin k, f x = f y →
          x = y ∨ (x = v ∧ y = u) ∨ (x = u ∧ y = v) := by
        intro x y hxy
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · left; exact hxu.trans hyu.symm
        · simp only [f, hxu, hyu, ↓reduceDIte, dite_false] at hxy
          have := congrArg Subtype.val (eS.injective hxy)
          right; right; exact ⟨hxu, this.symm⟩
        · simp only [f, hxu, hyu, ↓reduceDIte, dite_false] at hxy
          have := congrArg Subtype.val (eS.injective hxy)
          right; left; exact ⟨this, hyu⟩
        · simp only [f, hxu, hyu, dite_false] at hxy
          left; exact congrArg Subtype.val (eS.injective hxy)
      let H' : SimpleGraph (Fin (k - 1)) :=
        { Adj := fun a b => a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ H.Adj x y
          symm := ⟨fun a b ⟨hab, x, y, hx, hy, hxy⟩ => ⟨hab.symm, y, x, hy, hx, hxy.symm⟩⟩
          loopless := ⟨fun a ⟨ha, _⟩ => ha rfl⟩ }
      have hH'H : IsMinor H' H := by
        refine ⟨fun a => {x : Fin k | f x = a}, ?_, ?_, ?_⟩
        · intro a
          have hmem : (eS.symm a).1 ∈ {x : Fin k | f x = a} := by
            have hne_u : (eS.symm a).1 ≠ u := (𝒿.mp                (eS.symm a).2).1
            simp only [𝓰               , f, hne_u, dite_false]
            exact eS.apply_symm_apply a
          haveI : Nonempty {x : Fin k | f x = a} := ⟨⟨(eS.symm a).1, hmem⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
          have hfx : f x = f y := hx.trans hy.symm
          rcases hf_inj_on x y hfx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable hvu
          · exact SimpleGraph.Adj.reachable hvu.symm
        · intro a b hab
          rw [𝒞                ]
          intro x hxa hxb
          exact hab (hxa.symm.trans hxb)
        · intro a b ⟨_, x, y, hx, hy, hxy⟩
          exact ⟨x, hx, y, hy, hxy⟩
      have hH'G : IsMinor H' G := isMinor_trans hH'H hHG
      have hH'lt : H'.edgeFinset.card < 2 ^ (r + 1) * (k - 1) := by
        by_contra hge
        push_neg at hge
        refine hmin (k - 1) hk1_lt ⟨hk1_pos, H', hH'G, ?_⟩
        refine hge.trans (le_of_eq ?_)
        congr 1
        ext e
        simp only [SimpleGraph.mem_edgeFinset]
      let E_dup : Finset (Sym2 (Fin k)) := (N ∩ H.neighborFinset u).image (fun w => s(v, w))
      let E_rem : Finset (Sym2 (Fin k)) := (H.edgeFinset.erase s(v, u)) \ E_dup
      have hcard_H : H.edgeFinset.card ≤ E_rem.card + 1 + E_dup.card := by
        have h1 : H.edgeFinset.card ≤ (H.edgeFinset.erase s(v, u)).card + 1 := by
          have hmem_vu : s(v, u) ∈ H.edgeFinset := by simpa using hvu
          have := 𝔖                         hmem_vu
          omega
        have h2 : (H.edgeFinset.erase s(v, u)).card ≤ E_rem.card + E_dup.card := by
          have hsub : H.edgeFinset.erase s(v, u) ⊆ E_rem ∪ E_dup := by
            intro e he
            by_cases h : e ∈ E_dup
            · exact 𝔁                      _ h
            · exact 𝔂                     _ (𝓊.mpr                ⟨he, h⟩)
          exact (𝓀                   hsub).trans (𝔊                    _ _)
        omega
      have hcard_dup : E_dup.card ≤ (N ∩ H.neighborFinset u).card := 𝓢                   
      have hcard_rem : E_rem.card ≤ H'.edgeFinset.card := by
        refine 𝒲                            (Sym2.map f) ?_ ?_
        · intro e he
          have he' := 𝓊.mp                he
          have he_erase := 𝒿.mp                he'.1
          rcases Quot.exists_rep e with ⟨⟨x, y⟩, rfl⟩
          have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he_erase.2
          have hne_f : f x ≠ f y := by
            intro hfeq
            rcases hf_inj_on x y hfeq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.loopless.irrefl x hxy
            · exact he_erase.1 rfl
            · exact he_erase.1 Sym2.eq_swap
          rw [𝒶             , SimpleGraph.mem_edgeFinset]
          exact ⟨hne_f, x, y, rfl, rfl, hxy⟩
        · intro e₁ he₁ e₂ he₂ hmap
          have h1 := 𝓊.mp                he₁
          have h2 := 𝓊.mp                he₂
          have h1e := 𝒿.mp                h1.1
          have h2e := 𝒿.mp                h2.1
          rcases Quot.exists_rep e₁ with ⟨⟨x₁, y₁⟩, rfl⟩
          rcases Quot.exists_rep e₂ with ⟨⟨x₂, y₂⟩, rfl⟩
          have ha₁ : H.Adj x₁ y₁ := SimpleGraph.mem_edgeFinset.mp h1e.2
          have ha₂ : H.Adj x₂ y₂ := SimpleGraph.mem_edgeFinset.mp h2e.2
          change Sym2.map f s(x₁, y₁) = Sym2.map f s(x₂, y₂) at hmap
          simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmap
          have case_helper : ∀ a₁ b₁ a₂ b₂ : Fin k,
              H.Adj a₁ b₁ → H.Adj a₂ b₂ →
              s(a₁, b₁) ≠ s(v, u) → s(a₂, b₂) ≠ s(v, u) →
              s(a₁, b₁) ∉ E_dup → s(a₂, b₂) ∉ E_dup →
              f a₁ = f a₂ → f b₁ = f b₂ → s(a₁, b₁) = s(a₂, b₂) := by
            intro a₁ b₁ a₂ b₂ hab₁ hab₂ hne1 hne2 hnd1 hnd2 hfa hfb
            rcases hf_inj_on a₁ a₂ hfa with h_aeq | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
            · rcases hf_inj_on b₁ b₂ hfb with h_beq | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · rw [h_aeq, h_beq]
              · rw [h_aeq, hb1] at hab₁ hnd1
                rw [hb2] at hab₂
                exfalso; apply hnd1
                refine 𝒷.mpr                ⟨a₂, 𝒸.mpr               
                  ⟨(H.mem_neighborFinset v a₂).mpr hab₁.symm,
                   (H.mem_neighborFinset u a₂).mpr hab₂.symm⟩, Sym2.eq_swap⟩
              · rw [h_aeq, hb1] at hab₁
                rw [hb2] at hab₂ hnd2
                exfalso; apply hnd2
                refine 𝒷.mpr                ⟨a₂, 𝒸.mpr               
                  ⟨(H.mem_neighborFinset v a₂).mpr hab₂.symm,
                   (H.mem_neighborFinset u a₂).mpr hab₁.symm⟩, Sym2.eq_swap⟩
            · rcases hf_inj_on b₁ b₂ hfb with h_beq | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · rw [ha1, h_beq] at hab₁ hnd1
                rw [ha2] at hab₂
                exfalso; apply hnd1
                refine 𝒷.mpr                ⟨b₂, 𝒸.mpr               
                  ⟨(H.mem_neighborFinset v b₂).mpr hab₁,
                   (H.mem_neighborFinset u b₂).mpr hab₂⟩, rfl⟩
              · rw [ha1, hb1] at hab₁; exact absurd hab₁ (H.loopless.irrefl v)
              · rw [ha1, hb1] at hne1; exact absurd rfl hne1
            · rcases hf_inj_on b₁ b₂ hfb with h_beq | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · rw [ha1, h_beq] at hab₁
                rw [ha2] at hab₂ hnd2
                exfalso; apply hnd2
                refine 𝒷.mpr                ⟨b₂, 𝒸.mpr               
                  ⟨(H.mem_neighborFinset v b₂).mpr hab₂,
                   (H.mem_neighborFinset u b₂).mpr hab₁⟩, rfl⟩
              · rw [ha1, hb1] at hne1; exact absurd Sym2.eq_swap hne1
              · rw [ha1, hb1] at hab₁; exact absurd hab₁ (H.loopless.irrefl u)
          rcases hmap with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
          · exact case_helper x₁ y₁ x₂ y₂ ha₁ ha₂ h1e.1 h2e.1 h1.2 h2.2 hfa hfb
          · exact (case_helper x₁ y₁ y₂ x₂ ha₁ ha₂.symm h1e.1
              (by simpa [Sym2.eq_swap] using h2e.1) h1.2
              (by simpa [Sym2.eq_swap] using h2.2) hfa hfb).trans Sym2.eq_swap
      have hmul : 2 ^ (r + 1) * k = 2 ^ (r + 1) * (k - 1) + 2 ^ (r + 1) := by
        have : k = (k - 1) + 1 := by omega
        calc 2 ^ (r + 1) * k = 2 ^ (r + 1) * ((k - 1) + 1) := by rw [← this]
          _ = 2 ^ (r + 1) * (k - 1) + 2 ^ (r + 1) := by ring
      omega
    let eN : N ≃ Fin N.card := 𝓆                        (𝓷                N)
    let HN : SimpleGraph (Fin N.card) := (H.induce (N : Set (Fin k))).comap eN.symm
    have hHN_deg : ∀ a : Fin N.card, 2 ^ (r + 1) ≤ HN.degree a := by
      intro a
      let u := (eN.symm a).1
      have hu : u ∈ N := (eN.symm a).2
      have hle := hdeg_in_N u hu
      have hcard_eq : (N ∩ H.neighborFinset u).card ≤ HN.degree a := by
        rw [SimpleGraph.degree]
        refine 𝒲                           
          (fun w => if hw : w ∈ N then eN ⟨w, hw⟩ else a) ?_ ?_
        · intro w hw
          have hwm := 𝒸.mp                hw
          simp only [𝒶             , hwm.1, ↓reduceDIte, SimpleGraph.mem_neighborFinset]
          show H.Adj (eN.symm a).1 (eN.symm (eN ⟨w, hwm.1⟩)).1
          rw [eN.symm_apply_apply]
          exact (H.mem_neighborFinset u w).mp hwm.2
        · intro w₁ hw₁ w₂ hw₂ hfeq
          have hw₁N := (𝒸.mp                hw₁).1
          have hw₂N := (𝒸.mp                hw₂).1
          simp only [hw₁N, hw₂N, ↓reduceDIte] at hfeq
          exact congrArg Subtype.val (eN.injective hfeq)
      exact hle.trans hcard_eq
    have hHN_edges : 2 ^ r * N.card ≤ HN.edgeFinset.card := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := HN)
      have hlb : 2 ^ (r + 1) * N.card ≤ ∑ a : Fin N.card, HN.degree a := by
        calc 2 ^ (r + 1) * N.card = ∑ _a : Fin N.card, 2 ^ (r + 1) := by simp [mul_comm]
          _ ≤ ∑ a : Fin N.card, HN.degree a := 𝓁                 (fun a _ => hHN_deg a)
      rw [hsum] at hlb
      have hpow : 2 ^ (r + 1) * N.card = 2 * (2 ^ r * N.card) := by ring
      omega
    have hKr1 : IsMinor (⊤ : SimpleGraph (Fin (r + 1))) HN := ih N.card HN hNpos hHN_edges
    have hHN_ind : IsMinor HN (H.induce (N : Set (Fin k))) :=
      isMinor_of_equiv eN.symm (fun _ _ h => h)
    have hKr1_N : IsMinor (⊤ : SimpleGraph (Fin (r + 1))) (H.induce (N : Set (Fin k))) :=
      isMinor_trans hKr1 hHN_ind
    rcases hKr1_N with ⟨BN, hBNc, hBNd, hBNa⟩
    have hKr2_H : IsMinor (⊤ : SimpleGraph (Fin (r + 2))) H := by
      let B : Fin (r + 2) → Set (Fin k) := fun j =>
        if h : j.1 < r + 1 then Subtype.val '' BN ⟨j.1, h⟩ else {v}
      refine ⟨B, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j.1 < r + 1
        · have hBj : B j = Subtype.val '' BN ⟨j.1, hj⟩ := dif_pos hj
          rw [hBj]
          rcases (hBNc ⟨j.1, hj⟩).nonempty with ⟨⟨⟨w₀, hw₀N⟩, hw₀⟩⟩
          haveI : Nonempty (Subtype.val '' BN ⟨j.1, hj⟩ : Set (Fin k)) :=
            ⟨⟨w₀, ⟨⟨w₀, hw₀N⟩, hw₀, rfl⟩⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
          rcases hx with ⟨⟨x', hxN⟩, hxB, rfl⟩
          rcases hy with ⟨⟨y', hyN⟩, hyB, rfl⟩
          rcases (hBNc ⟨j.1, hj⟩).preconnected ⟨⟨x', hxN⟩, hxB⟩ ⟨⟨y', hyN⟩, hyB⟩ with ⟨p⟩
          exact ⟨p.map (⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun h => h⟩ :
            ((H.induce (N : Set (Fin k))).induce (BN ⟨j.1, hj⟩)) →g
            (H.induce (Subtype.val '' BN ⟨j.1, hj⟩)))⟩
        · have hBj : B j = {v} := dif_neg hj
          rw [hBj]
          haveI : Nonempty ({v} : Set (Fin k)) := ⟨⟨v, rfl⟩⟩
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
          have hx' : x = v := hx
          have hy' : y = v := hy
          subst hx'; subst hy'
          exact SimpleGraph.Reachable.refl _
      · intro i j hij
        by_cases hi : i.1 < r + 1 <;> by_cases hj : j.1 < r + 1
        · have hBi : B i = Subtype.val '' BN ⟨i.1, hi⟩ := dif_pos hi
          have hBj : B j = Subtype.val '' BN ⟨j.1, hj⟩ := dif_pos hj
          rw [hBi, hBj, 𝒞                ]
          have hne' : (⟨i.1, hi⟩ : Fin (r + 1)) ≠ ⟨j.1, hj⟩ := fun heq =>
            hij (Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) heq))
          rintro w ⟨⟨w₁, hw₁N⟩, hw1, rfl⟩ ⟨⟨w₂, hw₂N⟩, hw2, hw_eq⟩
          have hsub : (⟨w₁, hw₁N⟩ : (N : Set (Fin k))) = ⟨w₂, hw₂N⟩ := Subtype.ext hw_eq.symm
          rw [← hsub] at hw2
          exact 𝒞.mp                 (hBNd _ _ hne') hw1 hw2
        · have hBi : B i = Subtype.val '' BN ⟨i.1, hi⟩ := dif_pos hi
          have hBj : B j = {v} := dif_neg hj
          rw [hBi, hBj, Set.disjoint_singleton_right]
          rintro ⟨⟨w, hwN⟩, _, hweq⟩
          dsimp at hweq
          rw [hweq] at hwN
          exact H.loopless.irrefl v ((H.mem_neighborFinset v v).mp (𝒶.mp              hwN))
        · have hBi : B i = {v} := dif_neg hi
          have hBj : B j = Subtype.val '' BN ⟨j.1, hj⟩ := dif_pos hj
          rw [hBi, hBj, Set.disjoint_singleton_left]
          rintro ⟨⟨w, hwN⟩, _, hweq⟩
          dsimp at hweq
          rw [hweq] at hwN
          exact H.loopless.irrefl v ((H.mem_neighborFinset v v).mp (𝒶.mp              hwN))
        · exfalso
          exact hij (Fin.ext (by omega))
      · intro i j hij
        by_cases hi : i.1 < r + 1 <;> by_cases hj : j.1 < r + 1
        · have hBi : B i = Subtype.val '' BN ⟨i.1, hi⟩ := dif_pos hi
          have hBj : B j = Subtype.val '' BN ⟨j.1, hj⟩ := dif_pos hj
          rw [hBi, hBj]
          have hne' : (⟨i.1, hi⟩ : Fin (r + 1)) ≠ ⟨j.1, hj⟩ := fun heq =>
            hij (Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) heq))
          rcases hBNa _ _ hne' with ⟨⟨x, hxN⟩, hxB, ⟨y, hyN⟩, hyB, hxy⟩
          exact ⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩, y, ⟨⟨y, hyN⟩, hyB, rfl⟩, hxy⟩
        · have hBi : B i = Subtype.val '' BN ⟨i.1, hi⟩ := dif_pos hi
          have hBj : B j = {v} := dif_neg hj
          rw [hBi, hBj]
          rcases (hBNc ⟨i.1, hi⟩).nonempty with ⟨⟨⟨w, hwN⟩, hwB⟩⟩
          exact ⟨w, ⟨⟨w, hwN⟩, hwB, rfl⟩, v, rfl,
            ((H.mem_neighborFinset v w).mp (𝒶.mp              hwN)).symm⟩
        · have hBi : B i = {v} := dif_neg hi
          have hBj : B j = Subtype.val '' BN ⟨j.1, hj⟩ := dif_pos hj
          rw [hBi, hBj]
          rcases (hBNc ⟨j.1, hj⟩).nonempty with ⟨⟨⟨w, hwN⟩, hwB⟩⟩
          exact ⟨v, rfl, w, ⟨⟨w, hwN⟩, hwB, rfl⟩,
            (H.mem_neighborFinset v w).mp (𝒶.mp              hwN)⟩
        · exfalso
          exact hij (Fin.ext (by omega))
    exact isMinor_trans hKr2_H hHG

def gridGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj p q :=
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
    (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))
  symm := ⟨by
    intro p q h
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h2.symm, Or.inr h1⟩
    · exact Or.inl ⟨h2.symm, Or.inl h1⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, h1 | h1⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

def apexGrid (n : ℕ) : SimpleGraph (Option (Fin n × Fin n)) where
  Adj x y :=
    match x, y with
    | none, some _ => True
    | some _, none => True
    | some p, some q => (gridGraph n).Adj p q
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all
    exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp_all⟩

noncomputable def apexGridEquiv (n : ℕ) : Option (Fin n × Fin n) ≃ Fin (n * n + 1) :=
  𝓆                        (by simp [𝓶                  , 𝓦                ])

noncomputable def apexGridFin (n : ℕ) : FinGraph :=
  ⟨n * n + 1, (apexGrid n).comap (apexGridEquiv n).symm⟩

abbrev GridEdge := (ℤ × ℤ) × Bool

def geTail (e : GridEdge) : ℤ × ℤ := e.1

def geHead (e : GridEdge) : ℤ × ℤ :=
  if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

def geFaceL (e : GridEdge) : ℤ × ℤ :=
  if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2)

def geFaceR (e : GridEdge) : ℤ × ℤ :=
  if e.2 then (e.1.1, e.1.2) else (e.1.1, e.1.2 - 1)

def gridDiv (z : GridEdge → ℚ) (p : ℤ × ℤ) : ℚ :=
  z ((p.1 - 1, p.2), false) - z (p, false) + z ((p.1, p.2 - 1), true) - z (p, true)

lemma gridDiv_add (z₁ z₂ : GridEdge → ℚ) (p : ℤ × ℤ) :
    gridDiv (z₁ + z₂) p = gridDiv z₁ p + gridDiv z₂ p := by
  simp only [gridDiv, Pi.add_apply]; ring

lemma gridDiv_sub (z₁ z₂ : GridEdge → ℚ) (p : ℤ × ℤ) :
    gridDiv (z₁ - z₂) p = gridDiv z₁ p - gridDiv z₂ p := by
  simp only [gridDiv, Pi.sub_apply]; ring

lemma gridDiv_smul (a : ℚ) (z : GridEdge → ℚ) (p : ℤ × ℤ) :
    gridDiv (a • z) p = a * gridDiv z p := by
  simp only [gridDiv, Pi.smul_apply, smul_eq_mul]; ring

lemma gridDiv_zero (p : ℤ × ℤ) : gridDiv 0 p = 0 := by
  simp only [gridDiv, Pi.zero_apply]; ring

lemma gridDiv_sum {ι : Type*} (s : Finset ι) (f : ι → GridEdge → ℚ) (p : ℤ × ℤ) :
    gridDiv (fun e => ∑ i ∈ s, f i e) p = ∑ i ∈ s, gridDiv (f i) p := by
  induction s using 𝓣                   with
  | empty => simp [gridDiv]
  | @insert a s ha ih =>
    have hfun : (fun e => ∑ i ∈ insert a s, f i e) = f a + (fun e => ∑ i ∈ s, f i e) := by
      ext e; simp [𝒽                 ha]
    rw [hfun, gridDiv_add, ih, 𝒽                 ha]

lemma gridDiv_facePot (c : ℤ × ℤ → ℚ) (p : ℤ × ℤ) :
    gridDiv (fun e => c (geFaceL e) - c (geFaceR e)) p = 0 := by
  simp only [gridDiv, geFaceL, geFaceR, 𝒳                 , ↓reduceIte]; ring

lemma sum_Ioc_sub (f : ℤ → ℚ) (y m : ℤ) (hym : y ≤ m) :
    ∑ j ∈ 𝒰          y m, (f (j - 1) - f j) = f y - f m := by
  have hk : ∃ k : ℕ, m = y + k := ⟨(m - y).toNat, by omega⟩
  rcases hk with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : 𝒰          y (y + ↑(k + 1)) = insert (y + ↑(k + 1)) (𝒰          y (y + ↑k)) := by
      ext j
      simp only [𝓘             , 𝒱                , 𝓲           , 𝓱           ]
      omega
    have hnot : y + ↑(k + 1) ∉ 𝒰          y (y + ↑k) := by
      simp only [𝓘             , 𝓲           , 𝓱           ]
      omega
    rw [hset, 𝒽                 hnot, ih (by omega)]
    have hsub : y + ↑(k + 1) - 1 = y + ↑k := by push_cast; ring
    rw [hsub]
    ring

lemma discrete_poincare (n : ℕ) (z : GridEdge → ℚ)
    (hsupp : ∀ e : GridEdge, z e ≠ 0 → 0 ≤ e.1.1 ∧ e.1.1 < n ∧ 0 ≤ e.1.2 ∧ e.1.2 < n)
    (hdiv : ∀ p : ℤ × ℤ, gridDiv z p = 0) :
    ∃ c : ℤ × ℤ → ℚ, ∀ e : GridEdge, z e = c (geFaceL e) - c (geFaceR e) := by
  let c : ℤ × ℤ → ℚ := fun p => - ∑ j ∈ 𝒰          p.2 (n : ℤ), z ((p.1, j), false)
  refine ⟨c, fun ⟨⟨x, y⟩, b⟩ => ?_⟩
  cases b with
  | false =>
    simp only [geFaceL, geFaceR, 𝒳                 , ↓reduceIte, c]
    by_cases hy : y ≤ (n : ℤ)
    · have hset : 𝒰          (y - 1) (n : ℤ) = insert y (𝒰          y (n : ℤ)) := by
        ext j; simp only [𝓘             , 𝒱                ]; omega
      have hnot : y ∉ 𝒰          y (n : ℤ) := by simp
      rw [hset, 𝒽                 hnot]
      ring
    · have h1 : 𝒰          y (n : ℤ) = ∅ := 𝓎                   (by omega)
      have h2 : 𝒰          (y - 1) (n : ℤ) = ∅ := 𝓎                   (by omega)
      rw [h1, h2, 𝓫               ]
      by_contra hne
      have := hsupp ((x, y), false) (by simpa using hne)
      dsimp at this; omega
  | true =>
    simp only [geFaceL, geFaceR, ↓reduceIte, c]
    have hstep : ∀ j : ℤ, z ((x, j), false) - z ((x - 1, j), false) =
        z ((x, j - 1), true) - z ((x, j), true) := by
      intro j
      have hd := hdiv (x, j)
      simp only [gridDiv] at hd
      linarith
    have hsum : - ∑ j ∈ 𝒰          y (n : ℤ), z ((x - 1, j), false) -
        (- ∑ j ∈ 𝒰          y (n : ℤ), z ((x, j), false)) =
        ∑ j ∈ 𝒰          y (n : ℤ), (z ((x, j - 1), true) - z ((x, j), true)) := by
      calc - ∑ j ∈ 𝒰          y (n : ℤ), z ((x - 1, j), false) -
            (- ∑ j ∈ 𝒰          y (n : ℤ), z ((x, j), false))
          = ∑ j ∈ 𝒰          y (n : ℤ), z ((x, j), false) -
            ∑ j ∈ 𝒰          y (n : ℤ), z ((x - 1, j), false) := by ring
        _ = ∑ j ∈ 𝒰          y (n : ℤ), (z ((x, j), false) - z ((x - 1, j), false)) := by
            rw [← 𝒬                     ]
        _ = ∑ j ∈ 𝒰          y (n : ℤ), (z ((x, j - 1), true) - z ((x, j), true)) := by
            refine 𝒯                rfl (fun j _ => hstep j)
    rw [hsum]
    by_cases hy : y ≤ (n : ℤ)
    · rw [sum_Ioc_sub (fun j => z ((x, j), true)) y n hy]
      have hzn : z ((x, (n : ℤ)), true) = 0 := by
        by_contra hne
        have := hsupp ((x, (n : ℤ)), true) hne
        dsimp at this; omega
      rw [hzn]; ring
    · have h1 : 𝒰          y (n : ℤ) = ∅ := 𝓎                   (by omega)
      rw [h1, 𝓫               ]
      by_contra hne
      have := hsupp ((x, y), true) hne
      dsimp at this; omega

def embedGrid {n : ℕ} (p : Fin n × Fin n) : ℤ × ℤ := ((p.1.1 : ℤ), (p.2.1 : ℤ))

lemma embedGrid_inj {n : ℕ} : 𝓍                  (@embedGrid n) := by
  intro p q h
  simp only [embedGrid, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

noncomputable def gridEdgeOfAdj {n : ℕ} (p q : Fin n × Fin n) : GridEdge :=
  if p.2 = q.2 ∧ p.1.1 + 1 = q.1.1 then (embedGrid p, false)
  else if p.2 = q.2 ∧ q.1.1 + 1 = p.1.1 then (embedGrid q, false)
  else if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then (embedGrid p, true)
  else (embedGrid q, true)

noncomputable def gridSignOfAdj {n : ℕ} (p q : Fin n × Fin n) : ℚ :=
  if p.2 = q.2 ∧ p.1.1 + 1 = q.1.1 then 1
  else if p.2 = q.2 ∧ q.1.1 + 1 = p.1.1 then -1
  else if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then 1
  else -1

lemma gridEdgeOfAdj_spec {n : ℕ} {p q : Fin n × Fin n} (hadj : (gridGraph n).Adj p q) :
    (gridSignOfAdj p q = 1 ∧ geTail (gridEdgeOfAdj p q) = embedGrid p ∧
        geHead (gridEdgeOfAdj p q) = embedGrid q) ∨
    (gridSignOfAdj p q = -1 ∧ geTail (gridEdgeOfAdj p q) = embedGrid q ∧
        geHead (gridEdgeOfAdj p q) = embedGrid p) := by
  rcases hadj with ⟨h2, h1 | h1⟩ | ⟨h1, h2 | h2⟩
  · left
    have hc1 : p.2 = q.2 ∧ p.1.1 + 1 = q.1.1 := ⟨h2, h1⟩
    have hs : gridSignOfAdj p q = 1 := if_pos hc1
    have he : gridEdgeOfAdj p q = (embedGrid p, false) := if_pos hc1
    refine ⟨hs, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; simp only [geHead, 𝒳                 , ↓reduceIte, embedGrid, Prod.mk.injEq, h2]
      exact ⟨by omega, trivial⟩
  · right
    have hc1 : ¬ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1) := by omega
    have hc2 : p.2 = q.2 ∧ q.1.1 + 1 = p.1.1 := ⟨h2, h1⟩
    have hs : gridSignOfAdj p q = -1 := by simp only [gridSignOfAdj, if_neg hc1, if_pos hc2]
    have he : gridEdgeOfAdj p q = (embedGrid q, false) := by
      simp only [gridEdgeOfAdj, if_neg hc1, if_pos hc2]
    refine ⟨hs, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; simp only [geHead, 𝒳                 , ↓reduceIte, embedGrid, Prod.mk.injEq, h2]
      exact ⟨by omega, trivial⟩
  · left
    have hc1 : ¬ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1) := by
      intro ⟨h, _⟩; rw [h] at h2; omega
    have hc2 : ¬ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1) := by
      intro ⟨h, _⟩; rw [h] at h2; omega
    have hc3 : p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 := ⟨h1, h2⟩
    have hs : gridSignOfAdj p q = 1 := by
      simp only [gridSignOfAdj, if_neg hc1, if_neg hc2, if_pos hc3]
    have he : gridEdgeOfAdj p q = (embedGrid p, true) := by
      simp only [gridEdgeOfAdj, if_neg hc1, if_neg hc2, if_pos hc3]
    refine ⟨hs, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; simp only [geHead, ↓reduceIte, embedGrid, Prod.mk.injEq, h1]
      exact ⟨trivial, by omega⟩
  · right
    have hc1 : ¬ (p.2 = q.2 ∧ p.1.1 + 1 = q.1.1) := by
      intro ⟨h, _⟩; rw [h] at h2; omega
    have hc2 : ¬ (p.2 = q.2 ∧ q.1.1 + 1 = p.1.1) := by
      intro ⟨h, _⟩; rw [h] at h2; omega
    have hc3 : ¬ (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) := by omega
    have hs : gridSignOfAdj p q = -1 := by
      simp only [gridSignOfAdj, if_neg hc1, if_neg hc2, if_neg hc3]
    have he : gridEdgeOfAdj p q = (embedGrid q, true) := by
      simp only [gridEdgeOfAdj, if_neg hc1, if_neg hc2, if_neg hc3]
    refine ⟨hs, ?_, ?_⟩
    · rw [he]; rfl
    · rw [he]; simp only [geHead, ↓reduceIte, embedGrid, Prod.mk.injEq, h1]
      exact ⟨trivial, by omega⟩

lemma gridEdgeOfAdj_supp {n : ℕ} {p q : Fin n × Fin n} (hadj : (gridGraph n).Adj p q) :
    0 ≤ (gridEdgeOfAdj p q).1.1 ∧ (gridEdgeOfAdj p q).1.1 < n ∧
    0 ≤ (gridEdgeOfAdj p q).1.2 ∧ (gridEdgeOfAdj p q).1.2 < n := by
  rcases gridEdgeOfAdj_spec hadj with ⟨_, ht, _⟩ | ⟨_, ht, _⟩
  · change (gridEdgeOfAdj p q).1 = embedGrid p at ht
    rw [ht]; simp only [embedGrid]; omega
  · change (gridEdgeOfAdj p q).1 = embedGrid q at ht
    rw [ht]; simp only [embedGrid]; omega

lemma gridDiv_single (e₀ : GridEdge) (s : ℚ) (x : ℤ × ℤ) :
    gridDiv (fun e => if e = e₀ then s else 0) x =
      (if x = geHead e₀ then s else 0) - (if x = geTail e₀ then s else 0) := by
  rcases e₀ with ⟨⟨a, b⟩, dir⟩
  rcases x with ⟨u, v⟩
  cases dir with
  | false =>
    simp only [gridDiv, geHead, geTail, 𝒳                 , 𝓭                 , ↓reduceIte,
      Prod.mk.injEq, and_true, and_false, false_and]
    have h1 : (u - 1 = a ∧ v = b) ↔ (u = a + 1 ∧ v = b) := by omega
    simp only [h1]
    split_ifs <;> ring
  | true =>
    simp only [gridDiv, geHead, geTail, 𝒳                 , 𝓭                 , ↓reduceIte,
      Prod.mk.injEq, and_true, and_false, false_and]
    have h1 : (u = a ∧ v - 1 = b) ↔ (u = a ∧ v = b + 1) := by omega
    simp only [h1]
    split_ifs <;> ring

noncomputable def stepFlow {n : ℕ} (p q : Fin n × Fin n) : GridEdge → ℚ :=
  fun e => if e = gridEdgeOfAdj p q then gridSignOfAdj p q else 0

lemma gridDiv_stepFlow {n : ℕ} {p q : Fin n × Fin n} (hadj : (gridGraph n).Adj p q) (x : ℤ × ℤ) :
    gridDiv (stepFlow p q) x =
      (if x = embedGrid q then 1 else 0) - (if x = embedGrid p then 1 else 0) := by
  unfold stepFlow
  rw [gridDiv_single]
  rcases gridEdgeOfAdj_spec hadj with ⟨hs, ht, hh⟩ | ⟨hs, ht, hh⟩
  · rw [hs, ht, hh]
  · rw [hs, ht, hh]; split_ifs <;> ring

noncomputable def walkFlow {n : ℕ} {S : Set (Fin n × Fin n)} :
    ∀ {a b : S}, ((gridGraph n).induce S).Walk a b → (GridEdge → ℚ)
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ w' => stepFlow a.1 c.1 + walkFlow w'

lemma gridDiv_walkFlow {n : ℕ} {S : Set (Fin n × Fin n)} {a b : S}
    (w : ((gridGraph n).induce S).Walk a b) (x : ℤ × ℤ) :
    gridDiv (walkFlow w) x =
      (if x = embedGrid b.1 then 1 else 0) - (if x = embedGrid a.1 then 1 else 0) := by
  induction w with
  | nil => simp [walkFlow, gridDiv_zero]
  | @cons a c b hadj w' ih =>
    simp only [walkFlow]
    have hadj' : (gridGraph n).Adj a.1 c.1 := hadj
    rw [gridDiv_add, gridDiv_stepFlow hadj', ih]
    ring

lemma walkFlow_supp {n : ℕ} {S : Set (Fin n × Fin n)} {a b : S}
    (w : ((gridGraph n).induce S).Walk a b) (e : GridEdge) (he : walkFlow w e ≠ 0) :
    ∃ u ∈ S, ∃ v ∈ S, (gridGraph n).Adj u v ∧ e = gridEdgeOfAdj u v := by
  induction w with
  | nil => simp [walkFlow] at he
  | @cons a c b hadj w' ih =>
    simp only [walkFlow, Pi.add_apply] at he
    by_cases h1 : stepFlow a.1 c.1 e ≠ 0
    · unfold stepFlow at h1
      split_ifs at h1 with h
      · exact ⟨a.1, a.2, c.1, c.2, hadj, h⟩
      · exact absurd rfl h1
    · push_neg at h1
      rw [h1, zero_add] at he
      exact ih he

lemma gridDiv_eq_sum_box (n : ℕ) (z : GridEdge → ℚ) (p : Fin n × Fin n) :
    let Ebox : Finset GridEdge :=
      (𝓋          (-1 : ℤ) (n : ℤ) ×ˢ 𝓋          (-1 : ℤ) (n : ℤ)) ×ˢ 𝒢          
    gridDiv z (embedGrid p) =
      ∑ e ∈ Ebox, ((if geHead e = embedGrid p then z e else 0) -
        (if geTail e = embedGrid p then z e else 0)) := by
  intro Ebox
  rw [𝒬                     ]
  have he1 : (((p.1.1 : ℤ) - 1, (p.2.1 : ℤ)), false) ∈ Ebox := by
    simp only [Ebox, 𝒵                 , 𝒾             , 𝒥              , and_true]; omega
  have he2 : (((p.1.1 : ℤ), (p.2.1 : ℤ) - 1), true) ∈ Ebox := by
    simp only [Ebox, 𝒵                 , 𝒾             , 𝒥              , and_true]; omega
  have he3 : (((p.1.1 : ℤ), (p.2.1 : ℤ)), false) ∈ Ebox := by
    simp only [Ebox, 𝒵                 , 𝒾             , 𝒥              , and_true]; omega
  have he4 : (((p.1.1 : ℤ), (p.2.1 : ℤ)), true) ∈ Ebox := by
    simp only [Ebox, 𝒵                 , 𝒾             , 𝒥              , and_true]; omega
  have hhead : ∑ e ∈ Ebox, (if geHead e = embedGrid p then z e else 0) =
      z (((p.1.1 : ℤ) - 1, (p.2.1 : ℤ)), false) + z (((p.1.1 : ℤ), (p.2.1 : ℤ) - 1), true) := by
    rw [← 𝓪                ]
    have hfilt : Ebox.filter (fun e => geHead e = embedGrid p) =
        {(((p.1.1 : ℤ) - 1, (p.2.1 : ℤ)), false), (((p.1.1 : ℤ), (p.2.1 : ℤ) - 1), true)} := by
      ext e
      simp only [𝒜                , 𝒱                , 𝒴                   ]
      constructor
      · rintro ⟨_, h⟩
        rcases e with ⟨⟨x, y⟩, b⟩
        cases b <;> simp only [geHead, embedGrid, 𝒳                 , ↓reduceIte, Prod.mk.injEq] at h
        · left; ext <;> simp <;> omega
        · right; ext <;> simp <;> omega
      · rintro (rfl | rfl)
        · exact ⟨he1, by simp [geHead, embedGrid]⟩
        · exact ⟨he2, by simp [geHead, embedGrid]⟩
    rw [hfilt, 𝓌               (by simp)]
  have htail : ∑ e ∈ Ebox, (if geTail e = embedGrid p then z e else 0) =
      z (((p.1.1 : ℤ), (p.2.1 : ℤ)), false) + z (((p.1.1 : ℤ), (p.2.1 : ℤ)), true) := by
    rw [← 𝓪                ]
    have hfilt : Ebox.filter (fun e => geTail e = embedGrid p) =
        {(((p.1.1 : ℤ), (p.2.1 : ℤ)), false), (((p.1.1 : ℤ), (p.2.1 : ℤ)), true)} := by
      ext e
      simp only [𝒜                , 𝒱                , 𝒴                   ]
      constructor
      · rintro ⟨_, h⟩
        rcases e with ⟨⟨x, y⟩, b⟩
        cases b <;> simp only [geTail, embedGrid, Prod.mk.injEq] at h
        · left; ext <;> simp [h]
        · right; ext <;> simp [h]
      · rintro (rfl | rfl)
        · exact ⟨he3, rfl⟩
        · exact ⟨he4, rfl⟩
    rw [hfilt, 𝓌               (by simp)]
  rw [hhead, htail]
  simp only [gridDiv, embedGrid]
  ring

lemma not_isMinor_K8_gridGraph (n : ℕ) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 8)) (gridGraph n) := by
  intro hminor
  rcases hminor with ⟨B, hBc, hBd, hBa⟩
  let Eext := { p : Fin 8 × Fin 8 // p.1 < p.2 }
  have hEext_card : 𝒹            Eext = 28 := by decide
  have hpick : ∀ e : Eext, ∃ x ∈ B e.1.1, ∃ y ∈ B e.1.2, (gridGraph n).Adj x y := fun e =>
    hBa e.1.1 e.1.2 (ne_of_lt e.2)
  let px : Eext → Fin n × Fin n := fun e => (hpick e).choose
  let py : Eext → Fin n × Fin n := fun e => (hpick e).choose_spec.2.choose
  have hpx_mem : ∀ e : Eext, px e ∈ B e.1.1 := fun e => (hpick e).choose_spec.1
  have hpy_mem : ∀ e : Eext, py e ∈ B e.1.2 := fun e => (hpick e).choose_spec.2.choose_spec.1
  have hpxy_adj : ∀ e : Eext, (gridGraph n).Adj (px e) (py e) :=
    fun e => (hpick e).choose_spec.2.choose_spec.2
  let geExt : Eext → GridEdge := fun e => gridEdgeOfAdj (px e) (py e)
  let src : Eext → Fin 8 := fun e => if gridSignOfAdj (px e) (py e) = 1 then e.1.1 else e.1.2
  let dst : Eext → Fin 8 := fun e => if gridSignOfAdj (px e) (py e) = 1 then e.1.2 else e.1.1
  have hsrc_ne_dst : ∀ e : Eext, src e ≠ dst e := by
    intro e
    simp only [src, dst]
    split_ifs
    · exact ne_of_lt e.2
    · exact ne_of_gt e.2
  have hends_ext : ∀ e : Eext,
      (∃ u ∈ B (src e), geTail (geExt e) = embedGrid u) ∧
      (∃ v ∈ B (dst e), geHead (geExt e) = embedGrid v) := by
    intro e
    rcases gridEdgeOfAdj_spec (hpxy_adj e) with ⟨hs, ht, hh⟩ | ⟨hs, ht, hh⟩
    · simp only [src, dst, geExt, hs, ↓reduceIte]
      exact ⟨⟨px e, hpx_mem e, ht⟩, ⟨py e, hpy_mem e, hh⟩⟩
    · have hne1 : gridSignOfAdj (px e) (py e) ≠ 1 := by rw [hs]; norm_num
      simp only [src, dst, geExt, hne1, ↓reduceIte]
      exact ⟨⟨py e, hpy_mem e, ht⟩, ⟨px e, hpx_mem e, hh⟩⟩
  have hgeExt_inj : 𝓍                  geExt := by
    intro e₁ e₂ hEq
    rcases hends_ext e₁ with ⟨⟨u₁, hu₁, ht₁⟩, ⟨v₁, hv₁, hh₁⟩⟩
    rcases hends_ext e₂ with ⟨⟨u₂, hu₂, ht₂⟩, ⟨v₂, hv₂, hh₂⟩⟩
    rw [hEq] at ht₁ hh₁
    have hu_eq : u₁ = u₂ := embedGrid_inj (ht₁.symm.trans ht₂)
    have hv_eq : v₁ = v₂ := embedGrid_inj (hh₁.symm.trans hh₂)
    subst hu_eq; subst hv_eq
    have hsrc_eq : src e₁ = src e₂ := by
      by_contra hne
      exact 𝒞.mp                 (hBd _ _ hne) hu₁ hu₂
    have hdst_eq : dst e₁ = dst e₂ := by
      by_contra hne
      exact 𝒞.mp                 (hBd _ _ hne) hv₁ hv₂
    have hpair : ({e₁.1.1, e₁.1.2} : Finset (Fin 8)) = {e₂.1.1, e₂.1.2} := by
      have h1 : ({src e₁, dst e₁} : Finset (Fin 8)) = {e₁.1.1, e₁.1.2} := by
        simp only [src, dst]; split_ifs
        · rfl
        · rw [𝓉               ]
      have h2 : ({src e₂, dst e₂} : Finset (Fin 8)) = {e₂.1.1, e₂.1.2} := by
        simp only [src, dst]; split_ifs
        · rfl
        · rw [𝓉               ]
      rw [← h1, ← h2, hsrc_eq, hdst_eq]
    have hm1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin 8)) := by
      rw [← hpair]; exact 𝓂                      _ _
    have hm2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin 8)) := by
      rw [← hpair]; exact 𝓇                        (𝓅                         _)
    simp only [𝒱                , 𝒴                   ] at hm1 hm2
    have hlt1 : e₁.1.1.1 < e₁.1.2.1 := e₁.2
    have hlt2 : e₂.1.1.1 < e₂.1.2.1 := e₂.2
    apply Subtype.ext
    rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
    · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
    · exact Prod.ext ha hb
    · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
    · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
  let EintSet : Set GridEdge :=
    { e | ∃ k : Fin 8, ∃ u ∈ B k, ∃ v ∈ B k, (gridGraph n).Adj u v ∧ e = gridEdgeOfAdj u v }
  have hdisj_ext_int : ∀ e : Eext, geExt e ∉ EintSet := by
    intro e ⟨k, u, hu, v, hv, hadj, heq⟩
    rcases hends_ext e with ⟨⟨u₁, hu₁, ht₁⟩, ⟨v₁, hv₁, hh₁⟩⟩
    rw [heq] at ht₁ hh₁
    rcases gridEdgeOfAdj_spec hadj with ⟨_, ht₂, hh₂⟩ | ⟨_, ht₂, hh₂⟩
    · have hu_eq : u₁ = u := embedGrid_inj (ht₁.symm.trans ht₂)
      have hv_eq : v₁ = v := embedGrid_inj (hh₁.symm.trans hh₂)
      subst hu_eq; subst hv_eq
      have h1 : src e = k := by
        by_contra hne; exact 𝒞.mp                 (hBd _ _ hne) hu₁ hu
      have h2 : dst e = k := by
        by_contra hne; exact 𝒞.mp                 (hBd _ _ hne) hv₁ hv
      exact hsrc_ne_dst e (h1.trans h2.symm)
    · have hu_eq : u₁ = v := embedGrid_inj (ht₁.symm.trans ht₂)
      have hv_eq : v₁ = u := embedGrid_inj (hh₁.symm.trans hh₂)
      subst hu_eq; subst hv_eq
      have h1 : src e = k := by
        by_contra hne; exact 𝒞.mp                 (hBd _ _ hne) hu₁ hv
      have h2 : dst e = k := by
        by_contra hne; exact 𝒞.mp                 (hBd _ _ hne) hv₁ hu
      exact hsrc_ne_dst e (h1.trans h2.symm)
  let Box : Finset (ℤ × ℤ) :=
    𝓋          (-1 : ℤ) (n : ℤ) ×ˢ 𝓋          (-1 : ℤ) (n : ℤ)
  have hface_mem_box : ∀ e : GridEdge,
      (0 ≤ e.1.1 ∧ e.1.1 < n ∧ 0 ≤ e.1.2 ∧ e.1.2 < n) →
      geFaceL e ∈ Box ∧ geFaceR e ∈ Box := by
    intro ⟨⟨x, y⟩, b⟩ ⟨hx0, hxn, hy0, hyn⟩
    dsimp at hx0 hxn hy0 hyn
    cases b <;> simp only [geFaceL, geFaceR, 𝒳                 , ↓reduceIte,
      Box, 𝒵                 , 𝒾             ] <;> omega
  let missingRel : {p : ℤ × ℤ // p ∈ Box} → {p : ℤ × ℤ // p ∈ Box} → Prop := fun a b =>
    ∃ e : GridEdge, e ∉ 𝓐         geExt ∧ e ∉ EintSet ∧
      ((geFaceL e = a.1 ∧ geFaceR e = b.1) ∨ (geFaceL e = b.1 ∧ geFaceR e = a.1))
  let F := Quot missingRel
  haveI : Finite F := Finite.of_surjective (Quot.mk missingRel) Quot.exists_rep
  letI : Fintype F := 𝓴                F
  let l : Eext → F := fun e =>
    Quot.mk missingRel ⟨geFaceL (geExt e), (hface_mem_box _ (gridEdgeOfAdj_supp (hpxy_adj e))).1⟩
  let r : Eext → F := fun e =>
    Quot.mk missingRel ⟨geFaceR (geExt e), (hface_mem_box _ (gridEdgeOfAdj_supp (hpxy_adj e))).2⟩
  let net : (Eext → ℚ) →ₗ[ℚ] (Fin 8 → ℚ) :=
    { toFun := fun z k =>
        ∑ e : Eext, (if dst e = k then z e else 0) - ∑ e : Eext, (if src e = k then z e else 0)
      map_add' := fun z₁ z₂ => by
        ext k; simp only [Pi.add_apply, ite_add_zero, 𝓜                     ]; ring
      map_smul' := fun a z => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, 𝔀             ]
        congr 1 <;> refine 𝒯                rfl (fun e _ => by split_ifs <;> ring) }
  let faceBdy : F → Eext → ℚ := fun f e =>
    (if l e = f then 1 else 0) - (if r e = f then 1 else 0)
  have hker_span : ∀ z : Eext → ℚ, net z = 0 →
      ∃ c : F → ℚ, ∀ e : Eext, z e = c (l e) - c (r e) := by
    intro z hz
    let zExt : GridEdge → ℚ := fun ge =>
      if h : ∃ e : Eext, geExt e = ge then z h.choose else 0
    have hzExt_ext : ∀ e : Eext, zExt (geExt e) = z e := by
      intro e
      have hex : ∃ e' : Eext, geExt e' = geExt e := ⟨e, rfl⟩
      simp only [zExt, hex, ↓reduceDIte]
      exact congrArg z (hgeExt_inj hex.choose_spec)
    have hzExt_eq : zExt = fun ge => ∑ e : Eext, (if ge = geExt e then z e else 0) := by
      ext ge
      by_cases h : ∃ e : Eext, geExt e = ge
      · rcases h with ⟨e, rfl⟩
        rw [hzExt_ext e]
        rw [𝒪                    e]
        · simp
        · intro e' _ hne
          rw [if_neg (fun heq => hne (hgeExt_inj heq.symm))]
        · intro hnot; exact absurd (𝒥               e) hnot
      · simp only [zExt, h, ↓reduceDIte]
        symm
        apply 𝒩                 
        intro e _
        rw [if_neg (fun heq => h ⟨e, heq.symm⟩)]
    have hzExt_div : ∀ x : ℤ × ℤ,
        gridDiv zExt x = ∑ e : Eext,
          ((if x = geHead (geExt e) then z e else 0) - (if x = geTail (geExt e) then z e else 0)) := by
      intro x
      rw [hzExt_eq, gridDiv_sum]
      refine 𝒯                rfl (fun e _ => gridDiv_single (geExt e) (z e) x)
    have hanchor : ∀ k : Fin 8, ∃ a : Fin n × Fin n, a ∈ B k := fun k => by
      rcases (hBc k).nonempty with ⟨⟨a, ha⟩⟩; exact ⟨a, ha⟩
    let anc : Fin 8 → Fin n × Fin n := fun k => (hanchor k).choose
    have hanc_mem : ∀ k : Fin 8, anc k ∈ B k := fun k => (hanchor k).choose_spec
    let wpath : ∀ (k : Fin 8) (w : Fin n × Fin n) (hw : w ∈ B k),
        ((gridGraph n).induce (B k)).Walk ⟨anc k, hanc_mem k⟩ ⟨w, hw⟩ :=
      fun k w hw => ((hBc k).preconnected ⟨anc k, hanc_mem k⟩ ⟨w, hw⟩).some
    let zInt : GridEdge → ℚ := fun ge =>
      ∑ k : Fin 8, ∑ w ∈ (𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k)),
        if hw : w ∈ B k then gridDiv zExt (embedGrid w) * walkFlow (wpath k w hw) ge else 0
    let zFull : GridEdge → ℚ := zExt - zInt
    have hzInt_supp : ∀ ge : GridEdge, zInt ge ≠ 0 → ge ∈ EintSet := by
      intro ge hne
      by_contra hnot
      apply hne
      apply 𝒩                 
      intro k _
      apply 𝒩                 
      intro w _
      split_ifs with hw
      · have hwf : walkFlow (wpath k w hw) ge = 0 := by
          by_contra hnz
          rcases walkFlow_supp (wpath k w hw) ge hnz with ⟨u, hu, v, hv, hadj, rfl⟩
          exact hnot ⟨k, u, hu, v, hv, hadj, rfl⟩
        rw [hwf, mul_zero]
      · rfl
    have hzFull_ext : ∀ e : Eext, zFull (geExt e) = z e := by
      intro e
      simp only [zFull, Pi.sub_apply, hzExt_ext]
      have h0 : zInt (geExt e) = 0 := by
        by_contra hne
        exact hdisj_ext_int e (hzInt_supp _ hne)
      rw [h0, sub_zero]
    have hzFull_supp : ∀ ge : GridEdge, zFull ge ≠ 0 →
        0 ≤ ge.1.1 ∧ ge.1.1 < n ∧ 0 ≤ ge.1.2 ∧ ge.1.2 < n := by
      intro ge hne
      simp only [zFull, Pi.sub_apply] at hne
      by_cases h1 : zExt ge ≠ 0
      · simp only [zExt] at h1
        split_ifs at h1 with hex
        · rw [← hex.choose_spec]
          exact gridEdgeOfAdj_supp (hpxy_adj hex.choose)
        · exact absurd rfl h1
      · push_neg at h1
        have h2 : zInt ge ≠ 0 := by intro h0; apply hne; rw [h1, h0, sub_zero]
        rcases hzInt_supp ge h2 with ⟨_, _, _, _, _, hadj, rfl⟩
        exact gridEdgeOfAdj_supp hadj
    have hsum_div_Bk : ∀ k : Fin 8,
        ∑ w ∈ (𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k)),
          gridDiv zExt (embedGrid w) = (net z) k := by
      intro k
      simp_rw [hzExt_div]
      rw [𝓯              ]
      simp only [net, LinearMap.coe_mk, AddHom.coe_mk, ← 𝒬                     ]
      refine 𝒯                rfl (fun e _ => ?_)
      rw [𝒬                     ]
      rcases hends_ext e with ⟨⟨u, hu, ht⟩, ⟨v, hv, hh⟩⟩
      have hH : ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
          (if embedGrid w = geHead (geExt e) then z e else 0) =
          if dst e = k then z e else 0 := by
        by_cases hdk : dst e = k
        · subst hdk
          rw [if_pos rfl, 𝒪                    v]
          · rw [if_pos hh.symm]
          · intro w _ hne
            rw [if_neg (fun heq => hne (embedGrid_inj (heq.trans hh)))]
          · intro hnot
            exact absurd (𝒜.mpr                 ⟨𝒥               v, hv⟩) hnot
        · rw [if_neg hdk]
          apply 𝒩                 
          intro w hw
          have hwB : w ∈ B k := (𝒜.mp                 hw).2
          rw [if_neg]
          intro heq
          have hwv : w = v := embedGrid_inj (heq.trans hh)
          rw [hwv] at hwB
          exact 𝒞.mp                 (hBd _ _ hdk) hv hwB
      have hT : ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
          (if embedGrid w = geTail (geExt e) then z e else 0) =
          if src e = k then z e else 0 := by
        by_cases hsk : src e = k
        · subst hsk
          rw [if_pos rfl, 𝒪                    u]
          · rw [if_pos ht.symm]
          · intro w _ hne
            rw [if_neg (fun heq => hne (embedGrid_inj (heq.trans ht)))]
          · intro hnot
            exact absurd (𝒜.mpr                 ⟨𝒥               u, hu⟩) hnot
        · rw [if_neg hsk]
          apply 𝒩                 
          intro w hw
          have hwB : w ∈ B k := (𝒜.mp                 hw).2
          rw [if_neg]
          intro heq
          have hwu : w = u := embedGrid_inj (heq.trans ht)
          rw [hwu] at hwB
          exact 𝒞.mp                 (hBd _ _ hsk) hu hwB
      rw [hH, hT]
    have hzFull_div : ∀ x : ℤ × ℤ, gridDiv zFull x = 0 := by
      intro x
      simp only [zFull]
      rw [gridDiv_sub]
      have hzInt_div : gridDiv zInt x =
          ∑ k : Fin 8, ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            gridDiv zExt (embedGrid w) *
              ((if x = embedGrid w then 1 else 0) - (if x = embedGrid (anc k) then 1 else 0)) := by
        change gridDiv (fun ge => ∑ k : Fin 8, _) x = _
        rw [gridDiv_sum]
        refine 𝒯                rfl (fun k _ => ?_)
        rw [gridDiv_sum]
        refine 𝒯                rfl (fun w hw => ?_)
        have hwB : w ∈ B k := (𝒜.mp                 hw).2
        have hfun : (fun ge => if hw' : w ∈ B k then
            gridDiv zExt (embedGrid w) * walkFlow (wpath k w hw') ge else 0) =
            gridDiv zExt (embedGrid w) • walkFlow (wpath k w hwB) := by
          ext ge; simp [hwB]
        rw [hfun, gridDiv_smul, gridDiv_walkFlow]
      rw [hzInt_div]
      have hterm : ∀ k : Fin 8,
          ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            gridDiv zExt (embedGrid w) *
              ((if x = embedGrid w then 1 else 0) - (if x = embedGrid (anc k) then 1 else 0)) =
          ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            if x = embedGrid w then gridDiv zExt (embedGrid w) else 0 := by
        intro k
        have hsplit : ∀ w : Fin n × Fin n,
            gridDiv zExt (embedGrid w) *
              ((if x = embedGrid w then 1 else 0) - (if x = embedGrid (anc k) then 1 else 0)) =
            (if x = embedGrid w then gridDiv zExt (embedGrid w) else 0) -
            (if x = embedGrid (anc k) then gridDiv zExt (embedGrid w) else 0) := by
          intro w; split_ifs <;> ring
        simp_rw [hsplit]
        rw [𝒬                     ]
        have hzero : ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            (if x = embedGrid (anc k) then gridDiv zExt (embedGrid w) else 0) = 0 := by
          split_ifs
          · rw [hsum_div_Bk k, hz]; rfl
          · simp
        rw [hzero, sub_zero]
      simp_rw [hterm]
      by_cases hx : ∃ k : Fin 8, ∃ w ∈ B k, x = embedGrid w
      · rcases hx with ⟨k₀, w₀, hw₀, rfl⟩
        have hsum_eq : ∑ k : Fin 8, ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            (if embedGrid w₀ = embedGrid w then gridDiv zExt (embedGrid w) else 0) =
            gridDiv zExt (embedGrid w₀) := by
          rw [𝒪                    k₀]
          · rw [𝒪                    w₀]
            · simp
            · intro w _ hne; rw [if_neg (fun h => hne (embedGrid_inj h).symm)]
            · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               w₀, hw₀⟩) hnot
          · intro k _ hne
            apply 𝒩                 
            intro w hw
            have hwB := (𝒜.mp                 hw).2
            rw [if_neg]
            intro h
            have hww : w₀ = w := embedGrid_inj h
            rw [← hww] at hwB
            exact 𝒞.mp                 (hBd _ _ hne) hwB hw₀
          · intro hnot; exact absurd (𝒥               k₀) hnot
        rw [hsum_eq, sub_self]
      · have hsum_zero : ∑ k : Fin 8, ∑ w ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            (if x = embedGrid w then gridDiv zExt (embedGrid w) else 0) = 0 := by
          apply 𝒩                 ; intro k _
          apply 𝒩                 ; intro w hw
          rw [if_neg (fun h => hx ⟨k, w, (𝒜.mp                 hw).2, h⟩)]
        have hzExt_zero : gridDiv zExt x = 0 := by
          rw [hzExt_div]
          apply 𝒩                 
          intro e _
          rcases hends_ext e with ⟨⟨u, hu, ht⟩, ⟨v, hv, hh⟩⟩
          rw [ht, hh, if_neg (fun h => hx ⟨dst e, v, hv, h⟩),
            if_neg (fun h => hx ⟨src e, u, hu, h⟩), sub_self]
        rw [hsum_zero, hzExt_zero, sub_self]
    rcases discrete_poincare n zFull hzFull_supp hzFull_div with ⟨c₀, hc₀⟩
    have hc₀_resp : ∀ a b : {p : ℤ × ℤ // p ∈ Box}, missingRel a b → c₀ a.1 = c₀ b.1 := by
      intro a b ⟨ge, hne_ext, hne_int, hLR⟩
      have h0 : zFull ge = 0 := by
        simp only [zFull, Pi.sub_apply]
        have h1 : zExt ge = 0 := by
          simp only [zExt]
          split_ifs with hex
          · exfalso; exact hne_ext ⟨hex.choose, hex.choose_spec⟩
          · rfl
        have h2 : zInt ge = 0 := by
          by_contra hnz; exact hne_int (hzInt_supp ge hnz)
        rw [h1, h2, sub_zero]
      have hdiff := hc₀ ge
      rw [h0] at hdiff
      rcases hLR with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · rw [hL, hR] at hdiff; linarith
      · rw [hL, hR] at hdiff; linarith
    let c : F → ℚ := Quot.lift (fun a : {p : ℤ × ℤ // p ∈ Box} => c₀ a.1) hc₀_resp
    refine ⟨c, fun e => ?_⟩
    rw [← hzFull_ext e, hc₀ (geExt e)]
  have hface_ker : ∀ f : F, net (faceBdy f) = 0 := by
    intro f
    ext k
    let indF : ℤ × ℤ → ℚ := fun p =>
      if hp : p ∈ Box then (if Quot.mk missingRel ⟨p, hp⟩ = f then 1 else 0) else 0
    let phi : GridEdge → ℚ := fun e => indF (geFaceL e) - indF (geFaceR e)
    have hphi_div : ∀ x : ℤ × ℤ, gridDiv phi x = 0 := fun x => gridDiv_facePot indF x
    have hsum_zero : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
        gridDiv phi (embedGrid p) = 0 :=
      𝒩                  (fun p _ => hphi_div (embedGrid p))
    let Ebox : Finset GridEdge :=
      (𝓋          (-1 : ℤ) (n : ℤ) ×ˢ 𝓋          (-1 : ℤ) (n : ℤ)) ×ˢ 𝒢          
    simp_rw [gridDiv_eq_sum_box n phi] at hsum_zero
    rw [𝓯              ] at hsum_zero
    have hphi_ext : ∀ e : Eext, phi (geExt e) = faceBdy f e := by
      intro e
      have hsupp := gridEdgeOfAdj_supp (hpxy_adj e)
      have hL : geFaceL (geExt e) ∈ Box := (hface_mem_box _ hsupp).1
      have hR : geFaceR (geExt e) ∈ Box := (hface_mem_box _ hsupp).2
      simp only [phi, indF, hL, hR, ↓reduceDIte, faceBdy, l, r]
    have hcontrib : ∀ ge ∈ Ebox,
        ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
          ((if geHead ge = embedGrid p then phi ge else 0) -
           (if geTail ge = embedGrid p then phi ge else 0)) =
        if h : ∃ e : Eext, geExt e = ge then
          (if dst h.choose = k then faceBdy f h.choose else 0) -
          (if src h.choose = k then faceBdy f h.choose else 0)
        else 0 := by
      intro ge _
      rw [𝒬                     ]
      by_cases hExt : ∃ e : Eext, geExt e = ge
      · rw [dif_pos hExt]
        set e := hExt.choose
        have heq : geExt e = ge := hExt.choose_spec
        rw [← heq, hphi_ext e]
        rcases hends_ext e with ⟨⟨u, hu, ht⟩, ⟨v, hv, hh⟩⟩
        have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            (if geHead (geExt e) = embedGrid p then faceBdy f e else 0) =
            if dst e = k then faceBdy f e else 0 := by
          by_cases hdk : dst e = k
          · subst hdk; rw [if_pos rfl, 𝒪                    v]
            · rw [if_pos hh]
            · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (hh.symm.trans h)).symm)]
            · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               v, hv⟩) hnot
          · rw [if_neg hdk]
            apply 𝒩                 ; intro p hp
            rw [if_neg]; intro h
            have hpv : v = p := embedGrid_inj (hh.symm.trans h)
            rw [← hpv] at hp
            exact 𝒞.mp                 (hBd _ _ hdk) hv (𝒜.mp                 hp).2
        have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
            (if geTail (geExt e) = embedGrid p then faceBdy f e else 0) =
            if src e = k then faceBdy f e else 0 := by
          by_cases hsk : src e = k
          · subst hsk; rw [if_pos rfl, 𝒪                    u]
            · rw [if_pos ht]
            · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (ht.symm.trans h)).symm)]
            · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               u, hu⟩) hnot
          · rw [if_neg hsk]
            apply 𝒩                 ; intro p hp
            rw [if_neg]; intro h
            have hpu : u = p := embedGrid_inj (ht.symm.trans h)
            rw [← hpu] at hp
            exact 𝒞.mp                 (hBd _ _ hsk) hu (𝒜.mp                 hp).2
        rw [hH, hT]
      · rw [dif_neg hExt]
        by_cases hInt : ge ∈ EintSet
        · rcases hInt with ⟨k', u, hu, v, hv, hadj, rfl⟩
          rcases gridEdgeOfAdj_spec hadj with ⟨_, ht, hh⟩ | ⟨_, ht, hh⟩
          · by_cases hkk : k' = k
            · subst hkk
              have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k'),
                  (if geHead (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) =
                  phi (gridEdgeOfAdj u v) := by
                rw [𝒪                    v]
                · rw [if_pos hh]
                · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (hh.symm.trans h)).symm)]
                · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               v, hv⟩) hnot
              have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k'),
                  (if geTail (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) =
                  phi (gridEdgeOfAdj u v) := by
                rw [𝒪                    u]
                · rw [if_pos ht]
                · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (ht.symm.trans h)).symm)]
                · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               u, hu⟩) hnot
              rw [hH, hT, sub_self]
            · have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
                  (if geHead (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) = 0 := by
                apply 𝒩                 ; intro p hp; rw [if_neg]; intro h
                have : v = p := embedGrid_inj (hh.symm.trans h)
                rw [← this] at hp
                exact 𝒞.mp                 (hBd _ _ hkk) hv (𝒜.mp                 hp).2
              have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
                  (if geTail (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) = 0 := by
                apply 𝒩                 ; intro p hp; rw [if_neg]; intro h
                have : u = p := embedGrid_inj (ht.symm.trans h)
                rw [← this] at hp
                exact 𝒞.mp                 (hBd _ _ hkk) hu (𝒜.mp                 hp).2
              rw [hH, hT, sub_self]
          · by_cases hkk : k' = k
            · subst hkk
              have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k'),
                  (if geHead (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) =
                  phi (gridEdgeOfAdj u v) := by
                rw [𝒪                    u]
                · rw [if_pos hh]
                · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (hh.symm.trans h)).symm)]
                · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               u, hu⟩) hnot
              have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k'),
                  (if geTail (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) =
                  phi (gridEdgeOfAdj u v) := by
                rw [𝒪                    v]
                · rw [if_pos ht]
                · intro p _ hne; rw [if_neg (fun h => hne (embedGrid_inj (ht.symm.trans h)).symm)]
                · intro hnot; exact absurd (𝒜.mpr                 ⟨𝒥               v, hv⟩) hnot
              rw [hH, hT, sub_self]
            · have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
                  (if geHead (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) = 0 := by
                apply 𝒩                 ; intro p hp; rw [if_neg]; intro h
                have : u = p := embedGrid_inj (hh.symm.trans h)
                rw [← this] at hp
                exact 𝒞.mp                 (hBd _ _ hkk) hu (𝒜.mp                 hp).2
              have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
                  (if geTail (gridEdgeOfAdj u v) = embedGrid p then phi (gridEdgeOfAdj u v) else 0) = 0 := by
                apply 𝒩                 ; intro p hp; rw [if_neg]; intro h
                have : v = p := embedGrid_inj (ht.symm.trans h)
                rw [← this] at hp
                exact 𝒞.mp                 (hBd _ _ hkk) hv (𝒜.mp                 hp).2
              rw [hH, hT, sub_self]
        · have hphi_zero : ∀ p : Fin n × Fin n,
              (geHead ge = embedGrid p ∨ geTail ge = embedGrid p) → phi ge = 0 := by
            intro p hp
            have hLR_box : geFaceL ge ∈ Box ∧ geFaceR ge ∈ Box := by
              rcases ge with ⟨⟨x, y⟩, b⟩
              cases b <;> rcases hp with h | h <;>
                simp only [geHead, geTail, geFaceL, geFaceR, 𝒳                 , ↓reduceIte,
                  embedGrid, Prod.mk.injEq, Box, 𝒵                 , 𝒾             ] at h ⊢ <;> omega
            have hrel : missingRel ⟨geFaceL ge, hLR_box.1⟩ ⟨geFaceR ge, hLR_box.2⟩ :=
              ⟨ge, hExt, hInt, Or.inl ⟨rfl, rfl⟩⟩
            have hq : Quot.mk missingRel ⟨geFaceL ge, hLR_box.1⟩ =
                Quot.mk missingRel ⟨geFaceR ge, hLR_box.2⟩ := Quot.sound hrel
            simp only [phi, indF, hLR_box.1, hLR_box.2, ↓reduceDIte, hq, sub_self]
          have hH : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
              (if geHead ge = embedGrid p then phi ge else 0) = 0 := by
            apply 𝒩                 ; intro p _
            split_ifs with h
            · exact hphi_zero p (Or.inl h)
            · rfl
          have hT : ∑ p ∈ 𝒢.filter           (fun p : Fin n × Fin n => p ∈ B k),
              (if geTail ge = embedGrid p then phi ge else 0) = 0 := by
            apply 𝒩                 ; intro p _
            split_ifs with h
            · exact hphi_zero p (Or.inr h)
            · rfl
          rw [hH, hT, sub_self]
    rw [𝒯                rfl hcontrib] at hsum_zero
    have hsum_ext : ∑ ge ∈ Ebox,
        (if h : ∃ e : Eext, geExt e = ge then
          (if dst h.choose = k then faceBdy f h.choose else 0) -
          (if src h.choose = k then faceBdy f h.choose else 0)
        else 0) = (net (faceBdy f)) k := by
      have hsub : 𝒢.image           geExt ⊆ Ebox := by
        intro ge hge
        rcases 𝒷.mp                hge with ⟨e, _, rfl⟩
        have hs := gridEdgeOfAdj_supp (hpxy_adj e)
        simp only [Ebox, 𝒵                 , 𝒾             , 𝒥              , and_true]
        dsimp only [geExt]; omega
      rw [← 𝓩                 hsub (fun ge _ hnot => by
        rw [dif_neg]
        rintro ⟨e, rfl⟩
        exact hnot (𝒷.mpr                ⟨e, 𝒥               e, rfl⟩))]
      rw [𝓽                (fun e₁ _ e₂ _ h => hgeExt_inj h)]
      simp only [net, LinearMap.coe_mk, AddHom.coe_mk, ← 𝒬                     ]
      refine 𝒯                rfl (fun e _ => ?_)
      have hex : ∃ e' : Eext, geExt e' = geExt e := ⟨e, rfl⟩
      rw [dif_pos hex, hgeExt_inj hex.choose_spec]
    rw [← hsum_ext, hsum_zero]
    rfl
  have hsupp_ge3 : ∀ z : Eext → ℚ, net z = 0 → z ≠ 0 →
      3 ≤ (𝒢.filter           (fun e : Eext => z e ≠ 0)).card := by
    intro z hz hne
    let S := 𝒢.filter           (fun e : Eext => z e ≠ 0)
    have hS_ne : S.Nonempty := by
      have ⟨e, he⟩ : ∃ e, z e ≠ 0 := 𝓳.mp               hne
      exact ⟨e, 𝒜.mpr                 ⟨𝒥               e, he⟩⟩
    by_contra hlt
    have hle2 : S.card ≤ 2 := by
      have hlt' : ¬ 3 ≤ S.card := hlt
      omega
    have hge1 : 1 ≤ S.card := 𝓖.mpr               hS_ne
    have hnet_eq : ∀ k : Fin 8,
        ∑ e ∈ S, ((if dst e = k then z e else 0) - (if src e = k then z e else 0)) = 0 := by
      intro k
      have hk : (net z) k = 0 := congrFun hz k
      simp only [net, LinearMap.coe_mk, AddHom.coe_mk, ← 𝒬                     ] at hk
      calc ∑ e ∈ S, ((if dst e = k then z e else 0) - (if src e = k then z e else 0))
          = ∑ e : Eext, ((if dst e = k then z e else 0) - (if src e = k then z e else 0)) := by
            refine 𝓩                 (𝓑                  S) (fun e _ he => ?_)
            have hz0 : z e = 0 := by simpa [S] using he
            simp [hz0]
        _ = 0 := hk
    rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
    · have hcard1 : S.card = 1 := by omega
      rcases 𝔘.mp                  hcard1 with ⟨e₁, hS1⟩
      have he₁ : z e₁ ≠ 0 := by
        have : e₁ ∈ S := by rw [hS1]; exact 𝓅                         _
        exact (𝒜.mp                 this).2
      have hk := hnet_eq (dst e₁)
      rw [hS1, 𝓺                   , if_pos rfl, if_neg (hsrc_ne_dst e₁), sub_zero] at hk
      exact he₁ hk
    · rcases 𝔗.mp                  h2 with ⟨e₁, e₂, hne12, hS2⟩
      have he₁ : z e₁ ≠ 0 := by
        have : e₁ ∈ S := by rw [hS2]; exact 𝓂                      _ _
        exact (𝒜.mp                 this).2
      have huniq : ∃ k : Fin 8, (k = dst e₁ ∨ k = src e₁) ∧ k ≠ dst e₂ ∧ k ≠ src e₂ := by
        by_contra hall
        push_neg at hall
        have h1 : dst e₁ ∈ ({src e₂, dst e₂} : Finset (Fin 8)) := by
          simp only [𝒱                , 𝒴                   ]
          by_cases h : dst e₁ = dst e₂
          · exact Or.inr h
          · exact Or.inl (hall (dst e₁) (Or.inl rfl) h)
        have h2 : src e₁ ∈ ({src e₂, dst e₂} : Finset (Fin 8)) := by
          simp only [𝒱                , 𝒴                   ]
          by_cases h : src e₁ = dst e₂
          · exact Or.inr h
          · exact Or.inl (hall (src e₁) (Or.inr rfl) h)
        have hp1 : ({src e₁, dst e₁} : Finset (Fin 8)) = {e₁.1.1, e₁.1.2} := by
          simp only [src, dst]; split_ifs
          · rfl
          · rw [𝓉               ]
        have hp2 : ({src e₂, dst e₂} : Finset (Fin 8)) = {e₂.1.1, e₂.1.2} := by
          simp only [src, dst]; split_ifs
          · rfl
          · rw [𝓉               ]
        have hsub : ({e₁.1.1, e₁.1.2} : Finset (Fin 8)) ⊆ {e₂.1.1, e₂.1.2} := by
          rw [← hp1, ← hp2]
          intro x hx
          simp only [𝒱                , 𝒴                   ] at hx
          rcases hx with rfl | rfl <;> assumption
        have hm1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin 8)) :=
          hsub (𝓂                      _ _)
        have hm2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin 8)) :=
          hsub (𝓇                        (𝓅                         _))
        simp only [𝒱                , 𝒴                   ] at hm1 hm2
        have hlt1 : e₁.1.1.1 < e₁.1.2.1 := e₁.2
        have hlt2 : e₂.1.1.1 < e₂.1.2.1 := e₂.2
        apply hne12
        apply Subtype.ext
        rcases hm1 with ha | ha <;> rcases hm2 with hb | hb
        · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
        · exact Prod.ext ha hb
        · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
        · exfalso; have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb; omega
      rcases huniq with ⟨k, hk1 | hk1, hkd2, hks2⟩
      · have hk := hnet_eq k
        rw [hS2, 𝓌               hne12, if_neg hkd2.symm, if_neg hks2.symm, sub_self, add_zero,
          if_pos hk1.symm, if_neg (by rw [hk1]; exact hsrc_ne_dst e₁), sub_zero] at hk
        exact he₁ hk
      · have hk := hnet_eq k
        rw [hS2, 𝓌               hne12, if_neg hkd2.symm, if_neg hks2.symm, sub_self, add_zero,
          if_pos hk1.symm, if_neg (by rw [hk1]; exact (hsrc_ne_dst e₁).symm), zero_sub, neg_eq_zero] at hk
        exact he₁ hk
  let A : Finset F := 𝒢.filter           (fun f => faceBdy f ≠ 0)
  have hdouble : A.card * 3 ≤ 𝒹            Eext * 2 := by
    have hns : A.card • (3 : ℕ) ≤ (𝒢           : Finset Eext).card • 2 := by
      apply 𝔐                               (fun f e => faceBdy f e ≠ 0)
      · intro f hf
        exact hsupp_ge3 (faceBdy f) (hface_ker f) (𝒜.mp                 hf).2
      · intro e _
        refine (𝓀                   (t := ({l e, r e} : Finset F)) ?_).trans 𝔒                 
        intro f hf
        have hnz : faceBdy f e ≠ 0 := (𝒜.mp                 hf).2
        simp only [𝒱                , 𝒴                   ]
        by_contra hnot
        push_neg at hnot
        exact hnz (by simp [faceBdy, Ne.symm hnot.1, Ne.symm hnot.2])
    simpa using hns
  have hspan : LinearMap.ker net ≤ Submodule.span ℚ (𝓐         (fun f : A => faceBdy f.1)) := by
    intro z hz
    rcases hker_span z hz with ⟨c, hc⟩
    have hcomb : z = ∑ f : F, c f • faceBdy f := by
      ext e
      rw [hc e]
      simp only [𝓿               , Pi.smul_apply, smul_eq_mul, faceBdy,
        mul_sub, 𝒬                     , mul_ite, mul_one, mul_zero,
        𝓼                , 𝒥              , ↓reduceIte]
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)
    · have h0 : faceBdy f = 0 := by simpa [A] using hf
      simp [h0]
  have hker_le : Module.finrank ℚ (LinearMap.ker net) ≤ A.card := by
    calc Module.finrank ℚ (LinearMap.ker net)
        ≤ Module.finrank ℚ (Submodule.span ℚ (𝓐         (fun f : A => faceBdy f.1))) :=
          Submodule.finrank_mono hspan
      _ ≤ (𝓐         (fun f : A => faceBdy f.1)).toFinset.card :=
          finrank_span_le_card (𝓐         (fun f : A => faceBdy f.1))
      _ ≤ A.card := by
          have : (𝓐         (fun f : A => faceBdy f.1)).toFinset =
              𝒢.image           (fun f : A => faceBdy f.1) := by ext x; simp
          rw [this]
          exact 𝓢.trans                    (by simp)
  have hrange_le : Module.finrank ℚ (LinearMap.range net) ≤ 8 := by
    calc Module.finrank ℚ (LinearMap.range net)
        ≤ Module.finrank ℚ (Fin 8 → ℚ) := Submodule.finrank_le _
      _ = 8 := by simp
  have htotal := LinearMap.finrank_range_add_finrank_ker net
  simp only [Module.finrank_pi, hEext_card] at htotal hdouble
  omega

lemma not_isMinor_K9_apexGrid (n : ℕ) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 9)) (apexGrid n) := by
  intro hminor
  rcases hminor with ⟨B, hBc, hBd, hBa⟩
  let k₀ : Fin 9 :=
    if h : ∃ k : Fin 9, (none : Option (Fin n × Fin n)) ∈ B k then h.choose else 0
  have hnone_not : ∀ i : Fin 8, (none : Option (Fin n × Fin n)) ∉ B (k₀.succAbove i) := by
    intro i hmem
    have hex : ∃ k : Fin 9, (none : Option (Fin n × Fin n)) ∈ B k := ⟨k₀.succAbove i, hmem⟩
    have hk₀ : (none : Option (Fin n × Fin n)) ∈ B k₀ := by
      simp only [k₀, hex, ↓reduceDIte]
      exact hex.choose_spec
    exact 𝒞.mp                 (hBd k₀ (k₀.succAbove i) (Fin.succAbove_ne k₀ i).symm) hk₀ hmem
  have hK8 : IsMinor (⊤ : SimpleGraph (Fin 8)) (gridGraph n) := by
    refine ⟨fun i => {p : Fin n × Fin n | some p ∈ B (k₀.succAbove i)}, ?_, ?_, ?_⟩
    · intro i
      rcases (hBc (k₀.succAbove i)).nonempty with ⟨⟨x₀, hx₀⟩⟩
      cases x₀ with
      | none => exact absurd hx₀ (hnone_not i)
      | some p₀ =>
        haveI : Nonempty {p : Fin n × Fin n | some p ∈ B (k₀.succAbove i)} := ⟨⟨p₀, hx₀⟩⟩
        refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
        rcases (hBc (k₀.succAbove i)).preconnected ⟨some p, hp⟩ ⟨some q, hq⟩ with ⟨w⟩
        have hlift : ∀ {a b : B (k₀.succAbove i)}
            (w' : ((apexGrid n).induce (B (k₀.succAbove i))).Walk a b)
            {pa pb : Fin n × Fin n} (ha : a.1 = some pa) (hb : b.1 = some pb),
            ((gridGraph n).induce {p : Fin n × Fin n | some p ∈ B (k₀.succAbove i)}).Reachable
              ⟨pa, by change some pa ∈ B (k₀.succAbove i); rw [← ha]; exact a.2⟩
              ⟨pb, by change some pb ∈ B (k₀.succAbove i); rw [← hb]; exact b.2⟩ := by
          intro a b w'
          induction w' with
          | @nil a =>
            intro pa pb ha hb
            have hpab : pa = pb := Option.some.inj (ha.symm.trans hb)
            subst hpab
            exact SimpleGraph.Reachable.refl _
          | @cons a c b hadj w'' ih =>
            intro pa pb ha hb
            cases hc : c.1 with
            | none => exact absurd (hc ▸ c.2) (hnone_not i)
            | some pc =>
              have hadj' : ((gridGraph n).induce
                  {p : Fin n × Fin n | some p ∈ B (k₀.succAbove i)}).Adj
                  ⟨pa, by change some pa ∈ B (k₀.succAbove i); rw [← ha]; exact a.2⟩
                  ⟨pc, by change some pc ∈ B (k₀.succAbove i); rw [← hc]; exact c.2⟩ := by
                have h' : (apexGrid n).Adj a.1 c.1 := hadj
                rw [ha, hc] at h'
                exact h'
              exact (SimpleGraph.Adj.reachable hadj').trans (ih hc hb)
        exact hlift w rfl rfl
    · intro i j hij
      rw [𝒞                ]
      intro p hp1 hp2
      exact 𝒞.mp                
        (hBd _ _ ((Fin.succAbove_right_injective).ne hij)) hp1 hp2
    · intro i j hij
      rcases hBa (k₀.succAbove i) (k₀.succAbove j)
        ((Fin.succAbove_right_injective).ne hij) with ⟨x, hx, y, hy, hxy⟩
      cases x with
      | none => exact absurd hx (hnone_not i)
      | some px =>
        cases y with
        | none => exact absurd hy (hnone_not j)
        | some py => exact ⟨px, hx, py, hy, hxy⟩
  exact not_isMinor_K8_gridGraph n hK8

lemma walk_lift_induce {V : Type} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hS : ∀ x ∈ p.support, x ∈ S) :
    (G.induce S).Reachable ⟨a, hS a p.start_mem_support⟩ ⟨b, hS b p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a c b hadj q ih =>
    have hc : c ∈ S := hS c (by simp)
    have hq : ∀ x ∈ q.support, x ∈ S := fun x hx => hS x (by simp [hx])
    have r1 : (G.induce S).Reachable ⟨a, hS a (by simp)⟩ ⟨c, hc⟩ :=
      SimpleGraph.Adj.reachable (G := G.induce S) hadj
    exact r1.trans (ih hq)

lemma walk_length_takeUntil_lt {V : Type} {G : SimpleGraph V} {a b u : V}
    (p : G.Walk a b) (hu : u ∈ p.support) (hne : u ≠ b) :
    (p.takeUntil u hu).length < p.length := by
  have hspec := p.take_spec hu
  have hlen : (p.takeUntil u hu).length + (p.dropUntil u hu).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  have hpos : 0 < (p.dropUntil u hu).length := by
    cases hq : p.dropUntil u hu with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  omega

lemma tree_peel_one {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (d' M : ℕ) (hM : 1 ≤ M)
    (hdeg : ∀ u : V, (T.neighborFinset u).card ≤ d')
    (w : V → ℕ) (hw : ∀ u : V, w u ≤ d')
    (htot : M ≤ ∑ u : V, w u) :
    ∃ U : Set V,
      (T.induce U).Connected ∧
      (Uᶜ.Nonempty → (T.induce Uᶜ).Connected) ∧
      M ≤ ∑ u ∈ 𝒢.filter           (fun x => x ∈ U), w u ∧
      ∑ u ∈ 𝒢.filter           (fun x => x ∈ U), w u ≤ d' * M := by
  rcases hT.isConnected.nonempty with ⟨r₀⟩
  let pathTo : ∀ x : V, T.Walk r₀ x := fun x => (hT.existsUnique_path r₀ x).choose
  have hpath_is : ∀ x : V, (pathTo x).IsPath := fun x => (hT.existsUnique_path r₀ x).choose_spec.1
  have hpath_uniq : ∀ x : V, ∀ p : T.Walk r₀ x, p.IsPath → p = pathTo x :=
    fun x p hp => (hT.existsUnique_path r₀ x).choose_spec.2 p hp
  have hpath_take : ∀ {x y : V} (hy : y ∈ (pathTo x).support),
      pathTo y = (pathTo x).takeUntil y hy := fun hy =>
    (hpath_uniq _ _ ((hpath_is _).takeUntil hy)).symm
  let sub : V → Set V := fun u => { x : V | u ∈ (pathTo x).support }
  let subFin : V → Finset V := fun u => 𝒢.filter           (fun x => x ∈ sub u)
  let W : V → ℕ := fun u => ∑ x ∈ subFin u, w x
  have hsub_r₀ : subFin r₀ = 𝒢           := by
    ext x; simp only [subFin, sub, 𝒜                , 𝒥              , 𝓰               ,
      true_and, iff_true]
    exact (pathTo x).start_mem_support
  have hWr₀ : M ≤ W r₀ := by
    change M ≤ ∑ x ∈ subFin r₀, w x
    rw [hsub_r₀]; exact htot
  let good : Finset V := 𝒢.filter           (fun u => M ≤ W u)
  have hgood_ne : good.Nonempty := ⟨r₀, 𝒜.mpr                 ⟨𝒥               r₀, hWr₀⟩⟩
  rcases 𝔈                       good (fun u => (subFin u).card) hgood_ne with
    ⟨u, hu_good, hu_min⟩
  have hWu_ge : M ≤ W u := (𝒜.mp                 hu_good).2
  have hsub_conn : (T.induce (sub u)).Connected := by
    have hu_mem : u ∈ sub u := (pathTo u).end_mem_support
    haveI : Nonempty (sub u) := ⟨⟨u, hu_mem⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hreach : ∀ z (hz : z ∈ sub u),
        (T.induce (sub u)).Reachable ⟨u, hu_mem⟩ ⟨z, hz⟩ := by
      intro z hz
      let p := pathTo z
      let p₁ := p.takeUntil u hz
      let q := p.dropUntil u hz
      have hspec : p₁.append q = p := p.take_spec hz
      have hq_sub : ∀ v ∈ q.support, v ∈ sub u := by
        intro v hv
        let q₁ := q.takeUntil v hv
        let q₂ := q.dropUntil v hv
        have hqspec : q₁.append q₂ = q := q.take_spec hv
        let pv : T.Walk r₀ v := p₁.append q₁
        have hcat : pv.append q₂ = p := by
          change (p₁.append q₁).append q₂ = p
          rw [← SimpleGraph.Walk.append_assoc, hqspec, hspec]
        have hpv_path : pv.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          have hnodup : (pv.append q₂).support.Nodup := by rw [hcat]; exact (hpath_is z).support_nodup
          rw [SimpleGraph.Walk.support_append] at hnodup
          exact 𝓔                         hnodup
        have hpv_eq : pv = pathTo v := hpath_uniq v pv hpv_path
        change u ∈ (pathTo v).support
        rw [← hpv_eq]
        rw [SimpleGraph.Walk.support_append]
        exact 𝓃                    _ p₁.end_mem_support
      exact walk_lift_induce q hq_sub
    exact (hreach x hx).symm.trans (hreach y hy)
  have hcompl_conn : (sub u)ᶜ.Nonempty → (T.induce (sub u)ᶜ).Connected := by
    intro hne
    have hu_ne_r₀ : u ≠ r₀ := by
      rintro rfl
      rcases hne with ⟨x, hx⟩
      exact hx (pathTo x).start_mem_support
    have hr₀_mem : r₀ ∈ (sub u)ᶜ := by
      intro hmem
      have hp0 : pathTo r₀ = SimpleGraph.Walk.nil := (hpath_uniq r₀ .nil .nil).symm
      change u ∈ (pathTo r₀).support at hmem
      rw [hp0] at hmem
      simp only [SimpleGraph.Walk.support_nil, 𝔜                 ] at hmem
      exact hu_ne_r₀ hmem
    haveI : Nonempty ((sub u)ᶜ : Set V) := ⟨⟨r₀, hr₀_mem⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    have hreach : ∀ z (hz : z ∈ (sub u)ᶜ),
        (T.induce (sub u)ᶜ).Reachable ⟨r₀, hr₀_mem⟩ ⟨z, hz⟩ := by
      intro z hz
      have hS : ∀ v ∈ (pathTo z).support, v ∈ (sub u)ᶜ := by
        intro v hv hu_in_v
        change u ∈ (pathTo v).support at hu_in_v
        rw [hpath_take hv] at hu_in_v
        have hsub_supp : ((pathTo z).takeUntil v hv).support ⊆ (pathTo z).support := by
          intro a ha
          have hsp := (pathTo z).take_spec hv
          rw [← hsp, SimpleGraph.Walk.support_append]
          exact 𝓃                    _ ha
        exact hz (hsub_supp hu_in_v)
      exact walk_lift_induce (pathTo z) hS
    exact (hreach x hx).symm.trans (hreach y hy)
  let children : Finset V := (T.neighborFinset u).filter (fun c => u ∈ (pathTo c).support)
  have hchild_lt : ∀ c ∈ children, (subFin c).card < (subFin u).card := by
    intro c hc
    have hc_adj : T.Adj u c := (T.mem_neighborFinset u c).mp (𝒜.mp                 hc).1
    have hu_in_c : u ∈ (pathTo c).support := (𝒜.mp                 hc).2
    have huc_ne : u ≠ c := T.ne_of_adj hc_adj
    have hsub_ssub : subFin c ⊂ subFin u := by
      rw [𝓗                           ]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hcx : c ∈ (pathTo x).support := (𝒜.mp                 hx).2
        refine 𝒜.mpr                 ⟨𝒥               x, ?_⟩
        change u ∈ (pathTo x).support
        have hsp := (pathTo x).take_spec hcx
        rw [← hsp, SimpleGraph.Walk.support_append]
        apply 𝓃                   
        rw [← hpath_take hcx]
        exact hu_in_c
      · intro heq
        have hu_in_subu : u ∈ subFin u :=
          𝒜.mpr                 ⟨𝒥               u, (pathTo u).end_mem_support⟩
        rw [← heq] at hu_in_subu
        have hc_in_u : c ∈ (pathTo u).support := (𝒜.mp                 hu_in_subu).2
        have hlt1 : (pathTo u).length < (pathTo c).length := by
          rw [hpath_take hu_in_c]
          exact walk_length_takeUntil_lt (pathTo c) hu_in_c huc_ne
        have hlt2 : (pathTo c).length < (pathTo u).length := by
          rw [hpath_take hc_in_u]
          exact walk_length_takeUntil_lt (pathTo u) hc_in_u huc_ne.symm
        omega
    exact 𝓥                   hsub_ssub
  have hchild_W : ∀ c ∈ children, W c ≤ M - 1 := by
    intro c hc
    have hlt := hchild_lt c hc
    have hnot : c ∉ good := by
      intro hmem
      have := hu_min c hmem
      omega
    have hWlt : ¬ M ≤ W c := by simpa [good] using hnot
    omega
  have hcover : subFin u ⊆ insert u (children.biUnion subFin) := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu; exact 𝓂                      _ _
    · refine 𝓇                        (𝔄.mpr                  ?_)
      have hux : u ∈ (pathTo x).support := (𝒜.mp                 hx).2
      let p := pathTo x
      let p₁ := p.takeUntil u hux
      let q := p.dropUntil u hux
      have hspec : p₁.append q = p := p.take_spec hux
      cases hq : q with
      | nil => exact absurd rfl hxu
      | @cons _ c _ hadj q' =>
        have hc_mem_q : c ∈ q.support := by rw [hq]; simp
        have hq₁ : (p₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append q' = p := by
          rw [← SimpleGraph.Walk.append_assoc]
          change p₁.append (SimpleGraph.Walk.cons hadj q') = p
          rw [← hq, hspec]
        have hpc_path : (p₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          have hnodup : ((p₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append q').support.Nodup := by
            rw [hq₁]; exact (hpath_is x).support_nodup
          rw [SimpleGraph.Walk.support_append] at hnodup
          exact 𝓔                         hnodup
        have hpc_eq : p₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) = pathTo c :=
          hpath_uniq c _ hpc_path
        have hc_child : c ∈ children := by
          refine 𝒜.mpr                 ⟨(T.mem_neighborFinset u c).mpr hadj, ?_⟩
          rw [← hpc_eq, SimpleGraph.Walk.support_append]
          exact 𝓃                    _ p₁.end_mem_support
        have hx_subc : x ∈ subFin c := by
          refine 𝒜.mpr                 ⟨𝒥               x, ?_⟩
          change c ∈ (pathTo x).support
          exact SimpleGraph.Walk.support_dropUntil_subset_support p hux hc_mem_q
        exact ⟨c, hc_child, hx_subc⟩
  have hWu_le : W u ≤ d' * M := by
    have hsum1 : W u ≤ w u + ∑ x ∈ children.biUnion subFin, w x := by
      calc W u = ∑ x ∈ subFin u, w x := rfl
        _ ≤ ∑ x ∈ insert u (children.biUnion subFin), w x :=
            𝓻                           hcover
        _ ≤ w u + ∑ x ∈ children.biUnion subFin, w x := by
            by_cases h : u ∈ children.biUnion subFin
            · rw [𝔅                       h]; omega
            · rw [𝒽                 h]
    have hsum2 : ∑ x ∈ children.biUnion subFin, w x ≤ ∑ c ∈ children, W c := by
      have aux : ∀ s : Finset V, ∑ x ∈ s.biUnion subFin, w x ≤ ∑ c ∈ s, W c := by
        intro s
        induction s using 𝓣                   with
        | empty => simp
        | @insert c s hc ih =>
          rw [𝔚                    , 𝒽                 hc]
          have hun := 𝓹                      (s₁ := subFin c) (s₂ := s.biUnion subFin) (f := w)
          change ∑ x ∈ subFin c ∪ s.biUnion subFin, w x ≤ W c + ∑ c' ∈ s, W c'
          change ∑ x ∈ subFin c ∪ s.biUnion subFin, w x + ∑ x ∈ subFin c ∩ s.biUnion subFin, w x =
            W c + ∑ x ∈ s.biUnion subFin, w x at hun
          omega
      exact aux children
    have hsum3 : ∑ c ∈ children, W c ≤ children.card * (M - 1) := by
      calc ∑ c ∈ children, W c ≤ ∑ _c ∈ children, (M - 1) :=
            𝓁                 (fun c hc => hchild_W c hc)
        _ = children.card * (M - 1) := by simp
    have hchild_card : children.card ≤ d' :=
      (𝓀                   (𝔇                    _ _)).trans (hdeg u)
    have hwu : w u ≤ d' := hw u
    have hmul : d' + d' * (M - 1) = d' * M := by
      have : 1 + (M - 1) = M := by omega
      calc d' + d' * (M - 1) = d' * (1 + (M - 1)) := by ring
        _ = d' * M := by rw [this]
    have hmul2 : children.card * (M - 1) ≤ d' * (M - 1) := 𝓧                    _ hchild_card
    omega
  refine ⟨sub u, hsub_conn, hcompl_conn, ?_, ?_⟩
  · exact hWu_ge.trans (le_of_eq (𝒯                (by ext x; simp [subFin]) (fun _ _ => rfl)))
  · exact (le_of_eq (𝒯                (by ext x; simp [subFin]) (fun _ _ => rfl))).trans hWu_le

lemma isAcyclic_induce {V : Type} {G : SimpleGraph V} (hA : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  intro v c hc
  let f : (G.induce S) →g G := ⟨Subtype.val, fun h => h⟩
  have hinj : 𝓍                  f := Subtype.val_injective
  exact hA (c.map f) (hc.map hinj)

lemma tree_peel_all : ∀ (N : ℕ) {V : Type} [Fintype V], 𝒹            V = N →
    ∀ (T : SimpleGraph V), T.IsTree →
    ∀ (d' M : ℕ), 1 ≤ M →
    (∀ u : V, (T.neighborFinset u).card ≤ d') →
    ∀ (w : V → ℕ), (∀ u : V, w u ≤ d') →
    ∃ (q : ℕ) (U : Fin q → Set V),
      (∀ a, (T.induce (U a)).Connected) ∧
      (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
      (∀ a, M ≤ ∑ u ∈ 𝒢.filter           (fun x => x ∈ U a), w u) ∧
      (∀ a, ∑ u ∈ 𝒢.filter           (fun x => x ∈ U a), w u ≤ d' * M) ∧
      ∑ u : V, w u ≤ (∑ a : Fin q, ∑ u ∈ 𝒢.filter           (fun x => x ∈ U a), w u) + M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V _ hcard T hT d' M hM hdeg w hw
    by_cases htot : M ≤ ∑ u : V, w u
    · rcases tree_peel_one T hT d' M hM hdeg w hw htot with
        ⟨U₀, hU₀_conn, hU₀_compl, hW₀_ge, hW₀_le⟩
      by_cases hrem : U₀ᶜ.Nonempty
      · have hT'_conn : (T.induce U₀ᶜ).Connected := hU₀_compl hrem
        have hT'_tree : (T.induce U₀ᶜ).IsTree := ⟨hT'_conn, isAcyclic_induce hT.isAcyclic U₀ᶜ⟩
        let V' := { x : V // x ∈ U₀ᶜ }
        have hcard_lt : 𝒹            V' < N := by
          rw [← hcard]
          rcases hU₀_conn.nonempty with ⟨⟨u₀, hu₀⟩⟩
          have hssub : 𝒢.filter           (fun x : V => x ∈ U₀ᶜ) ⊂ 𝒢           := by
            rw [𝓗                           ]
            refine ⟨𝓑                  _, fun heq => ?_⟩
            have : u₀ ∈ 𝒢.filter           (fun x : V => x ∈ U₀ᶜ) := by rw [heq]; exact 𝒥               _
            exact (𝒜.mp                 this).2 hu₀
          calc 𝒹            V' = (𝒢.filter           (fun x : V => x ∈ U₀ᶜ)).card := by
                rw [𝓵                   ]
            _ < (𝒢           : Finset V).card := 𝓥                   hssub
            _ = 𝒹            V := 𝓬               
        have hdeg' : ∀ u : V', ((T.induce U₀ᶜ).neighborFinset u).card ≤ d' := by
          intro u
          refine (𝒲                            Subtype.val ?_ ?_).trans (hdeg u.1)
          · intro x hx
            have hadj : T.Adj u.1 x.1 := ((T.induce U₀ᶜ).mem_neighborFinset u x).mp hx
            exact 𝒶.mpr              ((T.mem_neighborFinset u.1 x.1).mpr hadj)
          · intro x _ y _ h; exact Subtype.ext h
        rcases ih (𝒹            V') hcard_lt rfl (T.induce U₀ᶜ) hT'_tree d' M hM hdeg'
            (fun x : V' => w x.1) (fun x : V' => hw x.1) with
          ⟨q', U', hU'c, hU'd, hU'ge, hU'le, hU'sum⟩
        let U : Fin (q' + 1) → Set V := fun a =>
          if h : a.1 < q' then Subtype.val '' U' ⟨a.1, h⟩ else U₀
        have hW_eq : ∀ (i : Fin q'),
            ∑ u ∈ 𝒢.filter           (fun x : V => x ∈ Subtype.val '' U' i), w u =
            ∑ x ∈ 𝒢.filter           (fun x : V' => x ∈ U' i), w x.1 := by
          intro i
          symm
          refine 𝓮               Subtype.val ?_ ?_ ?_ ?_
          · intro x hx
            exact 𝒜.mpr                 ⟨𝒥               x.1, ⟨x, (𝒜.mp                 hx).2, rfl⟩⟩
          · intro x _ y _ h; exact Subtype.ext h
          · intro u hu
            rcases (𝒜.mp                 hu).2 with ⟨x, hxU, rfl⟩
            exact ⟨x, 𝒜.mpr                 ⟨𝒥               x, hxU⟩, rfl⟩
          · intro _ _; rfl
        refine ⟨q' + 1, U, ?_, ?_, ?_, ?_, ?_⟩
        · intro a
          by_cases ha : a.1 < q'
          · have hUa : U a = Subtype.val '' U' ⟨a.1, ha⟩ := dif_pos ha
            rw [hUa]
            rcases (hU'c ⟨a.1, ha⟩).nonempty with ⟨⟨x₀, hx₀⟩⟩
            haveI : Nonempty (Subtype.val '' U' ⟨a.1, ha⟩ : Set V) := ⟨⟨x₀.1, ⟨x₀, hx₀, rfl⟩⟩⟩
            refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
            rcases hx with ⟨x', hx', rfl⟩
            rcases hy with ⟨y', hy', rfl⟩
            rcases (hU'c ⟨a.1, ha⟩).preconnected ⟨x', hx'⟩ ⟨y', hy'⟩ with ⟨p⟩
            exact ⟨p.map (⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun h => h⟩ :
              ((T.induce U₀ᶜ).induce (U' ⟨a.1, ha⟩)) →g (T.induce (Subtype.val '' U' ⟨a.1, ha⟩)))⟩
          · have hUa : U a = U₀ := dif_neg ha
            rw [hUa]; exact hU₀_conn
        · intro a b hab
          by_cases ha : a.1 < q' <;> by_cases hb : b.1 < q'
          · have hUa : U a = Subtype.val '' U' ⟨a.1, ha⟩ := dif_pos ha
            have hUb : U b = Subtype.val '' U' ⟨b.1, hb⟩ := dif_pos hb
            rw [hUa, hUb, 𝒞                ]
            have hne' : (⟨a.1, ha⟩ : Fin q') ≠ ⟨b.1, hb⟩ := fun h =>
              hab (Fin.ext (congrArg (Fin.val : Fin q' → ℕ) h))
            rintro x ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hxeq⟩
            have hx_eq : x₁ = x₂ := Subtype.ext hxeq.symm
            rw [← hx_eq] at hx₂
            exact 𝒞.mp                 (hU'd _ _ hne') hx₁ hx₂
          · have hUa : U a = Subtype.val '' U' ⟨a.1, ha⟩ := dif_pos ha
            have hUb : U b = U₀ := dif_neg hb
            rw [hUa, hUb, 𝒞                ]
            rintro x ⟨x₁, _, rfl⟩ hx₀
            exact x₁.2 hx₀
          · have hUa : U a = U₀ := dif_neg ha
            have hUb : U b = Subtype.val '' U' ⟨b.1, hb⟩ := dif_pos hb
            rw [hUa, hUb, 𝒞                ]
            rintro x hx₀ ⟨x₂, _, rfl⟩
            exact x₂.2 hx₀
          · exfalso; exact hab (Fin.ext (by omega))
        · intro a
          by_cases ha : a.1 < q'
          · have hUa : U a = Subtype.val '' U' ⟨a.1, ha⟩ := dif_pos ha
            simp_rw [hUa]; rw [hW_eq]; exact hU'ge ⟨a.1, ha⟩
          · have hUa : U a = U₀ := dif_neg ha
            simp_rw [hUa]; exact hW₀_ge
        · intro a
          by_cases ha : a.1 < q'
          · have hUa : U a = Subtype.val '' U' ⟨a.1, ha⟩ := dif_pos ha
            simp_rw [hUa]; rw [hW_eq]; exact hU'le ⟨a.1, ha⟩
          · have hUa : U a = U₀ := dif_neg ha
            simp_rw [hUa]; exact hW₀_le
        · have hsplit : ∑ u : V, w u =
              (∑ u ∈ 𝒢.filter           (fun x : V => x ∈ U₀), w u) + ∑ x : V', w x.1 := by
            have h1 := (𝓾                                    (𝒢           : Finset V) (fun x => x ∈ U₀) w).symm
            rw [h1]
            congr 1
            symm
            refine 𝓮               Subtype.val ?_ ?_ ?_ ?_
            · intro x _; exact 𝒜.mpr                 ⟨𝒥               x.1, x.2⟩
            · intro x _ y _ h; exact Subtype.ext h
            · intro u hu; exact ⟨⟨u, (𝒜.mp                 hu).2⟩, 𝒥               _, rfl⟩
            · intro _ _; rfl
          have hsumU : ∑ a : Fin (q' + 1), ∑ u ∈ 𝒢.filter           (fun x : V => x ∈ U a), w u =
              (∑ i : Fin q', ∑ x ∈ 𝒢.filter           (fun x : V' => x ∈ U' i), w x.1) +
              ∑ u ∈ 𝒢.filter           (fun x : V => x ∈ U₀), w u := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine 𝒯                rfl (fun i _ => ?_)
              have hi : (i.castSucc : Fin (q' + 1)).1 < q' := i.2
              have hUi : U i.castSucc = Subtype.val '' U' i := by
                change (if h : i.1 < q' then Subtype.val '' U' ⟨i.1, h⟩ else U₀) = _
                rw [dif_pos i.2]
              simp_rw [hUi]; exact hW_eq i
            · have hl : ¬ (Fin.last q' : Fin (q' + 1)).1 < q' := by simp
              have hUl : U (Fin.last q') = U₀ := dif_neg hl
              simp_rw [hUl]
          omega
      · have hU₀_univ : ∀ x : V, x ∈ U₀ := by
          intro x; by_contra hx; exact hrem ⟨x, hx⟩
        refine ⟨1, fun _ => U₀, fun _ => hU₀_conn, fun a b h => absurd (Fin.ext (by omega)) h,
          fun _ => hW₀_ge, fun _ => hW₀_le, ?_⟩
        have hfilt : 𝒢.filter           (fun x : V => x ∈ U₀) = 𝒢           := by
          ext x; simp [hU₀_univ x]
        simp [hfilt]
    · refine ⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
      simp; omega

lemma dense_minor_of_apexGrid_minor {d r : ℕ} (H : FinGraph)
    (hminor : IsMinor (apexGrid ((4 * max d 1 * 2 ^ r + 2) * (4 * max d 1 * 2 ^ r + 2))) H.2)
    (hdeg : ∀ v, (H.2.neighborSet v).ncard ≤ d) :
    IsMinor (⊤ : SimpleGraph (Fin r)) H.2 := by
  let d' := max d 1
  let m := 4 * d' * 2 ^ r + 2
  let n := m * m
  have hd'_pos : 1 ≤ d' := le_max_right d 1
  have hm_ge2 : 2 ≤ m := by omega
  have hn_ge4 : 4 ≤ n := by
    have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm_ge2 hm_ge2
    omega
  have hn_pos : 1 ≤ n := by omega
  rcases hminor with ⟨B, hBc, hBd, hBa⟩
  let A : Set (Fin H.1) := B none
  let Bg : Fin n × Fin n → Set (Fin H.1) := fun p => B (some p)
  have hBg_disj_A : ∀ p : Fin n × Fin n, Disjoint (Bg p) A := fun p =>
    hBd (some p) none (Option.some_ne_none p)
  have hBg_disj : ∀ p q : Fin n × Fin n, p ≠ q → Disjoint (Bg p) (Bg q) := fun p q hpq =>
    hBd (some p) (some q) (fun h => hpq (Option.some.inj h))
  have hattach : ∀ p : Fin n × Fin n, ∃ x ∈ A, ∃ y ∈ Bg p, H.2.Adj x y := fun p =>
    hBa none (some p) trivial
  let tA : Fin n × Fin n → A := fun p => ⟨(hattach p).choose, (hattach p).choose_spec.1⟩
  let yP : Fin n × Fin n → Fin H.1 := fun p => (hattach p).choose_spec.2.choose
  have hyP_mem : ∀ p, yP p ∈ Bg p := fun p => (hattach p).choose_spec.2.choose_spec.1
  have hty_adj : ∀ p, H.2.Adj (tA p).1 (yP p) := fun p => (hattach p).choose_spec.2.choose_spec.2
  have hdeg_fin : ∀ v : Fin H.1, (H.2.neighborFinset v).card ≤ d' := by
    intro v
    have h1 : (H.2.neighborFinset v).card = (H.2.neighborSet v).ncard := by
      have hcoe : ((H.2.neighborFinset v : Finset (Fin H.1)) : Set (Fin H.1)) = H.2.neighborSet v := by
        ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet]
      rw [← Set.ncard_coe_finset, hcoe]
    rw [h1]
    exact (hdeg v).trans (le_max_left d 1)
  let w : A → ℕ := fun u => (𝒢.filter           (fun p : Fin n × Fin n => tA p = u)).card
  have hw_le : ∀ u : A, w u ≤ d' := by
    intro u
    refine (𝒲                            yP ?_ ?_).trans (hdeg_fin u.1)
    · intro p hp
      have htu : tA p = u := (𝒜.mp                 hp).2
      rw [𝒶             , H.2.mem_neighborFinset]
      rw [← htu]; exact hty_adj p
    · intro p₁ _ p₂ _ hy
      by_contra hne
      exact 𝒞.mp                 (hBg_disj p₁ p₂ hne) (hyP_mem p₁) (hy ▸ hyP_mem p₂)
  have hw_sum : ∑ u : A, w u = n * n := by
    have h := 𝓓                                 (f := tA) (s := 𝒢          ) (t := 𝒢          )
      (fun _ _ => 𝒥               _)
    rw [𝓬               , 𝓦                , 𝓨               ] at h
    exact h.symm
  rcases (hBc none).exists_isTree_le with ⟨T, hTle, hTtree⟩
  have hTdeg : ∀ u : A, (T.neighborFinset u).card ≤ d' := by
    intro u
    refine (𝒲                            Subtype.val ?_ ?_).trans (hdeg_fin u.1)
    · intro x hx
      have hadj : H.2.Adj u.1 x.1 := hTle ((T.mem_neighborFinset u x).mp hx)
      exact 𝒶.mpr              ((H.2.mem_neighborFinset u.1 x.1).mpr hadj)
    · intro x _ y _ h; exact Subtype.ext h
  rcases tree_peel_all (𝒹            A) rfl T hTtree d' n hn_pos hTdeg w hw_le with
    ⟨q, U, hUc, hUd, hUge, hUle, hUsum⟩
  let Sa : Fin q → Finset (Fin n × Fin n) := fun a =>
    𝒢.filter           (fun p : Fin n × Fin n => tA p ∈ U a)
  have hSa_card : ∀ a : Fin q,
      (Sa a).card = ∑ u ∈ 𝒢.filter           (fun x : A => x ∈ U a), w u := by
    intro a
    have h := 𝓓                                 (f := tA) (s := Sa a)
      (t := 𝒢.filter           (fun x : A => x ∈ U a))
      (fun p hp => 𝒜.mpr                 ⟨𝒥               _, (𝒜.mp                 hp).2⟩)
    rw [h]
    refine 𝒯                rfl (fun u hu => ?_)
    congr 1
    ext p
    simp only [Sa, 𝒜                , 𝒥              , true_and]
    exact ⟨fun hp => hp.2, fun hp => ⟨hp ▸ (𝒜.mp                 hu).2, hp⟩⟩
  have hSa_disj : ∀ a b : Fin q, a ≠ b → Disjoint (Sa a) (Sa b) := by
    intro a b hab
    rw [𝔉                   ]
    intro p hpa hpb
    exact 𝒞.mp                 (hUd a b hab) (𝒜.mp                 hpa).2 (𝒜.mp                 hpb).2
  have hSa_sum_le : ∑ a : Fin q, (Sa a).card ≤ n * n := by
    calc ∑ a : Fin q, (Sa a).card
        = (𝒢.biUnion           Sa).card := by
          rw [𝔙                   (fun a _ b _ h => hSa_disj a b h)]
      _ ≤ (𝒢           : Finset (Fin n × Fin n)).card := 𝓀                   (𝓑                  _)
      _ = n * n := by simp
  have hq_le_n : q ≤ n := by
    have hqn : q * n ≤ n * n := by
      calc q * n = ∑ _a : Fin q, n := by simp
        _ ≤ ∑ a : Fin q, (Sa a).card := 𝓁                 (fun a _ => by rw [hSa_card]; exact hUge a)
        _ ≤ n * n := hSa_sum_le
    exact 𝓙                          hqn (by omega)
  have hdq_ge : n - 1 ≤ d' * q := by
    have h1 : n * n ≤ (∑ a : Fin q, (Sa a).card) + n := by
      rw [← hw_sum]
      simpa [hSa_card] using hUsum
    have h2 : ∑ a : Fin q, (Sa a).card ≤ q * (d' * n) := by
      calc ∑ a : Fin q, (Sa a).card
          ≤ ∑ _a : Fin q, (d' * n) := 𝓁                 (fun a _ => by rw [hSa_card]; exact hUle a)
        _ = q * (d' * n) := by simp
    have h3 : (n - 1) * n ≤ (d' * q) * n := by
      have hsub : (n - 1) * n + n = n * n := by
        have : n = (n - 1) + 1 := by omega
        calc (n - 1) * n + n = ((n - 1) + 1) * n := by ring
          _ = n * n := by rw [← this]
      have hcomm : q * (d' * n) = (d' * q) * n := by ring
      omega
    exact 𝓙                          h3 (by omega)
  let rows : Fin q → Finset (Fin n) := fun a => (Sa a).image Prod.fst
  let cols : Fin q → Finset (Fin n) := fun a => (Sa a).image Prod.snd
  have hloomis : ∀ a : Fin q, 2 * m ≤ (rows a).card + (cols a).card := by
    intro a
    have hsub : Sa a ⊆ rows a ×ˢ cols a := by
      intro p hp
      exact 𝒵.mpr                  ⟨𝓚                       _ hp, 𝓚                       _ hp⟩
    have hmul : m * m ≤ (rows a).card * (cols a).card := by
      calc m * m = n := rfl
        _ ≤ (Sa a).card := by rw [hSa_card]; exact hUge a
        _ ≤ (rows a ×ˢ cols a).card := 𝓀                   hsub
        _ = (rows a).card * (cols a).card := 𝔎                   _ _
    zify at hmul ⊢
    nlinarith [sq_nonneg (((rows a).card : ℤ) - ((cols a).card : ℤ))]
  have hsum_rc : 2 * m * q ≤ (∑ a : Fin q, (rows a).card) + (∑ a : Fin q, (cols a).card) := by
    calc 2 * m * q = ∑ _a : Fin q, (2 * m) := by simp [mul_comm]
      _ ≤ ∑ a : Fin q, ((rows a).card + (cols a).card) := 𝓁                 (fun a _ => hloomis a)
      _ = (∑ a : Fin q, (rows a).card) + (∑ a : Fin q, (cols a).card) := 𝓜                     
  have hbuild : ∀ (R : Fin n → Set (Fin H.1)) (idx : Fin q → Finset (Fin n)),
      (∀ i, (H.2.induce (R i)).Connected) →
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
      (∀ i, Disjoint A (R i)) →
      (∀ a i, i ∈ idx a → ∃ x ∈ (Subtype.val '' U a : Set (Fin H.1)), ∃ y ∈ R i, H.2.Adj x y) →
      m * q ≤ ∑ a : Fin q, (idx a).card →
      IsMinor (⊤ : SimpleGraph (Fin r)) H.2 := by
    intro R idx hRc hRd hAR hidx_adj hidx_sum
    let eQN : Fin q ⊕ Fin n ≃ Fin (q + n) := finSumFinEquiv
    let L : Fin q → Set (Fin H.1) := fun a => Subtype.val '' U a
    have hLc : ∀ a, (H.2.induce (L a)).Connected := by
      intro a
      rcases (hUc a).nonempty with ⟨⟨u₀, hu₀⟩⟩
      haveI : Nonempty (L a) := ⟨⟨u₀.1, ⟨u₀, hu₀, rfl⟩⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      rcases hx with ⟨u₁, hu₁, rfl⟩
      rcases hy with ⟨u₂, hu₂, rfl⟩
      rcases (hUc a).preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ with ⟨p⟩
      exact ⟨p.map (⟨fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun h => hTle h⟩ :
        (T.induce (U a)) →g (H.2.induce (L a)))⟩
    let B_bip : Fin (q + n) → Set (Fin H.1) := fun v =>
      match eQN.symm v with
      | Sum.inl a => L a
      | Sum.inr i => R i
    have hB_conn : ∀ v, (H.2.induce (B_bip v)).Connected := by
      intro v
      simp only [B_bip]
      cases eQN.symm v with
      | inl a => exact hLc a
      | inr i => exact hRc i
    have hB_disj : ∀ u v, u ≠ v → Disjoint (B_bip u) (B_bip v) := by
      intro u v huv
      have hsymm : eQN.symm u ≠ eQN.symm v := eQN.symm.injective.ne huv
      simp only [B_bip]
      cases hu : eQN.symm u with
      | inl a =>
        cases hv : eQN.symm v with
        | inl b =>
          have hab : a ≠ b := fun h => hsymm (by rw [hu, hv, h])
          rw [𝒞                ]
          rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hxeq⟩
          have hu_eq : u₁ = u₂ := Subtype.ext hxeq.symm
          rw [← hu_eq] at hu₂
          exact 𝒞.mp                 (hUd a b hab) hu₁ hu₂
        | inr i =>
          rw [𝒞                ]
          rintro x ⟨u₁, _, rfl⟩ hxR
          exact 𝒞.mp                 (hAR i) u₁.2 hxR
      | inr i =>
        cases hv : eQN.symm v with
        | inl a =>
          rw [𝒞                ]
          rintro x hxR ⟨u₁, _, rfl⟩
          exact 𝒞.mp                 (hAR i) u₁.2 hxR
        | inr j =>
          have hij : i ≠ j := fun h => hsymm (by rw [hu, hv, h])
          exact hRd i j hij
    let Gbip : SimpleGraph (Fin (q + n)) :=
      { Adj := fun u v => u ≠ v ∧ ∃ x ∈ B_bip u, ∃ y ∈ B_bip v, H.2.Adj x y
        symm := ⟨fun u v ⟨huv, x, hx, y, hy, hxy⟩ => ⟨huv.symm, y, hy, x, hx, hxy.symm⟩⟩
        loopless := ⟨fun u ⟨hu, _⟩ => hu rfl⟩ }
    have hGbip_minor : IsMinor Gbip H.2 :=
      ⟨B_bip, hB_conn, hB_disj, fun _ _ ⟨_, h⟩ => h⟩
    have hGbip_edges : m * q ≤ Gbip.edgeFinset.card := by
      let P : Finset (Σ a : Fin q, Fin n) := 𝒢.sigma           idx
      have hP_card : P.card = ∑ a : Fin q, (idx a).card := 𝔍                 _ _
      refine hidx_sum.trans ?_
      rw [← hP_card]
      refine 𝒲                           
        (fun p : (Σ _ : Fin q, Fin n) => s(eQN (Sum.inl p.1), eQN (Sum.inr p.2))) ?_ ?_
      · intro p hp
        have hi : p.2 ∈ idx p.1 := (𝔃.mp                hp).2
        rw [𝒶             , SimpleGraph.mem_edgeFinset]
        refine ⟨eQN.injective.ne Sum.inl_ne_inr, ?_⟩
        simp only [B_bip, Equiv.symm_apply_apply]
        exact hidx_adj p.1 p.2 hi
      · intro p₁ _ p₂ _ hEq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have ha : p₁.1 = p₂.1 := Sum.inl.inj (eQN.injective h1)
          have hi : p₁.2 = p₂.2 := Sum.inr.inj (eQN.injective h2)
          exact Sigma.ext ha (by simpa [ha] using hi)
        · exact absurd (eQN.injective h1) Sum.inl_ne_inr
    have h2r_le : 2 ^ r * (q + n) ≤ m * q := by
      have hqn2 : q + n ≤ 2 * n := by omega
      have h1 : 2 ^ r * (q + n) ≤ 2 ^ r * (2 * n) := 𝓒                   _ hqn2
      have h2 : 2 * d' * (2 ^ r * (2 * n)) ≤ 2 * d' * (m * q) := by
        have hstep1 : 2 * d' * (2 ^ r * (2 * n)) = (4 * d' * 2 ^ r) * n := by ring
        have hstep2 : (4 * d' * 2 ^ r) * n ≤ m * n := 𝓧                    n (by omega)
        have hstep3 : m * n ≤ 2 * m * (n - 1) := by
          have : n ≤ 2 * (n - 1) := by omega
          calc m * n ≤ m * (2 * (n - 1)) := 𝓒                   m this
            _ = 2 * m * (n - 1) := by ring
        have hstep4 : 2 * m * (n - 1) ≤ 2 * m * (d' * q) := 𝓒                   _ hdq_ge
        have hstep5 : 2 * m * (d' * q) = 2 * d' * (m * q) := by ring
        omega
      have h3 : 2 ^ r * (2 * n) ≤ m * q := Nat.le_of_mul_le_mul_left h2 (by omega)
      omega
    have hKr1 : IsMinor (⊤ : SimpleGraph (Fin (r + 1))) Gbip :=
      mader_clique_minor r (q + n) Gbip (by omega)
        ((h2r_le.trans hGbip_edges).trans (le_of_eq (by congr 1; ext e; simp only [SimpleGraph.mem_edgeFinset])))
    exact isMinor_trans (isMinor_top_mono (Nat.le_succ r)) (isMinor_trans hKr1 hGbip_minor)
  have hgrid_adj : ∀ p q : Fin n × Fin n, (gridGraph n).Adj p q →
      ∃ x ∈ Bg p, ∃ y ∈ Bg q, H.2.Adj x y := fun p q h => hBa (some p) (some q) h
  rcases le_or_gt (m * q) (∑ a : Fin q, (rows a).card) with hrows | hcols_gt
  · let R : Fin n → Set (Fin H.1) := fun i => ⋃ j : Fin n, Bg (i, j)
    refine hbuild R rows ?_ ?_ ?_ ?_ hrows
    · intro i
      have h0 : 0 < n := by omega
      rcases (hBc (some (i, ⟨0, h0⟩))).nonempty with ⟨⟨x₀, hx₀⟩⟩
      haveI : Nonempty (R i) := ⟨⟨x₀, 𝒦.mpr              ⟨⟨0, h0⟩, hx₀⟩⟩⟩
      have hreach0 : ∀ (k : ℕ) (hk : k < n) (x : Fin H.1) (hx : x ∈ Bg (i, ⟨k, hk⟩)),
          (H.2.induce (R i)).Reachable
            ⟨x₀, 𝒦.mpr              ⟨⟨0, h0⟩, hx₀⟩⟩
            ⟨x, 𝒦.mpr              ⟨⟨k, hk⟩, hx⟩⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk x hx
          have hsub : Bg (i, ⟨0, hk⟩) ⊆ R i := 𝓈                 (fun j => Bg (i, j)) ⟨0, hk⟩
          exact induce_walk_mono hsub hx₀ hx ((hBc (some (i, ⟨0, hk⟩))).preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩)
        | succ k ih =>
          intro hk x hx
          have hk' : k < n := by omega
          have hadj : (gridGraph n).Adj (i, ⟨k, hk'⟩) (i, ⟨k + 1, hk⟩) :=
            Or.inr ⟨rfl, Or.inl rfl⟩
          rcases hgrid_adj _ _ hadj with ⟨u, hu, v, hv, huv⟩
          have r1 := ih hk' u hu
          have r2 : (H.2.induce (R i)).Reachable
              ⟨u, 𝒦.mpr              ⟨⟨k, hk'⟩, hu⟩⟩
              ⟨v, 𝒦.mpr              ⟨⟨k + 1, hk⟩, hv⟩⟩ :=
            SimpleGraph.Adj.reachable huv
          have hsub : Bg (i, ⟨k + 1, hk⟩) ⊆ R i := 𝓈                 (fun j => Bg (i, j)) ⟨k + 1, hk⟩
          have r3 := induce_walk_mono hsub hv hx ((hBc (some (i, ⟨k + 1, hk⟩))).preconnected ⟨v, hv⟩ ⟨x, hx⟩)
          exact r1.trans (r2.trans r3)
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      rcases 𝒦.mp              hx with ⟨jx, hjx⟩
      rcases 𝒦.mp              hy with ⟨jy, hjy⟩
      exact (hreach0 jx.1 jx.2 x hjx).symm.trans (hreach0 jy.1 jy.2 y hjy)
    · intro i₁ i₂ hi
      rw [𝒞                ]
      intro x hx1 hx2
      rcases 𝒦.mp              hx1 with ⟨j₁, hj₁⟩
      rcases 𝒦.mp              hx2 with ⟨j₂, hj₂⟩
      have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hi (congrArg Prod.fst h)
      exact 𝒞.mp                 (hBg_disj _ _ hne) hj₁ hj₂
    · intro i
      rw [𝒞                ]
      intro x hxA hxR
      rcases 𝒦.mp              hxR with ⟨j, hj⟩
      exact 𝒞.mp                 (hBg_disj_A (i, j)) hj hxA
    · intro a i hi
      rcases 𝒷.mp                hi with ⟨p, hpSa, hpi⟩
      have htp : tA p ∈ U a := (𝒜.mp                 hpSa).2
      refine ⟨(tA p).1, ⟨tA p, htp, rfl⟩, yP p, ?_, hty_adj p⟩
      refine 𝒦.mpr              ⟨p.2, ?_⟩
      have hp_eq : (i, p.2) = p := Prod.ext hpi.symm rfl
      rw [hp_eq]; exact hyP_mem p
  · have hcols : m * q ≤ ∑ a : Fin q, (cols a).card := by
      have h2mq : 2 * m * q = 2 * (m * q) := by ring
      omega
    let Cset : Fin n → Set (Fin H.1) := fun j => ⋃ i : Fin n, Bg (i, j)
    refine hbuild Cset cols ?_ ?_ ?_ ?_ hcols
    · intro j
      have h0 : 0 < n := by omega
      rcases (hBc (some (⟨0, h0⟩, j))).nonempty with ⟨⟨x₀, hx₀⟩⟩
      haveI : Nonempty (Cset j) := ⟨⟨x₀, 𝒦.mpr              ⟨⟨0, h0⟩, hx₀⟩⟩⟩
      have hreach0 : ∀ (k : ℕ) (hk : k < n) (x : Fin H.1) (hx : x ∈ Bg (⟨k, hk⟩, j)),
          (H.2.induce (Cset j)).Reachable
            ⟨x₀, 𝒦.mpr              ⟨⟨0, h0⟩, hx₀⟩⟩
            ⟨x, 𝒦.mpr              ⟨⟨k, hk⟩, hx⟩⟩ := by
        intro k
        induction k with
        | zero =>
          intro hk x hx
          have hsub : Bg (⟨0, hk⟩, j) ⊆ Cset j := 𝓈                 (fun i => Bg (i, j)) ⟨0, hk⟩
          exact induce_walk_mono hsub hx₀ hx ((hBc (some (⟨0, hk⟩, j))).preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩)
        | succ k ih =>
          intro hk x hx
          have hk' : k < n := by omega
          have hadj : (gridGraph n).Adj (⟨k, hk'⟩, j) (⟨k + 1, hk⟩, j) :=
            Or.inl ⟨rfl, Or.inl rfl⟩
          rcases hgrid_adj _ _ hadj with ⟨u, hu, v, hv, huv⟩
          have r1 := ih hk' u hu
          have r2 : (H.2.induce (Cset j)).Reachable
              ⟨u, 𝒦.mpr              ⟨⟨k, hk'⟩, hu⟩⟩
              ⟨v, 𝒦.mpr              ⟨⟨k + 1, hk⟩, hv⟩⟩ :=
            SimpleGraph.Adj.reachable huv
          have hsub : Bg (⟨k + 1, hk⟩, j) ⊆ Cset j := 𝓈                 (fun i => Bg (i, j)) ⟨k + 1, hk⟩
          have r3 := induce_walk_mono hsub hv hx ((hBc (some (⟨k + 1, hk⟩, j))).preconnected ⟨v, hv⟩ ⟨x, hx⟩)
          exact r1.trans (r2.trans r3)
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      rcases 𝒦.mp              hx with ⟨ix, hix⟩
      rcases 𝒦.mp              hy with ⟨iy, hiy⟩
      exact (hreach0 ix.1 ix.2 x hix).symm.trans (hreach0 iy.1 iy.2 y hiy)
    · intro j₁ j₂ hj
      rw [𝒞                ]
      intro x hx1 hx2
      rcases 𝒦.mp              hx1 with ⟨i₁, hi₁⟩
      rcases 𝒦.mp              hx2 with ⟨i₂, hi₂⟩
      have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h => hj (congrArg Prod.snd h)
      exact 𝒞.mp                 (hBg_disj _ _ hne) hi₁ hi₂
    · intro j
      rw [𝒞                ]
      intro x hxA hxC
      rcases 𝒦.mp              hxC with ⟨i, hi⟩
      exact 𝒞.mp                 (hBg_disj_A (i, j)) hi hxA
    · intro a j hj
      rcases 𝒷.mp                hj with ⟨p, hpSa, hpj⟩
      have htp : tA p ∈ U a := (𝒜.mp                 hpSa).2
      refine ⟨(tA p).1, ⟨tA p, htp, rfl⟩, yP p, ?_, hty_adj p⟩
      refine 𝒦.mpr              ⟨p.1, ?_⟩
      have hp_eq : (p.1, j) = p := Prod.ext rfl hpj.symm
      rw [hp_eq]; exact hyP_mem p

end MO434782Disproof

open MO434782Disproof OMA.S_mo_434782 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434782.main) := by
  intro hmain
  let C : Set FinGraph := { G : FinGraph | ¬ IsMinor (⊤ : SimpleGraph (Fin 9)) G.2 }
  have hC_mc : MinorClosed C := by
    intro G H hH hGH hK9
    exact hH (isMinor_trans hK9 hGH)
  have hC_prop : IsProper C := by
    refine ⟨⟨9, ⊤⟩, ?_⟩
    intro hmem
    exact hmem (isMinor_refl (⊤ : SimpleGraph (Fin 9)))
  rcases hmain C hC_mc hC_prop with ⟨D, hD_mc, hD_prop, hCD, hD_fin⟩
  rcases hD_prop with ⟨F, hF_not⟩
  rcases hD_fin with ⟨d, hd⟩
  let r := F.1
  have hKr_not : (⟨r, ⊤⟩ : FinGraph) ∉ D := by
    intro hKr
    exact hF_not (hD_mc F ⟨r, ⊤⟩ hKr (isMinor_of_le (fun _ _ h => F.2.ne_of_adj h)))
  let m := 4 * max d 1 * 2 ^ r + 2
  let n := m * m
  have hG_in_C : apexGridFin n ∈ C := by
    intro hK9
    have hcomap : IsMinor (apexGridFin n).2 (apexGrid n) :=
      isMinor_of_equiv (apexGridEquiv n).symm (fun _ _ h => h)
    exact not_isMinor_K9_apexGrid n (isMinor_trans hK9 hcomap)
  rcases hd (apexGridFin n) (hCD hG_in_C) with ⟨H, hH_in_D, hGH, hHdeg⟩
  have hAG_H : IsMinor (apexGrid n) H.2 :=
    isMinor_trans (isMinor_of_equiv (apexGridEquiv n) (fun _ _ h => by simpa [apexGridFin] using h)) hGH
  have hKr_H : IsMinor (⊤ : SimpleGraph (Fin r)) H.2 :=
    dense_minor_of_apexGrid_minor H hAG_H hHdeg
  exact hKr_not (hD_mc ⟨r, ⊤⟩ H hH_in_D hKr_H)
