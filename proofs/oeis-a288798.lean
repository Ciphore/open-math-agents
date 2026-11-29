import OMAStatements.S_oeis_a288798
import Mathlib

namespace OMA.A288798Proof

open OMA.S_oeis_a288798

def admissible (l : List ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ∉ l ∧ 5 ≤ (Nat.dist (l.getLastD 0) k).primeFactors.card}

theorem admissible_iff {l : List ℕ} {k : ℕ} :
    k ∈ admissible l ↔
      1 ≤ k ∧ k ∉ l ∧ 5 ≤ (Nat.dist (l.getLastD 0) k).primeFactors.card :=
  Iff.rfl

theorem mem_le_sum : ∀ {l : List ℕ} {k : ℕ}, k ∈ l → k ≤ l.sum
  | [], _, h => by simp at h
  | b :: l, k, h => by
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · exact le_trans (mem_le_sum h) (Nat.le_add_left _ _)

theorem five_factors_of_2310_dvd {s : ℕ} (hs : s ≠ 0) (hd : 2310 ∣ s) :
    5 ≤ s.primeFactors.card := by
  have hsub : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ s.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Nat.mem_primeFactors.mpr
      refine ⟨by norm_num, ?_, hs⟩
      exact dvd_trans (by norm_num) hd
  have hc := Finset.card_le_card hsub
  norm_num at hc
  exact hc

theorem five_factors_of_2800733_dvd {s : ℕ} (hs : s ≠ 0) (hd : 2800733 ∣ s) :
    5 ≤ s.primeFactors.card := by
  have hsub : ({13, 17, 19, 23, 29} : Finset ℕ) ⊆ s.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Nat.mem_primeFactors.mpr
      refine ⟨by norm_num, ?_, hs⟩
      exact dvd_trans (by norm_num) hd
  have hc := Finset.card_le_card hsub
  norm_num at hc
  exact hc

theorem modEq_iff_dvd_dist (d u v : ℕ) :
    u ≡ v [MOD d] ↔ d ∣ Nat.dist u v := by
  rcases le_total u v with huv | hvu
  · rw [Nat.dist_eq_sub_of_le huv, Nat.modEq_iff_dvd' huv]
  · rw [Nat.dist_eq_sub_of_le_right hvu, Nat.ModEq.comm, Nat.modEq_iff_dvd' hvu]

theorem pre_step (n : ℕ) (hn : 1 ≤ n) :
    pre (n + 1) = pre n ++ [sInf (admissible (pre n))] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

theorem a_first : a 1 = 1 := rfl

theorem a_step (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = sInf (admissible (pre n)) := by
  unfold a
  rw [pre_step n hn]
  simp

theorem admissible_nonempty (l : List ℕ) : (admissible l).Nonempty := by
  let x := l.getLastD 0
  let t := l.sum + 1
  let k := x + 2310 * t
  have hsum : l.sum < k := by
    dsimp [k, t]
    omega
  refine ⟨k, ?_⟩
  rw [admissible_iff]
  refine ⟨by dsimp [k, t]; omega, ?_, ?_⟩
  · intro hk
    exact (not_le_of_gt hsum) (mem_le_sum hk)
  · have hxk : x ≤ k := by
      dsimp [k]
      omega
    have hdist : Nat.dist x k = 2310 * t := by
      rw [Nat.dist_eq_sub_of_le hxk]
      dsimp [k]
      omega
    rw [show l.getLastD 0 = x by rfl, hdist]
    apply five_factors_of_2310_dvd
    · dsimp [t]
      omega
    · exact dvd_mul_right 2310 t

theorem a_step_mem (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) ∈ admissible (pre n) := by
  rw [a_step n hn]
  exact Nat.sInf_mem (admissible_nonempty _)

theorem a_step_le (n : ℕ) (hn : 1 ≤ n) {k : ℕ}
    (hk : k ∈ admissible (pre n)) : a (n + 1) ≤ k := by
  rw [a_step n hn]
  exact Nat.sInf_le hk

theorem pre_as_values (n : ℕ) :
    pre n = (List.range n).map fun i => a (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · rfl
      · rw [pre_step n hn, List.range_succ, List.map_append, ← ih]
        simp only [List.map_cons, List.map_nil]
        rw [a_step n hn]

theorem mem_pre_iff (n k : ℕ) :
    k ∈ pre n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  rw [pre_as_values, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, hin, rfl⟩
    refine ⟨i - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1
    omega

theorem a_positive (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases hfirst : n = 1
  · subst n
    exact le_of_eq a_first.symm
  · let r := n - 1
    have hr : 1 ≤ r := by
      dsimp [r]
      omega
    have hn_eq : n = r + 1 := by
      dsimp [r]
      omega
    rw [hn_eq]
    exact (admissible_iff.mp (a_step_mem r hr)).1

theorem values_ne_of_lt (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  intro heq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnew := (admissible_iff.mp (a_step_mem r (by omega))).2.1
  apply hnew
  rw [← heq]
  exact (mem_pre_iff r (a i)).mpr ⟨i, hi, by omega, rfl⟩

theorem values_injective (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (values_ne_of_lt i j hi h hij).elim
  · exact h
  · exact (values_ne_of_lt j i hj h hij.symm).elim

theorem preceding_values_fit (m : ℕ)
    (hprev : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k) :
    ∃ T, 1 ≤ T ∧ ∀ k, 1 ≤ k → k < m → k ∈ pre T := by
  induction m with
  | zero =>
      exact ⟨1, by omega, by omega⟩
  | succ m ih =>
      rcases m.eq_zero_or_pos with rfl | hm
      · exact ⟨1, by omega, by omega⟩
      · have hprev' : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k :=
          fun k hk hkm => hprev k hk (by omega)
        obtain ⟨T, hT, hcover⟩ := ih hprev'
        obtain ⟨j, hj, haj⟩ := hprev m hm (by omega)
        refine ⟨max T j, le_trans hT (le_max_left _ _), ?_⟩
        intro k hk hkm
        rw [mem_pre_iff]
        rcases lt_or_eq_of_le (by omega : k ≤ m) with hlt | rfl
        · obtain ⟨i, hi, hiT, hai⟩ := (mem_pre_iff T k).mp (hcover k hk hlt)
          exact ⟨i, hi, le_trans hiT (le_max_left _ _), hai⟩
        · exact ⟨j, hj, le_max_right _ _, haj⟩

theorem no_missing_value (m : ℕ) (hm : 1 ≤ m)
    (hmiss : ∀ n, 1 ≤ n → a n ≠ m)
    (hprev : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k) : False := by
  obtain ⟨T, hT, hcover⟩ := preceding_values_fit m hprev
  have hforbid : ∀ n, T ≤ n → ¬ 2310 ∣ Nat.dist (a n) m := by
    intro n hn hd
    have hmnot : m ∉ pre n := by
      intro hmem
      obtain ⟨i, hi, _, hai⟩ := (mem_pre_iff n m).mp hmem
      exact hmiss i hi hai
    have hdist_ne : Nat.dist (a n) m ≠ 0 := by
      intro hzero
      exact hmiss n (by omega) (Nat.eq_of_dist_eq_zero hzero)
    have hm_ad : m ∈ admissible (pre n) := by
      rw [admissible_iff]
      refine ⟨hm, hmnot, ?_⟩
      rw [show (pre n).getLastD 0 = a n by rfl]
      exact five_factors_of_2310_dvd hdist_ne hd
    have hnext_le : a (n + 1) ≤ m := a_step_le n (by omega) hm_ad
    have hnext := admissible_iff.mp (a_step_mem n (by omega))
    rcases lt_or_ge (a (n + 1)) m with hlt | hge
    · apply hnext.2.1
      obtain ⟨i, hi, hiT, hai⟩ :=
        (mem_pre_iff T (a (n + 1))).mp (hcover _ hnext.1 hlt)
      exact (mem_pre_iff n _).mpr ⟨i, hi, le_trans hiT hn, hai⟩
    · exact hmiss (n + 1) (by omega) (by omega)
  let B := (pre T).sum
  let L := 2310 * 2800733
  let K := L * (B + 2)
  have hcop : Nat.Coprime 2310 2800733 := by norm_num
  have hnext_bound : ∀ n, T ≤ n → a (n + 1) ≤ K := by
    intro n hn
    let x := a n
    let crt := Nat.chineseRemainder hcop m x
    let z0 := (crt : ℕ)
    have hz0 : z0 < L := by
      dsimp [z0, crt, L]
      exact Nat.chineseRemainder_lt_mul hcop _ _ (by norm_num) (by norm_num)
    have hz0q : z0 ≡ m [MOD 2310] := by
      exact crt.property.1
    have hz0p : z0 ≡ x [MOD 2800733] := by
      exact crt.property.2
    let z := z0 + L * (B + 1)
    have hzB : B < z := by
      dsimp [z, L]
      omega
    have hzK : z ≤ K := by
      dsimp [z, K, L] at *
      omega
    have hzq : z ≡ m [MOD 2310] := by
      have hs : L * (B + 1) ≡ 0 [MOD 2310] :=
        Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_mul_right 2310 2800733) _)
      have hzz0 : z ≡ z0 [MOD 2310] := by
        dsimp [z]
        simpa using hs.add_left z0
      exact hzz0.trans hz0q
    have hzp : z ≡ x [MOD 2800733] := by
      have hs : L * (B + 1) ≡ 0 [MOD 2800733] := by
        apply Nat.modEq_zero_iff_dvd.mpr
        dsimp [L]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2800733 2310) _
      have hzz0 : z ≡ z0 [MOD 2800733] := by
        dsimp [z]
        simpa using hs.add_left z0
      exact hzz0.trans hz0p
    have hqdist : 2310 ∣ Nat.dist z m :=
      (modEq_iff_dvd_dist 2310 z m).mp hzq
    have hpdist : 2800733 ∣ Nat.dist x z := by
      have h := (modEq_iff_dvd_dist 2800733 z x).mp hzp
      simpa [Nat.dist_comm] using h
    have hznot : z ∉ pre n := by
      intro hzmem
      obtain ⟨i, hi, hin, hai⟩ := (mem_pre_iff n z).mp hzmem
      rcases le_total i T with hiT | hTi
      · have hi_mem : a i ∈ pre T := (mem_pre_iff T _).mpr ⟨i, hi, hiT, rfl⟩
        have hle := mem_le_sum hi_mem
        dsimp [B] at hzB hle
        omega
      · exact hforbid i hTi (by simpa [hai] using hqdist)
    have hxmem : x ∈ pre n := by
      dsimp [x]
      exact (mem_pre_iff n _).mpr ⟨n, by omega, le_rfl, rfl⟩
    have hdist_ne : Nat.dist x z ≠ 0 := by
      intro hzero
      have hxz : x = z := Nat.eq_of_dist_eq_zero hzero
      apply hznot
      rwa [← hxz]
    have hz_ad : z ∈ admissible (pre n) := by
      rw [admissible_iff]
      refine ⟨by omega, hznot, ?_⟩
      rw [show (pre n).getLastD 0 = a n by rfl]
      apply five_factors_of_2800733_dvd
      · simpa [x] using hdist_ne
      · simpa [x] using hpdist
    exact le_trans (a_step_le n (by omega) hz_ad) hzK
  have hall_bound : ∀ n, 1 ≤ n → a n ≤ K := by
    intro n hn
    rcases lt_or_ge n (T + 1) with hnT | hTn
    · have hnmem : a n ∈ pre T := (mem_pre_iff T _).mpr ⟨n, hn, by omega, rfl⟩
      have hle := mem_le_sum hnmem
      dsimp [B, K, L] at hle ⊢
      omega
    · have h := hnext_bound (n - 1) (by omega)
      simpa [Nat.sub_add_cancel hn] using h
  have hmaps : Set.MapsTo a (Finset.Icc 1 (K + 1) : Set ℕ)
      (Finset.Icc 1 K : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨a_positive n hn.1, hall_bound n hn.1⟩
  have hinj : Set.InjOn a (Finset.Icc 1 (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact values_injective i j hi.1 hj.1 hij
  have hcard := Finset.card_le_card_of_injOn a hmaps hinj
  rw [Nat.card_Icc, Nat.card_Icc] at hcard
  omega

theorem all_values (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_contra h
      push Not at h
      exact no_missing_value m hm h
        (fun k hk hkm => ih k hkm hk)

end OMA.A288798Proof


open Filter
open scoped BigOperators Topology

namespace OMA.GreedyPrimeFactors

private noncomputable def primeReciprocal (p : ℕ) : ℝ :=
  Set.indicator {p | Nat.Prime p} (fun p : ℕ => (1 : ℝ) / p) p

private theorem primeInterval (L : ℕ) (K : ℝ) :
    ∃ U : ℕ, L ≤ U ∧ K ≤ ∑ p ∈ (Finset.Ico L U).filter Nat.Prime, (1 : ℝ) / p := by
  have hdiv : Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, primeReciprocal p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ =>
      Set.indicator_nonneg (fun _ _ => by positivity) _).mp not_summable_one_div_on_primes
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.1 hdiv) (K + ∑ p ∈ Finset.range L, primeReciprocal p))
  let U := max N L
  have hLU : L ≤ U := le_max_right _ _
  have h := hN U (le_max_left _ _)
  have hadd := Finset.sum_range_add_sum_Ico primeReciprocal hLU
  refine ⟨U, hLU, ?_⟩
  rw [← hadd] at h
  rw [Finset.sum_filter]
  have heq : (∑ p ∈ Finset.Ico L U, primeReciprocal p) =
      ∑ p ∈ Finset.Ico L U, (if Nat.Prime p then (1 : ℝ) / p else 0) := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p <;> simp [primeReciprocal, hp]
  rw [← heq]
  linarith

private theorem totientRatio (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (M : ℕ) (hM : M = ∏ p ∈ s, p) :
    (M.totient : ℝ) / M ≤ Real.exp (- ∑ p ∈ s, (1 : ℝ) / p) := by
  have hMpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos fun p hp => (hs p hp).pos
  have hfac : M.primeFactors = s := by
    rw [hM]
    exact Nat.primeFactors_prod hs
  have htot := Nat.totient_mul_prod_primeFactors M
  rw [hfac, ← hM] at htot
  have htot' : M.totient = ∏ p ∈ s, (p - 1) := by
    exact mul_left_cancel₀ (Nat.ne_of_gt hMpos) (by simpa [mul_comm] using htot)
  have hr (p : ℕ) (hp : p ∈ s) : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
  calc
    (M.totient : ℝ) / M = ∏ p ∈ s, (1 - (1 : ℝ) / p) := by
      rw [htot', hM, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (hs p hp).one_lt.le, Nat.cast_one]
      field_simp [(hr p hp).ne']
    _ ≤ ∏ p ∈ s, Real.exp (-((1 : ℝ) / p)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
        exact sub_nonneg.mpr ((div_le_iff₀ (hr p hp)).mpr (by simpa using hp'))
      · intro p _
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((1 : ℝ) / p))
    _ = Real.exp (- ∑ p ∈ s, (1 : ℝ) / p) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]

private theorem rareBlock (L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℕ, L ≤ U ∧
      let M := ∏ p ∈ (Finset.Ico L U).filter Nat.Prime, p
      0 < M ∧ (M.totient : ℝ) / M ≤ ε := by
  obtain ⟨U, hLU, hsum⟩ := primeInterval L (-Real.log ε)
  let s := (Finset.Ico L U).filter Nat.Prime
  let M := ∏ p ∈ s, p
  have hp (p : ℕ) (h : p ∈ s) : Nat.Prime p := (Finset.mem_filter.mp h).2
  refine ⟨U, hLU, Finset.prod_pos (fun p h => (hp p h).pos), ?_⟩
  calc
    (M.totient : ℝ) / M ≤ Real.exp (- ∑ p ∈ s, (1 : ℝ) / p) := totientRatio s hp M rfl
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

private theorem coprimeCount (M N : ℕ) (hM : 0 < M) :
    (((Finset.range (N + 1)).filter (fun t => M.Coprime t)).card : ℝ) ≤
      ((M.totient : ℝ) / M) * N + M.totient := by
  have hcard : ((Finset.range (N + 1)).filter (fun t => M.Coprime t)).card ≤
      (N / M + 1) * M.totient := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_range (N / M + 1), ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (t / M, t % M))
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htN, htM⟩
      rw [Finset.mem_range] at htN
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
      · change Nat.gcd M (t % M) = 1
        change Nat.gcd M t = 1 at htM
        rw [Nat.gcd_rec M t, Nat.gcd_comm (t % M) M] at htM
        exact htM
    · intro a ha b hb hab
      have hdiv := congrArg Prod.fst hab
      have hmod := congrArg Prod.snd hab
      change a / M = b / M at hdiv
      change a % M = b % M at hmod
      calc
        a = a % M + M * (a / M) := (Nat.mod_add_div _ _).symm
        _ = b % M + M * (b / M) := by rw [hdiv, hmod]
        _ = b := Nat.mod_add_div _ _
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  calc
    _ ≤ (((N / M + 1) * M.totient : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ((M.totient : ℝ) / M) * N + M.totient := by
      push_cast
      calc
        _ ≤ ((N : ℝ) / M + 1) * M.totient :=
          mul_le_mul_of_nonneg_right (add_le_add_left hdiv 1) (by positivity)
        _ = _ := by ring

private def tailFactors (L t : ℕ) : Finset ℕ :=
  t.primeFactors.filter (L ≤ ·)

private theorem dropFactor {L U t : ℕ} (hLU : L ≤ U) (ht : t ≠ 0)
    (h : ¬ (∏ p ∈ (Finset.Ico L U).filter Nat.Prime, p).Coprime t) :
    (tailFactors U t).card < (tailFactors L t).card := by
  rw [Nat.coprime_prod_left_iff] at h
  push Not at h
  obtain ⟨p, hp, hpt⟩ := h
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hLp, hpU⟩ := Finset.mem_Ico.mp hpI
  have hpd : p ∣ t := Classical.not_not.mp (mt hpP.coprime_iff_not_dvd.mpr hpt)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hqf, hUq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqf, hLU.trans hUq⟩
  · intro heq
    have hmem : p ∈ tailFactors L t := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpP, hpd, ht⟩, hLp⟩
    rw [← heq] at hmem
    exact (not_le_of_gt hpU) (Finset.mem_filter.mp hmem).2

private theorem tailCount (k L : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun t => (tailFactors L t).card < k)).card : ℝ) ≤
        ε * N + C := by
  induction k generalizing L ε with
  | zero =>
    refine ⟨0, fun N => ?_⟩
    simpa using mul_nonneg hε.le (Nat.cast_nonneg N)
  | succ k ih =>
    obtain ⟨U, hLU, hM, hratio⟩ := rareBlock L (ε / 2) (by positivity)
    let M := ∏ p ∈ (Finset.Ico L U).filter Nat.Prime, p
    obtain ⟨C, hC⟩ := ih U (ε / 2) (by positivity)
    refine ⟨M.totient + C, fun N => ?_⟩
    let s := (Finset.Icc 1 N).filter (fun t => (tailFactors L t).card < k + 1)
    let v := (Finset.Icc 1 N).filter (fun t => (tailFactors U t).card < k)
    let u := (Finset.range (N + 1)).filter (fun t => M.Coprime t)
    have hcover : s ⊆ u ∪ v := by
      intro t ht
      obtain ⟨hI, hsmall⟩ := Finset.mem_filter.mp ht
      have htI := Finset.mem_Icc.mp hI
      by_cases hcop : M.Coprime t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hcop⟩)
      · have hdrop := dropFactor hLU (by omega : t ≠ 0) hcop
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, by omega⟩)
    have hu := coprimeCount M N hM
    have huc : (u.card : ℝ) ≤ ε / 2 * N + M.totient :=
      hu.trans (add_le_add_left (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg N)) _)
    have huv : s.card ≤ u.card + v.card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    change (s.card : ℝ) ≤ _
    calc
      _ ≤ (u.card : ℝ) + v.card := by exact_mod_cast huv
      _ ≤ (ε / 2 * N + M.totient) + (ε / 2 * N + C) := add_le_add huc (hC N)
      _ = _ := by push_cast; ring

def badValues (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun t => t.primeFactors.card < 5)

theorem badValues_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ N : ℕ, ((badValues N).card : ℝ) ≤ ε * N + C := by
  simpa [badValues, tailFactors] using tailCount 5 0 ε hε

end OMA.GreedyPrimeFactors

open Filter
open scoped Topology

namespace OMA.GreedyPrimeFactors

/-- The properties of the sum and distance needed for the same counting argument. -/
structure PairRule where
  value : ℕ → ℕ → ℕ
  side : ℕ → ℕ → Bool
  symm : ∀ x y, value x y = value y x
  bound : ∀ x y, value x y ≤ x + y
  positive : ∀ {x y}, x ≠ y → 0 < value x y
  encode_injective : ∀ x, Function.Injective (fun y => (value x y, side x y))

def distanceRule : PairRule where
  value := Nat.dist
  side := fun x y => decide (x ≤ y)
  symm := Nat.dist_comm
  bound := by
    intro x y
    unfold Nat.dist
    omega
  positive := by
    intro x y h
    exact Nat.pos_of_ne_zero (fun hz => h (Nat.eq_of_dist_eq_zero hz))
  encode_injective := by
    intro x y z h
    have he := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    change Nat.dist x y = Nat.dist x z at he
    change decide (x ≤ y) = decide (x ≤ z) at hs
    by_cases hy : x ≤ y
    · have hz : x ≤ z := by simpa [hy, eq_comm] using hs
      rw [Nat.dist_eq_sub_of_le hy, Nat.dist_eq_sub_of_le hz] at he
      omega
    · have hz : ¬ x ≤ z := by simpa [hy, eq_comm] using hs
      rw [Nat.dist_eq_sub_of_le_right (by omega : y ≤ x),
        Nat.dist_eq_sub_of_le_right (by omega : z ≤ x)] at he
      omega

/-- Greediness on the positive, one-based indices. -/
structure Greedy (r : PairRule) (a : ℕ → ℕ) : Prop where
  first : a 1 = 1
  positive : ∀ {n}, 1 ≤ n → 1 ≤ a n
  injective : ∀ {i j}, 1 ≤ i → 1 ≤ j → a i = a j → i = j
  minimal : ∀ {n y}, 1 ≤ n → 1 ≤ y → (∀ i, 1 ≤ i → i ≤ n → a i ≠ y) →
    5 ≤ (r.value (a n) y).primeFactors.card → a (n + 1) ≤ y

private def failed (r : PairRule) (x M : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun y => r.value x y ∈ badValues M)

private theorem failed_card (r : PairRule) (x M : ℕ) (s : Finset ℕ) :
    (failed r x M s).card ≤ 2 * (badValues M).card := by
  classical
  have h := Finset.card_le_card_of_injOn (fun y => (r.value x y, r.side x y))
    (s := failed r x M s) (t := (badValues M) ×ˢ (Finset.univ : Finset Bool))
    (fun y hy => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩)
    (r.encode_injective x).injOn
  simpa [Finset.card_product, mul_comm] using h

private theorem upperError {r : PairRule} {a : ℕ → ℕ} (g : Greedy r a) (n : ℕ)
    (hn : 1 ≤ n) (M : ℕ) (hM : a n + a (n + 1) ≤ M) :
    a (n + 1) ≤ n + 1 + 2 * (badValues M).card := by
  let m := a (n + 1)
  let s := Finset.Icc 1 (m - 1)
  let used := (Finset.Icc 1 n).image a
  let bad := failed r (a n) M s
  have hcover : s ⊆ used ∪ bad := by
    intro y hy
    by_cases hu : y ∈ used
    · exact Finset.mem_union_left _ hu
    · have hunused : ∀ i, 1 ≤ i → i ≤ n → a i ≠ y := by
        intro i hi hin hieq
        exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hin⟩, hieq⟩)
      have hyI := Finset.mem_Icc.mp hy
      have hsmall : (r.value (a n) y).primeFactors.card < 5 := by
        by_contra! h
        have hmin : m ≤ y := g.minimal hn hyI.1 hunused h
        omega
      have hpos := r.positive (hunused n hn le_rfl)
      have hub := r.bound (a n) y
      have hval : r.value (a n) y ∈ badValues M :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hsmall⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hval⟩)
  have hused : used.card ≤ n := by
    simpa [used, Nat.card_Icc] using (Finset.card_image_le (s := Finset.Icc 1 n) (f := a))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le used bad)
  have hb : bad.card ≤ 2 * (badValues M).card := failed_card r (a n) M s
  have hsc : s.card = m - 1 := by simp [s, Nat.card_Icc]
  change m ≤ _
  omega

private theorem lowerError {r : PairRule} {a : ℕ → ℕ} (g : Greedy r a) (n M : ℕ)
    (hM : ∀ i, 1 ≤ i → i ≤ n → a i + a (n + 1) ≤ M) :
    n + 1 ≤ a (n + 1) + 2 * (badValues M).card := by
  let m := a (n + 1)
  let earlier := Finset.Icc 1 n
  let smaller := earlier.filter (fun i => a i < m)
  let larger := earlier.filter (fun i => m < a i)
  let bad := failed r m M (earlier.image a)
  have hm : 1 ≤ m := g.positive (by omega)
  have hcover : earlier ⊆ smaller ∪ larger := by
    intro i hiI
    have hiN := Finset.mem_Icc.mp hiI
    rcases lt_trichotomy (a i) m with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, h⟩)
    · have := g.injective hiN.1 (by omega : 1 ≤ n + 1) h
      omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, h⟩)
  have hlo : smaller.card ≤ m - 1 := by
    have h := Finset.card_le_card_of_injOn a (s := smaller) (t := Finset.Icc 1 (m - 1))
      (by
        intro i hi
        obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Icc.mpr ⟨g.positive (Finset.mem_Icc.mp hiI).1, by omega⟩)
      (by
        intro i hi j hj h
        exact g.injective (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 h)
    simpa [Nat.card_Icc] using h
  have hhi : larger.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn (fun i => a (i - 1))
    · intro i hi
      obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
      have hiN := Finset.mem_Icc.mp hiI
      have hi1 : 1 < i := by
        by_contra! h
        have : i = 1 := by omega
        subst i
        rw [g.first] at hlt
        omega
      have hpred : 1 ≤ i - 1 := by omega
      have hunused : ∀ j, 1 ≤ j → j ≤ i - 1 → a j ≠ m := by
        intro j hj hj' he
        have := g.injective hj (by omega : 1 ≤ n + 1) he
        omega
      have hsmall : (r.value (a (i - 1)) m).primeFactors.card < 5 := by
        by_contra! h
        have hmin := g.minimal hpred hm hunused h
        exact (not_le_of_gt hlt) (by simpa [show i - 1 + 1 = i by omega] using hmin)
      have hpos := r.positive (hunused (i - 1) hpred le_rfl)
      have hval := (r.bound (a (i - 1)) m).trans (hM _ hpred (by omega))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨i - 1, Finset.mem_Icc.mpr ⟨hpred, by omega⟩, rfl⟩, ?_⟩
      change r.value m (a (i - 1)) ∈ badValues M
      rw [r.symm m]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hval⟩, hsmall⟩
    · intro i hi j hj he
      have hiN := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      have hjN := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hne (k : ℕ) (hk : k ∈ larger) : k ≠ 1 := by
        rintro rfl
        have hlt := (Finset.mem_filter.mp hk).2
        rw [g.first] at hlt
        omega
      have he' := g.injective (by have := hne i hi; omega : 1 ≤ i - 1)
        (by have := hne j hj; omega : 1 ≤ j - 1) he
      omega
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le smaller larger)
  have hb : bad.card ≤ 2 * (badValues M).card := failed_card r m M (earlier.image a)
  have hp : earlier.card = n := by simp [earlier, Nat.card_Icc]
  change n + 1 ≤ m + _
  omega

private theorem linearBound {r : PairRule} {a : ℕ → ℕ} (g : Greedy r a) :
    ∃ D : ℕ, ∀ n, 1 ≤ n → a n ≤ 2 * n + D := by
  obtain ⟨C, hC⟩ := badValues_bound (1 / 8) (by norm_num)
  refine ⟨4 * C, ?_⟩
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases h : n = 0
    · subst n
      rw [g.first]
      omega
    · have hprev : (a n : ℝ) ≤ 2 * n + 4 * C := by exact_mod_cast ih (by omega)
      have hcount := hC (a n + a (n + 1))
      have hupper : (a (n + 1) : ℝ) ≤ (n : ℝ) + 1 +
          2 * (badValues (a n + a (n + 1))).card := by
        exact_mod_cast upperError g n (by omega) _ le_rfl
      push_cast at hcount
      have hb : (a (n + 1) : ℝ) ≤ 2 * (n + 1) + 4 * C := by linarith
      exact_mod_cast hb

theorem tendsto_ratio {r : PairRule} {a : ℕ → ℕ} (g : Greedy r a) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := linearBound g
  obtain ⟨C, hC⟩ := badValues_bound (ε / 16) (by positivity)
  let K : ℝ := ε * D / 4 + 2 * C
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * K / ε)
  refine ⟨max 2 T, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hTn : (T : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 T).trans hn
  have hK : 2 * K < ε * n := by
    have h := (div_lt_iff₀ hε).mp (hT.trans_le hTn)
    simpa [mul_comm] using h
  let M := 4 * n + 2 * D
  have hM (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : a i + a n ≤ M := by
    have h₁ := hD i hi
    have h₂ := hD n (by omega)
    dsimp [M]
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hu : (a (k + 1) : ℝ) ≤ (k : ℝ) + 1 + 2 * (badValues M).card := by
    exact_mod_cast upperError g k (by omega) M (hM k (by omega) (by omega))
  have hl : (k : ℝ) + 1 ≤ (a (k + 1) : ℝ) + 2 * (badValues M).card := by
    exact_mod_cast lowerError g k M (fun i hi hik => hM i hi (by omega))
  have hb : 2 * ((badValues M).card : ℝ) ≤ ε * (k + 1) / 2 + K := by
    have hc := hC M
    dsimp [M] at hc
    push_cast at hc
    dsimp [K]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have he : (1 - ε) * (↑k + 1) < (a (k + 1) : ℝ) := by
      push_cast at hK
      nlinarith
    have h := (lt_div_iff₀ hnR).mpr (by exact_mod_cast he)
    linarith
  · have he : (a (k + 1) : ℝ) < (1 + ε) * (↑k + 1) := by
      push_cast at hK
      nlinarith
    have h := (div_lt_iff₀ hnR).mpr (by exact_mod_cast he)
    linarith

end OMA.GreedyPrimeFactors

namespace OMA.A288798Proof

open OMA.S_oeis_a288798 OMA.GreedyPrimeFactors

private theorem greedy : Greedy distanceRule a where
  first := a_first
  positive := fun hn => a_positive _ hn
  injective := fun hi hj he => values_injective _ _ hi hj he
  minimal := by
    intro n y hn hy hfresh hgood
    apply a_step_le n hn
    apply admissible_iff.mpr
    refine ⟨hy, ?_, hgood⟩
    intro hmem
    obtain ⟨i, hi, hin, he⟩ := (mem_pre_iff n y).mp hmem
    exact hfresh i hi hin he

end OMA.A288798Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a288798.main := by
  exact ⟨OMA.A288798Proof.a_positive,
    OMA.A288798Proof.values_injective,
    OMA.A288798Proof.all_values,
    OMA.GreedyPrimeFactors.tendsto_ratio OMA.A288798Proof.greedy⟩
