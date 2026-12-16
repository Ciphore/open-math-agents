import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1

/-! Complete verified core for Double-Exact Gap-Aware Envelope + V9 Truncated Search Engine. -/

namespace OMA.SumDistinct9Fast

open Finset

structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem qe {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem qj (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem zh {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [zh h, zh h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem sumDistinct_subset {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

theorem zg {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem zV {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def qG (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && qG p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem qF {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : qG p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ qG p a n = true := by
      simpa only [qG,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := zV rowsChecked n.isLt
  exact of_decide_eq_true (zV (zV (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [qe ha, qe ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := qj A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := qj A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem zS (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

theorem zQ (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  unfold bell
  apply zQ; intro j; dsimp only; split_ifs
  · exact zQ _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def qH (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand n j ≤ i ∧ expand n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem bellExact_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    qH n m b f ≤ qH n m b g := by
  unfold qH
  apply zQ; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def bellGap (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let dlo := expand 8 i - i
    let elo := max (i - j - g) (expand 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if expand 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      minFrom (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellGap_mono (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    bellGap g m b f ≤ bellGap g m b g' := by
  unfold bellGap
  apply zQ; intro j; dsimp only; split_ifs
  · exact zQ _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def zW (m N : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 j ≤ i ∧ expand 8 i - i + (i - j) ≤ N then
      (expand 8 i - i) + (expand 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellExactMax8_sound {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : zW m N ≤ M := by
  obtain ⟨t, ht⟩ := zg h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := qj U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, qe hNU]
  have hgiN : i ≤ rank U (t + N) := qj U (by omega)
  have hgN0 : expand 8 i ≤ rank U (t + N) := by simpa [hUcard] using growth U N hUleN (by omega) t
  have hgN1 : expand 8 j ≤ i := by
    have h1 := growth U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : rank A (t + N) ≤ m + N := by rw [← ht]; exact window h t N
  rw [← hUeq, qe hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change rank U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ rank U (t + M) := qj U (by omega)
  have hgjM : j ≤ rank U (t - N + M) := qj U (by omega)
  have hgM0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hM (by omega) t
  have hgM1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hM (by omega) (t - N)
  have hwinM : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, qe hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinM
  unfold zW
  refine (zS _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def qx (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => bell (r + k) m b (qx r k)

theorem za (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t + b) :
    qx r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, qx] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := qj B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t - a)
    let d := rank U (t + M) - i
    have hji : j ≤ i := qj U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := qj U (show t ≤ t + M by omega)
    have g1 := qj U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, qe haU, qe haU] at hwin
    change rank U (t + M) + rank U (t + M - a) ≤ i + j + b at hwin
    change expand (r + P.card) i ≤ rank U (t + M) at h0
    change expand (r + P.card) j ≤ rank U (t + M - a) at h1
    change i ≤ rank U (t + M) at g0
    change i ≤ rank U (t + M - a) at g1
    let L := expand (r + P.card) i - i
    let K := max (i - j) (expand (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change rank U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change rank U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, qe haU, qe haU, card_insert_of_notMem ha]
    change bell (r + P.card) (i + j) b (qx r P.card) + (i + j) ≤ rank U (t + w) + rank U (t + w - a)
    unfold bell
    refine Nat.le_trans (Nat.add_le_add_right (zS _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (zS _ _ _ d hdlo (by omega)) _) ?_
    change qx r P.card i d + i ≤ rank U (t + w) at e0
    change qx r P.card j (b - d) + j ≤ rank U (t + w - a) at e1
    omega

def qq (r m b : ℕ) : ℕ :=
  qH 7 m b (qx r (7 - r))

theorem zZ {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : rank U (t + M) ≤ rank U t + b) :
    qq r (rank U t) b + rank U t ≤ rank U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := rank V t
  let j := rank V (t - M)
  have hji : j ≤ i := qj V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using rank_le V t
  have hgi : i ≤ rank V (t + M) := qj V (by omega)
  have hg0 : expand 7 i ≤ rank V (t + M) := by simpa [hVcard] using growth V M hVle (by omega) t
  have hg1 : expand 7 j ≤ i := by
    have h1 := growth V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, qe hMV, qe hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change rank V (t + M) + i ≤ i + j + b at hwin
  have e0 := za P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change rank V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := za P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change qx r (7 - r) i (b - (i - j)) + i ≤ rank V (t + w) at e0
  change qx r (7 - r) j (i - j) + j ≤ rank V (t + w - M) at e1
  change qH 7 (i + j) b (qx r (7 - r)) + (i + j) ≤ rank V (t + w) + rank V (t + w - M)
  unfold qH
  refine Nat.le_trans (Nat.add_le_add_right (zS _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem gap_bound_on_subset {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    bellGap (N - M) m M (qq r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := zg h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := sumDistinct_subset h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := qj U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, qe hNU]
  have hgi : i ≤ rank U (t + M) := qj U (by omega)
  have hg0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hMle (by omega) t
  have hg1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hMle (by omega) (t - N)
  have hmono : rank U (t - N + M) ≤ i := qj U (by omega)
  have hwinG : i ≤ rank U (t - N + M) + (N - M) := by
    have hw' := window hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, qe hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinA
  let e := rank U (t - N + M) - j
  have hje : j ≤ rank U (t - N + M) := qj U (by omega)
  have helo : max (i - j - (N - M)) (expand 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (expand 8 i - i)) := by dsimp [e]; omega
  have e0 := zZ hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change rank U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := zZ hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change rank U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change qq r i (M - e) + i ≤ rank U (t + w) at e0
  change qq r j e + j ≤ rank U (t + w - N) at e1
  have hwinW : rank A (t + w) ≤ m + w := by rw [← ht]; exact window h t w
  rw [← hUeq, qe hNU] at hwinW
  change rank U (t + w) + rank U (t + w - N) ≤ m + w at hwinW
  have hstep : bellGap (N - M) m M (qq r) ≤ qq r i (M - e) + qq r j e := by
    unfold bellGap
    refine (zS _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact zS _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def ze (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := ze s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := ze s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

def qO (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (rowOK s f) s.2.1

theorem qI (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : qO s f = true := by
  subst hn; exact h

theorem zm {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : qO s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := ze s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := zV h hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := zV row (i := b - lo) (by omega)
    by_cases hz : digit v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def qD (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => lookup (st r (k+1)) m b

theorem certified_le_envelope (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → qO (st r (j+1)) (fun m b => bell (r+j) m b (qD st r j)) = true) →
    ∀ m b, qD st r k m b ≤ qx r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (zm hk m b).trans (bell_mono (r + k) m b hprev)

theorem qd (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → qO (st r (j+1)) (fun m b => bell (r+j) m b (qD st r j)) = true)
    (hexact : qO (st r (8 - r)) (fun m b => qH 7 m b (qD st r (7 - r))) = true)
    (m b : ℕ) :
    lookup (st r (8 - r)) m b ≤ qq r m b := by
  exact (zm hexact m b).trans (bellExact_mono 7 m b (certified_le_envelope st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def F0 : Nat := FZ 1450
def maskPow (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def MASK482 : Nat := maskPow 482
def MASK802 : Nat := maskPow 802
theorem zl : MASK482 = maskPow 482 := rfl
theorem zk : MASK802 = maskPow 802 := rfl
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k2V9 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  pickK (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (fcommon W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def k3V9 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          pickK (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => k2V9 l1 cand2 (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def k4V9 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  pickK (fun q4 k' => k3V9 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (fcommon F q4) 1130) MASK802) k')
    160 (fopts l4 p F) k

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k5V9 (l1 l2 l3 l4 l5 : Nat) := levelK (k4V9 l1 l2 l3 l4) l5
noncomputable def k6V9 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5V9 l1 l2 l3 l4 l5) l6
noncomputable def k7V9 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6V9 l1 l2 l3 l4 l5 l6) l7

theorem zY (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem zT (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem zX {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [zY, ih]; exact hq _

theorem qw {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [zY]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def qW (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem zj : qW 1450 1450 1450 ∅ F0 := by
  intro n _ hn hb
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem qh {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : qW c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    qW c (lo - a) (hi - a) (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem zb {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : qW c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = maskPow w) :
    qW c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (maskPow w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem qs {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem qk {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : qW c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def Ctx (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def St (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    qW 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : St A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      St A N M j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    qk c.1 hPA hF haP haA (by omega)
  have hF' : qW 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := qh hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

theorem zo (l1 cand2 W2 : ℕ) : k2V9 l1 cand2 W2 true = true := by
  unfold k2V9
  exact zX (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem k2V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : qW 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    k2V9 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
  have hF' : qW 160 (160 - a2) (320 - a2) (insert a2 P) (fcommon W2 (2^a2)) :=
    qh hF ha2P (by omega) (by omega) (by omega)
  have hbit : (fcommon W2 (2^a2)).testBit (160 + a1) = true :=
    qk c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    qs ha1bd ha1lt hbit
  unfold k2V9
  refine qw (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem zf (l1 l2 l3 p W3 : ℕ) : k3V9 l1 l2 l3 p W3 true = true := by
  unfold k3V9
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      pickK (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => k2V9 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine zX (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact zo _ _ _

theorem zc {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : qW 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    k3V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : qW 160 160 320 P U3 :=
    zb hF (by omega) (by omega) (by omega) (by omega) (by omega) zl
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    qs ha1bd (by omega) (qk c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    qs (by omega) (by omega) (qk c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    qs (by omega) ha3lt (qk c.1 hPA hU3 ha3P ha3A (by omega))
  unfold k3V9; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := zT m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := zT m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := zT m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine qw (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact zo _ _ _
      · intro k'
        have hU3' : qW 160 (160 - a3) (320 - a3) (insert a3 P) (fcommon U3 (2^a3)) :=
          qh hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          qs ha1bd (by omega) (qk c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          qs (by omega) ha2lt (qk c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := zT mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : qW 320 (320 - a3) (480 - a3) (insert a3 P) (fcommon W3 (2^a3)) :=
              qh hF ha3P (by omega) (by omega) (by omega)
            have hW2 : qW 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (fcommon W3 (2^a3)) 160) MASK482) :=
              zb hW3' (by omega) (by omega) (by omega) (by omega) (by omega) zl
            refine k2V9_complete c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def zR (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem qN (l1 l2 l3 l4 : ℕ) : Mono (k4V9 l1 l2 l3 l4) :=
  fun _ _ => zX (fun _ => zf _ _ _ _ _) _ _

theorem qJ {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    zR A N M 4 (k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := st_step c (by decide) h
  unfold k4V9
  refine qw (fun _ => zf _ _ _ _ _) ?_ _ _ _ (qs h1 h2 hf)
  intro k'
  have hW3 : qW 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
    zb hF (by omega) (by omega) (by omega) (by omega) (by omega) zk
  exact zc c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem zd {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => zX (fun q => hm q (fcommon F q)) _ _

theorem zi {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : zR A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : St A N M j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  qw (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (qs h1 h2 hf)

theorem zU {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : zR A N M j nxt) (hm : Mono nxt) :
    zR A N M (j + 1) (levelK nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c hj h
  exact zi hc hm h1 h2 hf hst k

theorem qE (l1 l2 l3 l4 l5 : ℕ) : Mono (k5V9 l1 l2 l3 l4 l5) := zd (qN _ _ _ _) l5
theorem zn (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6V9 l1 l2 l3 l4 l5 l6) := zd (qE _ _ _ _ _) l6
theorem k7V9_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7V9 l1 l2 l3 l4 l5 l6 l7) := zd (zn _ _ _ _ _ _) l7

theorem qA {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    zR A N M 5 (k5V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  zU c (by decide) (qJ c) (qN _ _ _ _)

theorem k6V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    zR A N M 6 (k6V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  zU c (by decide) (qA c) (qE _ _ _ _ _)

theorem k7V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    zR A N M 7 (k7V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  zU c (by decide) (k6V9_complete c) (zn _ _ _ _ _ _)

theorem st_start_NM {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : qW 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using qh zj (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : qW 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := qh hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- Build Ctx A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem mk_ctx {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ qq r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r)))) :
    Ctx A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := bellGap_mono (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := gap_bound_on_subset h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem slice_refute {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ qq r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem R_range {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : zR A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M j a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (zi hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside k4V9)! -/
theorem R3_range {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi a F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M 3 a (fcommon F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold k4V9
    refine qw (fun _ => zf _ _ _ _ _) ?_ _ _ _ (qs h1 h2 hf)
    intro k'
    have hW3 : qW 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
      zb hF (by omega) (by omega) (by omega) (by omega) (by omega) zk
    exact zc c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem rowOK_lt {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    rowOK s f m = true := by
  unfold rowOK ze
  rw [if_pos hm]; rfl

theorem qM (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    every (rowOK s f) s.1 = true :=
  every_intro fun _ hi => rowOK_lt hi

theorem erase_le_pred {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
  omega

theorem by_max2 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ zW 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (bellExactMax8_sound hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem qC {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem single_M {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem empty_range {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem qB {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : zR A N M j nxt) (hm : Mono nxt) {lo hi F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M j a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R_range hc hm hch h1 h2 hf hst

theorem R3_range_all {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M 3 a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R3_range c hch h1 h2 hf hst

theorem qL {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (fcommon F (Nat.pow 2 k)).testBit (1450 + a) = true →
      St A N M j a (fcommon (fcommon F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      St A N M (j + 1) a (fcommon F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := st_step c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem start_range {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := st_step c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem st_start_NM_hi {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : qW 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using qh zj (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : qW 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := qh hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

theorem slice_refute_hi {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ qq r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM_hi c hNA hMA hhi7 hBle)

theorem start_range_lo {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    qk c.1 hPA hF haP haA (by omega)
  have hF' : qW 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := qh hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.SumDistinct9Fast

namespace OMA.SumDistinct9Fast
open Finset

-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019502)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019503)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019504)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019505)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1208, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019506)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 2, 32, 0x101029a)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (1, 2, 32, 0x101029b)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 304, 0x1010101010101010101010101010101010101010115010000000000000000000000000000000202020202020202020202020202020202020202021502000000000000000000000000000000020202020202020202020202020202020202020202150300000000000000000000000000000000000000000000000000000000000000000000000301030000000000000000000101010101010101010101010101010101010101010101010101011b040000000000020202020202020202020202020202020202020202020202020202020202021f040202020202020202020202020202020202020202020202020202020202020202020202022403)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 304, 0x10101010101010101010101010101010101011301000000000000000000000000000000000202020202020202020202020202020202020202140200000000000000000000000000000002020202020202020202020202020202020202020215030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010104150400000000000000000000000000000000020202020202020202020202020202020202020214050000000000000000000000000000000002020202020202020202020202020202020202031406000000000000000000000000000000000000000000000000000000000000000000000304020600000000000000000000000000000000010101010101010101010101010101010101010414070000000000000000000000000000000202020202020202020202020202020202020202041507000000000000000000000000000202020202020202020202020202020202020202020205170600000000000000000000000000000000000000000000000000000000000000000000000301070000000000000000000101010101010101010101010101010101010101010101010101011b070000000000020202020202020202020202020202020202020202020202020202020202021f060202020202020202020202020202020202020202020202020202020202020202020202022404)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 304, 0x1010101010101010101010b010000000000000000000000000000000000000000000000000202020202020202020202020c020000000000000000000000000000000000000000000000000202020202020202020202020c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010b050000000000000000000000000000000000000000000000000202020202020202020202050c050000000000000000000000000000000000000000000000020202020202020202020202030d0600000000000000000000000000000000000000000000000000000000000000000000000401070000000000000000000000000000000000000000000101010101010101010101010101040f0800000000000000000000000000000000000000020202020202020202020202020202020611080000000000000000000000000000000000000202020202020202020202020202020203061209000000000000000000000000000000000000000000000000000000000000000000000304020a000000000000000000000000000000010101010101010101010101010101010101010406150a000000000000000000000000000000000002020202020202020202020202020202020204130b000000000000000000000000000000000002020202020202020202020202020202020202130b000000000000000000000000000000000000000000000000000000000000000000000609020a000000000000000000000000000000000001010101010101010101010101010101010407130b000000000000000000000000000000000000020202020202020202020202020202020205120c000000000000000000000000000000000002020202020202020202020202020202030303130c000000000000000000000000000000000000000000000000000000000000000000030304030d000000000000000000000000000000000001010101010101010101010101010101010405130d000000000000000000000000000000020202020202020202020202020202020202020506150c000000000000000000000000000000000002020202020202020202020202020202020306130d000000000000000000000000000000000000000000000000000000000000000000030306030d000000000000000000000000000000010101010101010101010101010101010101040406150c000000000000000000000000000202020202020202020202020202020202020204040407170a000000000000000000000000000202020202020202020202020202020202020202020205170b000000000000000000000000000000000000000000000000000000000000000000000003010b0000000000000000000101010101010101010101010101010101010101010101010101011b0a0000000000020202020202020202020202020202020202020202020202020202020202021f080202020202020202020202020202020202020202020202020202020202020202020202022405)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 62, 304, 0x2010300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010305000000000000000000000000000000000000000000000000000000000000000002020202040600000000000000000000000000000000000000000000000000000000000002020202020606060000000000000000000000000000000000000000000000000000000000000000000000040107000000000000000000000000000000000000000000000000000000000101010101010105080800000000000000000000000000000000000000000000000000000002020202020202020509090000000000000000000000000000000000000000000000000000020202020202020202030a0a000000000000000000000000000000000000000000000000000000000000000000000408020a0000000000000000000000000000000000000000000000000101010101010101010104080c0b0000000000000000000000000000000000000000000000000000020202020202020202060a0c000000000000000000000000000000000000000000000000000000020202020202020306090d000000000000000000000000000000000000000000000000000000000000000000030408030d000000000000000000000000000000000000000000000000000000010101010101010406090e000000000000000000000000000000000000000000000000000000020202020202020204090f0000000000000000000000000000000000000000000000000000020202020202020202020a0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101070a10000000000000000000000000000000000000000000000000020202020202020202050b0e0c0f00000000000000000000000000000000000000000000000002020202020202020203090c0c1000000000000000000000000000000000000000000000000000000000000000000004070a031100000000000000000000000000000000000000000000000000000001010101010104050809120000000000000000000000000000000000000000000000000000020202020202020505060a12000000000000000000000000000000000000000000000000000000020202020203030307091300000000000000000000000000000000000000000000000000000000000000000303040704140000000000000000000000000000000000000000000000000000010101010101010405090a1400000000000000000000000000000000000000000000000000000002020202020202020609150000000000000000000000000000000000000000000000000000020202020202020206090a1500000000000000000000000000000000000000000000000000000000000000000407080c041400000000000000000000000000000000000000000000000001010101010101010405080c0c150000000000000000000000000000000000000000000000020202020202020202020505090d1600000000000000000000000000000000000000000002020202020202020202030303070c0f1600000000000000000000000000000000000000000000000000000000000000030304070a05170000000000000000000000000000000000000101010101010101010101010101040407081217000000000000000000000000000000020202020202020202020202020202020205060a0c151600000000000000000000000000000000000002020202020202020202020202020305080a121700000000000000000000000000000000000000000000000000000000000000030306060805170000000000000000000000000000000000000101010101010101010101010104040606061216000000000000000000000000000000020202020202020202020202020202040404070d101514000000000000000000000000000000000000020202020202020202020202020202050b0e1215000000000000000000000000000000000000000000000000000000000000000000000609021600000000000000000000000000000000000000000101010101010101010101010104070a101600000000000000000000000000000000000000000202020202020202020202020202050810170000000000000000000000000000000000000000000202020202020202020202030303060f17000000000000000000000000000000000000000000000000000000000000030303040404061600000000000000000000000000000000000000000101010101010101010101010104040510170000000000000000000000000000000000000000020202020202020202020202020205061017000000000000000000000000000000000000020202020202020202020202020303030607121600000000000000000000000000000000000000000000000000000000030303040404070808140000000000000000000000000000000000000101010101010101010101010104040405081215000000000000000000000000000000000000000202020202020202020202020202040508111500000000000000000000000000000000000002020202020202020202020202020205050812140000000000000000000000000000000000000000000000000000000000000303030606080612000000000000000000000000000101010101010101010101010101010104040406060609170f00000000000000000000000000000202020202020202020202020202020202020404040716100000000000000000000000000002020202020202020202020202020202020202020202051710000000000000000000000000000000000000000000000000000000000000000000000003010f0000000000000000000101010101010101010101010101010101010101010101010101011b0d0000000000020202020202020202020202020202020202020202020202020202020202021f0a0202020202020202020202020202020202020202020202020202020202020202020202022406)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (1, 91, 96, 0xe011c0000000000000000060b021d0000000000000000040b021e0000000000010105090e051e0000000002020205090c061f00000202020203070a0b081f00000000000407080b10051f000000000101010101010625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010140228000000000000000010140229000000000000000c0d11032a000000000006090a0e14052a00000000000407080c11052b000001010405070a0a0e082b02020202050508080b0f0a2b00000202020203030306082f0000000000000000030302320000000101010101010107340000000202020202020207360000000000000000000201390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021c0000000005050508080a061900000000030303030606061a00000000010101010104061c00000000020202020202061e000000000002020202020520000000000000000000000000000000000000010101010424000000000000000202020326000000000000000202020328)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (42, 130, 56, 0x1a1b0248171a1b1f240547101417181f05490c0d111415054b070a0b0f12054d0407090a0e054f0104050708055100000005050253000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111502480f0f12151905470a0a0d0d100549050808080b054b0303060606054d0303030304054f0101010101055100000002020253)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 328, 0x1010101010101010101010101010101010112010000000000000000000000000000000000000000020202020202020202020202020202020202021302000000000000000000000000000000000000000003030303030303030303030303030303030303130300000000000000000000000000000000000000000003030303030303030303030303030303030312040000000000000000000000000000000000000000040404040404040404040404040404040404041304000000000000000000000000000000000000000004040404040404040404040404040404040405130500000000000000000000000000000000000000000003030303030303030303030303030303030512060000000000000000000000000000000000000000000000000000000000000000000000000004060206000000000000000000000000000000000000000101010101010101010101010101010101010105140700000000000000000000000000000000020202020202020202020202020202020202020202020617070000000000000000000000000303030303030303030303030303030303030303030303030306061b060000000000000000030303030303030303030303030303030303030303030303030303030303031f07000000000404040404040404040404040404040404040404040404040404040404040404040404230700000000040404040404040404040404040404040404040404040404040404040404040404040423060303030303030303030303030303030303030303030303030303030303030303030303030303032704)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 328, 0x101010101010101010101010c010000000000000000000000000000000000000000000000000000000202020202020202020202020c020000000000000000000000000000000000000000000000000000000303030303030303030303030c030000000000000000000000000000000000000000000000000000000303030303030303030303030c040000000000000000000000000000000000000000000000000000000404040404040404040404040c050000000000000000000000000000000000000000000000000004040404040404040404040404050e050000000000000000000000000000000000000000000000000303030303030303030303030303060f060000000000000000000000000000000000000000000000000000000000000000000000000000060107000000000000000000000000000000000000000000000101010101010101010101010101010105110800000000000000000000000000000000000000000202020202020202020202020202020202020813080000000000000000000000000000000000000000030303030303030303030303030303030303071309000000000000000000000000000000000000000000000303030303030303030303030303030404110a000000000000000000000000000000000000000000040404040404040404040404040404040509120a000000000000000000000000000000000000000000000404040404040404040404040404050506110b000000000000000000000000000000000000000000000303030303030303030303030305060609110b000000000000000000000000000000000000000000000000000000000000000000040606060a0a060a000000000000000000000000000000000000000001010101010101010101010101010507070707130b000000000000000000000000000000000000000000000202020202020202020202020206070708110c000000000000000000000000000000000000000000030303030303030303030303030306060809120c000000000000000000000000000000000000000000000303030303030303030303030303030709110d000000000000000000000000000000000000000000000404040404040404040404040404040709110d00000000000000000000000000000000000000040404040404040404040404040404040404080a140c000000000000000000000000000000000000000003030303030303030303030303030303030509130d000000000000000000000000000000000000000000000000000000000000000000000000040408030d000000000000000000000000000000000001010101010101010101010101010101010101050509160c0000000000000000000000000002020202020202020202020202020202020202020202060609091a0a0000000000000000000000000303030303030303030303030303030303030303030303030306061b0b0000000000000000030303030303030303030303030303030303030303030303030303030303031f0b000000000404040404040404040404040404040404040404040404040404040404040404040404230a00000000040404040404040404040404040404040404040404040404040404040404040404040423080303030303030303030303030303030303030303030303030303030303030303030303030303032705)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 64, 328, 0x10101010401000000000000000000000000000000000000000000000000000000000000000000000202020202050200000000000000000000000000000000000000000000000000000000000000000003030303030306030000000000000000000000000000000000000000000000000000000000000000030303030303030704000000000000000000000000000000000000000000000000000000000000000404040404040404080500000000000000000000000000000000000000000000000000000000000004040404040404040409060000000000000000000000000000000000000000000000000000000003030303030303030303060b0600000000000000000000000000000000000000000000000000000000000000000000000000000701070000000000000000000000000000000000000000000000000000000101010101010101010101070c080000000000000000000000000000000000000000000000000000000202020202020202020202060c090000000000000000000000000000000000000000000000000000000003030303030303030303030b0a00000000000000000000000000000000000000000000000000000003030303030303030303040a0c0a0000000000000000000000000000000000000000000000000000000404040404040404040405090c0b0000000000000000000000000000000000000000000000000000000404040404040404040405060c0c0000000000000000000000000000000000000000000000000000000000030303030303030306070a0d00000000000000000000000000000000000000000000000000000000000000000000000006070c030d0000000000000000000000000000000000000000000000000000000000010101010101010508090a0e000000000000000000000000000000000000000000000000000000000000020202020202020809090f00000000000000000000000000000000000000000000000000000000000303030303030307090c0a0f0000000000000000000000000000000000000000000000000000000000030303030303040409090a10000000000000000000000000000000000000000000000000000000000004040404040405090a0e0a1000000000000000000000000000000000000000000000000000000004040404040505060a0b0e0f0c0f0000000000000000000000000000000000000000000000000000000303030303050606090b0b0c0c100000000000000000000000000000000000000000000000000000000000000000040606060a0a0d071100000000000000000000000000000000000000000000000000000000010101010105070707070d0b12000000000000000000000000000000000000000000000000000000020202020202060707080c0f0c1200000000000000000000000000000000000000000000000000000003030303030303060608090f0c1300000000000000000000000000000000000000000000000000000003030303030303030307090d0c1400000000000000000000000000000000000000000000000000040404040404040404040407090f0e1400000000000000000000000000000000000000000000000004040404040404040404040404040a0f1500000000000000000000000000000000000000000000030303030303030303030303030303090d11150000000000000000000000000000000000000000000000000000000000000000000000060a0c120414000000000000000000000000000000000000000001010101010101010101010101010105070b11131500000000000000000000000000000000000000000000020202020202020202020202020206060c111600000000000000000000000000000000000000000003030303030303030303030303030303090f121600000000000000000000000000000000000000000000000303030303030303030303040404080c10170000000000000000000000000000000000000000000000000404040404040404040404050509090f17000000000000000000000000000000000000000000000000040404040404040505050506060e120f16000000000000000000000000000000000000000000000000030303030303030505060606070b0f0f17000000000000000000000000000000000000000000000000000000000000040406060707080b0c0917000000000000000000000000000000000000000000000101010101010101050507070808090f121116000000000000000000000000000000000000000202020202020202020206060808090c0f0f1313141400000000000000000000000000000000000000000303030303030303030303060609090c0c10101315000000000000000000000000000000000000000000000303030303030303030303070909090d0d111600000000000000000000000000000000000000000004040404040404040404040404080a0a0a0a12160000000000000000000000000000000000000000000000000404040404040404050505090a0a0b0f17000000000000000000000000000000000000000000000000030303030303030505060609090b0c0f1700000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d0a16000000000000000000000000000000000000000000000000010101010101010505070707070b0d0f17000000000000000000000000000000000000000000000000020202020202020206060707070b0d0f17000000000000000000000000000000000000000000000303030303030303030306060608080b0d1116000000000000000000000000000000000000000303030303030303030303030307070808080c0e141400000000000000000000000000000000000000000404040404040404040404040404070707090d131500000000000000000000000000000000000000000004040404040404040404040404040406080c121500000000000000000000000000000000000000030303030303030303030303030303030307070b141400000000000000000000000000000000000000000000000000000000000000000004040408080c0612000000000000000000000000000101010101010101010101010101010101010105050509090c0c1a0f0000000000000000000000000002020202020202020202020202020202020202020202060609091a100000000000000000000000000303030303030303030303030303030303030303030303030306061b100000000000000000030303030303030303030303030303030303030303030303030303030303031f0f000000000404040404040404040404040404040404040404040404040404040404040404040404230d000000000404040404040404040404040404040404040404040404040404040404040404040404230a0303030303030303030303030303030303030303030303030303030303030303030303030303032706)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (3, 101, 96, 0x1201160000000000000e0f1215041500000000000a0b0e0f1205160000000006090b0b0c1306170000000606060a0a0d13071800000105070707070d120819020202060707080c0f160a1900000003030303030606071e0000000000000303030304230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191c02280000000000000000161c02290000000000000013161a032a0000000000001014161c042a00000000000b0e101117052b000000090b0b0e101418072b06060a0a0b0d1114161c0a2a0005070707070a0c0c0f092d0000020206060707070b083000000003030303030606073300000003030303030303073500000000000400000404053700000000000000000404023900000000000000000003013b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110121000000000b0c0c0c1012061e00000000080b0b0b0d11061f000000070708080a0c10071f00000004040407070707072100000000040404040404062300000000030303030303062500000000000000000000000000000000000001010101042900000000000002020202042b00000000000000030303032d00000000000000030303032f000000000000000000040132)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (55, 150, 56, 0x2b01420023282b3204411d23282b320542171b21262905441515171d220546101213151905480d0d111112054a0b0d0d1111054c00080c0c0e044e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002225272d044b191d202228054c131618181b054e111213131705500e0e0f111205520a0e0e0e0f055409090b0b0b05560006060a0a04580000000007015a)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 272, 0x1010101010101010101010101010e0100000000000000000000000000000000000202020202020202020202020202020f0200000000000000000000000000000000000003030303030303030303030303030e0300000000000000000000000000000000000004040404040404040404040404040e0400000000000000000000000000000000000004040404040404040404040404040e0500000000000000000000000000000000000505050505050505050505050505050f0500000000000000000000000000000000000006060606060606060606060606060e0600000000000000000000000000000000000006060606060606060606060606070e0700000000000000000000000000000000000007070707070707070707070707070e0800000000000000000000000000000000000707070707070707070707070708080f08000000000000000000000000000000000606060606060606060606060606080910090000000000000000000000000000000707070707070707070707070707070709110a000000000000000000000000000000070707070707070707070707070708080a110a0000000000000000000000000000060606060606060606060606060606080909120b0000000000000000000000000404040404040404040404040404040407090a0a140b000000000000000000000000000000000000000000000000000005080a0a0a0a060a00000000000000000001010101010101010101010101010101010106090b0b0b170b00000000000000000002020202020202020202020202020202020202070a0b0b170c00000000000000000000000303030303030303030303030303030303080a0a0c150c000000000000000000000000000404040404040404040404040404040408080b130d000000000000000000000000000404040404040404040404040404040404090c130d00000000000000000000000505050505050505050505050505050505050a0c0c150c0000000000000000000000000006060606060606060606060606060606060a0a130d000000000000000000000000000606060606060606060606060606060606060b130d0000000000000000000000070707070707070707070707070707070707070b0b150c00000000000000000007070707070707070707070707070707070707070a0a0a170a0000000000000000000606060606060606060606060606060606060606060606170b0000000000000000070707070707070707070707070707070707070707070707180b00000000000707070707070707070707070707070707070707070707070707071b0a00000000060606060606060606060606060606060606060606060606060606061c0804040404040404040404040404040404040404040404040404040404040404042005)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 64, 272, 0x101020100000000000000000000000000000000000000000000000000000000000202020302000000000000000000000000000000000000000000000000000000000303030304030000000000000000000000000000000000000000000000000000000404040404050400000000000000000000000000000000000000000000000000000404040404040605000000000000000000000000000000000000000000000000000505050505050507060000000000000000000000000000000000000000000000060606060606060606090600000000000000000000000000000000000000000000060606060606060606070a0700000000000000000000000000000000000000000007070707070707070707080b0800000000000000000000000000000000000000000707070707070707070707080c0900000000000000000000000000000000000000060606060606060606060606090d0a000000000000000000000000000000000007070707070707070707070707090a0f0a000000000000000000000000000000000000000707070707070707070707080b0d0b000000000000000000000000000000000000000006060606060606060606090b0c0c000000000000000000000000000000000000000004040404040404040404090a0c0d0000000000000000000000000000000000000000000000000000000000080b0d030d0000000000000000000000000000000000000000010101010101010101060b0c0c0e0000000000000000000000000000000000000000020202020202020202020a0d0c0f0000000000000000000000000000000000000000030303030303030303080d0e0c0f0000000000000000000000000000000000000000040404040404040404040c0e0c1000000000000000000000000000000000000000040404040404040405050a0e0e0d10000000000000000000000000000000000005050505050505050506060e0f0f0f0f0f000000000000000000000000000000000000000606060606060606070c0f10100d1000000000000000000000000000000000000000000606060606070707080e10100c1100000000000000000000000000000000000000000707070707070808080c0f0f0c1200000000000000000000000000000000000000000707070708080808080d0d120c1200000000000000000000000000000000000000000606060608090909090909110c1300000000000000000000000000000000000000000707070707090a0a0a0a0a0f0c14000000000000000000000000000000000000000007070708080a0a0a0a0b0b130c1400000000000000000000000000000000000000000606060809090b0b0b0b0c110c150000000000000000000000000000000000000004040407090a0a0b0b0c0c0d130d15000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140c1400000000000000000000000000000000000001010106090b0b0b0b0d0d0d12120e1500000000000000000000000000000000000002020202070a0b0b0c0c0d0d0e0e0e1600000000000000000000000000000000000303030303080a0a0c0c0c0c0e0f140f16000000000000000000000000000000000004040404040408080b0d0d0d0d0f100f17000000000000000000000000000000040404040404040404090c0d0d0d0e1014111700000000000000000000000000000005050505050505050a0c0c0c0e0e10131511160000000000000000000000000000000606060606060606060a0a0d0d0d0f0f111117000000000000000000000000000006060606060606060606060b0d0d0e0e101312170000000000000000000000000707070707070707070707070b0b0c0e0f0f1414141600000000000000000007070700000007070707070707070a0a0a0f1010141414171400000000000000000006060000000000000606060606060606060b0e1010101017150000000000000000000700000000000000000707070707070707070c0f11111117160000000000000000000000000000000000070707070707070708080d101111120f16000000000000000000000000000000000000000606060606060808090e1010120d17000000000000000000000000000000000000000404040404070709090e0e11120d1700000000000000000000000000000000000000000000050508080a0a0f1111130a16000000000000000000000000000000000000010101010101060609090b0f0f120e170000000000000000000000000000000000020202020202020207070a0a0b0e110f170000000000000000000000000000000303030303030303030308080a0a0a0f1211160000000000000000000000000000000404040404040404040808080b0b101212111400000000000000000000000000000000000404040404040404040409090c10100f15000000000000000000000000000000000005050505050505050505050a0a0c0e0f15000000000000000000000000000000060606060606060606060606060a0a0a0f1114000000000000000000000000000006060606060606060606060606060b0b0f0f121200000000000000000000000707070707070707070707070707070b0b0b0e0e0e150f00000000000000000000000707070707070707070707070707070707070a0a0a1510000000000000000000000006060606060606060606060606060606060606060615100000000000000000000707070707070707070707070707070707070707070707170f00000000000707070707070707070707070707070707070707070707070707071b0d00000000060606060606060606060606060606060606060606060606060606061c0a04040404040404040404040404040404040404040404040404040404040404042006)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (3, 94, 88, 0x18011a000000000000001116021b000000000000101112031c000000000f0f12131b051c0000000f1010121319061d0000080e1010111315071e08080c0f0f1214151b091e0000080808080d0d1207220000000809090909090625000000000707090a0a052800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f25022a000000191d1f232626062800000016171d1f242406290000121213191d1e20072a1012121317191a1e20092a000010101012121317072e0000000c0c1111111106310000000808080d1011063300000000000009090e033500000000000000090a0237000000000000000008013a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001012021e0000000a0a0e0e0e13061c00000006060a0a0a0a061d000000060606060606061f00000000070707070705210000000000070707070423000000000000060606032500000000000000070702270000000000000007070229)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (47, 134, 56, 0x32340249292f323a40054824252a2c34054a2223242628054c1e1f232426054e191a1b222305500000001c210252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e30024927282a303205481f2324262c054a191d202124054c1818191c1d054e1616161818055000000012170252)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 64, 312, 0x10101010401000000000000000000000000000000000000000000000000000000000000000002020202020502000000000000000000000000000000000000000000000000000000000000000303030303030603000000000000000000000000000000000000000000000000000000000000040404040404040704000000000000000000000000000000000000000000000000000000000005050505050505050805000000000000000000000000000000000000000000000000000000000505050505050505050906000000000000000000000000000000000000000000000000000006060606060606060606060b06000000000000000000000000000000000000000000000000000707070707070707070707070c07000000000000000000000000000000000000000000000000080808080808080808080808080d08000000000000000000000000000000000000000000000008080808080808080808080808090e09000000000000000000000000000000000000000000000000090909090909090909090909090d0a00000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0e0a0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0b0d0b0000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0c0d0c0000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0c0c0d0d0000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0c0d0d0d0d0000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0d0e0d0e0000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0e0d0f00000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0d0d0d0f0e0f000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0e0e0e0c10000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0e0e0f0f0f0c1000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e0f0f0f0f0f0f0e0f0000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0f10101010100d100000000000000000000000000000000000000000000000000d0d0d0d0d0d0e0e10111111110d110000000000000000000000000000000000000000000000000c0c0c0c0c0c0e0f0f111111110d120000000000000000000000000000000000000000000000000a0a0a0a0a0d0f1010121212120d120000000000000000000000000000000000000000000000000b0b0b0b0b0b0e1011111212130d130000000000000000000000000000000000000000000000000b0b0b0b0b0c0c0f11111111130d1400000000000000000000000000000000000000000000000a0a0a0a0a0c0d0d1012121212140e14000000000000000000000000000000000000000000000000080808080b0d0e0e11121213130d15000000000000000000000000000000000000000000000005050505090c0e0f0f11111314140e1500000000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140c140000000000000000000000000000000000000000000101010101070b0e10101010131515151015000000000000000000000000000000000000000000020202020202080c0f101011111415151016000000000000000000000000000000000000000303030303030303090d0f0f1112121414161216000000000000000000000000000000000000040404040404040404040a0d0d1012121212151317000000000000000000000000000000000505050505050505050505050a0a0e1113131313161517000000000000000000000000000505050505050505050505050505050b0f12131314141616181600000000000000000000000000000000060606060606060606060606060c10121214141414151700000000000000000000000000000000000707070707070707070707070d101013151515151417000000000000000000000000000000080808080808080808080808080d0d1114151515151516160000000000000000000000000008080808080808080808080808080e1214141414141414141814000000000000000000000000000000000909090909090909090909090f121215151515151515150000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0f0f13151515151513160000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a1013131414141613160000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b1010121212151317000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f131612170000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1014161613160000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b11141413170000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1111151317000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1215151516000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121414141814000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111151500000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c121415000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121514000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111181200000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1a0f0000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a191000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a10000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1b0f000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1e0d00000008080808080808080808080808080808080808080808080808080808080808080808220a050505050505050505050500050505050505050505050505050505050505050505050505052506)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (4, 98, 96, 0x1701170000000000000000171702180000000000000017181803190000000000161618181905190000000013161717171a061a0000000e13141718181a071b0000050b121416181819081c06060610141417171a1c0a1c0000060607070d141515082000000000070707070808062400000000000808080808052700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729022a00000000000000002426022b0000000000001f1f2127042b000000001e1e20242828062a1d1e1e1f1f25252828280a2800001a1b1b1d1d1f2020082c0000001216191b1b1b1b072f0000000d0d13171a1c1c073100000000000e0e14181b05330000000000000e0e0f140435000000000000000d0d0f0337000000000000000b0b0b033900000000000000000b0c023b00000000000000000a0a023d00000000000000000008013f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c011e00000000000000000019011f00000000000000141416031f00000000001111111117051e000000000c0c0c0c1212061e00000000000d0d0d0d0d052000000000000d0d0d0d0d05220000000000000c0c0c0c0424000000000000000a0a0a0326000000000000000b0b0b032800000000000000000b0b022a)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (50, 140, 56, 0x40014700393d43450446363738404205472f3536373b05492b2c333537054b2526273135054d222326272e054f21212125260551001f2122220453000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004144444404463c3e41414105473339393c3c05493030343636054b2a2b2b3031054d272729292b054f1e222527270551001f1f2528045300000000200155)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (2, 92, 72, 0x1b011c000000001b1c1c031c0000001a1a1c1d041d00001b1b1b1b1d051e1c1c1c1c1c1c1e071e1a1c1c1c1c1d1d0720001a1b1b1d1d1d0623000016191b1c1c052600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029012a00002828282828052800002929292929052900272929292929062a2427272828282a072a24242424262626072c00232323232323062f00001e2121242405320000131a1e1e22053400000000001a1a02360000000000001401380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b011e000015151a1a1a051c00141414141418061c00121212121212061e00000f0f0f0f0f0520000010101010100522000000101010100424000000000f0f0f032600000000000d0d02280000000000000a012a)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (46, 133, 56, 0x4545470348004444444604494041444545054a3e3f414445054c393d3d3f41054e00353a3a3e045000002f363603520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e43450348003b3d3d3f044938383b3c3e054a383838383a054c3336363637054e0032333333045000002b32320352)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (52, 143, 56, 0x4501460000444446034600444445450447414343454605484141414144054a4242424242054c4042434343054e00414143430450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004848484804494646464646054a4747474747054c3f44474747054e404040444405500040404040045200003f3f3f0354000000003d0156)

def stTable : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => st_1_1
  | 1, 2 => st_1_2
  | 1, 3 => st_1_3
  | 1, 4 => st_1_4
  | 1, 5 => st_1_5
  | 1, 6 => st_1_6
  | 1, 7 => st_1_7
  | 2, 1 => st_2_1
  | 2, 2 => st_2_2
  | 2, 3 => st_2_3
  | 2, 4 => st_2_4
  | 2, 5 => st_2_5
  | 2, 6 => st_2_6
  | 3, 1 => st_3_1
  | 3, 2 => st_3_2
  | 3, 3 => st_3_3
  | 3, 4 => st_3_4
  | 3, 5 => st_3_5
  | 4, 1 => st_4_1
  | 4, 2 => st_4_2
  | 4, 3 => st_4_3
  | 4, 4 => st_4_4
  | 5, 1 => st_5_1
  | 5, 2 => st_5_2
  | 5, 3 => st_5_3
  | 6, 1 => st_6_1
  | 6, 2 => st_6_2
  | 7, 1 => st_7_1
  | _, _ => (0, 0, 8, 0)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_1_c0 : Holds (qG (rowOK st_1_1 (fun m b => bell 1 m b (qD stTable 1 0))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_1 : qO (stTable 1 1) (fun m b => bell 1 m b (qD stTable 1 0)) = true := by
  refine qI st_1_1 (fun m b => bell 1 m b (qD stTable 1 0)) 2 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (qD stTable 1 0))) 1 = true := qM st_1_1 (fun m b => bell 1 m b (qD stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (qD stTable 1 0))) 2 = true := qF 2 h0 vst_1_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (qG (rowOK st_1_2 (fun m b => bell 2 m b (qD stTable 1 1))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_2 : qO (stTable 1 2) (fun m b => bell 2 m b (qD stTable 1 1)) = true := by
  refine qI st_1_2 (fun m b => bell 2 m b (qD stTable 1 1)) 2 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (qD stTable 1 1))) 1 = true := qM st_1_2 (fun m b => bell 2 m b (qD stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (qD stTable 1 1))) 2 = true := qF 2 h0 vst_1_2_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (qG (rowOK st_1_3 (fun m b => bell 3 m b (qD stTable 1 2))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_3 : qO (stTable 1 3) (fun m b => bell 3 m b (qD stTable 1 2)) = true := by
  refine qI st_1_3 (fun m b => bell 3 m b (qD stTable 1 2)) 2 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (qD stTable 1 2))) 1 = true := qM st_1_3 (fun m b => bell 3 m b (qD stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (qD stTable 1 2))) 2 = true := qF 2 h0 vst_1_3_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (qG (rowOK st_1_4 (fun m b => bell 4 m b (qD stTable 1 3))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_4 : qO (stTable 1 4) (fun m b => bell 4 m b (qD stTable 1 3)) = true := by
  refine qI st_1_4 (fun m b => bell 4 m b (qD stTable 1 3)) 2 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (qD stTable 1 3))) 1 = true := qM st_1_4 (fun m b => bell 4 m b (qD stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (qD stTable 1 3))) 2 = true := qF 2 h0 vst_1_4_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (qG (rowOK st_1_5 (fun m b => bell 5 m b (qD stTable 1 4))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_5 : qO (stTable 1 5) (fun m b => bell 5 m b (qD stTable 1 4)) = true := by
  refine qI st_1_5 (fun m b => bell 5 m b (qD stTable 1 4)) 2 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (qD stTable 1 4))) 1 = true := qM st_1_5 (fun m b => bell 5 m b (qD stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (qD stTable 1 4))) 2 = true := qF 2 h0 vst_1_5_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (qG (rowOK st_1_6 (fun m b => bell 6 m b (qD stTable 1 5))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_6 : qO (stTable 1 6) (fun m b => bell 6 m b (qD stTable 1 5)) = true := by
  refine qI st_1_6 (fun m b => bell 6 m b (qD stTable 1 5)) 2 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (qD stTable 1 5))) 1 = true := qM st_1_6 (fun m b => bell 6 m b (qD stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (qD stTable 1 5))) 2 = true := qF 2 h0 vst_1_6_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (qG (rowOK st_1_7 (fun m b => qH 7 m b (qD stTable 1 6))) 1 1 = true) := ⟨by decide +kernel⟩
theorem vst_1_7 : qO (stTable 1 7) (fun m b => qH 7 m b (qD stTable 1 6)) = true := by
  refine qI st_1_7 (fun m b => qH 7 m b (qD stTable 1 6)) 2 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => qH 7 m b (qD stTable 1 6))) 1 = true := qM st_1_7 (fun m b => qH 7 m b (qD stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => qH 7 m b (qD stTable 1 6))) 2 = true := qF 2 h0 vst_1_7_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (qG (rowOK st_2_1 (fun m b => bell 2 m b (qD stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_1 : qO (stTable 2 1) (fun m b => bell 2 m b (qD stTable 2 0)) = true := by
  refine qI st_2_1 (fun m b => bell 2 m b (qD stTable 2 0)) 8 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (qD stTable 2 0))) 1 = true := qM st_2_1 (fun m b => bell 2 m b (qD stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (qD stTable 2 0))) 8 = true := qF 8 h0 vst_2_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (qG (rowOK st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c1 : Holds (qG (rowOK st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))) 9 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_2 : qO (stTable 2 2) (fun m b => bell 3 m b (qD stTable 2 1)) = true := by
  refine qI st_2_2 (fun m b => bell 3 m b (qD stTable 2 1)) 16 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))) 1 = true := qM st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))) 9 = true := qF 9 h0 vst_2_2_c0.out rfl
  have h2 : every (rowOK st_2_2 (fun m b => bell 3 m b (qD stTable 2 1))) 16 = true := qF 16 h1 vst_2_2_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (qG (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (qG (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 9 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c2 : Holds (qG (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 20 12 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : qO (stTable 2 3) (fun m b => bell 4 m b (qD stTable 2 2)) = true := by
  refine qI st_2_3 (fun m b => bell 4 m b (qD stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 1 = true := qM st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 9 = true := qF 9 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 20 = true := qF 20 h1 vst_2_3_c1.out rfl
  have h3 : every (rowOK st_2_3 (fun m b => bell 4 m b (qD stTable 2 2))) 32 = true := qF 32 h2 vst_2_3_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (qG (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (qG (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 9 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (qG (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 21 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c3 : Holds (qG (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 34 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c4 : Holds (qG (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 57 5 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : qO (stTable 2 4) (fun m b => bell 5 m b (qD stTable 2 3)) = true := by
  refine qI st_2_4 (fun m b => bell 5 m b (qD stTable 2 3)) 62 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 1 = true := qM st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 9 = true := qF 9 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 21 = true := qF 21 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 34 = true := qF 34 h2 vst_2_4_c2.out rfl
  have h4 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 57 = true := qF 57 h3 vst_2_4_c3.out rfl
  have h5 : every (rowOK st_2_4 (fun m b => bell 5 m b (qD stTable 2 3))) 62 = true := qF 62 h4 vst_2_4_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (qG (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (qG (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (qG (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (qG (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 73 18 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : qO (stTable 2 5) (fun m b => bell 6 m b (qD stTable 2 4)) = true := by
  refine qI st_2_5 (fun m b => bell 6 m b (qD stTable 2 4)) 91 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 1 = true := qM st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 25 = true := qF 25 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 49 = true := qF 49 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 73 = true := qF 73 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (qD stTable 2 4))) 91 = true := qF 91 h3 vst_2_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (qG (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 42 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (qG (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 66 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (qG (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 90 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (qG (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 114 16 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : qO (stTable 2 6) (fun m b => qH 7 m b (qD stTable 2 5)) = true := by
  refine qI st_2_6 (fun m b => qH 7 m b (qD stTable 2 5)) 130 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 42 = true := qM st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 66 = true := qF 66 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 90 = true := qF 90 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 114 = true := qF 114 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => qH 7 m b (qD stTable 2 5))) 130 = true := qF 130 h3 vst_2_6_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (qG (rowOK st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c1 : Holds (qG (rowOK st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))) 6 10 = true) := ⟨by decide +kernel⟩
theorem vst_3_1 : qO (stTable 3 1) (fun m b => bell 3 m b (qD stTable 3 0)) = true := by
  refine qI st_3_1 (fun m b => bell 3 m b (qD stTable 3 0)) 16 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))) 1 = true := qM st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))) 6 = true := qF 6 h0 vst_3_1_c0.out rfl
  have h2 : every (rowOK st_3_1 (fun m b => bell 3 m b (qD stTable 3 0))) 16 = true := qF 16 h1 vst_3_1_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (qG (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (qG (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 6 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c2 : Holds (qG (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 16 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c3 : Holds (qG (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 28 4 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : qO (stTable 3 2) (fun m b => bell 4 m b (qD stTable 3 1)) = true := by
  refine qI st_3_2 (fun m b => bell 4 m b (qD stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 1 = true := qM st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 6 = true := qF 6 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 16 = true := qF 16 h1 vst_3_2_c1.out rfl
  have h3 : every (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 28 = true := qF 28 h2 vst_3_2_c2.out rfl
  have h4 : every (rowOK st_3_2 (fun m b => bell 4 m b (qD stTable 3 1))) 32 = true := qF 32 h3 vst_3_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 6 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 15 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 26 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c4 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 38 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c5 : Holds (qG (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 55 9 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : qO (stTable 3 3) (fun m b => bell 5 m b (qD stTable 3 2)) = true := by
  refine qI st_3_3 (fun m b => bell 5 m b (qD stTable 3 2)) 64 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 1 = true := qM st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 6 = true := qF 6 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 15 = true := qF 15 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 26 = true := qF 26 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 38 = true := qF 38 h3 vst_3_3_c3.out rfl
  have h5 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 55 = true := qF 55 h4 vst_3_3_c4.out rfl
  have h6 : every (rowOK st_3_3 (fun m b => bell 5 m b (qD stTable 3 2))) 64 = true := qF 64 h5 vst_3_3_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (qG (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 3 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (qG (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 27 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (qG (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (qG (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 75 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (qG (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 99 2 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : qO (stTable 3 4) (fun m b => bell 6 m b (qD stTable 3 3)) = true := by
  refine qI st_3_4 (fun m b => bell 6 m b (qD stTable 3 3)) 101 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 3 = true := qM st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 27 = true := qF 27 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 51 = true := qF 51 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 75 = true := qF 75 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 99 = true := qF 99 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (qD stTable 3 3))) 101 = true := qF 101 h4 vst_3_4_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (qG (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 55 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (qG (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 79 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (qG (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 103 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (qG (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 127 23 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : qO (stTable 3 5) (fun m b => qH 7 m b (qD stTable 3 4)) = true := by
  refine qI st_3_5 (fun m b => qH 7 m b (qD stTable 3 4)) 150 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 55 = true := qM st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 79 = true := qF 79 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 103 = true := qF 103 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 127 = true := qF 127 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => qH 7 m b (qD stTable 3 4))) 150 = true := qF 150 h3 vst_3_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (qG (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 1 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (qG (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 8 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c2 : Holds (qG (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 17 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c3 : Holds (qG (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 28 4 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : qO (stTable 4 1) (fun m b => bell 4 m b (qD stTable 4 0)) = true := by
  refine qI st_4_1 (fun m b => bell 4 m b (qD stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 1 = true := qM st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 8 = true := qF 8 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 17 = true := qF 17 h1 vst_4_1_c1.out rfl
  have h3 : every (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 28 = true := qF 28 h2 vst_4_1_c2.out rfl
  have h4 : every (rowOK st_4_1 (fun m b => bell 4 m b (qD stTable 4 0))) 32 = true := qF 32 h3 vst_4_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 1 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 8 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 20 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c3 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 29 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c4 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 43 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c5 : Holds (qG (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 59 5 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : qO (stTable 4 2) (fun m b => bell 5 m b (qD stTable 4 1)) = true := by
  refine qI st_4_2 (fun m b => bell 5 m b (qD stTable 4 1)) 64 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 1 = true := qM st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 8 = true := qF 8 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 20 = true := qF 20 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 29 = true := qF 29 h2 vst_4_2_c2.out rfl
  have h4 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 43 = true := qF 43 h3 vst_4_2_c3.out rfl
  have h5 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 59 = true := qF 59 h4 vst_4_2_c4.out rfl
  have h6 : every (rowOK st_4_2 (fun m b => bell 5 m b (qD stTable 4 1))) 64 = true := qF 64 h5 vst_4_2_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (qG (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 3 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (qG (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 27 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (qG (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (qG (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 75 19 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : qO (stTable 4 3) (fun m b => bell 6 m b (qD stTable 4 2)) = true := by
  refine qI st_4_3 (fun m b => bell 6 m b (qD stTable 4 2)) 94 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 3 = true := qM st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 27 = true := qF 27 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 51 = true := qF 51 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 75 = true := qF 75 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (qD stTable 4 2))) 94 = true := qF 94 h3 vst_4_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (qG (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 47 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (qG (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 71 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (qG (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 95 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (qG (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 119 15 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : qO (stTable 4 4) (fun m b => qH 7 m b (qD stTable 4 3)) = true := by
  refine qI st_4_4 (fun m b => qH 7 m b (qD stTable 4 3)) 134 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 47 = true := qM st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 71 = true := qF 71 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 95 = true := qF 95 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 119 = true := qF 119 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => qH 7 m b (qD stTable 4 3))) 134 = true := qF 134 h3 vst_4_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 1 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 7 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 15 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 24 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c4 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 33 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c5 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 46 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c6 : Holds (qG (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 61 3 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : qO (stTable 5 1) (fun m b => bell 5 m b (qD stTable 5 0)) = true := by
  refine qI st_5_1 (fun m b => bell 5 m b (qD stTable 5 0)) 64 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 1 = true := qM st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 7 = true := qF 7 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 15 = true := qF 15 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 24 = true := qF 24 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 33 = true := qF 33 h3 vst_5_1_c3.out rfl
  have h5 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 46 = true := qF 46 h4 vst_5_1_c4.out rfl
  have h6 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 61 = true := qF 61 h5 vst_5_1_c5.out rfl
  have h7 : every (rowOK st_5_1 (fun m b => bell 5 m b (qD stTable 5 0))) 64 = true := qF 64 h6 vst_5_1_c6.out rfl
  exact h7

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (qG (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 4 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (qG (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (qG (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (qG (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 76 22 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : qO (stTable 5 2) (fun m b => bell 6 m b (qD stTable 5 1)) = true := by
  refine qI st_5_2 (fun m b => bell 6 m b (qD stTable 5 1)) 98 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 4 = true := qM st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 28 = true := qF 28 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 52 = true := qF 52 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 76 = true := qF 76 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (qD stTable 5 1))) 98 = true := qF 98 h3 vst_5_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (qG (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (qG (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 74 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (qG (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 98 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (qG (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 122 18 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : qO (stTable 5 3) (fun m b => qH 7 m b (qD stTable 5 2)) = true := by
  refine qI st_5_3 (fun m b => qH 7 m b (qD stTable 5 2)) 140 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 50 = true := qM st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 74 = true := qF 74 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 98 = true := qF 98 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 122 = true := qF 122 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => qH 7 m b (qD stTable 5 2))) 140 = true := qF 140 h3 vst_5_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (qG (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (qG (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (qG (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (qG (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 74 18 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : qO (stTable 6 1) (fun m b => bell 6 m b (qD stTable 6 0)) = true := by
  refine qI st_6_1 (fun m b => bell 6 m b (qD stTable 6 0)) 92 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 2 = true := qM st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 26 = true := qF 26 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 50 = true := qF 50 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 74 = true := qF 74 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (qD stTable 6 0))) 92 = true := qF 92 h3 vst_6_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (qG (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 46 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (qG (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 70 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (qG (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 94 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (qG (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 118 15 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : qO (stTable 6 2) (fun m b => qH 7 m b (qD stTable 6 1)) = true := by
  refine qI st_6_2 (fun m b => qH 7 m b (qD stTable 6 1)) 133 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 46 = true := qM st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 70 = true := qF 70 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 94 = true := qF 94 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 118 = true := qF 118 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => qH 7 m b (qD stTable 6 1))) 133 = true := qF 133 h3 vst_6_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (qG (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (qG (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 76 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (qG (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 100 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (qG (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 124 19 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : qO (stTable 7 1) (fun m b => qH 7 m b (qD stTable 7 0)) = true := by
  refine qI st_7_1 (fun m b => qH 7 m b (qD stTable 7 0)) 143 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 52 = true := qM st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 76 = true := qF 76 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 100 = true := qF 100 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 124 = true := qF 124 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => qH 7 m b (qD stTable 7 0))) 143 = true := qF 143 h3 vst_7_1_c3.out rfl
  exact h4

theorem hex8_all : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (stTable r (8 - r)) m b ≤ qq r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine qd stTable 1 (fun j hj => ?_) vst_1_7
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vst_1_1
    · exact vst_1_2
    · exact vst_1_3
    · exact vst_1_4
    · exact vst_1_5
    · exact vst_1_6
  · refine qd stTable 2 (fun j hj => ?_) vst_2_6
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact vst_2_1
    · exact vst_2_2
    · exact vst_2_3
    · exact vst_2_4
    · exact vst_2_5
  · refine qd stTable 3 (fun j hj => ?_) vst_3_5
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact vst_3_1
    · exact vst_3_2
    · exact vst_3_3
    · exact vst_3_4
  · refine qd stTable 4 (fun j hj => ?_) vst_4_4
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact vst_4_1
    · exact vst_4_2
    · exact vst_4_3
  · refine qd stTable 5 (fun j hj => ?_) vst_5_3
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact vst_5_1
    · exact vst_5_2
  · refine qd stTable 6 (fun j hj => ?_) vst_6_2
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact vst_6_1
  · refine qd stTable 7 (fun j hj => ?_) vst_7_1
    omega

def cut_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 171
  | 3 => 204
  | 4 => 180
  | 5 => 189
  | 6 => 178
  | 7 => 194
  | _ => 0
def bd_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 18
  | 3 => 37
  | 4 => 65
  | 5 => 90
  | 6 => 114
  | 7 => 130
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_156_chk : Holds (1 ≤ bellGap 4 1 156 (lookup st_1_7) ∧ 18 ≤ bellGap 4 171 156 (lookup st_2_6) ∧ 37 ≤ bellGap 4 204 156 (lookup st_3_5) ∧ 65 ≤ bellGap 4 180 156 (lookup st_4_4) ∧ 90 ≤ bellGap 4 189 156 (lookup st_5_3) ∧ 114 ≤ bellGap 4 178 156 (lookup st_6_2) ∧ 130 ≤ bellGap 4 194 156 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_156 : ∀ r, 1 ≤ r → r ≤ 7 → cut_156 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_156 : ∀ r, 1 ≤ r → r ≤ 7 → bd_156 r ≤ bellGap (160 - 156) (cut_156 r) 156 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_156_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

-- ==================== V9 KERNEL SEARCH CHUNKS ====================

def F_156 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 156)
noncomputable def K4_156 := k4V9 (Nat.pow 2 1) (Nat.pow 2 18) (Nat.pow 2 37) (Nat.pow 2 65)
noncomputable def K5_156 := levelK K4_156 (Nat.pow 2 90)
noncomputable def K6_156 := levelK K5_156 (Nat.pow 2 114)

def zA : Nat := fcommon F_156 (Nat.pow 2 130)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_0 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) zA false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_1 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 128) zA false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_2 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 130) zA false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_1 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 130 → zA.testBit (1450 + a) = true → St A 160 156 5 a (fcommon zA (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_0.out) (qB (qA c) (qE _ _ _ _ _) ch_1.out)) (qB (qA c) (qE _ _ _ _ _) ch_2.out))

def qz : Nat := fcommon F_156 (Nat.pow 2 131)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_3 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qz false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_4 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qz false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_5 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 131) qz false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_2 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 131 → qz.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qz (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_3.out) (qB (qA c) (qE _ _ _ _ _) ch_4.out)) (qB (qA c) (qE _ _ _ _ _) ch_5.out))

def qu : Nat := fcommon F_156 (Nat.pow 2 132)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_6 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 120) qu false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_7 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 124) qu false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_8 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 129) qu false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_9 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 132) qu false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_3 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 132 → qu.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qu (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_6.out) (qB (qA c) (qE _ _ _ _ _) ch_7.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_8.out) (qB (qA c) (qE _ _ _ _ _) ch_9.out)))

def qy : Nat := fcommon F_156 (Nat.pow 2 133)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_10 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qy false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_11 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 128) qy false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_12 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 133) qy false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_4 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 133 → qy.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qy (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_10.out) (qB (qA c) (qE _ _ _ _ _) ch_11.out)) (qB (qA c) (qE _ _ _ _ _) ch_12.out))

def qp : Nat := fcommon F_156 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_13 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 121) qp false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_14 : Holds (levelK K5_156 (Nat.pow 2 121) (Nat.pow 2 126) qp false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_15 : Holds (levelK K5_156 (Nat.pow 2 126) (Nat.pow 2 129) qp false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_16 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 133) qp false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_17 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 134) qp false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_5 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 134 → qp.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qp (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_13.out) (qB (qA c) (qE _ _ _ _ _) ch_14.out)) (qB (qA c) (qE _ _ _ _ _) ch_15.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_16.out) (qB (qA c) (qE _ _ _ _ _) ch_17.out)))

def qt : Nat := fcommon F_156 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_18 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qt false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_19 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 128) qt false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_20 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 133) qt false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_21 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 135) qt false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_6 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 135 → qt.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qt (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_18.out) (qB (qA c) (qE _ _ _ _ _) ch_19.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_20.out) (qB (qA c) (qE _ _ _ _ _) ch_21.out)))

def qm : Nat := fcommon F_156 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_22 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 120) qm false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_23 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 124) qm false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_24 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 128) qm false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_25 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 131) qm false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_26 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 135) qm false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_27 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 136) qm false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_7 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 136 → qm.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qm (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_22.out) (qB (qA c) (qE _ _ _ _ _) ch_23.out)) (qB (qA c) (qE _ _ _ _ _) ch_24.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_25.out) (qB (qA c) (qE _ _ _ _ _) ch_26.out)) (qB (qA c) (qE _ _ _ _ _) ch_27.out)))

def qo : Nat := fcommon F_156 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_28 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qo false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_29 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 128) qo false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_30 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 132) qo false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_31 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 136) qo false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_32 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 137) qo false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_8 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 137 → qo.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qo (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_28.out) (qB (qA c) (qE _ _ _ _ _) ch_29.out)) (qB (qA c) (qE _ _ _ _ _) ch_30.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_31.out) (qB (qA c) (qE _ _ _ _ _) ch_32.out)))

def qi : Nat := fcommon F_156 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_33 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 120) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_34 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 124) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_35 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 128) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_36 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 131) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_37 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 135) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_38 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 137) qi false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_39 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 138) qi false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_9 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 138 → qi.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qi (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_33.out) (qB (qA c) (qE _ _ _ _ _) ch_34.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_35.out) (qB (qA c) (qE _ _ _ _ _) ch_36.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_37.out) (qB (qA c) (qE _ _ _ _ _) ch_38.out)) (qB (qA c) (qE _ _ _ _ _) ch_39.out)))

def ql : Nat := fcommon F_156 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_40 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) ql false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_41 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 127) ql false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_42 : Holds (levelK K5_156 (Nat.pow 2 127) (Nat.pow 2 131) ql false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_43 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 134) ql false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_44 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 138) ql false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_45 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 139) ql false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_10 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 139 → ql.testBit (1450 + a) = true → St A 160 156 5 a (fcommon ql (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_40.out) (qB (qA c) (qE _ _ _ _ _) ch_41.out)) (qB (qA c) (qE _ _ _ _ _) ch_42.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_43.out) (qB (qA c) (qE _ _ _ _ _) ch_44.out)) (qB (qA c) (qE _ _ _ _ _) ch_45.out)))

def qb : Nat := fcommon F_156 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_46 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 120) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_47 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 124) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_48 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 126) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_49 : Holds (levelK K5_156 (Nat.pow 2 126) (Nat.pow 2 129) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_50 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 132) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_51 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 134) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_52 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 137) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_53 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 139) qb false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_54 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 140) qb false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_11 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 140 → qb.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qb (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_46.out) (qB (qA c) (qE _ _ _ _ _) ch_47.out)) (qB (qA c) (qE _ _ _ _ _) ch_48.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_49.out) (qB (qA c) (qE _ _ _ _ _) ch_50.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_51.out) (qB (qA c) (qE _ _ _ _ _) ch_52.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_53.out) (qB (qA c) (qE _ _ _ _ _) ch_54.out))))

def qg : Nat := fcommon F_156 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_55 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_56 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 127) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_57 : Holds (levelK K5_156 (Nat.pow 2 127) (Nat.pow 2 131) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_58 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 134) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_59 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 138) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_60 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qg false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_61 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 141) qg false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_12 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 141 → qg.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qg (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_55.out) (qB (qA c) (qE _ _ _ _ _) ch_56.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_57.out) (qB (qA c) (qE _ _ _ _ _) ch_58.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_59.out) (qB (qA c) (qE _ _ _ _ _) ch_60.out)) (qB (qA c) (qE _ _ _ _ _) ch_61.out)))

def qa : Nat := fcommon F_156 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_62 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_63 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 126) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_64 : Holds (levelK K5_156 (Nat.pow 2 126) (Nat.pow 2 128) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_65 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 130) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_66 : Holds (levelK K5_156 (Nat.pow 2 130) (Nat.pow 2 133) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_67 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 135) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_68 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 139) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_69 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 141) qa false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_70 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 142) qa false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_13 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 142 → qa.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qa (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_62.out) (qB (qA c) (qE _ _ _ _ _) ch_63.out)) (qB (qA c) (qE _ _ _ _ _) ch_64.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_65.out) (qB (qA c) (qE _ _ _ _ _) ch_66.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_67.out) (qB (qA c) (qE _ _ _ _ _) ch_68.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_69.out) (qB (qA c) (qE _ _ _ _ _) ch_70.out))))

def qf : Nat := fcommon F_156 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_71 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_72 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 128) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_73 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 132) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_74 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 135) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_75 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 138) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_76 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 141) qf false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_77 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 143) qf false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_14 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 143 → qf.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qf (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_71.out) (qB (qA c) (qE _ _ _ _ _) ch_72.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_73.out) (qB (qA c) (qE _ _ _ _ _) ch_74.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_75.out) (qB (qA c) (qE _ _ _ _ _) ch_76.out)) (qB (qA c) (qE _ _ _ _ _) ch_77.out)))

def qV : Nat := fcommon F_156 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_78 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 120) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_79 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 124) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_80 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 128) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_81 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 130) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_82 : Holds (levelK K5_156 (Nat.pow 2 130) (Nat.pow 2 132) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_83 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 133) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_84 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 135) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_85 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 136) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_86 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 137) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_87 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 139) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_88 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 142) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_89 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 143) qV false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_90 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 144) qV false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_15 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 144 → qV.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qV (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_78.out) (qB (qA c) (qE _ _ _ _ _) ch_79.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_80.out) (qB (qA c) (qE _ _ _ _ _) ch_81.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_82.out) (qB (qA c) (qE _ _ _ _ _) ch_83.out)) (qB (qA c) (qE _ _ _ _ _) ch_84.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_85.out) (qB (qA c) (qE _ _ _ _ _) ch_86.out)) (qB (qA c) (qE _ _ _ _ _) ch_87.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_88.out) (qB (qA c) (qE _ _ _ _ _) ch_89.out)) (qB (qA c) (qE _ _ _ _ _) ch_90.out))))

def qc : Nat := fcommon F_156 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_91 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_92 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_93 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 132) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_94 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 135) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_95 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 138) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_96 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_97 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 143) qc false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_98 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 145) qc false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_16 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 145 → qc.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qc (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_91.out) (qB (qA c) (qE _ _ _ _ _) ch_92.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_93.out) (qB (qA c) (qE _ _ _ _ _) ch_94.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_95.out) (qB (qA c) (qE _ _ _ _ _) ch_96.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_97.out) (qB (qA c) (qE _ _ _ _ _) ch_98.out))))

def qY : Nat := fcommon F_156 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_99 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_100 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 127) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_101 : Holds (levelK K5_156 (Nat.pow 2 127) (Nat.pow 2 131) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_102 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 133) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_103 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_104 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 137) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_105 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 139) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_106 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 141) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_107 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 144) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_108 : Holds (levelK K5_156 (Nat.pow 2 144) (Nat.pow 2 145) qY false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_109 : Holds (levelK K5_156 (Nat.pow 2 145) (Nat.pow 2 146) qY false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_17 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 146 → qY.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qY (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_99.out) (qB (qA c) (qE _ _ _ _ _) ch_100.out)) (qB (qA c) (qE _ _ _ _ _) ch_101.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_102.out) (qB (qA c) (qE _ _ _ _ _) ch_103.out)) (qB (qA c) (qE _ _ _ _ _) ch_104.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_105.out) (qB (qA c) (qE _ _ _ _ _) ch_106.out)) (qB (qA c) (qE _ _ _ _ _) ch_107.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_108.out) (qB (qA c) (qE _ _ _ _ _) ch_109.out))))

def qZ : Nat := fcommon F_156 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_110 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_111 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_112 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 133) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_113 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_114 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 138) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_115 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_116 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 142) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_117 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 145) qZ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_118 : Holds (levelK K5_156 (Nat.pow 2 145) (Nat.pow 2 147) qZ false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_18 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 147 → qZ.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qZ (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_110.out) (qB (qA c) (qE _ _ _ _ _) ch_111.out)) (qB (qA c) (qE _ _ _ _ _) ch_112.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_113.out) (qB (qA c) (qE _ _ _ _ _) ch_114.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_115.out) (qB (qA c) (qE _ _ _ _ _) ch_116.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_117.out) (qB (qA c) (qE _ _ _ _ _) ch_118.out))))

def qU : Nat := fcommon F_156 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_119 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 121) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_120 : Holds (levelK K5_156 (Nat.pow 2 121) (Nat.pow 2 127) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_121 : Holds (levelK K5_156 (Nat.pow 2 127) (Nat.pow 2 131) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_122 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 134) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_123 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 136) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_124 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 137) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_125 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 139) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_126 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 140) qU false = false) := ⟨by decide +kernel⟩
def zP : Nat := fcommon qU (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_127 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 124) zP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_128 : Holds (levelK K4_156 (Nat.pow 2 124) (Nat.pow 2 140) zP false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_20 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 140 → zP.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zP (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_127.out) (qB (qJ c) (qN _ _ _ _) ch_128.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_129 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 143) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_130 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 146) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_131 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 147) qU false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_132 : Holds (levelK K5_156 (Nat.pow 2 147) (Nat.pow 2 148) qU false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_19 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 148 → qU.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qU (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_119.out) (qB (qA c) (qE _ _ _ _ _) ch_120.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_121.out) (qB (qA c) (qE _ _ _ _ _) ch_122.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_123.out) (qB (qA c) (qE _ _ _ _ _) ch_124.out)) (qB (qA c) (qE _ _ _ _ _) ch_125.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_126.out) (qL c (by decide) (rej_156_L4_20 c))) (qB (qA c) (qE _ _ _ _ _) ch_129.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_130.out) (qB (qA c) (qE _ _ _ _ _) ch_131.out)) (qB (qA c) (qE _ _ _ _ _) ch_132.out))))

def qX : Nat := fcommon F_156 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_133 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_134 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_135 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 133) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_136 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_137 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 138) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_138 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_139 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 142) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_140 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 143) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_141 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 146) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_142 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 147) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_143 : Holds (levelK K5_156 (Nat.pow 2 147) (Nat.pow 2 148) qX false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_144 : Holds (levelK K5_156 (Nat.pow 2 148) (Nat.pow 2 149) qX false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_21 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 149 → qX.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qX (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_133.out) (qB (qA c) (qE _ _ _ _ _) ch_134.out)) (qB (qA c) (qE _ _ _ _ _) ch_135.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_136.out) (qB (qA c) (qE _ _ _ _ _) ch_137.out)) (qB (qA c) (qE _ _ _ _ _) ch_138.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_139.out) (qB (qA c) (qE _ _ _ _ _) ch_140.out)) (qB (qA c) (qE _ _ _ _ _) ch_141.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_142.out) (qB (qA c) (qE _ _ _ _ _) ch_143.out)) (qB (qA c) (qE _ _ _ _ _) ch_144.out))))

def qR : Nat := fcommon F_156 (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_145 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 121) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_146 : Holds (levelK K5_156 (Nat.pow 2 121) (Nat.pow 2 126) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_147 : Holds (levelK K5_156 (Nat.pow 2 126) (Nat.pow 2 130) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_148 : Holds (levelK K5_156 (Nat.pow 2 130) (Nat.pow 2 133) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_149 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_150 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 138) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_151 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qR false = false) := ⟨by decide +kernel⟩
def zO : Nat := fcommon qR (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_152 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 139) zO false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_153 : Holds (levelK K4_156 (Nat.pow 2 139) (Nat.pow 2 140) zO false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_23 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 140 → zO.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zO (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_152.out) (qB (qJ c) (qN _ _ _ _) ch_153.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_154 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 142) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_155 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 143) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_156 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 144) qR false = false) := ⟨by decide +kernel⟩
def zL : Nat := fcommon qR (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_157 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 141) zL false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_158 : Holds (levelK K4_156 (Nat.pow 2 141) (Nat.pow 2 144) zL false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_24 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 144 → zL.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zL (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_157.out) (qB (qJ c) (qN _ _ _ _) ch_158.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_159 : Holds (levelK K5_156 (Nat.pow 2 145) (Nat.pow 2 148) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_160 : Holds (levelK K5_156 (Nat.pow 2 148) (Nat.pow 2 149) qR false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_161 : Holds (levelK K5_156 (Nat.pow 2 149) (Nat.pow 2 150) qR false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_22 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 150 → qR.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qR (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_145.out) (qB (qA c) (qE _ _ _ _ _) ch_146.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_147.out) (qB (qA c) (qE _ _ _ _ _) ch_148.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_149.out) (qB (qA c) (qE _ _ _ _ _) ch_150.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_151.out) (qL c (by decide) (rej_156_L4_23 c))))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_154.out) (qB (qA c) (qE _ _ _ _ _) ch_155.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_156.out) (qL c (by decide) (rej_156_L4_24 c)))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_159.out) (qB (qA c) (qE _ _ _ _ _) ch_160.out)) (qB (qA c) (qE _ _ _ _ _) ch_161.out))))

def qT : Nat := fcommon F_156 (Nat.pow 2 151)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_162 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_163 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_164 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 133) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_165 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_166 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 139) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_167 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 142) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_168 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 143) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_169 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 145) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_170 : Holds (levelK K5_156 (Nat.pow 2 145) (Nat.pow 2 146) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_171 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 148) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_172 : Holds (levelK K5_156 (Nat.pow 2 148) (Nat.pow 2 149) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_173 : Holds (levelK K5_156 (Nat.pow 2 149) (Nat.pow 2 150) qT false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_174 : Holds (levelK K5_156 (Nat.pow 2 150) (Nat.pow 2 151) qT false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_25 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 151 → qT.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qT (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_162.out) (qB (qA c) (qE _ _ _ _ _) ch_163.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_164.out) (qB (qA c) (qE _ _ _ _ _) ch_165.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_166.out) (qB (qA c) (qE _ _ _ _ _) ch_167.out)) (qB (qA c) (qE _ _ _ _ _) ch_168.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_169.out) (qB (qA c) (qE _ _ _ _ _) ch_170.out)) (qB (qA c) (qE _ _ _ _ _) ch_171.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_172.out) (qB (qA c) (qE _ _ _ _ _) ch_173.out)) (qB (qA c) (qE _ _ _ _ _) ch_174.out))))

def qK : Nat := fcommon F_156 (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_175 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 116) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_176 : Holds (levelK K5_156 (Nat.pow 2 116) (Nat.pow 2 118) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_177 : Holds (levelK K5_156 (Nat.pow 2 118) (Nat.pow 2 120) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_178 : Holds (levelK K5_156 (Nat.pow 2 120) (Nat.pow 2 122) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_179 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 124) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_180 : Holds (levelK K5_156 (Nat.pow 2 124) (Nat.pow 2 125) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_181 : Holds (levelK K5_156 (Nat.pow 2 125) (Nat.pow 2 127) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_182 : Holds (levelK K5_156 (Nat.pow 2 127) (Nat.pow 2 128) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_183 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 129) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_184 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 130) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_185 : Holds (levelK K5_156 (Nat.pow 2 130) (Nat.pow 2 131) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_186 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 132) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_187 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 133) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_188 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 134) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_189 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 135) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_190 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 136) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_191 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 137) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_192 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 138) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_193 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 139) qK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_194 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 140) qK false = false) := ⟨by decide +kernel⟩
def zN : Nat := fcommon qK (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_195 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 125) zN false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_196 : Holds (levelK K4_156 (Nat.pow 2 125) (Nat.pow 2 140) zN false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_27 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 140 → zN.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zN (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_195.out) (qB (qJ c) (qN _ _ _ _) ch_196.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_197 : Holds (levelK K5_156 (Nat.pow 2 141) (Nat.pow 2 142) qK false = false) := ⟨by decide +kernel⟩
def zM : Nat := fcommon qK (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_198 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 136) zM false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_199 : Holds (levelK K4_156 (Nat.pow 2 136) (Nat.pow 2 142) zM false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_28 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 142 → zM.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zM (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_198.out) (qB (qJ c) (qN _ _ _ _) ch_199.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_200 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 144) qK false = false) := ⟨by decide +kernel⟩
def qr : Nat := fcommon qK (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_201 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 117) qr false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_202 : Holds (levelK K4_156 (Nat.pow 2 117) (Nat.pow 2 128) qr false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_203 : Holds (levelK K4_156 (Nat.pow 2 128) (Nat.pow 2 135) qr false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_204 : Holds (levelK K4_156 (Nat.pow 2 135) (Nat.pow 2 144) qr false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_29 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 144 → qr.testBit (1450 + a) = true → St A 160 156 4 a (fcommon qr (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qJ c) (qN _ _ _ _) ch_201.out) (qB (qJ c) (qN _ _ _ _) ch_202.out)) (qC (qB (qJ c) (qN _ _ _ _) ch_203.out) (qB (qJ c) (qN _ _ _ _) ch_204.out)))

def zK : Nat := fcommon qK (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_205 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zK false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_206 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 145) zK false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_30 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 145 → zK.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zK (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_205.out) (qB (qJ c) (qN _ _ _ _) ch_206.out))

def zJ : Nat := fcommon qK (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_207 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 140) zJ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_208 : Holds (levelK K4_156 (Nat.pow 2 140) (Nat.pow 2 146) zJ false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_31 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 146 → zJ.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zJ (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_207.out) (qB (qJ c) (qN _ _ _ _) ch_208.out))

def zI : Nat := fcommon qK (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_209 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zI false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_210 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 147) zI false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_32 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 147 → zI.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zI (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_209.out) (qB (qJ c) (qN _ _ _ _) ch_210.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_211 : Holds (levelK K5_156 (Nat.pow 2 148) (Nat.pow 2 149) qK false = false) := ⟨by decide +kernel⟩
def zG : Nat := fcommon qK (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_212 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zG false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_213 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 149) zG false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_33 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 149 → zG.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zG (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_212.out) (qB (qJ c) (qN _ _ _ _) ch_213.out))

def qv : Nat := fcommon qK (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_214 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 135) qv false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_215 : Holds (levelK K4_156 (Nat.pow 2 135) (Nat.pow 2 149) qv false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_216 : Holds (levelK K4_156 (Nat.pow 2 149) (Nat.pow 2 150) qv false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_34 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 150 → qv.testBit (1450 + a) = true → St A 160 156 4 a (fcommon qv (Nat.pow 2 a)) → False :=
  (qC (qC (qB (qJ c) (qN _ _ _ _) ch_214.out) (qB (qJ c) (qN _ _ _ _) ch_215.out)) (qB (qJ c) (qN _ _ _ _) ch_216.out))

def zE : Nat := fcommon qK (Nat.pow 2 151)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_217 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zE false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_218 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 151) zE false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_35 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 151 → zE.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zE (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_217.out) (qB (qJ c) (qN _ _ _ _) ch_218.out))

theorem rej_156_L5_26 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 152 → qK.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qK (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_175.out) (qB (qA c) (qE _ _ _ _ _) ch_176.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_177.out) (qB (qA c) (qE _ _ _ _ _) ch_178.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_179.out) (qB (qA c) (qE _ _ _ _ _) ch_180.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_181.out) (qB (qA c) (qE _ _ _ _ _) ch_182.out)))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_183.out) (qB (qA c) (qE _ _ _ _ _) ch_184.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_185.out) (qB (qA c) (qE _ _ _ _ _) ch_186.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_187.out) (qB (qA c) (qE _ _ _ _ _) ch_188.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_189.out) (qB (qA c) (qE _ _ _ _ _) ch_190.out))))) (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_191.out) (qB (qA c) (qE _ _ _ _ _) ch_192.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_193.out) (qB (qA c) (qE _ _ _ _ _) ch_194.out))) (qC (qC (qL c (by decide) (rej_156_L4_27 c)) (qB (qA c) (qE _ _ _ _ _) ch_197.out)) (qC (qL c (by decide) (rej_156_L4_28 c)) (qB (qA c) (qE _ _ _ _ _) ch_200.out)))) (qC (qC (qC (qL c (by decide) (rej_156_L4_29 c)) (qL c (by decide) (rej_156_L4_30 c))) (qC (qL c (by decide) (rej_156_L4_31 c)) (qL c (by decide) (rej_156_L4_32 c)))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_211.out) (qL c (by decide) (rej_156_L4_33 c))) (qC (qL c (by decide) (rej_156_L4_34 c)) (qL c (by decide) (rej_156_L4_35 c)))))))

def qS : Nat := fcommon F_156 (Nat.pow 2 153)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_219 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_220 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 129) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_221 : Holds (levelK K5_156 (Nat.pow 2 129) (Nat.pow 2 133) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_222 : Holds (levelK K5_156 (Nat.pow 2 133) (Nat.pow 2 136) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_223 : Holds (levelK K5_156 (Nat.pow 2 136) (Nat.pow 2 139) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_224 : Holds (levelK K5_156 (Nat.pow 2 139) (Nat.pow 2 142) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_225 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 144) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_226 : Holds (levelK K5_156 (Nat.pow 2 144) (Nat.pow 2 146) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_227 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 147) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_228 : Holds (levelK K5_156 (Nat.pow 2 147) (Nat.pow 2 150) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_229 : Holds (levelK K5_156 (Nat.pow 2 150) (Nat.pow 2 151) qS false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_230 : Holds (levelK K5_156 (Nat.pow 2 151) (Nat.pow 2 152) qS false = false) := ⟨by decide +kernel⟩
def zD : Nat := fcommon qS (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_231 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zD false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_232 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 152) zD false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_37 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 152 → zD.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zD (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_231.out) (qB (qJ c) (qN _ _ _ _) ch_232.out))

theorem rej_156_L5_36 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 153 → qS.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qS (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_219.out) (qB (qA c) (qE _ _ _ _ _) ch_220.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_221.out) (qB (qA c) (qE _ _ _ _ _) ch_222.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_223.out) (qB (qA c) (qE _ _ _ _ _) ch_224.out)) (qB (qA c) (qE _ _ _ _ _) ch_225.out))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_226.out) (qB (qA c) (qE _ _ _ _ _) ch_227.out)) (qB (qA c) (qE _ _ _ _ _) ch_228.out)) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_229.out) (qB (qA c) (qE _ _ _ _ _) ch_230.out)) (qL c (by decide) (rej_156_L4_37 c)))))

def qQ : Nat := fcommon F_156 (Nat.pow 2 154)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_233 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 122) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_234 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 128) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_235 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 132) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_236 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 135) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_237 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 138) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_238 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_239 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 142) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_240 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 144) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_241 : Holds (levelK K5_156 (Nat.pow 2 144) (Nat.pow 2 145) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_242 : Holds (levelK K5_156 (Nat.pow 2 145) (Nat.pow 2 147) qQ false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_243 : Holds (levelK K5_156 (Nat.pow 2 147) (Nat.pow 2 148) qQ false = false) := ⟨by decide +kernel⟩
def zH : Nat := fcommon qQ (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_244 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 143) zH false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_245 : Holds (levelK K4_156 (Nat.pow 2 143) (Nat.pow 2 148) zH false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_39 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 148 → zH.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zH (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_244.out) (qB (qJ c) (qN _ _ _ _) ch_245.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_246 : Holds (levelK K5_156 (Nat.pow 2 149) (Nat.pow 2 152) qQ false = false) := ⟨by decide +kernel⟩
def qn : Nat := fcommon qQ (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_247 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 120) qn false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_248 : Holds (levelK K4_156 (Nat.pow 2 120) (Nat.pow 2 135) qn false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_249 : Holds (levelK K4_156 (Nat.pow 2 135) (Nat.pow 2 142) qn false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_250 : Holds (levelK K4_156 (Nat.pow 2 142) (Nat.pow 2 149) qn false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_251 : Holds (levelK K4_156 (Nat.pow 2 149) (Nat.pow 2 152) qn false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_40 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 152 → qn.testBit (1450 + a) = true → St A 160 156 4 a (fcommon qn (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qB (qJ c) (qN _ _ _ _) ch_247.out) (qB (qJ c) (qN _ _ _ _) ch_248.out)) (qB (qJ c) (qN _ _ _ _) ch_249.out)) (qC (qB (qJ c) (qN _ _ _ _) ch_250.out) (qB (qJ c) (qN _ _ _ _) ch_251.out)))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_252 : Holds (levelK K5_156 (Nat.pow 2 153) (Nat.pow 2 154) qQ false = false) := ⟨by decide +kernel⟩
theorem rej_156_L5_38 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 154 → qQ.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qQ (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_233.out) (qB (qA c) (qE _ _ _ _ _) ch_234.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_235.out) (qB (qA c) (qE _ _ _ _ _) ch_236.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_237.out) (qB (qA c) (qE _ _ _ _ _) ch_238.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_239.out) (qB (qA c) (qE _ _ _ _ _) ch_240.out)))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_241.out) (qB (qA c) (qE _ _ _ _ _) ch_242.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_243.out) (qL c (by decide) (rej_156_L4_39 c)))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_246.out) (qL c (by decide) (rej_156_L4_40 c))) (qB (qA c) (qE _ _ _ _ _) ch_252.out))))

def qP : Nat := fcommon F_156 (Nat.pow 2 155)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_253 : Holds (levelK K5_156 (Nat.pow 2 114) (Nat.pow 2 123) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_254 : Holds (levelK K5_156 (Nat.pow 2 123) (Nat.pow 2 128) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_255 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 132) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_256 : Holds (levelK K5_156 (Nat.pow 2 132) (Nat.pow 2 135) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_257 : Holds (levelK K5_156 (Nat.pow 2 135) (Nat.pow 2 138) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_258 : Holds (levelK K5_156 (Nat.pow 2 138) (Nat.pow 2 140) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_259 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 142) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_260 : Holds (levelK K5_156 (Nat.pow 2 142) (Nat.pow 2 144) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_261 : Holds (levelK K5_156 (Nat.pow 2 144) (Nat.pow 2 146) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_262 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 147) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_263 : Holds (levelK K5_156 (Nat.pow 2 147) (Nat.pow 2 148) qP false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_264 : Holds (levelK K5_156 (Nat.pow 2 148) (Nat.pow 2 150) qP false = false) := ⟨by decide +kernel⟩
def zF : Nat := fcommon qP (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_265 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 147) zF false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_266 : Holds (levelK K4_156 (Nat.pow 2 147) (Nat.pow 2 150) zF false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_42 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 150 → zF.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zF (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_265.out) (qB (qJ c) (qN _ _ _ _) ch_266.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_267 : Holds (levelK K5_156 (Nat.pow 2 151) (Nat.pow 2 152) qP false = false) := ⟨by decide +kernel⟩
def zC : Nat := fcommon qP (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_268 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 144) zC false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_269 : Holds (levelK K4_156 (Nat.pow 2 144) (Nat.pow 2 152) zC false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_43 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 152 → zC.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zC (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_268.out) (qB (qJ c) (qN _ _ _ _) ch_269.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_270 : Holds (levelK K5_156 (Nat.pow 2 153) (Nat.pow 2 154) qP false = false) := ⟨by decide +kernel⟩
def zB : Nat := fcommon qP (Nat.pow 2 154)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_271 : Holds (levelK K4_156 (Nat.pow 2 90) (Nat.pow 2 152) zB false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_272 : Holds (levelK K4_156 (Nat.pow 2 152) (Nat.pow 2 154) zB false = false) := ⟨by decide +kernel⟩
theorem rej_156_L4_44 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 90 ≤ a → a < 154 → zB.testBit (1450 + a) = true → St A 160 156 4 a (fcommon zB (Nat.pow 2 a)) → False :=
  (qC (qB (qJ c) (qN _ _ _ _) ch_271.out) (qB (qJ c) (qN _ _ _ _) ch_272.out))

theorem rej_156_L5_41 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 114 ≤ a → a < 155 → qP.testBit (1450 + a) = true → St A 160 156 5 a (fcommon qP (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_253.out) (qB (qA c) (qE _ _ _ _ _) ch_254.out)) (qB (qA c) (qE _ _ _ _ _) ch_255.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_256.out) (qB (qA c) (qE _ _ _ _ _) ch_257.out))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_258.out) (qB (qA c) (qE _ _ _ _ _) ch_259.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_260.out) (qB (qA c) (qE _ _ _ _ _) ch_261.out)))) (qC (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_262.out) (qB (qA c) (qE _ _ _ _ _) ch_263.out)) (qC (qB (qA c) (qE _ _ _ _ _) ch_264.out) (qL c (by decide) (rej_156_L4_42 c)))) (qC (qC (qB (qA c) (qE _ _ _ _ _) ch_267.out) (qL c (by decide) (rej_156_L4_43 c))) (qC (qB (qA c) (qE _ _ _ _ _) ch_270.out) (qL c (by decide) (rej_156_L4_44 c))))))

theorem rej_156_L6_0 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ∀ a, 130 ≤ a → a < 156 → F_156.testBit (1450 + a) = true → St A 160 156 6 a (fcommon F_156 (Nat.pow 2 a)) → False :=
  (qC (qC (qC (qC (qC (qL c (by decide) (rej_156_L5_1 c)) (qL c (by decide) (rej_156_L5_2 c))) (qC (qL c (by decide) (rej_156_L5_3 c)) (qL c (by decide) (rej_156_L5_4 c)))) (qC (qC (qL c (by decide) (rej_156_L5_5 c)) (qL c (by decide) (rej_156_L5_6 c))) (qL c (by decide) (rej_156_L5_7 c)))) (qC (qC (qC (qL c (by decide) (rej_156_L5_8 c)) (qL c (by decide) (rej_156_L5_9 c))) (qL c (by decide) (rej_156_L5_10 c))) (qC (qC (qL c (by decide) (rej_156_L5_11 c)) (qL c (by decide) (rej_156_L5_12 c))) (qL c (by decide) (rej_156_L5_13 c))))) (qC (qC (qC (qC (qL c (by decide) (rej_156_L5_14 c)) (qL c (by decide) (rej_156_L5_15 c))) (qC (qL c (by decide) (rej_156_L5_16 c)) (qL c (by decide) (rej_156_L5_17 c)))) (qC (qC (qL c (by decide) (rej_156_L5_18 c)) (qL c (by decide) (rej_156_L5_19 c))) (qL c (by decide) (rej_156_L5_21 c)))) (qC (qC (qC (qL c (by decide) (rej_156_L5_22 c)) (qL c (by decide) (rej_156_L5_25 c))) (qL c (by decide) (rej_156_L5_26 c))) (qC (qC (qL c (by decide) (rej_156_L5_36 c)) (qL c (by decide) (rej_156_L5_38 c))) (qL c (by decide) (rej_156_L5_41 c))))))

theorem refute_M_156 {A : Finset ℕ} (c : Ctx A 160 156 bd_156) :
    ¬ St A 160 156 7 156 F_156 :=
  start_range c (rej_156_L6_0 c)

theorem solve_M_156 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 156 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 156) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_156) (bd := bd_156)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_156 hex8_all hbd_156 refute_M_156

end OMA.SumDistinct9Fast

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro A hA hNA hMA hMle hc _ _ _
  exact OMA.SumDistinct9Fast.solve_M_156 hA hNA (Finset.mem_erase.mpr ⟨by decide, hMA⟩) hMle hc

