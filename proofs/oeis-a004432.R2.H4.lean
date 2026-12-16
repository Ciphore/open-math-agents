import OMAReductions.R_oeis_a004432_R2

/-! Step H4 of reduction oeis-a004432.R2: radicands in `[2^30, 2^39)` whose odd prime factors
are all `1` or `3` modulo `8`.

Everything below is copied unchanged from the merged proof `proofs/oeis-a004432.lean` on main
(credit to its authors; the factor sieve is the one of @MattGaiser's merged proof of R2.H3), except
that its final theorem is dropped. Its tree certificates `complete_tree_checks` cover both residue
families (`f = false`: `1, 5 mod 8`; `f = true`: `1, 3 mod 8`), and `coverage_of_trees` with
`f = true` is this step. -/


namespace A004432FactorSieve

def cap (N d e : Nat) : Nat := min 4096 (2^((N/d).log2/e+1))

def allowed (f : Bool) (p : Nat) : Bool :=
  decide ((p%8=1 ∨ p%8=(if f then 3 else 5)) ∧
    (p=3 ∨ p%3≠0) ∧ (p=5 ∨ p%5≠0) ∧ (p=7 ∨ p%7≠0) ∧
    (p=11 ∨ p%11≠0) ∧ (p=13 ∨ p%13≠0)) && decide (2 ≤ p)

/-- Internal nodes use small cofactor ranges; terminal nodes retain the final finite check. -/
def tree (N : Nat) (f : Bool) (leaf : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, d => leaf d
  | r+1, lo, d =>
    if (N-1)/d < 4096 ∧ leaf d = true then true else
    let b := cap N d (r+2)
    decide (N ≤ d*b^(r+2)) &&
      ((List.range' lo (b-lo)).all fun p =>
        if allowed f p && decide (d*p^(r+2)<N) then
          match d*p with
          | 0 => false
          | j+1 => tree N f leaf r (p+1) (j+1)
        else true)

structure Row where
  p : Nat
  depth : Nat
  squares : Nat
  negatives : Nat

def rows : List Row :=
  [⟨3, 18, 2, 4⟩,
   ⟨5, 17, 18, 18⟩,
   ⟨7, 17, 22, 104⟩,
   ⟨11, 16, 570, 1476⟩,
   ⟨13, 16, 5658, 5658⟩,
   ⟨17, 15, 107286, 107286⟩,
   ⟨19, 15, 199410, 324876⟩,
   ⟨23, 15, 340830, 8047776⟩,
   ⟨29, 15, 332473074, 332473074⟩,
   ⟨31, 15, 303908790, 1843574856⟩,
   ⟨37, 14, 96068509338, 96068509338⟩,
   ⟨41, 14, 1870503675702, 1870503675702⟩,
   ⟨43, 14, 3678700564050, 5117392458156⟩,
   ⟨47, 14, 4626135339998, 136111353015328⟩,
   ⟨53, 14, 5310023542746834, 5310023542746834⟩,
   ⟨59, 14, 156326468341437114, 420134283961986372⟩,
   ⟨61, 14, 1662926210933060154, 1662926210933060154⟩,
   ⟨67, 13, 61808106872519771730, 85765845717156641196⟩,
   ⟨71, 13, 20052041432995567486, 2341131200001827039360⟩,
   ⟨73, 13, 9059857384996697084766, 9059857384996697084766⟩,
   ⟨79, 13, 89932533647391829339958, 514530376159922758013128⟩,
   ⟨83, 13, 2911111237809585785085594, 6760295319107447612563812⟩,
   ⟨89, 13, 526807005835216593886842678, 526807005835216593886842678⟩,
   ⟨97, 13, 152076272278209298711361952606, 152076272278209298711361952606⟩,
   ⟨101, 13, 1550432784880709368503235994226, 1550432784880709368503235994226⟩,
   ⟨103, 13, 1760368345969468176824550810518, 8380836455856367035149074832488⟩,
   ⟨107, 13, 50079290986288516948354744811034, 112179985842924846443223265477092⟩,
   ⟨109, 13, 473022961816146413042658758988474, 473022961816146413042658758988474⟩,
   ⟨113, 13, 8586949319576899938239170417650582, 8586949319576899938239170417650582⟩,
   ⟨127, 13, 30790515292689894969866990722818747158, 139350668167779336761820312993065358568⟩,
   ⟨131, 12, 736595995152387833549853625256200223418, 1985662940215119874157143234197945468228⟩]

def qT (r : Row) : Nat := 2^r.p-1-r.squares

def qS (r : Row) : Nat := r.squares+1

def pattern (r : Row) (a : Nat) : Nat :=
  if r.negatives.testBit a then qT r else qS r

def stripe (p mask k : Nat) : Nat :=
  mask * (((1 <<< (p * k)) - 1) / ((1 <<< p) - 1))

def sieve (d V : Nat) : List Row → Nat → Nat
  | [], b => b
  | _::_, 0 => 0
  | r::rs, b+1 =>
    if d%r.p=0 then sieve d V rs (b+1) else
      let k := V / r.p + 1
      let mask := pattern r (d%r.p)
      if V < r.p*k ∧ mask < 2^r.p then
        sieve d V rs ((b+1) &&& stripe r.p mask k)
      else sieve d V rs (b+1)

def leaf (N d : Nat) : Bool :=
  let V := (N-1)/d
  decide (V < 524288) && decide (sieve d V rows (((1 <<< V)-1) <<< 1) = 0)

def limit (j : Fin 4) : Nat :=
  if j.val = 3 then 2^39 else 2^(32+2*j.val)

def qU (f : Bool) (j : Fin 4) : Bool :=
  tree (limit j) f (leaf (limit j)) (j.val+4) 0 1

def qV : Prop := ∀ (f : Bool) (j : Fin 4), qU f j = true

def enabled (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  allowed f p && decide (d*p^(r+2)<N)

def branch (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  if enabled N f r d p then
    match d*p with
    | 0 => false
    | k+1 => tree N f (leaf N) r (p+1) (k+1)
  else true

abbrev tree_of_children (N : Nat) (f : Bool) (r lo d : Nat) (P : List Nat)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) (r+1) lo d = true := by
  rw [tree]
  split
  · rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,?_⟩
    change (List.range' lo (cap N d (r+2)-lo)).all (branch N f r d)=true
    apply List.all_eq_true.mpr
    intro p hp
    have h := List.all_eq_true.mp cover p hp
    cases he : enabled N f r d p with
    | false => simp [branch,he]
    | true =>
      have hmem : p ∈ P := by simpa [he] using h
      exact List.all_eq_true.mp children p hmem

end A004432FactorSieve

namespace A004432FactorSieve

abbrev branch_of_record (N : Nat) (f : Bool) (r d p lo m : Nat)
    (hl : p + 1 = lo) (hm : d * p = m) (hp : 0 < m)
    (h : tree N f (leaf N) r lo m = true) : branch N f r d p=true := by
  cases m with
  | zero => omega
  | succ m =>
    unfold branch
    split
    · simpa only [hm,hl] using h
    · rfl

abbrev all_cons_of_records {α : Type} {g : α → Bool} {p : α} {ps : List α}
    (h : g p=true) (ht : ps.all g=true) : (p::ps).all g=true := by
  simp only [List.all_cons,h,ht,Bool.true_and]

abbrev qL (N : Nat) (f : Bool) (r parent lo d : Nat) (P : List Nat)
    (height : r+1=parent)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) parent lo d = true := by
  rw [←height]
  exact tree_of_children N f r lo d P guard cover children

abbrev qQ (f : Bool) (j : Fin 4) (N r : Nat) (bound : limit j=N)
    (height : j.val+4=r) (h : tree N f (leaf N) r 0 1=true) : qU f j=true := by
  unfold qU
  rw [bound,height]
  exact h

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

private abbrev allowed_prime (f : Bool) (p : ℕ) (hp : p.Prime)
    (hf : p%8=1 ∨ p%8=(if f then 3 else 5)) : allowed f p = true := by
  have test (q : ℕ) (hq : q.Prime) : p=q ∨ p%q≠0 := by
    by_cases he : p=q
    · exact Or.inl he
    · refine Or.inr fun h => he ?_
      exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim
        (fun e => (hq.ne_one e).elim) Eq.symm
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hf,test 3 (by decide),test 5 (by decide),test 7 (by decide),
       test 11 (by decide),test 13 (by decide)⟩,hp.two_le⟩

/-- Universal interpretation of the finite tree. The last cofactor can be
composite and the selected product need only divide n. -/
private abbrev tree_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (three : Bool) {P : Prop} (leaf : ℕ → Bool)
    (hleaf : ∀ d, 0 < d → d ∣ n → leaf d = true → P) :
    ∀ (r lo d : ℕ) (s : Finset ℕ),
      0 < d → r+1 ≤ s.card → (∀ p ∈ s, lo ≤ p) →
      (∀ p ∈ s, p.Prime ∧ (p%8=1 ∨ p%8=(if three then 3 else 5))) →
      d * (∏ p ∈ s, p) ∣ n → tree N three leaf r lo d = true → P := by
  intro r
  induction r with
  | zero =>
    intro lo d s hd _ _ _ hdiv hcert
    exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hcert
  | succ r ih =>
    intro lo d s hd hc hlow hfamily hdiv hcert
    by_cases hdleaf : leaf d = true
    · exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hdleaf
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hs
    have hp : p ∈ s := s.min'_mem hs
    have hmin (q : ℕ) (hq : q ∈ s) : p ≤ q := s.min'_le q hq
    have hpr := (hfamily p hp).1
    have hsize : p^(r+2) ≤ ∏ q ∈ s, q := by
      calc
        _ ≤ p^s.card := Nat.pow_le_pow_right hpr.pos (by omega)
        _ = ∏ _ ∈ s, p := by simp
        _ ≤ _ := Finset.prod_le_prod' hmin
    have hlt : d*p^(r+2) < N :=
      (Nat.mul_le_mul_left d hsize).trans_lt ((Nat.le_of_dvd hn hdiv).trans_lt hnN)
    have hnot : ¬ ((N-1)/d < 4096 ∧ leaf d = true) := fun h => hdleaf h.2
    simp only [tree,if_neg hnot] at hcert
    obtain ⟨hcut,hall⟩ := Bool.and_eq_true_iff.mp hcert
    let b := cap N d (r+2)
    have hB : N ≤ d*b^(r+2) := of_decide_eq_true hcut
    have hpb : p < b := by
      by_contra! hb
      exact (Nat.not_le_of_gt hlt) (hB.trans
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hb _)))
    have hlo := hlow p hp
    have hpIn : p ∈ List.range' lo (b-lo) := List.mem_range'_1.mpr ⟨hlo,by omega⟩
    have hnext := List.all_eq_true.mp hall p hpIn
    have hh := allowed_prime three p hpr (hfamily p hp).2
    simp only [hh,decide_eq_true hlt,Bool.true_and,if_true] at hnext
    have hpos := Nat.mul_pos hd hpr.pos
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hgo : tree N three leaf r (p+1) (d*p) = true := by
      rw [hj] at hnext ⊢
      exact hnext
    apply ih (p+1) (d*p) (s.erase p) (Nat.mul_pos hd hpr.pos) ?_ ?_ ?_ ?_ hgo
    · rw [Finset.card_erase_of_mem hp]
      omega
    · intro q hq
      have h := Finset.mem_erase.mp hq
      have := hmin q h.2
      omega
    · intro q hq
      exact hfamily q (Finset.mem_of_mem_erase hq)
    · rw [Nat.mul_assoc,Finset.mul_prod_erase s (fun q : ℕ => q) hp]
      exact hdiv

end A004432FactorSieve

namespace A004432FactorSieve

/-- The upper bound is uniform across all the finite factor trees. -/
def qR (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

/-- Each row records the two possible Euler-criterion signs. Checking one
residue at a time suffices because exponentiation respects multiplication. -/
private def Valid (r : Row) : Prop :=
  r.p.Prime ∧ 2 < r.p ∧ r.p ≤ 131 ∧ 524288 ≤ r.p*2^r.depth ∧
  ∀ a : Fin r.p,
    (0 < a.val → (r.p-a.val)^(r.p/2)%r.p =
      (if r.negatives.testBit a.val then 1 else r.p-1)) ∧
    ((qT r).testBit a.val = false → a.val^(r.p/2)%r.p = 1) ∧
    ((qS r).testBit a.val = false → a.val^(r.p/2)%r.p = r.p-1)

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

private abbrev split_of_pair (d v : ℕ) (r : Row) (hr : Valid r) (hd : d%r.p ≠ 0)
    (hb : (pattern r (d%r.p)).testBit (v%r.p) = false) : qR (d*v) := by
  obtain ⟨hp,ho,hpB,_,table⟩ := hr
  let _ : Fact r.p.Prime := ⟨hp⟩
  have hdlt := Nat.mod_lt d hp.pos
  have hvlt := Nat.mod_lt v hp.pos
  have hdrow := (table ⟨d%r.p,hdlt⟩).1 (Nat.pos_of_ne_zero hd)
  have hvrow := (table ⟨v%r.p,hvlt⟩).2
  have ep : r.p/2 ≠ 0 := by omega
  have poweq : (-(d : ZMod r.p) * (v : ZMod r.p))^(r.p/2) = 1 := by
    rw [mul_pow]
    cases he : r.negatives.testBit (d%r.p) with
    | false =>
      simp only [pattern,he,Bool.false_eq_true,if_false] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.2 hb)
      simp [he,Nat.cast_sub hdlt.le,Nat.cast_sub (show 1 ≤ r.p by omega)] at h₁ h₂
      rw [h₁,h₂]; ring
    | true =>
      simp only [pattern,he,if_true] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.1 hb)
      simp [he,Nat.cast_sub hdlt.le] at h₁ h₂
      rw [h₁,h₂]; ring
  have hne : -(d : ZMod r.p) * (v : ZMod r.p) ≠ 0 := by
    intro h
    simp [h,zero_pow ep] at poweq
  obtain ⟨t,ht⟩ := (ZMod.euler_criterion r.p hne).mpr poweq
  refine ⟨r.p,hp,ho,hpB,t,?_,?_⟩
  · rintro rfl
    exact hne (by simpa using ht)
  · push_cast
    linear_combination -ht

private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => B * ones B l + 1

private abbrev ones_id {B : ℕ} (hB : 1 < B) (l : ℕ) :
    (B-1)*ones B l+1 = B^l := by
  induction l with
  | zero => simp [ones]
  | succ l ih =>
    rw [ones,pow_succ',← ih]
    have h : B-1+1=B := by omega
    nlinarith

/-- The geometric series repeats the p-bit mask without expanding a binary
tree of shifts during kernel reduction. -/
private abbrev stripe_keeps {p mask k i : ℕ} (hp : 0 < p) (hm : mask < 2^p)
    (hi : i < p*k) (hb : mask.testBit (i%p) = true) :
    (stripe p mask k).testBit i = true := by
  have hB : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have hpos : 0 < 2^p-1 := by omega
  have he := ones_id hB k
  have he' : (2^p)^k-1 = ones (2^p) k * (2^p-1) := by
    rw [Nat.mul_comm]
    omega
  simp only [stripe,Nat.shiftLeft_eq,one_mul,pow_mul,he',Nat.mul_div_cancel _ hpos]
  suffices h : ∀ l i : ℕ, i < p*l → mask.testBit (i%p) = true →
      (mask * ones (2^p) l).testBit i = true from h _ _ hi hb
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro i hi hb
    rw [ones,show mask*(2^p*ones (2^p) l+1) =
      2^p*(mask*ones (2^p) l)+mask by ring,Nat.testBit_two_pow_mul_add _ hm]
    split
    · rename_i hlt
      simpa only [Nat.mod_eq_of_lt hlt] using hb
    · rename_i hle
      rw [Nat.mul_succ] at hi
      apply ih (i-p) (by omega)
      have h : ((i-p)+p)%p = i%p := by rw [Nat.sub_add_cancel (by omega)]
      simpa using (show mask.testBit (((i-p)+p)%p) = true by rw [h]; exact hb)

private abbrev sieve_keeps {d V v : ℕ} (hv : v ≤ V) (h : ¬ qR (d*v)) :
    ∀ (rs : List Row), (∀ r ∈ rs, Valid r) → ∀ b : ℕ, b.testBit v = true →
      (sieve d V rs b).testBit v = true := by
  intro rs
  induction rs with
  | nil => intro _ b hb; exact hb
  | cons r rs ih =>
    intro hall b hb
    have hr := hall r (by simp)
    have ht (q) (hq : q ∈ rs) := hall q (by simp [hq])
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [sieve]
    split
    · exact ih ht _ hb
    · rename_i ha
      dsimp only
      split
      · rename_i hc
        have he : (pattern r (d%r.p)).testBit (v%r.p) = true := by
          cases eh : (pattern r (d%r.p)).testBit (v%r.p) with
          | true => rfl
          | false => exact (h (split_of_pair d v r hr ha eh)).elim
        have hh := stripe_keeps hr.1.pos hc.2 (hv.trans_lt hc.1) he
        exact ih ht _ (by simp only [Nat.testBit_and,hb,hh,Bool.true_and])
      · exact ih ht _ hb

private abbrev leaf_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (hr : ∀ r ∈ rows, Valid r) {d : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hc : leaf N d = true) : qR n := by
  obtain ⟨v,rfl⟩ := hdn
  let V := (N-1)/d
  have hv0 : 0 < v := by by_contra! hz; simp [show v=0 by omega] at hn
  have hv : v ≤ V := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨_,hzero⟩ := Bool.and_eq_true_iff.mp hc
  have hZ : sieve d V rows (((1 <<< V)-1) <<< 1) = 0 := of_decide_eq_true hzero
  by_contra h
  have hb : (((1 <<< V)-1) <<< 1).testBit v = true := by
    rw [show (1 <<< V : ℕ) = 2^V by simp [Nat.shiftLeft_eq]]
    simp [Nat.testBit_shiftLeft,show 1≤v by omega,show v-1<V by omega]
  have he := sieve_keeps hv h rows hr _ hb
  simp [hZ] at he

end A004432FactorSieve

namespace A004432FactorSieve

/-- In the range left by the large-radicand estimate, excessive root
multiplicity gives a splitting prime at most 131. -/
abbrev finite_factor_sieve {n : ℕ} (hl : 2^30 ≤ n) (hu : n < 2^39) (f : Bool)
    (masks_valid : rows.all (fun r => decide (Valid r)) = true)
    (trees_valid : ∀ (f : Bool) (j : Fin 4), tree (limit j) f (leaf (limit j)) (j.val+4) 0 1 = true)
    (hf : ∀ p ∈ n.primeFactors.erase 2, p%8=1 ∨ p%8=(if f then 3 else 5)) :
    2^(22+2*(n.primeFactors.erase 2).card) ≤ n ∨ qR n := by
  let s := n.primeFactors.erase 2
  let k := s.card
  change 2^(22+2*k) ≤ n ∨ _
  by_cases h : 2^(22+2*k) ≤ n
  · exact Or.inl h
  right
  have hn : 0 < n := by omega
  have hk : 5 ≤ k := by
    by_contra! hsmall
    have hx : 2^(22+2*k) ≤ 2^30 := Nat.pow_le_pow_right (by decide) (by omega)
    exact h (hx.trans hl)
  let j : Fin 4 := ⟨min (k-5) 3,by omega⟩
  have hN : n < limit j := by
    unfold limit
    change n < if min (k-5) 3 = 3 then _ else _
    split
    · exact hu
    · rename_i hlt
      have e : 32+2*j.val=22+2*k := by dsimp [j]; omega
      rw [e]
      omega
  have hs : j.val+4+1 ≤ s.card := by change min (k-5) 3+4+1 ≤ k; omega
  have hprod : 1*(∏ p ∈ s, p) ∣ n := by
    rw [one_mul]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
      n.prod_primeFactors_dvd
  exact tree_sound hn hN f (leaf (limit j))
    (fun _ hd hdn hc => leaf_sound hn hN (fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp masks_valid r hr)) hd hdn hc)
    (j.val+4) 0 1 s (by decide) hs (fun _ _ => Nat.zero_le _)
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)),hf p hp⟩)
    hprod (trees_valid f j)

end A004432FactorSieve

namespace A004432FactorSieve

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev masks_checked : rows.all (fun r => decide (Valid r)) = true := by
  decide +kernel

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

end A004432FactorSieve

namespace A004432FactorSieve

abbrev coverage_of_trees (trees : qV) {n : ℕ} (hl : 2^30 ≤ n) (hu : n < 2^39)
    (f : Bool) (hf : ∀ p ∈ n.primeFactors.erase 2, p%8=1 ∨ p%8=(if f then 3 else 5)) :
    2^(22+2*(n.primeFactors.erase 2).card) ≤ n ∨ qR n :=
  finite_factor_sieve hl hu f masks_checked trees hf

end A004432FactorSieve

namespace A004432FactorSieve

abbrev qA (N r d p : Nat) (f : Bool) {ps : List Nat}
    (hp : 0 < d*p) (h : tree N f (leaf N) r (p+1) (d*p) = true)
    (ht : ps.all (branch N f r d) = true) :
    (p::ps).all (branch N f r d) = true :=
  all_cons_of_records (branch_of_record N f r d p (p+1) (d*p) rfl rfl hp h) ht

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_18_1105 : tree 4294967296 false (leaf 4294967296) 1 18 1105 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_1885 : tree 4294967296 false (leaf 4294967296) 1 30 1885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_2405 : tree 4294967296 false (leaf 4294967296) 1 38 2405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_2665 : tree 4294967296 false (leaf 4294967296) 1 42 2665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_3445 : tree 4294967296 false (leaf 4294967296) 1 54 3445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_3965 : tree 4294967296 false (leaf 4294967296) 1 62 3965 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_4745 : tree 4294967296 false (leaf 4294967296) 1 74 4745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_5785 : tree 4294967296 false (leaf 4294967296) 1 90 5785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_6305 : tree 4294967296 false (leaf 4294967296) 1 98 6305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_6565 : tree 4294967296 false (leaf 4294967296) 1 102 6565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_7085 : tree 4294967296 false (leaf 4294967296) 1 110 7085 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_7345 : tree 4294967296 false (leaf 4294967296) 1 114 7345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_8905 : tree 4294967296 false (leaf 4294967296) 1 138 8905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_9685 : tree 4294967296 false (leaf 4294967296) 1 150 9685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_10205 : tree 4294967296 false (leaf 4294967296) 1 158 10205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_11245 : tree 4294967296 false (leaf 4294967296) 1 174 11245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_11765 : tree 4294967296 false (leaf 4294967296) 1 182 11765 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_12545 : tree 4294967296 false (leaf 4294967296) 1 194 12545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_12805 : tree 4294967296 false (leaf 4294967296) 1 198 12805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_14885 : tree 4294967296 false (leaf 4294967296) 1 230 14885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_15145 : tree 4294967296 false (leaf 4294967296) 1 234 15145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_15665 : tree 4294967296 false (leaf 4294967296) 1 242 15665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_16705 : tree 4294967296 false (leaf 4294967296) 1 258 16705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_17485 : tree 4294967296 false (leaf 4294967296) 1 270 17485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_18005 : tree 4294967296 false (leaf 4294967296) 1 278 18005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_18265 : tree 4294967296 false (leaf 4294967296) 1 282 18265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_18785 : tree 4294967296 false (leaf 4294967296) 1 290 18785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_19045 : tree 4294967296 false (leaf 4294967296) 1 294 19045 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_20345 : tree 4294967296 false (leaf 4294967296) 1 314 20345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_20605 : tree 4294967296 false (leaf 4294967296) 1 318 20605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_21905 : tree 4294967296 false (leaf 4294967296) 1 338 21905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_22685 : tree 4294967296 false (leaf 4294967296) 1 350 22685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_22945 : tree 4294967296 false (leaf 4294967296) 1 354 22945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_23465 : tree 4294967296 false (leaf 4294967296) 1 362 23465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_374_24245 : tree 4294967296 false (leaf 4294967296) 1 374 24245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_390_25285 : tree 4294967296 false (leaf 4294967296) 1 390 25285 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_398_25805 : tree 4294967296 false (leaf 4294967296) 1 398 25805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_402_26065 : tree 4294967296 false (leaf 4294967296) 1 402 26065 = true := by
  decide +kernel

def qF : List Nat := [17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361, 373, 389, 397, 401]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_14_65 : tree 4294967296 false (leaf 4294967296) 2 14 65 = true := by
  exact qL 4294967296 false 1 2 14 65 qF
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 1 65 17 false (ps := List.drop 1 qF) (by decide) TreeCert_0_0_1_18_1105
      (qA 4294967296 1 65 29 false (ps := List.drop 2 qF) (by decide) TreeCert_0_0_1_30_1885
      (qA 4294967296 1 65 37 false (ps := List.drop 3 qF) (by decide) TreeCert_0_0_1_38_2405
      (qA 4294967296 1 65 41 false (ps := List.drop 4 qF) (by decide) TreeCert_0_0_1_42_2665
      (qA 4294967296 1 65 53 false (ps := List.drop 5 qF) (by decide) TreeCert_0_0_1_54_3445
      (qA 4294967296 1 65 61 false (ps := List.drop 6 qF) (by decide) TreeCert_0_0_1_62_3965
      (qA 4294967296 1 65 73 false (ps := List.drop 7 qF) (by decide) TreeCert_0_0_1_74_4745
      (qA 4294967296 1 65 89 false (ps := List.drop 8 qF) (by decide) TreeCert_0_0_1_90_5785
      (qA 4294967296 1 65 97 false (ps := List.drop 9 qF) (by decide) TreeCert_0_0_1_98_6305
      (qA 4294967296 1 65 101 false (ps := List.drop 10 qF) (by decide) TreeCert_0_0_1_102_6565
      (qA 4294967296 1 65 109 false (ps := List.drop 11 qF) (by decide) TreeCert_0_0_1_110_7085
      (qA 4294967296 1 65 113 false (ps := List.drop 12 qF) (by decide) TreeCert_0_0_1_114_7345
      (qA 4294967296 1 65 137 false (ps := List.drop 13 qF) (by decide) TreeCert_0_0_1_138_8905
      (qA 4294967296 1 65 149 false (ps := List.drop 14 qF) (by decide) TreeCert_0_0_1_150_9685
      (qA 4294967296 1 65 157 false (ps := List.drop 15 qF) (by decide) TreeCert_0_0_1_158_10205
      (qA 4294967296 1 65 173 false (ps := List.drop 16 qF) (by decide) TreeCert_0_0_1_174_11245
      (qA 4294967296 1 65 181 false (ps := List.drop 17 qF) (by decide) TreeCert_0_0_1_182_11765
      (qA 4294967296 1 65 193 false (ps := List.drop 18 qF) (by decide) TreeCert_0_0_1_194_12545
      (qA 4294967296 1 65 197 false (ps := List.drop 19 qF) (by decide) TreeCert_0_0_1_198_12805
      (qA 4294967296 1 65 229 false (ps := List.drop 20 qF) (by decide) TreeCert_0_0_1_230_14885
      (qA 4294967296 1 65 233 false (ps := List.drop 21 qF) (by decide) TreeCert_0_0_1_234_15145
      (qA 4294967296 1 65 241 false (ps := List.drop 22 qF) (by decide) TreeCert_0_0_1_242_15665
      (qA 4294967296 1 65 257 false (ps := List.drop 23 qF) (by decide) TreeCert_0_0_1_258_16705
      (qA 4294967296 1 65 269 false (ps := List.drop 24 qF) (by decide) TreeCert_0_0_1_270_17485
      (qA 4294967296 1 65 277 false (ps := List.drop 25 qF) (by decide) TreeCert_0_0_1_278_18005
      (qA 4294967296 1 65 281 false (ps := List.drop 26 qF) (by decide) TreeCert_0_0_1_282_18265
      (qA 4294967296 1 65 289 false (ps := List.drop 27 qF) (by decide) TreeCert_0_0_1_290_18785
      (qA 4294967296 1 65 293 false (ps := List.drop 28 qF) (by decide) TreeCert_0_0_1_294_19045
      (qA 4294967296 1 65 313 false (ps := List.drop 29 qF) (by decide) TreeCert_0_0_1_314_20345
      (qA 4294967296 1 65 317 false (ps := List.drop 30 qF) (by decide) TreeCert_0_0_1_318_20605
      (qA 4294967296 1 65 337 false (ps := List.drop 31 qF) (by decide) TreeCert_0_0_1_338_21905
      (qA 4294967296 1 65 349 false (ps := List.drop 32 qF) (by decide) TreeCert_0_0_1_350_22685
      (qA 4294967296 1 65 353 false (ps := List.drop 33 qF) (by decide) TreeCert_0_0_1_354_22945
      (qA 4294967296 1 65 361 false (ps := List.drop 34 qF) (by decide) TreeCert_0_0_1_362_23465
      (qA 4294967296 1 65 373 false (ps := List.drop 35 qF) (by decide) TreeCert_0_0_1_374_24245
      (qA 4294967296 1 65 389 false (ps := List.drop 36 qF) (by decide) TreeCert_0_0_1_390_25285
      (qA 4294967296 1 65 397 false (ps := List.drop 37 qF) (by decide) TreeCert_0_0_1_398_25805
      (qA 4294967296 1 65 401 false (ps := List.drop 38 qF) (by decide) TreeCert_0_0_1_402_26065
      rfl))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_2465 : tree 4294967296 false (leaf 4294967296) 1 30 2465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_3145 : tree 4294967296 false (leaf 4294967296) 1 38 3145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_3485 : tree 4294967296 false (leaf 4294967296) 1 42 3485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_4505 : tree 4294967296 false (leaf 4294967296) 1 54 4505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_5185 : tree 4294967296 false (leaf 4294967296) 1 62 5185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_6205 : tree 4294967296 false (leaf 4294967296) 1 74 6205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_7565 : tree 4294967296 false (leaf 4294967296) 1 90 7565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_8245 : tree 4294967296 false (leaf 4294967296) 1 98 8245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_8585 : tree 4294967296 false (leaf 4294967296) 1 102 8585 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_9265 : tree 4294967296 false (leaf 4294967296) 1 110 9265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_9605 : tree 4294967296 false (leaf 4294967296) 1 114 9605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_11645 : tree 4294967296 false (leaf 4294967296) 1 138 11645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_12665 : tree 4294967296 false (leaf 4294967296) 1 150 12665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_13345 : tree 4294967296 false (leaf 4294967296) 1 158 13345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_14705 : tree 4294967296 false (leaf 4294967296) 1 174 14705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_15385 : tree 4294967296 false (leaf 4294967296) 1 182 15385 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_16405 : tree 4294967296 false (leaf 4294967296) 1 194 16405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_16745 : tree 4294967296 false (leaf 4294967296) 1 198 16745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_19465 : tree 4294967296 false (leaf 4294967296) 1 230 19465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_19805 : tree 4294967296 false (leaf 4294967296) 1 234 19805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_20485 : tree 4294967296 false (leaf 4294967296) 1 242 20485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_21845 : tree 4294967296 false (leaf 4294967296) 1 258 21845 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_22865 : tree 4294967296 false (leaf 4294967296) 1 270 22865 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_23545 : tree 4294967296 false (leaf 4294967296) 1 278 23545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_23885 : tree 4294967296 false (leaf 4294967296) 1 282 23885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_24565 : tree 4294967296 false (leaf 4294967296) 1 290 24565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_24905 : tree 4294967296 false (leaf 4294967296) 1 294 24905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_26605 : tree 4294967296 false (leaf 4294967296) 1 314 26605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_26945 : tree 4294967296 false (leaf 4294967296) 1 318 26945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_28645 : tree 4294967296 false (leaf 4294967296) 1 338 28645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_29665 : tree 4294967296 false (leaf 4294967296) 1 350 29665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_30005 : tree 4294967296 false (leaf 4294967296) 1 354 30005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_30685 : tree 4294967296 false (leaf 4294967296) 1 362 30685 = true := by
  decide +kernel

def qH : List Nat := [29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_18_85 : tree 4294967296 false (leaf 4294967296) 2 18 85 = true := by
  exact qL 4294967296 false 1 2 18 85 qH
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 1 85 29 false (ps := List.drop 1 qH) (by decide) TreeCert_0_0_1_30_2465
      (qA 4294967296 1 85 37 false (ps := List.drop 2 qH) (by decide) TreeCert_0_0_1_38_3145
      (qA 4294967296 1 85 41 false (ps := List.drop 3 qH) (by decide) TreeCert_0_0_1_42_3485
      (qA 4294967296 1 85 53 false (ps := List.drop 4 qH) (by decide) TreeCert_0_0_1_54_4505
      (qA 4294967296 1 85 61 false (ps := List.drop 5 qH) (by decide) TreeCert_0_0_1_62_5185
      (qA 4294967296 1 85 73 false (ps := List.drop 6 qH) (by decide) TreeCert_0_0_1_74_6205
      (qA 4294967296 1 85 89 false (ps := List.drop 7 qH) (by decide) TreeCert_0_0_1_90_7565
      (qA 4294967296 1 85 97 false (ps := List.drop 8 qH) (by decide) TreeCert_0_0_1_98_8245
      (qA 4294967296 1 85 101 false (ps := List.drop 9 qH) (by decide) TreeCert_0_0_1_102_8585
      (qA 4294967296 1 85 109 false (ps := List.drop 10 qH) (by decide) TreeCert_0_0_1_110_9265
      (qA 4294967296 1 85 113 false (ps := List.drop 11 qH) (by decide) TreeCert_0_0_1_114_9605
      (qA 4294967296 1 85 137 false (ps := List.drop 12 qH) (by decide) TreeCert_0_0_1_138_11645
      (qA 4294967296 1 85 149 false (ps := List.drop 13 qH) (by decide) TreeCert_0_0_1_150_12665
      (qA 4294967296 1 85 157 false (ps := List.drop 14 qH) (by decide) TreeCert_0_0_1_158_13345
      (qA 4294967296 1 85 173 false (ps := List.drop 15 qH) (by decide) TreeCert_0_0_1_174_14705
      (qA 4294967296 1 85 181 false (ps := List.drop 16 qH) (by decide) TreeCert_0_0_1_182_15385
      (qA 4294967296 1 85 193 false (ps := List.drop 17 qH) (by decide) TreeCert_0_0_1_194_16405
      (qA 4294967296 1 85 197 false (ps := List.drop 18 qH) (by decide) TreeCert_0_0_1_198_16745
      (qA 4294967296 1 85 229 false (ps := List.drop 19 qH) (by decide) TreeCert_0_0_1_230_19465
      (qA 4294967296 1 85 233 false (ps := List.drop 20 qH) (by decide) TreeCert_0_0_1_234_19805
      (qA 4294967296 1 85 241 false (ps := List.drop 21 qH) (by decide) TreeCert_0_0_1_242_20485
      (qA 4294967296 1 85 257 false (ps := List.drop 22 qH) (by decide) TreeCert_0_0_1_258_21845
      (qA 4294967296 1 85 269 false (ps := List.drop 23 qH) (by decide) TreeCert_0_0_1_270_22865
      (qA 4294967296 1 85 277 false (ps := List.drop 24 qH) (by decide) TreeCert_0_0_1_278_23545
      (qA 4294967296 1 85 281 false (ps := List.drop 25 qH) (by decide) TreeCert_0_0_1_282_23885
      (qA 4294967296 1 85 289 false (ps := List.drop 26 qH) (by decide) TreeCert_0_0_1_290_24565
      (qA 4294967296 1 85 293 false (ps := List.drop 27 qH) (by decide) TreeCert_0_0_1_294_24905
      (qA 4294967296 1 85 313 false (ps := List.drop 28 qH) (by decide) TreeCert_0_0_1_314_26605
      (qA 4294967296 1 85 317 false (ps := List.drop 29 qH) (by decide) TreeCert_0_0_1_318_26945
      (qA 4294967296 1 85 337 false (ps := List.drop 30 qH) (by decide) TreeCert_0_0_1_338_28645
      (qA 4294967296 1 85 349 false (ps := List.drop 31 qH) (by decide) TreeCert_0_0_1_350_29665
      (qA 4294967296 1 85 353 false (ps := List.drop 32 qH) (by decide) TreeCert_0_0_1_354_30005
      (qA 4294967296 1 85 361 false (ps := List.drop 33 qH) (by decide) TreeCert_0_0_1_362_30685
      rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_30_145 : tree 4294967296 false (leaf 4294967296) 2 30 145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_38_185 : tree 4294967296 false (leaf 4294967296) 2 38 185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_42_205 : tree 4294967296 false (leaf 4294967296) 2 42 205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_54_265 : tree 4294967296 false (leaf 4294967296) 2 54 265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_62_305 : tree 4294967296 false (leaf 4294967296) 2 62 305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_74_365 : tree 4294967296 false (leaf 4294967296) 2 74 365 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_90_445 : tree 4294967296 false (leaf 4294967296) 2 90 445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_98_485 : tree 4294967296 false (leaf 4294967296) 2 98 485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_102_505 : tree 4294967296 false (leaf 4294967296) 2 102 505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_110_545 : tree 4294967296 false (leaf 4294967296) 2 110 545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_114_565 : tree 4294967296 false (leaf 4294967296) 2 114 565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_138_685 : tree 4294967296 false (leaf 4294967296) 2 138 685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_150_745 : tree 4294967296 false (leaf 4294967296) 2 150 745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_158_785 : tree 4294967296 false (leaf 4294967296) 2 158 785 = true := by
  decide +kernel

def qK : List Nat := [13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_6_5 : tree 4294967296 false (leaf 4294967296) 3 6 5 = true := by
  exact qL 4294967296 false 2 3 6 5 qK
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 2 5 13 false (ps := List.drop 1 qK) (by decide) TreeCert_0_0_2_14_65
      (qA 4294967296 2 5 17 false (ps := List.drop 2 qK) (by decide) TreeCert_0_0_2_18_85
      (qA 4294967296 2 5 29 false (ps := List.drop 3 qK) (by decide) TreeCert_0_0_2_30_145
      (qA 4294967296 2 5 37 false (ps := List.drop 4 qK) (by decide) TreeCert_0_0_2_38_185
      (qA 4294967296 2 5 41 false (ps := List.drop 5 qK) (by decide) TreeCert_0_0_2_42_205
      (qA 4294967296 2 5 53 false (ps := List.drop 6 qK) (by decide) TreeCert_0_0_2_54_265
      (qA 4294967296 2 5 61 false (ps := List.drop 7 qK) (by decide) TreeCert_0_0_2_62_305
      (qA 4294967296 2 5 73 false (ps := List.drop 8 qK) (by decide) TreeCert_0_0_2_74_365
      (qA 4294967296 2 5 89 false (ps := List.drop 9 qK) (by decide) TreeCert_0_0_2_90_445
      (qA 4294967296 2 5 97 false (ps := List.drop 10 qK) (by decide) TreeCert_0_0_2_98_485
      (qA 4294967296 2 5 101 false (ps := List.drop 11 qK) (by decide) TreeCert_0_0_2_102_505
      (qA 4294967296 2 5 109 false (ps := List.drop 12 qK) (by decide) TreeCert_0_0_2_110_545
      (qA 4294967296 2 5 113 false (ps := List.drop 13 qK) (by decide) TreeCert_0_0_2_114_565
      (qA 4294967296 2 5 137 false (ps := List.drop 14 qK) (by decide) TreeCert_0_0_2_138_685
      (qA 4294967296 2 5 149 false (ps := List.drop 15 qK) (by decide) TreeCert_0_0_2_150_745
      (qA 4294967296 2 5 157 false (ps := List.drop 16 qK) (by decide) TreeCert_0_0_2_158_785
      rfl))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_14_13 : tree 4294967296 false (leaf 4294967296) 3 14 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_18_17 : tree 4294967296 false (leaf 4294967296) 3 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_30_29 : tree 4294967296 false (leaf 4294967296) 3 30 29 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_38_37 : tree 4294967296 false (leaf 4294967296) 3 38 37 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_42_41 : tree 4294967296 false (leaf 4294967296) 3 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_54_53 : tree 4294967296 false (leaf 4294967296) 3 54 53 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_62_61 : tree 4294967296 false (leaf 4294967296) 3 62 61 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_74_73 : tree 4294967296 false (leaf 4294967296) 3 74 73 = true := by
  decide +kernel

def qO : List Nat := [5, 13, 17, 29, 37, 41, 53, 61, 73]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_4_0_1 : tree 4294967296 false (leaf 4294967296) 4 0 1 = true := by
  exact qL 4294967296 false 3 4 0 1 qO
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 3 1 5 false (ps := List.drop 1 qO) (by decide) TreeCert_0_0_3_6_5
      (qA 4294967296 3 1 13 false (ps := List.drop 2 qO) (by decide) TreeCert_0_0_3_14_13
      (qA 4294967296 3 1 17 false (ps := List.drop 3 qO) (by decide) TreeCert_0_0_3_18_17
      (qA 4294967296 3 1 29 false (ps := List.drop 4 qO) (by decide) TreeCert_0_0_3_30_29
      (qA 4294967296 3 1 37 false (ps := List.drop 5 qO) (by decide) TreeCert_0_0_3_38_37
      (qA 4294967296 3 1 41 false (ps := List.drop 6 qO) (by decide) TreeCert_0_0_3_42_41
      (qA 4294967296 3 1 53 false (ps := List.drop 7 qO) (by decide) TreeCert_0_0_3_54_53
      (qA 4294967296 3 1 61 false (ps := List.drop 8 qO) (by decide) TreeCert_0_0_3_62_61
      (qA 4294967296 3 1 73 false (ps := List.drop 9 qO) (by decide) TreeCert_0_0_3_74_73
      rfl)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_20_10659 : tree 4294967296 true (leaf 4294967296) 0 20 10659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_42_23001 : tree 4294967296 true (leaf 4294967296) 0 42 23001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_44_24123 : tree 4294967296 true (leaf 4294967296) 0 44 24123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_60_33099 : tree 4294967296 true (leaf 4294967296) 0 60 33099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_68_37587 : tree 4294967296 true (leaf 4294967296) 0 68 37587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_74_40953 : tree 4294967296 true (leaf 4294967296) 0 74 40953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_84_46563 : tree 4294967296 true (leaf 4294967296) 0 84 46563 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_90_49929 : tree 4294967296 true (leaf 4294967296) 0 90 49929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_98_54417 : tree 4294967296 true (leaf 4294967296) 0 98 54417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_108_60027 : tree 4294967296 true (leaf 4294967296) 0 108 60027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_114_63393 : tree 4294967296 true (leaf 4294967296) 0 114 63393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_132_73491 : tree 4294967296 true (leaf 4294967296) 0 132 73491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_138_76857 : tree 4294967296 true (leaf 4294967296) 0 138 76857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_140_77979 : tree 4294967296 true (leaf 4294967296) 0 140 77979 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_164_91443 : tree 4294967296 true (leaf 4294967296) 0 164 91443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_180_100419 : tree 4294967296 true (leaf 4294967296) 0 180 100419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_194_108273 : tree 4294967296 true (leaf 4294967296) 0 194 108273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_212_118371 : tree 4294967296 true (leaf 4294967296) 0 212 118371 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_228_127347 : tree 4294967296 true (leaf 4294967296) 0 228 127347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_234_130713 : tree 4294967296 true (leaf 4294967296) 0 234 130713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_242_135201 : tree 4294967296 true (leaf 4294967296) 0 242 135201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_252_140811 : tree 4294967296 true (leaf 4294967296) 0 252 140811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_258_144177 : tree 4294967296 true (leaf 4294967296) 0 258 144177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_282_157641 : tree 4294967296 true (leaf 4294967296) 0 282 157641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_284_158763 : tree 4294967296 true (leaf 4294967296) 0 284 158763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_290_162129 : tree 4294967296 true (leaf 4294967296) 0 290 162129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_308_172227 : tree 4294967296 true (leaf 4294967296) 0 308 172227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_314_175593 : tree 4294967296 true (leaf 4294967296) 0 314 175593 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_324_181203 : tree 4294967296 true (leaf 4294967296) 0 324 181203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_332_185691 : tree 4294967296 true (leaf 4294967296) 0 332 185691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_338_189057 : tree 4294967296 true (leaf 4294967296) 0 338 189057 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_348_194667 : tree 4294967296 true (leaf 4294967296) 0 348 194667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_354_198033 : tree 4294967296 true (leaf 4294967296) 0 354 198033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_362_202521 : tree 4294967296 true (leaf 4294967296) 0 362 202521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_380_212619 : tree 4294967296 true (leaf 4294967296) 0 380 212619 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_402_224961 : tree 4294967296 true (leaf 4294967296) 0 402 224961 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_410_229449 : tree 4294967296 true (leaf 4294967296) 0 410 229449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_420_235059 : tree 4294967296 true (leaf 4294967296) 0 420 235059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_434_242913 : tree 4294967296 true (leaf 4294967296) 0 434 242913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_444_248523 : tree 4294967296 true (leaf 4294967296) 0 444 248523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_450_251889 : tree 4294967296 true (leaf 4294967296) 0 450 251889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_458_256377 : tree 4294967296 true (leaf 4294967296) 0 458 256377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_468_261987 : tree 4294967296 true (leaf 4294967296) 0 468 261987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_492_275451 : tree 4294967296 true (leaf 4294967296) 0 492 275451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_500_279939 : tree 4294967296 true (leaf 4294967296) 0 500 279939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_522_292281 : tree 4294967296 true (leaf 4294967296) 0 522 292281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_524_293403 : tree 4294967296 true (leaf 4294967296) 0 524 293403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_530_296769 : tree 4294967296 true (leaf 4294967296) 0 530 296769 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_548_306867 : tree 4294967296 true (leaf 4294967296) 0 548 306867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_564_315843 : tree 4294967296 true (leaf 4294967296) 0 564 315843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_570_319209 : tree 4294967296 true (leaf 4294967296) 0 570 319209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_572_320331 : tree 4294967296 true (leaf 4294967296) 0 572 320331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_578_323697 : tree 4294967296 true (leaf 4294967296) 0 578 323697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_588_329307 : tree 4294967296 true (leaf 4294967296) 0 588 329307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_594_332673 : tree 4294967296 true (leaf 4294967296) 0 594 332673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_602_337161 : tree 4294967296 true (leaf 4294967296) 0 602 337161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_618_346137 : tree 4294967296 true (leaf 4294967296) 0 618 346137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_620_347259 : tree 4294967296 true (leaf 4294967296) 0 620 347259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_642_359601 : tree 4294967296 true (leaf 4294967296) 0 642 359601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_644_360723 : tree 4294967296 true (leaf 4294967296) 0 644 360723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_660_369699 : tree 4294967296 true (leaf 4294967296) 0 660 369699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_668_374187 : tree 4294967296 true (leaf 4294967296) 0 668 374187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_674_377553 : tree 4294967296 true (leaf 4294967296) 0 674 377553 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_684_383163 : tree 4294967296 true (leaf 4294967296) 0 684 383163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_692_387651 : tree 4294967296 true (leaf 4294967296) 0 692 387651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_698_391017 : tree 4294967296 true (leaf 4294967296) 0 698 391017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_714_399993 : tree 4294967296 true (leaf 4294967296) 0 714 399993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_732_410091 : tree 4294967296 true (leaf 4294967296) 0 732 410091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_740_414579 : tree 4294967296 true (leaf 4294967296) 0 740 414579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_762_426921 : tree 4294967296 true (leaf 4294967296) 0 762 426921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_770_431409 : tree 4294967296 true (leaf 4294967296) 0 770 431409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_780_437019 : tree 4294967296 true (leaf 4294967296) 0 780 437019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_788_441507 : tree 4294967296 true (leaf 4294967296) 0 788 441507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_810_453849 : tree 4294967296 true (leaf 4294967296) 0 810 453849 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_812_454971 : tree 4294967296 true (leaf 4294967296) 0 812 454971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_818_458337 : tree 4294967296 true (leaf 4294967296) 0 818 458337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_828_463947 : tree 4294967296 true (leaf 4294967296) 0 828 463947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_842_471801 : tree 4294967296 true (leaf 4294967296) 0 842 471801 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_852_477411 : tree 4294967296 true (leaf 4294967296) 0 852 477411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_858_480777 : tree 4294967296 true (leaf 4294967296) 0 858 480777 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_860_481899 : tree 4294967296 true (leaf 4294967296) 0 860 481899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_882_494241 : tree 4294967296 true (leaf 4294967296) 0 882 494241 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_884_495363 : tree 4294967296 true (leaf 4294967296) 0 884 495363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_900_504339 : tree 4294967296 true (leaf 4294967296) 0 900 504339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_908_508827 : tree 4294967296 true (leaf 4294967296) 0 908 508827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_930_521169 : tree 4294967296 true (leaf 4294967296) 0 930 521169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_938_525657 : tree 4294967296 true (leaf 4294967296) 0 938 525657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_948_531267 : tree 4294967296 true (leaf 4294967296) 0 948 531267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_954_534633 : tree 4294967296 true (leaf 4294967296) 0 954 534633 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_962_539121 : tree 4294967296 true (leaf 4294967296) 0 962 539121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_972_544731 : tree 4294967296 true (leaf 4294967296) 0 972 544731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_978_548097 : tree 4294967296 true (leaf 4294967296) 0 978 548097 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1004_562683 : tree 4294967296 true (leaf 4294967296) 0 1004 562683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1010_566049 : tree 4294967296 true (leaf 4294967296) 0 1010 566049 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1020_571659 : tree 4294967296 true (leaf 4294967296) 0 1020 571659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1034_579513 : tree 4294967296 true (leaf 4294967296) 0 1034 579513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1050_588489 : tree 4294967296 true (leaf 4294967296) 0 1050 588489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1052_589611 : tree 4294967296 true (leaf 4294967296) 0 1052 589611 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1074_601953 : tree 4294967296 true (leaf 4294967296) 0 1074 601953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1082_606441 : tree 4294967296 true (leaf 4294967296) 0 1082 606441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1092_612051 : tree 4294967296 true (leaf 4294967296) 0 1092 612051 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1098_615417 : tree 4294967296 true (leaf 4294967296) 0 1098 615417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1122_628881 : tree 4294967296 true (leaf 4294967296) 0 1122 628881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1124_630003 : tree 4294967296 true (leaf 4294967296) 0 1124 630003 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1130_633369 : tree 4294967296 true (leaf 4294967296) 0 1130 633369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1140_638979 : tree 4294967296 true (leaf 4294967296) 0 1140 638979 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1148_643467 : tree 4294967296 true (leaf 4294967296) 0 1148 643467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1154_646833 : tree 4294967296 true (leaf 4294967296) 0 1154 646833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1164_652443 : tree 4294967296 true (leaf 4294967296) 0 1164 652443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1172_656931 : tree 4294967296 true (leaf 4294967296) 0 1172 656931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1188_665907 : tree 4294967296 true (leaf 4294967296) 0 1188 665907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1194_669273 : tree 4294967296 true (leaf 4294967296) 0 1194 669273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1202_673761 : tree 4294967296 true (leaf 4294967296) 0 1202 673761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1218_682737 : tree 4294967296 true (leaf 4294967296) 0 1218 682737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1220_683859 : tree 4294967296 true (leaf 4294967296) 0 1220 683859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1242_696201 : tree 4294967296 true (leaf 4294967296) 0 1242 696201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1250_700689 : tree 4294967296 true (leaf 4294967296) 0 1250 700689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1260_706299 : tree 4294967296 true (leaf 4294967296) 0 1260 706299 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1274_714153 : tree 4294967296 true (leaf 4294967296) 0 1274 714153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1284_719763 : tree 4294967296 true (leaf 4294967296) 0 1284 719763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1290_723129 : tree 4294967296 true (leaf 4294967296) 0 1290 723129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1292_724251 : tree 4294967296 true (leaf 4294967296) 0 1292 724251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1298_727617 : tree 4294967296 true (leaf 4294967296) 0 1298 727617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1308_733227 : tree 4294967296 true (leaf 4294967296) 0 1308 733227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1322_741081 : tree 4294967296 true (leaf 4294967296) 0 1322 741081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1362_763521 : tree 4294967296 true (leaf 4294967296) 0 1362 763521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1364_764643 : tree 4294967296 true (leaf 4294967296) 0 1364 764643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1370_768009 : tree 4294967296 true (leaf 4294967296) 0 1370 768009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1388_778107 : tree 4294967296 true (leaf 4294967296) 0 1388 778107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1404_787083 : tree 4294967296 true (leaf 4294967296) 0 1404 787083 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1410_790449 : tree 4294967296 true (leaf 4294967296) 0 1410 790449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1412_791571 : tree 4294967296 true (leaf 4294967296) 0 1412 791571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1428_800547 : tree 4294967296 true (leaf 4294967296) 0 1428 800547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1434_803913 : tree 4294967296 true (leaf 4294967296) 0 1434 803913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1452_814011 : tree 4294967296 true (leaf 4294967296) 0 1452 814011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1458_817377 : tree 4294967296 true (leaf 4294967296) 0 1458 817377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1460_818499 : tree 4294967296 true (leaf 4294967296) 0 1460 818499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1482_830841 : tree 4294967296 true (leaf 4294967296) 0 1482 830841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1484_831963 : tree 4294967296 true (leaf 4294967296) 0 1484 831963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1490_835329 : tree 4294967296 true (leaf 4294967296) 0 1490 835329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1500_840939 : tree 4294967296 true (leaf 4294967296) 0 1500 840939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1514_848793 : tree 4294967296 true (leaf 4294967296) 0 1514 848793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1524_854403 : tree 4294967296 true (leaf 4294967296) 0 1524 854403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1532_858891 : tree 4294967296 true (leaf 4294967296) 0 1532 858891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1538_862257 : tree 4294967296 true (leaf 4294967296) 0 1538 862257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1554_871233 : tree 4294967296 true (leaf 4294967296) 0 1554 871233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1572_881331 : tree 4294967296 true (leaf 4294967296) 0 1572 881331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1578_884697 : tree 4294967296 true (leaf 4294967296) 0 1578 884697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1580_885819 : tree 4294967296 true (leaf 4294967296) 0 1580 885819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1602_898161 : tree 4294967296 true (leaf 4294967296) 0 1602 898161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1610_902649 : tree 4294967296 true (leaf 4294967296) 0 1610 902649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1620_908259 : tree 4294967296 true (leaf 4294967296) 0 1620 908259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1628_912747 : tree 4294967296 true (leaf 4294967296) 0 1628 912747 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1634_916113 : tree 4294967296 true (leaf 4294967296) 0 1634 916113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1644_921723 : tree 4294967296 true (leaf 4294967296) 0 1644 921723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1650_925089 : tree 4294967296 true (leaf 4294967296) 0 1650 925089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1658_929577 : tree 4294967296 true (leaf 4294967296) 0 1658 929577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1668_935187 : tree 4294967296 true (leaf 4294967296) 0 1668 935187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1682_943041 : tree 4294967296 true (leaf 4294967296) 0 1682 943041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1692_948651 : tree 4294967296 true (leaf 4294967296) 0 1692 948651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1698_952017 : tree 4294967296 true (leaf 4294967296) 0 1698 952017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1700_953139 : tree 4294967296 true (leaf 4294967296) 0 1700 953139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1722_965481 : tree 4294967296 true (leaf 4294967296) 0 1722 965481 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1724_966603 : tree 4294967296 true (leaf 4294967296) 0 1724 966603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1740_975579 : tree 4294967296 true (leaf 4294967296) 0 1740 975579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1748_980067 : tree 4294967296 true (leaf 4294967296) 0 1748 980067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1754_983433 : tree 4294967296 true (leaf 4294967296) 0 1754 983433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1764_989043 : tree 4294967296 true (leaf 4294967296) 0 1764 989043 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1770_992409 : tree 4294967296 true (leaf 4294967296) 0 1770 992409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1778_996897 : tree 4294967296 true (leaf 4294967296) 0 1778 996897 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1788_1002507 : tree 4294967296 true (leaf 4294967296) 0 1788 1002507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1802_1010361 : tree 4294967296 true (leaf 4294967296) 0 1802 1010361 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1812_1015971 : tree 4294967296 true (leaf 4294967296) 0 1812 1015971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1818_1019337 : tree 4294967296 true (leaf 4294967296) 0 1818 1019337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1820_1020459 : tree 4294967296 true (leaf 4294967296) 0 1820 1020459 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1844_1033923 : tree 4294967296 true (leaf 4294967296) 0 1844 1033923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1850_1037289 : tree 4294967296 true (leaf 4294967296) 0 1850 1037289 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1868_1047387 : tree 4294967296 true (leaf 4294967296) 0 1868 1047387 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1874_1050753 : tree 4294967296 true (leaf 4294967296) 0 1874 1050753 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1890_1059729 : tree 4294967296 true (leaf 4294967296) 0 1890 1059729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1892_1060851 : tree 4294967296 true (leaf 4294967296) 0 1892 1060851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1908_1069827 : tree 4294967296 true (leaf 4294967296) 0 1908 1069827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1914_1073193 : tree 4294967296 true (leaf 4294967296) 0 1914 1073193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1922_1077681 : tree 4294967296 true (leaf 4294967296) 0 1922 1077681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1932_1083291 : tree 4294967296 true (leaf 4294967296) 0 1932 1083291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1962_1100121 : tree 4294967296 true (leaf 4294967296) 0 1962 1100121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1980_1110219 : tree 4294967296 true (leaf 4294967296) 0 1980 1110219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1988_1114707 : tree 4294967296 true (leaf 4294967296) 0 1988 1114707 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1994_1118073 : tree 4294967296 true (leaf 4294967296) 0 1994 1118073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2004_1123683 : tree 4294967296 true (leaf 4294967296) 0 2004 1123683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2012_1128171 : tree 4294967296 true (leaf 4294967296) 0 2012 1128171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2018_1131537 : tree 4294967296 true (leaf 4294967296) 0 2018 1131537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2028_1137147 : tree 4294967296 true (leaf 4294967296) 0 2028 1137147 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2034_1140513 : tree 4294967296 true (leaf 4294967296) 0 2034 1140513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2060_1155099 : tree 4294967296 true (leaf 4294967296) 0 2060 1155099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2082_1167441 : tree 4294967296 true (leaf 4294967296) 0 2082 1167441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2084_1168563 : tree 4294967296 true (leaf 4294967296) 0 2084 1168563 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2090_1171929 : tree 4294967296 true (leaf 4294967296) 0 2090 1171929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2100_1177539 : tree 4294967296 true (leaf 4294967296) 0 2100 1177539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2114_1185393 : tree 4294967296 true (leaf 4294967296) 0 2114 1185393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2130_1194369 : tree 4294967296 true (leaf 4294967296) 0 2130 1194369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2132_1195491 : tree 4294967296 true (leaf 4294967296) 0 2132 1195491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2138_1198857 : tree 4294967296 true (leaf 4294967296) 0 2138 1198857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2148_1204467 : tree 4294967296 true (leaf 4294967296) 0 2148 1204467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2154_1207833 : tree 4294967296 true (leaf 4294967296) 0 2154 1207833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2162_1212321 : tree 4294967296 true (leaf 4294967296) 0 2162 1212321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2180_1222419 : tree 4294967296 true (leaf 4294967296) 0 2180 1222419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2202_1234761 : tree 4294967296 true (leaf 4294967296) 0 2202 1234761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2204_1235883 : tree 4294967296 true (leaf 4294967296) 0 2204 1235883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2210_1239249 : tree 4294967296 true (leaf 4294967296) 0 2210 1239249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2228_1249347 : tree 4294967296 true (leaf 4294967296) 0 2228 1249347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2244_1258323 : tree 4294967296 true (leaf 4294967296) 0 2244 1258323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2252_1262811 : tree 4294967296 true (leaf 4294967296) 0 2252 1262811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2258_1266177 : tree 4294967296 true (leaf 4294967296) 0 2258 1266177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2268_1271787 : tree 4294967296 true (leaf 4294967296) 0 2268 1271787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2274_1275153 : tree 4294967296 true (leaf 4294967296) 0 2274 1275153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2282_1279641 : tree 4294967296 true (leaf 4294967296) 0 2282 1279641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2292_1285251 : tree 4294967296 true (leaf 4294967296) 0 2292 1285251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2298_1288617 : tree 4294967296 true (leaf 4294967296) 0 2298 1288617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2324_1303203 : tree 4294967296 true (leaf 4294967296) 0 2324 1303203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2330_1306569 : tree 4294967296 true (leaf 4294967296) 0 2330 1306569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2340_1312179 : tree 4294967296 true (leaf 4294967296) 0 2340 1312179 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2348_1316667 : tree 4294967296 true (leaf 4294967296) 0 2348 1316667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2364_1325643 : tree 4294967296 true (leaf 4294967296) 0 2364 1325643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2370_1329009 : tree 4294967296 true (leaf 4294967296) 0 2370 1329009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2372_1330131 : tree 4294967296 true (leaf 4294967296) 0 2372 1330131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2378_1333497 : tree 4294967296 true (leaf 4294967296) 0 2378 1333497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2394_1342473 : tree 4294967296 true (leaf 4294967296) 0 2394 1342473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2412_1352571 : tree 4294967296 true (leaf 4294967296) 0 2412 1352571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2418_1355937 : tree 4294967296 true (leaf 4294967296) 0 2418 1355937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2420_1357059 : tree 4294967296 true (leaf 4294967296) 0 2420 1357059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2442_1369401 : tree 4294967296 true (leaf 4294967296) 0 2442 1369401 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2450_1373889 : tree 4294967296 true (leaf 4294967296) 0 2450 1373889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2460_1379499 : tree 4294967296 true (leaf 4294967296) 0 2460 1379499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2468_1383987 : tree 4294967296 true (leaf 4294967296) 0 2468 1383987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2474_1387353 : tree 4294967296 true (leaf 4294967296) 0 2474 1387353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2490_1396329 : tree 4294967296 true (leaf 4294967296) 0 2490 1396329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2492_1397451 : tree 4294967296 true (leaf 4294967296) 0 2492 1397451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2508_1406427 : tree 4294967296 true (leaf 4294967296) 0 2508 1406427 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2522_1414281 : tree 4294967296 true (leaf 4294967296) 0 2522 1414281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2532_1419891 : tree 4294967296 true (leaf 4294967296) 0 2532 1419891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2538_1423257 : tree 4294967296 true (leaf 4294967296) 0 2538 1423257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2540_1424379 : tree 4294967296 true (leaf 4294967296) 0 2540 1424379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2580_1446819 : tree 4294967296 true (leaf 4294967296) 0 2580 1446819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2594_1454673 : tree 4294967296 true (leaf 4294967296) 0 2594 1454673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2604_1460283 : tree 4294967296 true (leaf 4294967296) 0 2604 1460283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2610_1463649 : tree 4294967296 true (leaf 4294967296) 0 2610 1463649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2618_1468137 : tree 4294967296 true (leaf 4294967296) 0 2618 1468137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2628_1473747 : tree 4294967296 true (leaf 4294967296) 0 2628 1473747 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2634_1477113 : tree 4294967296 true (leaf 4294967296) 0 2634 1477113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2642_1481601 : tree 4294967296 true (leaf 4294967296) 0 2642 1481601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2658_1490577 : tree 4294967296 true (leaf 4294967296) 0 2658 1490577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2660_1491699 : tree 4294967296 true (leaf 4294967296) 0 2660 1491699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2684_1505163 : tree 4294967296 true (leaf 4294967296) 0 2684 1505163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2690_1508529 : tree 4294967296 true (leaf 4294967296) 0 2690 1508529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2700_1514139 : tree 4294967296 true (leaf 4294967296) 0 2700 1514139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2708_1518627 : tree 4294967296 true (leaf 4294967296) 0 2708 1518627 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2714_1521993 : tree 4294967296 true (leaf 4294967296) 0 2714 1521993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2730_1530969 : tree 4294967296 true (leaf 4294967296) 0 2730 1530969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2732_1532091 : tree 4294967296 true (leaf 4294967296) 0 2732 1532091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2748_1541067 : tree 4294967296 true (leaf 4294967296) 0 2748 1541067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2754_1544433 : tree 4294967296 true (leaf 4294967296) 0 2754 1544433 = true := by
  decide +kernel

def qB : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617, 2627, 2633, 2641, 2657, 2659, 2683, 2689, 2699, 2707, 2713, 2729, 2731, 2747, 2753]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_18_561 : tree 4294967296 true (leaf 4294967296) 1 18 561 = true := by
  exact qL 4294967296 true 0 1 18 561 qB
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 0 561 19 true (ps := List.drop 1 qB) (by decide) TreeCert_1_0_0_20_10659
      (qA 4294967296 0 561 41 true (ps := List.drop 2 qB) (by decide) TreeCert_1_0_0_42_23001
      (qA 4294967296 0 561 43 true (ps := List.drop 3 qB) (by decide) TreeCert_1_0_0_44_24123
      (qA 4294967296 0 561 59 true (ps := List.drop 4 qB) (by decide) TreeCert_1_0_0_60_33099
      (qA 4294967296 0 561 67 true (ps := List.drop 5 qB) (by decide) TreeCert_1_0_0_68_37587
      (qA 4294967296 0 561 73 true (ps := List.drop 6 qB) (by decide) TreeCert_1_0_0_74_40953
      (qA 4294967296 0 561 83 true (ps := List.drop 7 qB) (by decide) TreeCert_1_0_0_84_46563
      (qA 4294967296 0 561 89 true (ps := List.drop 8 qB) (by decide) TreeCert_1_0_0_90_49929
      (qA 4294967296 0 561 97 true (ps := List.drop 9 qB) (by decide) TreeCert_1_0_0_98_54417
      (qA 4294967296 0 561 107 true (ps := List.drop 10 qB) (by decide) TreeCert_1_0_0_108_60027
      (qA 4294967296 0 561 113 true (ps := List.drop 11 qB) (by decide) TreeCert_1_0_0_114_63393
      (qA 4294967296 0 561 131 true (ps := List.drop 12 qB) (by decide) TreeCert_1_0_0_132_73491
      (qA 4294967296 0 561 137 true (ps := List.drop 13 qB) (by decide) TreeCert_1_0_0_138_76857
      (qA 4294967296 0 561 139 true (ps := List.drop 14 qB) (by decide) TreeCert_1_0_0_140_77979
      (qA 4294967296 0 561 163 true (ps := List.drop 15 qB) (by decide) TreeCert_1_0_0_164_91443
      (qA 4294967296 0 561 179 true (ps := List.drop 16 qB) (by decide) TreeCert_1_0_0_180_100419
      (qA 4294967296 0 561 193 true (ps := List.drop 17 qB) (by decide) TreeCert_1_0_0_194_108273
      (qA 4294967296 0 561 211 true (ps := List.drop 18 qB) (by decide) TreeCert_1_0_0_212_118371
      (qA 4294967296 0 561 227 true (ps := List.drop 19 qB) (by decide) TreeCert_1_0_0_228_127347
      (qA 4294967296 0 561 233 true (ps := List.drop 20 qB) (by decide) TreeCert_1_0_0_234_130713
      (qA 4294967296 0 561 241 true (ps := List.drop 21 qB) (by decide) TreeCert_1_0_0_242_135201
      (qA 4294967296 0 561 251 true (ps := List.drop 22 qB) (by decide) TreeCert_1_0_0_252_140811
      (qA 4294967296 0 561 257 true (ps := List.drop 23 qB) (by decide) TreeCert_1_0_0_258_144177
      (qA 4294967296 0 561 281 true (ps := List.drop 24 qB) (by decide) TreeCert_1_0_0_282_157641
      (qA 4294967296 0 561 283 true (ps := List.drop 25 qB) (by decide) TreeCert_1_0_0_284_158763
      (qA 4294967296 0 561 289 true (ps := List.drop 26 qB) (by decide) TreeCert_1_0_0_290_162129
      (qA 4294967296 0 561 307 true (ps := List.drop 27 qB) (by decide) TreeCert_1_0_0_308_172227
      (qA 4294967296 0 561 313 true (ps := List.drop 28 qB) (by decide) TreeCert_1_0_0_314_175593
      (qA 4294967296 0 561 323 true (ps := List.drop 29 qB) (by decide) TreeCert_1_0_0_324_181203
      (qA 4294967296 0 561 331 true (ps := List.drop 30 qB) (by decide) TreeCert_1_0_0_332_185691
      (qA 4294967296 0 561 337 true (ps := List.drop 31 qB) (by decide) TreeCert_1_0_0_338_189057
      (qA 4294967296 0 561 347 true (ps := List.drop 32 qB) (by decide) TreeCert_1_0_0_348_194667
      (qA 4294967296 0 561 353 true (ps := List.drop 33 qB) (by decide) TreeCert_1_0_0_354_198033
      (qA 4294967296 0 561 361 true (ps := List.drop 34 qB) (by decide) TreeCert_1_0_0_362_202521
      (qA 4294967296 0 561 379 true (ps := List.drop 35 qB) (by decide) TreeCert_1_0_0_380_212619
      (qA 4294967296 0 561 401 true (ps := List.drop 36 qB) (by decide) TreeCert_1_0_0_402_224961
      (qA 4294967296 0 561 409 true (ps := List.drop 37 qB) (by decide) TreeCert_1_0_0_410_229449
      (qA 4294967296 0 561 419 true (ps := List.drop 38 qB) (by decide) TreeCert_1_0_0_420_235059
      (qA 4294967296 0 561 433 true (ps := List.drop 39 qB) (by decide) TreeCert_1_0_0_434_242913
      (qA 4294967296 0 561 443 true (ps := List.drop 40 qB) (by decide) TreeCert_1_0_0_444_248523
      (qA 4294967296 0 561 449 true (ps := List.drop 41 qB) (by decide) TreeCert_1_0_0_450_251889
      (qA 4294967296 0 561 457 true (ps := List.drop 42 qB) (by decide) TreeCert_1_0_0_458_256377
      (qA 4294967296 0 561 467 true (ps := List.drop 43 qB) (by decide) TreeCert_1_0_0_468_261987
      (qA 4294967296 0 561 491 true (ps := List.drop 44 qB) (by decide) TreeCert_1_0_0_492_275451
      (qA 4294967296 0 561 499 true (ps := List.drop 45 qB) (by decide) TreeCert_1_0_0_500_279939
      (qA 4294967296 0 561 521 true (ps := List.drop 46 qB) (by decide) TreeCert_1_0_0_522_292281
      (qA 4294967296 0 561 523 true (ps := List.drop 47 qB) (by decide) TreeCert_1_0_0_524_293403
      (qA 4294967296 0 561 529 true (ps := List.drop 48 qB) (by decide) TreeCert_1_0_0_530_296769
      (qA 4294967296 0 561 547 true (ps := List.drop 49 qB) (by decide) TreeCert_1_0_0_548_306867
      (qA 4294967296 0 561 563 true (ps := List.drop 50 qB) (by decide) TreeCert_1_0_0_564_315843
      (qA 4294967296 0 561 569 true (ps := List.drop 51 qB) (by decide) TreeCert_1_0_0_570_319209
      (qA 4294967296 0 561 571 true (ps := List.drop 52 qB) (by decide) TreeCert_1_0_0_572_320331
      (qA 4294967296 0 561 577 true (ps := List.drop 53 qB) (by decide) TreeCert_1_0_0_578_323697
      (qA 4294967296 0 561 587 true (ps := List.drop 54 qB) (by decide) TreeCert_1_0_0_588_329307
      (qA 4294967296 0 561 593 true (ps := List.drop 55 qB) (by decide) TreeCert_1_0_0_594_332673
      (qA 4294967296 0 561 601 true (ps := List.drop 56 qB) (by decide) TreeCert_1_0_0_602_337161
      (qA 4294967296 0 561 617 true (ps := List.drop 57 qB) (by decide) TreeCert_1_0_0_618_346137
      (qA 4294967296 0 561 619 true (ps := List.drop 58 qB) (by decide) TreeCert_1_0_0_620_347259
      (qA 4294967296 0 561 641 true (ps := List.drop 59 qB) (by decide) TreeCert_1_0_0_642_359601
      (qA 4294967296 0 561 643 true (ps := List.drop 60 qB) (by decide) TreeCert_1_0_0_644_360723
      (qA 4294967296 0 561 659 true (ps := List.drop 61 qB) (by decide) TreeCert_1_0_0_660_369699
      (qA 4294967296 0 561 667 true (ps := List.drop 62 qB) (by decide) TreeCert_1_0_0_668_374187
      (qA 4294967296 0 561 673 true (ps := List.drop 63 qB) (by decide) TreeCert_1_0_0_674_377553
      (qA 4294967296 0 561 683 true (ps := List.drop 64 qB) (by decide) TreeCert_1_0_0_684_383163
      (qA 4294967296 0 561 691 true (ps := List.drop 65 qB) (by decide) TreeCert_1_0_0_692_387651
      (qA 4294967296 0 561 697 true (ps := List.drop 66 qB) (by decide) TreeCert_1_0_0_698_391017
      (qA 4294967296 0 561 713 true (ps := List.drop 67 qB) (by decide) TreeCert_1_0_0_714_399993
      (qA 4294967296 0 561 731 true (ps := List.drop 68 qB) (by decide) TreeCert_1_0_0_732_410091
      (qA 4294967296 0 561 739 true (ps := List.drop 69 qB) (by decide) TreeCert_1_0_0_740_414579
      (qA 4294967296 0 561 761 true (ps := List.drop 70 qB) (by decide) TreeCert_1_0_0_762_426921
      (qA 4294967296 0 561 769 true (ps := List.drop 71 qB) (by decide) TreeCert_1_0_0_770_431409
      (qA 4294967296 0 561 779 true (ps := List.drop 72 qB) (by decide) TreeCert_1_0_0_780_437019
      (qA 4294967296 0 561 787 true (ps := List.drop 73 qB) (by decide) TreeCert_1_0_0_788_441507
      (qA 4294967296 0 561 809 true (ps := List.drop 74 qB) (by decide) TreeCert_1_0_0_810_453849
      (qA 4294967296 0 561 811 true (ps := List.drop 75 qB) (by decide) TreeCert_1_0_0_812_454971
      (qA 4294967296 0 561 817 true (ps := List.drop 76 qB) (by decide) TreeCert_1_0_0_818_458337
      (qA 4294967296 0 561 827 true (ps := List.drop 77 qB) (by decide) TreeCert_1_0_0_828_463947
      (qA 4294967296 0 561 841 true (ps := List.drop 78 qB) (by decide) TreeCert_1_0_0_842_471801
      (qA 4294967296 0 561 851 true (ps := List.drop 79 qB) (by decide) TreeCert_1_0_0_852_477411
      (qA 4294967296 0 561 857 true (ps := List.drop 80 qB) (by decide) TreeCert_1_0_0_858_480777
      (qA 4294967296 0 561 859 true (ps := List.drop 81 qB) (by decide) TreeCert_1_0_0_860_481899
      (qA 4294967296 0 561 881 true (ps := List.drop 82 qB) (by decide) TreeCert_1_0_0_882_494241
      (qA 4294967296 0 561 883 true (ps := List.drop 83 qB) (by decide) TreeCert_1_0_0_884_495363
      (qA 4294967296 0 561 899 true (ps := List.drop 84 qB) (by decide) TreeCert_1_0_0_900_504339
      (qA 4294967296 0 561 907 true (ps := List.drop 85 qB) (by decide) TreeCert_1_0_0_908_508827
      (qA 4294967296 0 561 929 true (ps := List.drop 86 qB) (by decide) TreeCert_1_0_0_930_521169
      (qA 4294967296 0 561 937 true (ps := List.drop 87 qB) (by decide) TreeCert_1_0_0_938_525657
      (qA 4294967296 0 561 947 true (ps := List.drop 88 qB) (by decide) TreeCert_1_0_0_948_531267
      (qA 4294967296 0 561 953 true (ps := List.drop 89 qB) (by decide) TreeCert_1_0_0_954_534633
      (qA 4294967296 0 561 961 true (ps := List.drop 90 qB) (by decide) TreeCert_1_0_0_962_539121
      (qA 4294967296 0 561 971 true (ps := List.drop 91 qB) (by decide) TreeCert_1_0_0_972_544731
      (qA 4294967296 0 561 977 true (ps := List.drop 92 qB) (by decide) TreeCert_1_0_0_978_548097
      (qA 4294967296 0 561 1003 true (ps := List.drop 93 qB) (by decide) TreeCert_1_0_0_1004_562683
      (qA 4294967296 0 561 1009 true (ps := List.drop 94 qB) (by decide) TreeCert_1_0_0_1010_566049
      (qA 4294967296 0 561 1019 true (ps := List.drop 95 qB) (by decide) TreeCert_1_0_0_1020_571659
      (qA 4294967296 0 561 1033 true (ps := List.drop 96 qB) (by decide) TreeCert_1_0_0_1034_579513
      (qA 4294967296 0 561 1049 true (ps := List.drop 97 qB) (by decide) TreeCert_1_0_0_1050_588489
      (qA 4294967296 0 561 1051 true (ps := List.drop 98 qB) (by decide) TreeCert_1_0_0_1052_589611
      (qA 4294967296 0 561 1073 true (ps := List.drop 99 qB) (by decide) TreeCert_1_0_0_1074_601953
      (qA 4294967296 0 561 1081 true (ps := List.drop 100 qB) (by decide) TreeCert_1_0_0_1082_606441
      (qA 4294967296 0 561 1091 true (ps := List.drop 101 qB) (by decide) TreeCert_1_0_0_1092_612051
      (qA 4294967296 0 561 1097 true (ps := List.drop 102 qB) (by decide) TreeCert_1_0_0_1098_615417
      (qA 4294967296 0 561 1121 true (ps := List.drop 103 qB) (by decide) TreeCert_1_0_0_1122_628881
      (qA 4294967296 0 561 1123 true (ps := List.drop 104 qB) (by decide) TreeCert_1_0_0_1124_630003
      (qA 4294967296 0 561 1129 true (ps := List.drop 105 qB) (by decide) TreeCert_1_0_0_1130_633369
      (qA 4294967296 0 561 1139 true (ps := List.drop 106 qB) (by decide) TreeCert_1_0_0_1140_638979
      (qA 4294967296 0 561 1147 true (ps := List.drop 107 qB) (by decide) TreeCert_1_0_0_1148_643467
      (qA 4294967296 0 561 1153 true (ps := List.drop 108 qB) (by decide) TreeCert_1_0_0_1154_646833
      (qA 4294967296 0 561 1163 true (ps := List.drop 109 qB) (by decide) TreeCert_1_0_0_1164_652443
      (qA 4294967296 0 561 1171 true (ps := List.drop 110 qB) (by decide) TreeCert_1_0_0_1172_656931
      (qA 4294967296 0 561 1187 true (ps := List.drop 111 qB) (by decide) TreeCert_1_0_0_1188_665907
      (qA 4294967296 0 561 1193 true (ps := List.drop 112 qB) (by decide) TreeCert_1_0_0_1194_669273
      (qA 4294967296 0 561 1201 true (ps := List.drop 113 qB) (by decide) TreeCert_1_0_0_1202_673761
      (qA 4294967296 0 561 1217 true (ps := List.drop 114 qB) (by decide) TreeCert_1_0_0_1218_682737
      (qA 4294967296 0 561 1219 true (ps := List.drop 115 qB) (by decide) TreeCert_1_0_0_1220_683859
      (qA 4294967296 0 561 1241 true (ps := List.drop 116 qB) (by decide) TreeCert_1_0_0_1242_696201
      (qA 4294967296 0 561 1249 true (ps := List.drop 117 qB) (by decide) TreeCert_1_0_0_1250_700689
      (qA 4294967296 0 561 1259 true (ps := List.drop 118 qB) (by decide) TreeCert_1_0_0_1260_706299
      (qA 4294967296 0 561 1273 true (ps := List.drop 119 qB) (by decide) TreeCert_1_0_0_1274_714153
      (qA 4294967296 0 561 1283 true (ps := List.drop 120 qB) (by decide) TreeCert_1_0_0_1284_719763
      (qA 4294967296 0 561 1289 true (ps := List.drop 121 qB) (by decide) TreeCert_1_0_0_1290_723129
      (qA 4294967296 0 561 1291 true (ps := List.drop 122 qB) (by decide) TreeCert_1_0_0_1292_724251
      (qA 4294967296 0 561 1297 true (ps := List.drop 123 qB) (by decide) TreeCert_1_0_0_1298_727617
      (qA 4294967296 0 561 1307 true (ps := List.drop 124 qB) (by decide) TreeCert_1_0_0_1308_733227
      (qA 4294967296 0 561 1321 true (ps := List.drop 125 qB) (by decide) TreeCert_1_0_0_1322_741081
      (qA 4294967296 0 561 1361 true (ps := List.drop 126 qB) (by decide) TreeCert_1_0_0_1362_763521
      (qA 4294967296 0 561 1363 true (ps := List.drop 127 qB) (by decide) TreeCert_1_0_0_1364_764643
      (qA 4294967296 0 561 1369 true (ps := List.drop 128 qB) (by decide) TreeCert_1_0_0_1370_768009
      (qA 4294967296 0 561 1387 true (ps := List.drop 129 qB) (by decide) TreeCert_1_0_0_1388_778107
      (qA 4294967296 0 561 1403 true (ps := List.drop 130 qB) (by decide) TreeCert_1_0_0_1404_787083
      (qA 4294967296 0 561 1409 true (ps := List.drop 131 qB) (by decide) TreeCert_1_0_0_1410_790449
      (qA 4294967296 0 561 1411 true (ps := List.drop 132 qB) (by decide) TreeCert_1_0_0_1412_791571
      (qA 4294967296 0 561 1427 true (ps := List.drop 133 qB) (by decide) TreeCert_1_0_0_1428_800547
      (qA 4294967296 0 561 1433 true (ps := List.drop 134 qB) (by decide) TreeCert_1_0_0_1434_803913
      (qA 4294967296 0 561 1451 true (ps := List.drop 135 qB) (by decide) TreeCert_1_0_0_1452_814011
      (qA 4294967296 0 561 1457 true (ps := List.drop 136 qB) (by decide) TreeCert_1_0_0_1458_817377
      (qA 4294967296 0 561 1459 true (ps := List.drop 137 qB) (by decide) TreeCert_1_0_0_1460_818499
      (qA 4294967296 0 561 1481 true (ps := List.drop 138 qB) (by decide) TreeCert_1_0_0_1482_830841
      (qA 4294967296 0 561 1483 true (ps := List.drop 139 qB) (by decide) TreeCert_1_0_0_1484_831963
      (qA 4294967296 0 561 1489 true (ps := List.drop 140 qB) (by decide) TreeCert_1_0_0_1490_835329
      (qA 4294967296 0 561 1499 true (ps := List.drop 141 qB) (by decide) TreeCert_1_0_0_1500_840939
      (qA 4294967296 0 561 1513 true (ps := List.drop 142 qB) (by decide) TreeCert_1_0_0_1514_848793
      (qA 4294967296 0 561 1523 true (ps := List.drop 143 qB) (by decide) TreeCert_1_0_0_1524_854403
      (qA 4294967296 0 561 1531 true (ps := List.drop 144 qB) (by decide) TreeCert_1_0_0_1532_858891
      (qA 4294967296 0 561 1537 true (ps := List.drop 145 qB) (by decide) TreeCert_1_0_0_1538_862257
      (qA 4294967296 0 561 1553 true (ps := List.drop 146 qB) (by decide) TreeCert_1_0_0_1554_871233
      (qA 4294967296 0 561 1571 true (ps := List.drop 147 qB) (by decide) TreeCert_1_0_0_1572_881331
      (qA 4294967296 0 561 1577 true (ps := List.drop 148 qB) (by decide) TreeCert_1_0_0_1578_884697
      (qA 4294967296 0 561 1579 true (ps := List.drop 149 qB) (by decide) TreeCert_1_0_0_1580_885819
      (qA 4294967296 0 561 1601 true (ps := List.drop 150 qB) (by decide) TreeCert_1_0_0_1602_898161
      (qA 4294967296 0 561 1609 true (ps := List.drop 151 qB) (by decide) TreeCert_1_0_0_1610_902649
      (qA 4294967296 0 561 1619 true (ps := List.drop 152 qB) (by decide) TreeCert_1_0_0_1620_908259
      (qA 4294967296 0 561 1627 true (ps := List.drop 153 qB) (by decide) TreeCert_1_0_0_1628_912747
      (qA 4294967296 0 561 1633 true (ps := List.drop 154 qB) (by decide) TreeCert_1_0_0_1634_916113
      (qA 4294967296 0 561 1643 true (ps := List.drop 155 qB) (by decide) TreeCert_1_0_0_1644_921723
      (qA 4294967296 0 561 1649 true (ps := List.drop 156 qB) (by decide) TreeCert_1_0_0_1650_925089
      (qA 4294967296 0 561 1657 true (ps := List.drop 157 qB) (by decide) TreeCert_1_0_0_1658_929577
      (qA 4294967296 0 561 1667 true (ps := List.drop 158 qB) (by decide) TreeCert_1_0_0_1668_935187
      (qA 4294967296 0 561 1681 true (ps := List.drop 159 qB) (by decide) TreeCert_1_0_0_1682_943041
      (qA 4294967296 0 561 1691 true (ps := List.drop 160 qB) (by decide) TreeCert_1_0_0_1692_948651
      (qA 4294967296 0 561 1697 true (ps := List.drop 161 qB) (by decide) TreeCert_1_0_0_1698_952017
      (qA 4294967296 0 561 1699 true (ps := List.drop 162 qB) (by decide) TreeCert_1_0_0_1700_953139
      (qA 4294967296 0 561 1721 true (ps := List.drop 163 qB) (by decide) TreeCert_1_0_0_1722_965481
      (qA 4294967296 0 561 1723 true (ps := List.drop 164 qB) (by decide) TreeCert_1_0_0_1724_966603
      (qA 4294967296 0 561 1739 true (ps := List.drop 165 qB) (by decide) TreeCert_1_0_0_1740_975579
      (qA 4294967296 0 561 1747 true (ps := List.drop 166 qB) (by decide) TreeCert_1_0_0_1748_980067
      (qA 4294967296 0 561 1753 true (ps := List.drop 167 qB) (by decide) TreeCert_1_0_0_1754_983433
      (qA 4294967296 0 561 1763 true (ps := List.drop 168 qB) (by decide) TreeCert_1_0_0_1764_989043
      (qA 4294967296 0 561 1769 true (ps := List.drop 169 qB) (by decide) TreeCert_1_0_0_1770_992409
      (qA 4294967296 0 561 1777 true (ps := List.drop 170 qB) (by decide) TreeCert_1_0_0_1778_996897
      (qA 4294967296 0 561 1787 true (ps := List.drop 171 qB) (by decide) TreeCert_1_0_0_1788_1002507
      (qA 4294967296 0 561 1801 true (ps := List.drop 172 qB) (by decide) TreeCert_1_0_0_1802_1010361
      (qA 4294967296 0 561 1811 true (ps := List.drop 173 qB) (by decide) TreeCert_1_0_0_1812_1015971
      (qA 4294967296 0 561 1817 true (ps := List.drop 174 qB) (by decide) TreeCert_1_0_0_1818_1019337
      (qA 4294967296 0 561 1819 true (ps := List.drop 175 qB) (by decide) TreeCert_1_0_0_1820_1020459
      (qA 4294967296 0 561 1843 true (ps := List.drop 176 qB) (by decide) TreeCert_1_0_0_1844_1033923
      (qA 4294967296 0 561 1849 true (ps := List.drop 177 qB) (by decide) TreeCert_1_0_0_1850_1037289
      (qA 4294967296 0 561 1867 true (ps := List.drop 178 qB) (by decide) TreeCert_1_0_0_1868_1047387
      (qA 4294967296 0 561 1873 true (ps := List.drop 179 qB) (by decide) TreeCert_1_0_0_1874_1050753
      (qA 4294967296 0 561 1889 true (ps := List.drop 180 qB) (by decide) TreeCert_1_0_0_1890_1059729
      (qA 4294967296 0 561 1891 true (ps := List.drop 181 qB) (by decide) TreeCert_1_0_0_1892_1060851
      (qA 4294967296 0 561 1907 true (ps := List.drop 182 qB) (by decide) TreeCert_1_0_0_1908_1069827
      (qA 4294967296 0 561 1913 true (ps := List.drop 183 qB) (by decide) TreeCert_1_0_0_1914_1073193
      (qA 4294967296 0 561 1921 true (ps := List.drop 184 qB) (by decide) TreeCert_1_0_0_1922_1077681
      (qA 4294967296 0 561 1931 true (ps := List.drop 185 qB) (by decide) TreeCert_1_0_0_1932_1083291
      (qA 4294967296 0 561 1961 true (ps := List.drop 186 qB) (by decide) TreeCert_1_0_0_1962_1100121
      (qA 4294967296 0 561 1979 true (ps := List.drop 187 qB) (by decide) TreeCert_1_0_0_1980_1110219
      (qA 4294967296 0 561 1987 true (ps := List.drop 188 qB) (by decide) TreeCert_1_0_0_1988_1114707
      (qA 4294967296 0 561 1993 true (ps := List.drop 189 qB) (by decide) TreeCert_1_0_0_1994_1118073
      (qA 4294967296 0 561 2003 true (ps := List.drop 190 qB) (by decide) TreeCert_1_0_0_2004_1123683
      (qA 4294967296 0 561 2011 true (ps := List.drop 191 qB) (by decide) TreeCert_1_0_0_2012_1128171
      (qA 4294967296 0 561 2017 true (ps := List.drop 192 qB) (by decide) TreeCert_1_0_0_2018_1131537
      (qA 4294967296 0 561 2027 true (ps := List.drop 193 qB) (by decide) TreeCert_1_0_0_2028_1137147
      (qA 4294967296 0 561 2033 true (ps := List.drop 194 qB) (by decide) TreeCert_1_0_0_2034_1140513
      (qA 4294967296 0 561 2059 true (ps := List.drop 195 qB) (by decide) TreeCert_1_0_0_2060_1155099
      (qA 4294967296 0 561 2081 true (ps := List.drop 196 qB) (by decide) TreeCert_1_0_0_2082_1167441
      (qA 4294967296 0 561 2083 true (ps := List.drop 197 qB) (by decide) TreeCert_1_0_0_2084_1168563
      (qA 4294967296 0 561 2089 true (ps := List.drop 198 qB) (by decide) TreeCert_1_0_0_2090_1171929
      (qA 4294967296 0 561 2099 true (ps := List.drop 199 qB) (by decide) TreeCert_1_0_0_2100_1177539
      (qA 4294967296 0 561 2113 true (ps := List.drop 200 qB) (by decide) TreeCert_1_0_0_2114_1185393
      (qA 4294967296 0 561 2129 true (ps := List.drop 201 qB) (by decide) TreeCert_1_0_0_2130_1194369
      (qA 4294967296 0 561 2131 true (ps := List.drop 202 qB) (by decide) TreeCert_1_0_0_2132_1195491
      (qA 4294967296 0 561 2137 true (ps := List.drop 203 qB) (by decide) TreeCert_1_0_0_2138_1198857
      (qA 4294967296 0 561 2147 true (ps := List.drop 204 qB) (by decide) TreeCert_1_0_0_2148_1204467
      (qA 4294967296 0 561 2153 true (ps := List.drop 205 qB) (by decide) TreeCert_1_0_0_2154_1207833
      (qA 4294967296 0 561 2161 true (ps := List.drop 206 qB) (by decide) TreeCert_1_0_0_2162_1212321
      (qA 4294967296 0 561 2179 true (ps := List.drop 207 qB) (by decide) TreeCert_1_0_0_2180_1222419
      (qA 4294967296 0 561 2201 true (ps := List.drop 208 qB) (by decide) TreeCert_1_0_0_2202_1234761
      (qA 4294967296 0 561 2203 true (ps := List.drop 209 qB) (by decide) TreeCert_1_0_0_2204_1235883
      (qA 4294967296 0 561 2209 true (ps := List.drop 210 qB) (by decide) TreeCert_1_0_0_2210_1239249
      (qA 4294967296 0 561 2227 true (ps := List.drop 211 qB) (by decide) TreeCert_1_0_0_2228_1249347
      (qA 4294967296 0 561 2243 true (ps := List.drop 212 qB) (by decide) TreeCert_1_0_0_2244_1258323
      (qA 4294967296 0 561 2251 true (ps := List.drop 213 qB) (by decide) TreeCert_1_0_0_2252_1262811
      (qA 4294967296 0 561 2257 true (ps := List.drop 214 qB) (by decide) TreeCert_1_0_0_2258_1266177
      (qA 4294967296 0 561 2267 true (ps := List.drop 215 qB) (by decide) TreeCert_1_0_0_2268_1271787
      (qA 4294967296 0 561 2273 true (ps := List.drop 216 qB) (by decide) TreeCert_1_0_0_2274_1275153
      (qA 4294967296 0 561 2281 true (ps := List.drop 217 qB) (by decide) TreeCert_1_0_0_2282_1279641
      (qA 4294967296 0 561 2291 true (ps := List.drop 218 qB) (by decide) TreeCert_1_0_0_2292_1285251
      (qA 4294967296 0 561 2297 true (ps := List.drop 219 qB) (by decide) TreeCert_1_0_0_2298_1288617
      (qA 4294967296 0 561 2323 true (ps := List.drop 220 qB) (by decide) TreeCert_1_0_0_2324_1303203
      (qA 4294967296 0 561 2329 true (ps := List.drop 221 qB) (by decide) TreeCert_1_0_0_2330_1306569
      (qA 4294967296 0 561 2339 true (ps := List.drop 222 qB) (by decide) TreeCert_1_0_0_2340_1312179
      (qA 4294967296 0 561 2347 true (ps := List.drop 223 qB) (by decide) TreeCert_1_0_0_2348_1316667
      (qA 4294967296 0 561 2363 true (ps := List.drop 224 qB) (by decide) TreeCert_1_0_0_2364_1325643
      (qA 4294967296 0 561 2369 true (ps := List.drop 225 qB) (by decide) TreeCert_1_0_0_2370_1329009
      (qA 4294967296 0 561 2371 true (ps := List.drop 226 qB) (by decide) TreeCert_1_0_0_2372_1330131
      (qA 4294967296 0 561 2377 true (ps := List.drop 227 qB) (by decide) TreeCert_1_0_0_2378_1333497
      (qA 4294967296 0 561 2393 true (ps := List.drop 228 qB) (by decide) TreeCert_1_0_0_2394_1342473
      (qA 4294967296 0 561 2411 true (ps := List.drop 229 qB) (by decide) TreeCert_1_0_0_2412_1352571
      (qA 4294967296 0 561 2417 true (ps := List.drop 230 qB) (by decide) TreeCert_1_0_0_2418_1355937
      (qA 4294967296 0 561 2419 true (ps := List.drop 231 qB) (by decide) TreeCert_1_0_0_2420_1357059
      (qA 4294967296 0 561 2441 true (ps := List.drop 232 qB) (by decide) TreeCert_1_0_0_2442_1369401
      (qA 4294967296 0 561 2449 true (ps := List.drop 233 qB) (by decide) TreeCert_1_0_0_2450_1373889
      (qA 4294967296 0 561 2459 true (ps := List.drop 234 qB) (by decide) TreeCert_1_0_0_2460_1379499
      (qA 4294967296 0 561 2467 true (ps := List.drop 235 qB) (by decide) TreeCert_1_0_0_2468_1383987
      (qA 4294967296 0 561 2473 true (ps := List.drop 236 qB) (by decide) TreeCert_1_0_0_2474_1387353
      (qA 4294967296 0 561 2489 true (ps := List.drop 237 qB) (by decide) TreeCert_1_0_0_2490_1396329
      (qA 4294967296 0 561 2491 true (ps := List.drop 238 qB) (by decide) TreeCert_1_0_0_2492_1397451
      (qA 4294967296 0 561 2507 true (ps := List.drop 239 qB) (by decide) TreeCert_1_0_0_2508_1406427
      (qA 4294967296 0 561 2521 true (ps := List.drop 240 qB) (by decide) TreeCert_1_0_0_2522_1414281
      (qA 4294967296 0 561 2531 true (ps := List.drop 241 qB) (by decide) TreeCert_1_0_0_2532_1419891
      (qA 4294967296 0 561 2537 true (ps := List.drop 242 qB) (by decide) TreeCert_1_0_0_2538_1423257
      (qA 4294967296 0 561 2539 true (ps := List.drop 243 qB) (by decide) TreeCert_1_0_0_2540_1424379
      (qA 4294967296 0 561 2579 true (ps := List.drop 244 qB) (by decide) TreeCert_1_0_0_2580_1446819
      (qA 4294967296 0 561 2593 true (ps := List.drop 245 qB) (by decide) TreeCert_1_0_0_2594_1454673
      (qA 4294967296 0 561 2603 true (ps := List.drop 246 qB) (by decide) TreeCert_1_0_0_2604_1460283
      (qA 4294967296 0 561 2609 true (ps := List.drop 247 qB) (by decide) TreeCert_1_0_0_2610_1463649
      (qA 4294967296 0 561 2617 true (ps := List.drop 248 qB) (by decide) TreeCert_1_0_0_2618_1468137
      (qA 4294967296 0 561 2627 true (ps := List.drop 249 qB) (by decide) TreeCert_1_0_0_2628_1473747
      (qA 4294967296 0 561 2633 true (ps := List.drop 250 qB) (by decide) TreeCert_1_0_0_2634_1477113
      (qA 4294967296 0 561 2641 true (ps := List.drop 251 qB) (by decide) TreeCert_1_0_0_2642_1481601
      (qA 4294967296 0 561 2657 true (ps := List.drop 252 qB) (by decide) TreeCert_1_0_0_2658_1490577
      (qA 4294967296 0 561 2659 true (ps := List.drop 253 qB) (by decide) TreeCert_1_0_0_2660_1491699
      (qA 4294967296 0 561 2683 true (ps := List.drop 254 qB) (by decide) TreeCert_1_0_0_2684_1505163
      (qA 4294967296 0 561 2689 true (ps := List.drop 255 qB) (by decide) TreeCert_1_0_0_2690_1508529
      (qA 4294967296 0 561 2699 true (ps := List.drop 256 qB) (by decide) TreeCert_1_0_0_2700_1514139
      (qA 4294967296 0 561 2707 true (ps := List.drop 257 qB) (by decide) TreeCert_1_0_0_2708_1518627
      (qA 4294967296 0 561 2713 true (ps := List.drop 258 qB) (by decide) TreeCert_1_0_0_2714_1521993
      (qA 4294967296 0 561 2729 true (ps := List.drop 259 qB) (by decide) TreeCert_1_0_0_2730_1530969
      (qA 4294967296 0 561 2731 true (ps := List.drop 260 qB) (by decide) TreeCert_1_0_0_2732_1532091
      (qA 4294967296 0 561 2747 true (ps := List.drop 261 qB) (by decide) TreeCert_1_0_0_2748_1541067
      (qA 4294967296 0 561 2753 true (ps := List.drop 262 qB) (by decide) TreeCert_1_0_0_2754_1544433
      rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_42_25707 : tree 4294967296 true (leaf 4294967296) 0 42 25707 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_44_26961 : tree 4294967296 true (leaf 4294967296) 0 44 26961 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_60_36993 : tree 4294967296 true (leaf 4294967296) 0 60 36993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_68_42009 : tree 4294967296 true (leaf 4294967296) 0 68 42009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_74_45771 : tree 4294967296 true (leaf 4294967296) 0 74 45771 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_84_52041 : tree 4294967296 true (leaf 4294967296) 0 84 52041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_90_55803 : tree 4294967296 true (leaf 4294967296) 0 90 55803 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_98_60819 : tree 4294967296 true (leaf 4294967296) 0 98 60819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_108_67089 : tree 4294967296 true (leaf 4294967296) 0 108 67089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_114_70851 : tree 4294967296 true (leaf 4294967296) 0 114 70851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_132_82137 : tree 4294967296 true (leaf 4294967296) 0 132 82137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_138_85899 : tree 4294967296 true (leaf 4294967296) 0 138 85899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_140_87153 : tree 4294967296 true (leaf 4294967296) 0 140 87153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_164_102201 : tree 4294967296 true (leaf 4294967296) 0 164 102201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_180_112233 : tree 4294967296 true (leaf 4294967296) 0 180 112233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_194_121011 : tree 4294967296 true (leaf 4294967296) 0 194 121011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_212_132297 : tree 4294967296 true (leaf 4294967296) 0 212 132297 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_228_142329 : tree 4294967296 true (leaf 4294967296) 0 228 142329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_234_146091 : tree 4294967296 true (leaf 4294967296) 0 234 146091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_242_151107 : tree 4294967296 true (leaf 4294967296) 0 242 151107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_252_157377 : tree 4294967296 true (leaf 4294967296) 0 252 157377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_258_161139 : tree 4294967296 true (leaf 4294967296) 0 258 161139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_282_176187 : tree 4294967296 true (leaf 4294967296) 0 282 176187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_284_177441 : tree 4294967296 true (leaf 4294967296) 0 284 177441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_290_181203 : tree 4294967296 true (leaf 4294967296) 0 290 181203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_308_192489 : tree 4294967296 true (leaf 4294967296) 0 308 192489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_314_196251 : tree 4294967296 true (leaf 4294967296) 0 314 196251 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_324_202521 : tree 4294967296 true (leaf 4294967296) 0 324 202521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_332_207537 : tree 4294967296 true (leaf 4294967296) 0 332 207537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_338_211299 : tree 4294967296 true (leaf 4294967296) 0 338 211299 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_348_217569 : tree 4294967296 true (leaf 4294967296) 0 348 217569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_354_221331 : tree 4294967296 true (leaf 4294967296) 0 354 221331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_362_226347 : tree 4294967296 true (leaf 4294967296) 0 362 226347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_380_237633 : tree 4294967296 true (leaf 4294967296) 0 380 237633 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_402_251427 : tree 4294967296 true (leaf 4294967296) 0 402 251427 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_410_256443 : tree 4294967296 true (leaf 4294967296) 0 410 256443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_420_262713 : tree 4294967296 true (leaf 4294967296) 0 420 262713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_434_271491 : tree 4294967296 true (leaf 4294967296) 0 434 271491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_444_277761 : tree 4294967296 true (leaf 4294967296) 0 444 277761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_450_281523 : tree 4294967296 true (leaf 4294967296) 0 450 281523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_458_286539 : tree 4294967296 true (leaf 4294967296) 0 458 286539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_468_292809 : tree 4294967296 true (leaf 4294967296) 0 468 292809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_492_307857 : tree 4294967296 true (leaf 4294967296) 0 492 307857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_500_312873 : tree 4294967296 true (leaf 4294967296) 0 500 312873 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_522_326667 : tree 4294967296 true (leaf 4294967296) 0 522 326667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_524_327921 : tree 4294967296 true (leaf 4294967296) 0 524 327921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_530_331683 : tree 4294967296 true (leaf 4294967296) 0 530 331683 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_548_342969 : tree 4294967296 true (leaf 4294967296) 0 548 342969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_564_353001 : tree 4294967296 true (leaf 4294967296) 0 564 353001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_570_356763 : tree 4294967296 true (leaf 4294967296) 0 570 356763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_572_358017 : tree 4294967296 true (leaf 4294967296) 0 572 358017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_578_361779 : tree 4294967296 true (leaf 4294967296) 0 578 361779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_588_368049 : tree 4294967296 true (leaf 4294967296) 0 588 368049 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_594_371811 : tree 4294967296 true (leaf 4294967296) 0 594 371811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_602_376827 : tree 4294967296 true (leaf 4294967296) 0 602 376827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_618_386859 : tree 4294967296 true (leaf 4294967296) 0 618 386859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_620_388113 : tree 4294967296 true (leaf 4294967296) 0 620 388113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_642_401907 : tree 4294967296 true (leaf 4294967296) 0 642 401907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_644_403161 : tree 4294967296 true (leaf 4294967296) 0 644 403161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_660_413193 : tree 4294967296 true (leaf 4294967296) 0 660 413193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_668_418209 : tree 4294967296 true (leaf 4294967296) 0 668 418209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_674_421971 : tree 4294967296 true (leaf 4294967296) 0 674 421971 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_684_428241 : tree 4294967296 true (leaf 4294967296) 0 684 428241 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_692_433257 : tree 4294967296 true (leaf 4294967296) 0 692 433257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_698_437019 : tree 4294967296 true (leaf 4294967296) 0 698 437019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_714_447051 : tree 4294967296 true (leaf 4294967296) 0 714 447051 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_732_458337 : tree 4294967296 true (leaf 4294967296) 0 732 458337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_740_463353 : tree 4294967296 true (leaf 4294967296) 0 740 463353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_762_477147 : tree 4294967296 true (leaf 4294967296) 0 762 477147 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_770_482163 : tree 4294967296 true (leaf 4294967296) 0 770 482163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_780_488433 : tree 4294967296 true (leaf 4294967296) 0 780 488433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_788_493449 : tree 4294967296 true (leaf 4294967296) 0 788 493449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_810_507243 : tree 4294967296 true (leaf 4294967296) 0 810 507243 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_812_508497 : tree 4294967296 true (leaf 4294967296) 0 812 508497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_818_512259 : tree 4294967296 true (leaf 4294967296) 0 818 512259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_828_518529 : tree 4294967296 true (leaf 4294967296) 0 828 518529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_842_527307 : tree 4294967296 true (leaf 4294967296) 0 842 527307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_852_533577 : tree 4294967296 true (leaf 4294967296) 0 852 533577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_858_537339 : tree 4294967296 true (leaf 4294967296) 0 858 537339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_860_538593 : tree 4294967296 true (leaf 4294967296) 0 860 538593 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_882_552387 : tree 4294967296 true (leaf 4294967296) 0 882 552387 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_884_553641 : tree 4294967296 true (leaf 4294967296) 0 884 553641 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_900_563673 : tree 4294967296 true (leaf 4294967296) 0 900 563673 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_908_568689 : tree 4294967296 true (leaf 4294967296) 0 908 568689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_930_582483 : tree 4294967296 true (leaf 4294967296) 0 930 582483 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_938_587499 : tree 4294967296 true (leaf 4294967296) 0 938 587499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_948_593769 : tree 4294967296 true (leaf 4294967296) 0 948 593769 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_954_597531 : tree 4294967296 true (leaf 4294967296) 0 954 597531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_962_602547 : tree 4294967296 true (leaf 4294967296) 0 962 602547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_972_608817 : tree 4294967296 true (leaf 4294967296) 0 972 608817 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_978_612579 : tree 4294967296 true (leaf 4294967296) 0 978 612579 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1004_628881 : tree 4294967296 true (leaf 4294967296) 0 1004 628881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1010_632643 : tree 4294967296 true (leaf 4294967296) 0 1010 632643 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1020_638913 : tree 4294967296 true (leaf 4294967296) 0 1020 638913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1034_647691 : tree 4294967296 true (leaf 4294967296) 0 1034 647691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1050_657723 : tree 4294967296 true (leaf 4294967296) 0 1050 657723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1052_658977 : tree 4294967296 true (leaf 4294967296) 0 1052 658977 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1074_672771 : tree 4294967296 true (leaf 4294967296) 0 1074 672771 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1082_677787 : tree 4294967296 true (leaf 4294967296) 0 1082 677787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1092_684057 : tree 4294967296 true (leaf 4294967296) 0 1092 684057 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1098_687819 : tree 4294967296 true (leaf 4294967296) 0 1098 687819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1122_702867 : tree 4294967296 true (leaf 4294967296) 0 1122 702867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1124_704121 : tree 4294967296 true (leaf 4294967296) 0 1124 704121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1130_707883 : tree 4294967296 true (leaf 4294967296) 0 1130 707883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1140_714153 : tree 4294967296 true (leaf 4294967296) 0 1140 714153 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1148_719169 : tree 4294967296 true (leaf 4294967296) 0 1148 719169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1154_722931 : tree 4294967296 true (leaf 4294967296) 0 1154 722931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1164_729201 : tree 4294967296 true (leaf 4294967296) 0 1164 729201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1172_734217 : tree 4294967296 true (leaf 4294967296) 0 1172 734217 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1188_744249 : tree 4294967296 true (leaf 4294967296) 0 1188 744249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1194_748011 : tree 4294967296 true (leaf 4294967296) 0 1194 748011 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1202_753027 : tree 4294967296 true (leaf 4294967296) 0 1202 753027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1218_763059 : tree 4294967296 true (leaf 4294967296) 0 1218 763059 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1220_764313 : tree 4294967296 true (leaf 4294967296) 0 1220 764313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1242_778107 : tree 4294967296 true (leaf 4294967296) 0 1242 778107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1250_783123 : tree 4294967296 true (leaf 4294967296) 0 1250 783123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1260_789393 : tree 4294967296 true (leaf 4294967296) 0 1260 789393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1274_798171 : tree 4294967296 true (leaf 4294967296) 0 1274 798171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1284_804441 : tree 4294967296 true (leaf 4294967296) 0 1284 804441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1290_808203 : tree 4294967296 true (leaf 4294967296) 0 1290 808203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1292_809457 : tree 4294967296 true (leaf 4294967296) 0 1292 809457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1298_813219 : tree 4294967296 true (leaf 4294967296) 0 1298 813219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1308_819489 : tree 4294967296 true (leaf 4294967296) 0 1308 819489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1322_828267 : tree 4294967296 true (leaf 4294967296) 0 1322 828267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1362_853347 : tree 4294967296 true (leaf 4294967296) 0 1362 853347 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1364_854601 : tree 4294967296 true (leaf 4294967296) 0 1364 854601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1370_858363 : tree 4294967296 true (leaf 4294967296) 0 1370 858363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1388_869649 : tree 4294967296 true (leaf 4294967296) 0 1388 869649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1404_879681 : tree 4294967296 true (leaf 4294967296) 0 1404 879681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1410_883443 : tree 4294967296 true (leaf 4294967296) 0 1410 883443 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1412_884697 : tree 4294967296 true (leaf 4294967296) 0 1412 884697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1428_894729 : tree 4294967296 true (leaf 4294967296) 0 1428 894729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1434_898491 : tree 4294967296 true (leaf 4294967296) 0 1434 898491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1452_909777 : tree 4294967296 true (leaf 4294967296) 0 1452 909777 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1458_913539 : tree 4294967296 true (leaf 4294967296) 0 1458 913539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1460_914793 : tree 4294967296 true (leaf 4294967296) 0 1460 914793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1482_928587 : tree 4294967296 true (leaf 4294967296) 0 1482 928587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1484_929841 : tree 4294967296 true (leaf 4294967296) 0 1484 929841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1490_933603 : tree 4294967296 true (leaf 4294967296) 0 1490 933603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1500_939873 : tree 4294967296 true (leaf 4294967296) 0 1500 939873 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1514_948651 : tree 4294967296 true (leaf 4294967296) 0 1514 948651 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1524_954921 : tree 4294967296 true (leaf 4294967296) 0 1524 954921 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1532_959937 : tree 4294967296 true (leaf 4294967296) 0 1532 959937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1538_963699 : tree 4294967296 true (leaf 4294967296) 0 1538 963699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1554_973731 : tree 4294967296 true (leaf 4294967296) 0 1554 973731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1572_985017 : tree 4294967296 true (leaf 4294967296) 0 1572 985017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1578_988779 : tree 4294967296 true (leaf 4294967296) 0 1578 988779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1580_990033 : tree 4294967296 true (leaf 4294967296) 0 1580 990033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1602_1003827 : tree 4294967296 true (leaf 4294967296) 0 1602 1003827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1610_1008843 : tree 4294967296 true (leaf 4294967296) 0 1610 1008843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1620_1015113 : tree 4294967296 true (leaf 4294967296) 0 1620 1015113 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1628_1020129 : tree 4294967296 true (leaf 4294967296) 0 1628 1020129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1634_1023891 : tree 4294967296 true (leaf 4294967296) 0 1634 1023891 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1644_1030161 : tree 4294967296 true (leaf 4294967296) 0 1644 1030161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1650_1033923 : tree 4294967296 true (leaf 4294967296) 0 1650 1033923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1658_1038939 : tree 4294967296 true (leaf 4294967296) 0 1658 1038939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1668_1045209 : tree 4294967296 true (leaf 4294967296) 0 1668 1045209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1682_1053987 : tree 4294967296 true (leaf 4294967296) 0 1682 1053987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1692_1060257 : tree 4294967296 true (leaf 4294967296) 0 1692 1060257 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1698_1064019 : tree 4294967296 true (leaf 4294967296) 0 1698 1064019 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1700_1065273 : tree 4294967296 true (leaf 4294967296) 0 1700 1065273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1722_1079067 : tree 4294967296 true (leaf 4294967296) 0 1722 1079067 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1724_1080321 : tree 4294967296 true (leaf 4294967296) 0 1724 1080321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1740_1090353 : tree 4294967296 true (leaf 4294967296) 0 1740 1090353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1748_1095369 : tree 4294967296 true (leaf 4294967296) 0 1748 1095369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1754_1099131 : tree 4294967296 true (leaf 4294967296) 0 1754 1099131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1764_1105401 : tree 4294967296 true (leaf 4294967296) 0 1764 1105401 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1770_1109163 : tree 4294967296 true (leaf 4294967296) 0 1770 1109163 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1778_1114179 : tree 4294967296 true (leaf 4294967296) 0 1778 1114179 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1788_1120449 : tree 4294967296 true (leaf 4294967296) 0 1788 1120449 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1802_1129227 : tree 4294967296 true (leaf 4294967296) 0 1802 1129227 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1812_1135497 : tree 4294967296 true (leaf 4294967296) 0 1812 1135497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1818_1139259 : tree 4294967296 true (leaf 4294967296) 0 1818 1139259 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1820_1140513 : tree 4294967296 true (leaf 4294967296) 0 1820 1140513 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1844_1155561 : tree 4294967296 true (leaf 4294967296) 0 1844 1155561 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1850_1159323 : tree 4294967296 true (leaf 4294967296) 0 1850 1159323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1868_1170609 : tree 4294967296 true (leaf 4294967296) 0 1868 1170609 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1874_1174371 : tree 4294967296 true (leaf 4294967296) 0 1874 1174371 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1890_1184403 : tree 4294967296 true (leaf 4294967296) 0 1890 1184403 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1892_1185657 : tree 4294967296 true (leaf 4294967296) 0 1892 1185657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1908_1195689 : tree 4294967296 true (leaf 4294967296) 0 1908 1195689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1914_1199451 : tree 4294967296 true (leaf 4294967296) 0 1914 1199451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1922_1204467 : tree 4294967296 true (leaf 4294967296) 0 1922 1204467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1932_1210737 : tree 4294967296 true (leaf 4294967296) 0 1932 1210737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1962_1229547 : tree 4294967296 true (leaf 4294967296) 0 1962 1229547 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1980_1240833 : tree 4294967296 true (leaf 4294967296) 0 1980 1240833 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1988_1245849 : tree 4294967296 true (leaf 4294967296) 0 1988 1245849 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_1994_1249611 : tree 4294967296 true (leaf 4294967296) 0 1994 1249611 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2004_1255881 : tree 4294967296 true (leaf 4294967296) 0 2004 1255881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2012_1260897 : tree 4294967296 true (leaf 4294967296) 0 2012 1260897 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2018_1264659 : tree 4294967296 true (leaf 4294967296) 0 2018 1264659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2028_1270929 : tree 4294967296 true (leaf 4294967296) 0 2028 1270929 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2034_1274691 : tree 4294967296 true (leaf 4294967296) 0 2034 1274691 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2060_1290993 : tree 4294967296 true (leaf 4294967296) 0 2060 1290993 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2082_1304787 : tree 4294967296 true (leaf 4294967296) 0 2082 1304787 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2084_1306041 : tree 4294967296 true (leaf 4294967296) 0 2084 1306041 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2090_1309803 : tree 4294967296 true (leaf 4294967296) 0 2090 1309803 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2100_1316073 : tree 4294967296 true (leaf 4294967296) 0 2100 1316073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2114_1324851 : tree 4294967296 true (leaf 4294967296) 0 2114 1324851 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2130_1334883 : tree 4294967296 true (leaf 4294967296) 0 2130 1334883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2132_1336137 : tree 4294967296 true (leaf 4294967296) 0 2132 1336137 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2138_1339899 : tree 4294967296 true (leaf 4294967296) 0 2138 1339899 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2148_1346169 : tree 4294967296 true (leaf 4294967296) 0 2148 1346169 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2154_1349931 : tree 4294967296 true (leaf 4294967296) 0 2154 1349931 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2162_1354947 : tree 4294967296 true (leaf 4294967296) 0 2162 1354947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2180_1366233 : tree 4294967296 true (leaf 4294967296) 0 2180 1366233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2202_1380027 : tree 4294967296 true (leaf 4294967296) 0 2202 1380027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2204_1381281 : tree 4294967296 true (leaf 4294967296) 0 2204 1381281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2210_1385043 : tree 4294967296 true (leaf 4294967296) 0 2210 1385043 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2228_1396329 : tree 4294967296 true (leaf 4294967296) 0 2228 1396329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2244_1406361 : tree 4294967296 true (leaf 4294967296) 0 2244 1406361 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2252_1411377 : tree 4294967296 true (leaf 4294967296) 0 2252 1411377 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2258_1415139 : tree 4294967296 true (leaf 4294967296) 0 2258 1415139 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2268_1421409 : tree 4294967296 true (leaf 4294967296) 0 2268 1421409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2274_1425171 : tree 4294967296 true (leaf 4294967296) 0 2274 1425171 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2282_1430187 : tree 4294967296 true (leaf 4294967296) 0 2282 1430187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2292_1436457 : tree 4294967296 true (leaf 4294967296) 0 2292 1436457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2298_1440219 : tree 4294967296 true (leaf 4294967296) 0 2298 1440219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2324_1456521 : tree 4294967296 true (leaf 4294967296) 0 2324 1456521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2330_1460283 : tree 4294967296 true (leaf 4294967296) 0 2330 1460283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2340_1466553 : tree 4294967296 true (leaf 4294967296) 0 2340 1466553 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2348_1471569 : tree 4294967296 true (leaf 4294967296) 0 2348 1471569 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2364_1481601 : tree 4294967296 true (leaf 4294967296) 0 2364 1481601 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2370_1485363 : tree 4294967296 true (leaf 4294967296) 0 2370 1485363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2372_1486617 : tree 4294967296 true (leaf 4294967296) 0 2372 1486617 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2378_1490379 : tree 4294967296 true (leaf 4294967296) 0 2378 1490379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2394_1500411 : tree 4294967296 true (leaf 4294967296) 0 2394 1500411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2412_1511697 : tree 4294967296 true (leaf 4294967296) 0 2412 1511697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2418_1515459 : tree 4294967296 true (leaf 4294967296) 0 2418 1515459 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2420_1516713 : tree 4294967296 true (leaf 4294967296) 0 2420 1516713 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2442_1530507 : tree 4294967296 true (leaf 4294967296) 0 2442 1530507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2450_1535523 : tree 4294967296 true (leaf 4294967296) 0 2450 1535523 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2460_1541793 : tree 4294967296 true (leaf 4294967296) 0 2460 1541793 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2468_1546809 : tree 4294967296 true (leaf 4294967296) 0 2468 1546809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2474_1550571 : tree 4294967296 true (leaf 4294967296) 0 2474 1550571 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2490_1560603 : tree 4294967296 true (leaf 4294967296) 0 2490 1560603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2492_1561857 : tree 4294967296 true (leaf 4294967296) 0 2492 1561857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2508_1571889 : tree 4294967296 true (leaf 4294967296) 0 2508 1571889 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2522_1580667 : tree 4294967296 true (leaf 4294967296) 0 2522 1580667 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2532_1586937 : tree 4294967296 true (leaf 4294967296) 0 2532 1586937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2538_1590699 : tree 4294967296 true (leaf 4294967296) 0 2538 1590699 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2540_1591953 : tree 4294967296 true (leaf 4294967296) 0 2540 1591953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2580_1617033 : tree 4294967296 true (leaf 4294967296) 0 2580 1617033 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2594_1625811 : tree 4294967296 true (leaf 4294967296) 0 2594 1625811 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2604_1632081 : tree 4294967296 true (leaf 4294967296) 0 2604 1632081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2610_1635843 : tree 4294967296 true (leaf 4294967296) 0 2610 1635843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_0_2618_1640859 : tree 4294967296 true (leaf 4294967296) 0 2618 1640859 = true := by
  decide +kernel

def qC : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_20_627 : tree 4294967296 true (leaf 4294967296) 1 20 627 = true := by
  exact qL 4294967296 true 0 1 20 627 qC
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 0 627 41 true (ps := List.drop 1 qC) (by decide) TreeCert_1_0_0_42_25707
      (qA 4294967296 0 627 43 true (ps := List.drop 2 qC) (by decide) TreeCert_1_0_0_44_26961
      (qA 4294967296 0 627 59 true (ps := List.drop 3 qC) (by decide) TreeCert_1_0_0_60_36993
      (qA 4294967296 0 627 67 true (ps := List.drop 4 qC) (by decide) TreeCert_1_0_0_68_42009
      (qA 4294967296 0 627 73 true (ps := List.drop 5 qC) (by decide) TreeCert_1_0_0_74_45771
      (qA 4294967296 0 627 83 true (ps := List.drop 6 qC) (by decide) TreeCert_1_0_0_84_52041
      (qA 4294967296 0 627 89 true (ps := List.drop 7 qC) (by decide) TreeCert_1_0_0_90_55803
      (qA 4294967296 0 627 97 true (ps := List.drop 8 qC) (by decide) TreeCert_1_0_0_98_60819
      (qA 4294967296 0 627 107 true (ps := List.drop 9 qC) (by decide) TreeCert_1_0_0_108_67089
      (qA 4294967296 0 627 113 true (ps := List.drop 10 qC) (by decide) TreeCert_1_0_0_114_70851
      (qA 4294967296 0 627 131 true (ps := List.drop 11 qC) (by decide) TreeCert_1_0_0_132_82137
      (qA 4294967296 0 627 137 true (ps := List.drop 12 qC) (by decide) TreeCert_1_0_0_138_85899
      (qA 4294967296 0 627 139 true (ps := List.drop 13 qC) (by decide) TreeCert_1_0_0_140_87153
      (qA 4294967296 0 627 163 true (ps := List.drop 14 qC) (by decide) TreeCert_1_0_0_164_102201
      (qA 4294967296 0 627 179 true (ps := List.drop 15 qC) (by decide) TreeCert_1_0_0_180_112233
      (qA 4294967296 0 627 193 true (ps := List.drop 16 qC) (by decide) TreeCert_1_0_0_194_121011
      (qA 4294967296 0 627 211 true (ps := List.drop 17 qC) (by decide) TreeCert_1_0_0_212_132297
      (qA 4294967296 0 627 227 true (ps := List.drop 18 qC) (by decide) TreeCert_1_0_0_228_142329
      (qA 4294967296 0 627 233 true (ps := List.drop 19 qC) (by decide) TreeCert_1_0_0_234_146091
      (qA 4294967296 0 627 241 true (ps := List.drop 20 qC) (by decide) TreeCert_1_0_0_242_151107
      (qA 4294967296 0 627 251 true (ps := List.drop 21 qC) (by decide) TreeCert_1_0_0_252_157377
      (qA 4294967296 0 627 257 true (ps := List.drop 22 qC) (by decide) TreeCert_1_0_0_258_161139
      (qA 4294967296 0 627 281 true (ps := List.drop 23 qC) (by decide) TreeCert_1_0_0_282_176187
      (qA 4294967296 0 627 283 true (ps := List.drop 24 qC) (by decide) TreeCert_1_0_0_284_177441
      (qA 4294967296 0 627 289 true (ps := List.drop 25 qC) (by decide) TreeCert_1_0_0_290_181203
      (qA 4294967296 0 627 307 true (ps := List.drop 26 qC) (by decide) TreeCert_1_0_0_308_192489
      (qA 4294967296 0 627 313 true (ps := List.drop 27 qC) (by decide) TreeCert_1_0_0_314_196251
      (qA 4294967296 0 627 323 true (ps := List.drop 28 qC) (by decide) TreeCert_1_0_0_324_202521
      (qA 4294967296 0 627 331 true (ps := List.drop 29 qC) (by decide) TreeCert_1_0_0_332_207537
      (qA 4294967296 0 627 337 true (ps := List.drop 30 qC) (by decide) TreeCert_1_0_0_338_211299
      (qA 4294967296 0 627 347 true (ps := List.drop 31 qC) (by decide) TreeCert_1_0_0_348_217569
      (qA 4294967296 0 627 353 true (ps := List.drop 32 qC) (by decide) TreeCert_1_0_0_354_221331
      (qA 4294967296 0 627 361 true (ps := List.drop 33 qC) (by decide) TreeCert_1_0_0_362_226347
      (qA 4294967296 0 627 379 true (ps := List.drop 34 qC) (by decide) TreeCert_1_0_0_380_237633
      (qA 4294967296 0 627 401 true (ps := List.drop 35 qC) (by decide) TreeCert_1_0_0_402_251427
      (qA 4294967296 0 627 409 true (ps := List.drop 36 qC) (by decide) TreeCert_1_0_0_410_256443
      (qA 4294967296 0 627 419 true (ps := List.drop 37 qC) (by decide) TreeCert_1_0_0_420_262713
      (qA 4294967296 0 627 433 true (ps := List.drop 38 qC) (by decide) TreeCert_1_0_0_434_271491
      (qA 4294967296 0 627 443 true (ps := List.drop 39 qC) (by decide) TreeCert_1_0_0_444_277761
      (qA 4294967296 0 627 449 true (ps := List.drop 40 qC) (by decide) TreeCert_1_0_0_450_281523
      (qA 4294967296 0 627 457 true (ps := List.drop 41 qC) (by decide) TreeCert_1_0_0_458_286539
      (qA 4294967296 0 627 467 true (ps := List.drop 42 qC) (by decide) TreeCert_1_0_0_468_292809
      (qA 4294967296 0 627 491 true (ps := List.drop 43 qC) (by decide) TreeCert_1_0_0_492_307857
      (qA 4294967296 0 627 499 true (ps := List.drop 44 qC) (by decide) TreeCert_1_0_0_500_312873
      (qA 4294967296 0 627 521 true (ps := List.drop 45 qC) (by decide) TreeCert_1_0_0_522_326667
      (qA 4294967296 0 627 523 true (ps := List.drop 46 qC) (by decide) TreeCert_1_0_0_524_327921
      (qA 4294967296 0 627 529 true (ps := List.drop 47 qC) (by decide) TreeCert_1_0_0_530_331683
      (qA 4294967296 0 627 547 true (ps := List.drop 48 qC) (by decide) TreeCert_1_0_0_548_342969
      (qA 4294967296 0 627 563 true (ps := List.drop 49 qC) (by decide) TreeCert_1_0_0_564_353001
      (qA 4294967296 0 627 569 true (ps := List.drop 50 qC) (by decide) TreeCert_1_0_0_570_356763
      (qA 4294967296 0 627 571 true (ps := List.drop 51 qC) (by decide) TreeCert_1_0_0_572_358017
      (qA 4294967296 0 627 577 true (ps := List.drop 52 qC) (by decide) TreeCert_1_0_0_578_361779
      (qA 4294967296 0 627 587 true (ps := List.drop 53 qC) (by decide) TreeCert_1_0_0_588_368049
      (qA 4294967296 0 627 593 true (ps := List.drop 54 qC) (by decide) TreeCert_1_0_0_594_371811
      (qA 4294967296 0 627 601 true (ps := List.drop 55 qC) (by decide) TreeCert_1_0_0_602_376827
      (qA 4294967296 0 627 617 true (ps := List.drop 56 qC) (by decide) TreeCert_1_0_0_618_386859
      (qA 4294967296 0 627 619 true (ps := List.drop 57 qC) (by decide) TreeCert_1_0_0_620_388113
      (qA 4294967296 0 627 641 true (ps := List.drop 58 qC) (by decide) TreeCert_1_0_0_642_401907
      (qA 4294967296 0 627 643 true (ps := List.drop 59 qC) (by decide) TreeCert_1_0_0_644_403161
      (qA 4294967296 0 627 659 true (ps := List.drop 60 qC) (by decide) TreeCert_1_0_0_660_413193
      (qA 4294967296 0 627 667 true (ps := List.drop 61 qC) (by decide) TreeCert_1_0_0_668_418209
      (qA 4294967296 0 627 673 true (ps := List.drop 62 qC) (by decide) TreeCert_1_0_0_674_421971
      (qA 4294967296 0 627 683 true (ps := List.drop 63 qC) (by decide) TreeCert_1_0_0_684_428241
      (qA 4294967296 0 627 691 true (ps := List.drop 64 qC) (by decide) TreeCert_1_0_0_692_433257
      (qA 4294967296 0 627 697 true (ps := List.drop 65 qC) (by decide) TreeCert_1_0_0_698_437019
      (qA 4294967296 0 627 713 true (ps := List.drop 66 qC) (by decide) TreeCert_1_0_0_714_447051
      (qA 4294967296 0 627 731 true (ps := List.drop 67 qC) (by decide) TreeCert_1_0_0_732_458337
      (qA 4294967296 0 627 739 true (ps := List.drop 68 qC) (by decide) TreeCert_1_0_0_740_463353
      (qA 4294967296 0 627 761 true (ps := List.drop 69 qC) (by decide) TreeCert_1_0_0_762_477147
      (qA 4294967296 0 627 769 true (ps := List.drop 70 qC) (by decide) TreeCert_1_0_0_770_482163
      (qA 4294967296 0 627 779 true (ps := List.drop 71 qC) (by decide) TreeCert_1_0_0_780_488433
      (qA 4294967296 0 627 787 true (ps := List.drop 72 qC) (by decide) TreeCert_1_0_0_788_493449
      (qA 4294967296 0 627 809 true (ps := List.drop 73 qC) (by decide) TreeCert_1_0_0_810_507243
      (qA 4294967296 0 627 811 true (ps := List.drop 74 qC) (by decide) TreeCert_1_0_0_812_508497
      (qA 4294967296 0 627 817 true (ps := List.drop 75 qC) (by decide) TreeCert_1_0_0_818_512259
      (qA 4294967296 0 627 827 true (ps := List.drop 76 qC) (by decide) TreeCert_1_0_0_828_518529
      (qA 4294967296 0 627 841 true (ps := List.drop 77 qC) (by decide) TreeCert_1_0_0_842_527307
      (qA 4294967296 0 627 851 true (ps := List.drop 78 qC) (by decide) TreeCert_1_0_0_852_533577
      (qA 4294967296 0 627 857 true (ps := List.drop 79 qC) (by decide) TreeCert_1_0_0_858_537339
      (qA 4294967296 0 627 859 true (ps := List.drop 80 qC) (by decide) TreeCert_1_0_0_860_538593
      (qA 4294967296 0 627 881 true (ps := List.drop 81 qC) (by decide) TreeCert_1_0_0_882_552387
      (qA 4294967296 0 627 883 true (ps := List.drop 82 qC) (by decide) TreeCert_1_0_0_884_553641
      (qA 4294967296 0 627 899 true (ps := List.drop 83 qC) (by decide) TreeCert_1_0_0_900_563673
      (qA 4294967296 0 627 907 true (ps := List.drop 84 qC) (by decide) TreeCert_1_0_0_908_568689
      (qA 4294967296 0 627 929 true (ps := List.drop 85 qC) (by decide) TreeCert_1_0_0_930_582483
      (qA 4294967296 0 627 937 true (ps := List.drop 86 qC) (by decide) TreeCert_1_0_0_938_587499
      (qA 4294967296 0 627 947 true (ps := List.drop 87 qC) (by decide) TreeCert_1_0_0_948_593769
      (qA 4294967296 0 627 953 true (ps := List.drop 88 qC) (by decide) TreeCert_1_0_0_954_597531
      (qA 4294967296 0 627 961 true (ps := List.drop 89 qC) (by decide) TreeCert_1_0_0_962_602547
      (qA 4294967296 0 627 971 true (ps := List.drop 90 qC) (by decide) TreeCert_1_0_0_972_608817
      (qA 4294967296 0 627 977 true (ps := List.drop 91 qC) (by decide) TreeCert_1_0_0_978_612579
      (qA 4294967296 0 627 1003 true (ps := List.drop 92 qC) (by decide) TreeCert_1_0_0_1004_628881
      (qA 4294967296 0 627 1009 true (ps := List.drop 93 qC) (by decide) TreeCert_1_0_0_1010_632643
      (qA 4294967296 0 627 1019 true (ps := List.drop 94 qC) (by decide) TreeCert_1_0_0_1020_638913
      (qA 4294967296 0 627 1033 true (ps := List.drop 95 qC) (by decide) TreeCert_1_0_0_1034_647691
      (qA 4294967296 0 627 1049 true (ps := List.drop 96 qC) (by decide) TreeCert_1_0_0_1050_657723
      (qA 4294967296 0 627 1051 true (ps := List.drop 97 qC) (by decide) TreeCert_1_0_0_1052_658977
      (qA 4294967296 0 627 1073 true (ps := List.drop 98 qC) (by decide) TreeCert_1_0_0_1074_672771
      (qA 4294967296 0 627 1081 true (ps := List.drop 99 qC) (by decide) TreeCert_1_0_0_1082_677787
      (qA 4294967296 0 627 1091 true (ps := List.drop 100 qC) (by decide) TreeCert_1_0_0_1092_684057
      (qA 4294967296 0 627 1097 true (ps := List.drop 101 qC) (by decide) TreeCert_1_0_0_1098_687819
      (qA 4294967296 0 627 1121 true (ps := List.drop 102 qC) (by decide) TreeCert_1_0_0_1122_702867
      (qA 4294967296 0 627 1123 true (ps := List.drop 103 qC) (by decide) TreeCert_1_0_0_1124_704121
      (qA 4294967296 0 627 1129 true (ps := List.drop 104 qC) (by decide) TreeCert_1_0_0_1130_707883
      (qA 4294967296 0 627 1139 true (ps := List.drop 105 qC) (by decide) TreeCert_1_0_0_1140_714153
      (qA 4294967296 0 627 1147 true (ps := List.drop 106 qC) (by decide) TreeCert_1_0_0_1148_719169
      (qA 4294967296 0 627 1153 true (ps := List.drop 107 qC) (by decide) TreeCert_1_0_0_1154_722931
      (qA 4294967296 0 627 1163 true (ps := List.drop 108 qC) (by decide) TreeCert_1_0_0_1164_729201
      (qA 4294967296 0 627 1171 true (ps := List.drop 109 qC) (by decide) TreeCert_1_0_0_1172_734217
      (qA 4294967296 0 627 1187 true (ps := List.drop 110 qC) (by decide) TreeCert_1_0_0_1188_744249
      (qA 4294967296 0 627 1193 true (ps := List.drop 111 qC) (by decide) TreeCert_1_0_0_1194_748011
      (qA 4294967296 0 627 1201 true (ps := List.drop 112 qC) (by decide) TreeCert_1_0_0_1202_753027
      (qA 4294967296 0 627 1217 true (ps := List.drop 113 qC) (by decide) TreeCert_1_0_0_1218_763059
      (qA 4294967296 0 627 1219 true (ps := List.drop 114 qC) (by decide) TreeCert_1_0_0_1220_764313
      (qA 4294967296 0 627 1241 true (ps := List.drop 115 qC) (by decide) TreeCert_1_0_0_1242_778107
      (qA 4294967296 0 627 1249 true (ps := List.drop 116 qC) (by decide) TreeCert_1_0_0_1250_783123
      (qA 4294967296 0 627 1259 true (ps := List.drop 117 qC) (by decide) TreeCert_1_0_0_1260_789393
      (qA 4294967296 0 627 1273 true (ps := List.drop 118 qC) (by decide) TreeCert_1_0_0_1274_798171
      (qA 4294967296 0 627 1283 true (ps := List.drop 119 qC) (by decide) TreeCert_1_0_0_1284_804441
      (qA 4294967296 0 627 1289 true (ps := List.drop 120 qC) (by decide) TreeCert_1_0_0_1290_808203
      (qA 4294967296 0 627 1291 true (ps := List.drop 121 qC) (by decide) TreeCert_1_0_0_1292_809457
      (qA 4294967296 0 627 1297 true (ps := List.drop 122 qC) (by decide) TreeCert_1_0_0_1298_813219
      (qA 4294967296 0 627 1307 true (ps := List.drop 123 qC) (by decide) TreeCert_1_0_0_1308_819489
      (qA 4294967296 0 627 1321 true (ps := List.drop 124 qC) (by decide) TreeCert_1_0_0_1322_828267
      (qA 4294967296 0 627 1361 true (ps := List.drop 125 qC) (by decide) TreeCert_1_0_0_1362_853347
      (qA 4294967296 0 627 1363 true (ps := List.drop 126 qC) (by decide) TreeCert_1_0_0_1364_854601
      (qA 4294967296 0 627 1369 true (ps := List.drop 127 qC) (by decide) TreeCert_1_0_0_1370_858363
      (qA 4294967296 0 627 1387 true (ps := List.drop 128 qC) (by decide) TreeCert_1_0_0_1388_869649
      (qA 4294967296 0 627 1403 true (ps := List.drop 129 qC) (by decide) TreeCert_1_0_0_1404_879681
      (qA 4294967296 0 627 1409 true (ps := List.drop 130 qC) (by decide) TreeCert_1_0_0_1410_883443
      (qA 4294967296 0 627 1411 true (ps := List.drop 131 qC) (by decide) TreeCert_1_0_0_1412_884697
      (qA 4294967296 0 627 1427 true (ps := List.drop 132 qC) (by decide) TreeCert_1_0_0_1428_894729
      (qA 4294967296 0 627 1433 true (ps := List.drop 133 qC) (by decide) TreeCert_1_0_0_1434_898491
      (qA 4294967296 0 627 1451 true (ps := List.drop 134 qC) (by decide) TreeCert_1_0_0_1452_909777
      (qA 4294967296 0 627 1457 true (ps := List.drop 135 qC) (by decide) TreeCert_1_0_0_1458_913539
      (qA 4294967296 0 627 1459 true (ps := List.drop 136 qC) (by decide) TreeCert_1_0_0_1460_914793
      (qA 4294967296 0 627 1481 true (ps := List.drop 137 qC) (by decide) TreeCert_1_0_0_1482_928587
      (qA 4294967296 0 627 1483 true (ps := List.drop 138 qC) (by decide) TreeCert_1_0_0_1484_929841
      (qA 4294967296 0 627 1489 true (ps := List.drop 139 qC) (by decide) TreeCert_1_0_0_1490_933603
      (qA 4294967296 0 627 1499 true (ps := List.drop 140 qC) (by decide) TreeCert_1_0_0_1500_939873
      (qA 4294967296 0 627 1513 true (ps := List.drop 141 qC) (by decide) TreeCert_1_0_0_1514_948651
      (qA 4294967296 0 627 1523 true (ps := List.drop 142 qC) (by decide) TreeCert_1_0_0_1524_954921
      (qA 4294967296 0 627 1531 true (ps := List.drop 143 qC) (by decide) TreeCert_1_0_0_1532_959937
      (qA 4294967296 0 627 1537 true (ps := List.drop 144 qC) (by decide) TreeCert_1_0_0_1538_963699
      (qA 4294967296 0 627 1553 true (ps := List.drop 145 qC) (by decide) TreeCert_1_0_0_1554_973731
      (qA 4294967296 0 627 1571 true (ps := List.drop 146 qC) (by decide) TreeCert_1_0_0_1572_985017
      (qA 4294967296 0 627 1577 true (ps := List.drop 147 qC) (by decide) TreeCert_1_0_0_1578_988779
      (qA 4294967296 0 627 1579 true (ps := List.drop 148 qC) (by decide) TreeCert_1_0_0_1580_990033
      (qA 4294967296 0 627 1601 true (ps := List.drop 149 qC) (by decide) TreeCert_1_0_0_1602_1003827
      (qA 4294967296 0 627 1609 true (ps := List.drop 150 qC) (by decide) TreeCert_1_0_0_1610_1008843
      (qA 4294967296 0 627 1619 true (ps := List.drop 151 qC) (by decide) TreeCert_1_0_0_1620_1015113
      (qA 4294967296 0 627 1627 true (ps := List.drop 152 qC) (by decide) TreeCert_1_0_0_1628_1020129
      (qA 4294967296 0 627 1633 true (ps := List.drop 153 qC) (by decide) TreeCert_1_0_0_1634_1023891
      (qA 4294967296 0 627 1643 true (ps := List.drop 154 qC) (by decide) TreeCert_1_0_0_1644_1030161
      (qA 4294967296 0 627 1649 true (ps := List.drop 155 qC) (by decide) TreeCert_1_0_0_1650_1033923
      (qA 4294967296 0 627 1657 true (ps := List.drop 156 qC) (by decide) TreeCert_1_0_0_1658_1038939
      (qA 4294967296 0 627 1667 true (ps := List.drop 157 qC) (by decide) TreeCert_1_0_0_1668_1045209
      (qA 4294967296 0 627 1681 true (ps := List.drop 158 qC) (by decide) TreeCert_1_0_0_1682_1053987
      (qA 4294967296 0 627 1691 true (ps := List.drop 159 qC) (by decide) TreeCert_1_0_0_1692_1060257
      (qA 4294967296 0 627 1697 true (ps := List.drop 160 qC) (by decide) TreeCert_1_0_0_1698_1064019
      (qA 4294967296 0 627 1699 true (ps := List.drop 161 qC) (by decide) TreeCert_1_0_0_1700_1065273
      (qA 4294967296 0 627 1721 true (ps := List.drop 162 qC) (by decide) TreeCert_1_0_0_1722_1079067
      (qA 4294967296 0 627 1723 true (ps := List.drop 163 qC) (by decide) TreeCert_1_0_0_1724_1080321
      (qA 4294967296 0 627 1739 true (ps := List.drop 164 qC) (by decide) TreeCert_1_0_0_1740_1090353
      (qA 4294967296 0 627 1747 true (ps := List.drop 165 qC) (by decide) TreeCert_1_0_0_1748_1095369
      (qA 4294967296 0 627 1753 true (ps := List.drop 166 qC) (by decide) TreeCert_1_0_0_1754_1099131
      (qA 4294967296 0 627 1763 true (ps := List.drop 167 qC) (by decide) TreeCert_1_0_0_1764_1105401
      (qA 4294967296 0 627 1769 true (ps := List.drop 168 qC) (by decide) TreeCert_1_0_0_1770_1109163
      (qA 4294967296 0 627 1777 true (ps := List.drop 169 qC) (by decide) TreeCert_1_0_0_1778_1114179
      (qA 4294967296 0 627 1787 true (ps := List.drop 170 qC) (by decide) TreeCert_1_0_0_1788_1120449
      (qA 4294967296 0 627 1801 true (ps := List.drop 171 qC) (by decide) TreeCert_1_0_0_1802_1129227
      (qA 4294967296 0 627 1811 true (ps := List.drop 172 qC) (by decide) TreeCert_1_0_0_1812_1135497
      (qA 4294967296 0 627 1817 true (ps := List.drop 173 qC) (by decide) TreeCert_1_0_0_1818_1139259
      (qA 4294967296 0 627 1819 true (ps := List.drop 174 qC) (by decide) TreeCert_1_0_0_1820_1140513
      (qA 4294967296 0 627 1843 true (ps := List.drop 175 qC) (by decide) TreeCert_1_0_0_1844_1155561
      (qA 4294967296 0 627 1849 true (ps := List.drop 176 qC) (by decide) TreeCert_1_0_0_1850_1159323
      (qA 4294967296 0 627 1867 true (ps := List.drop 177 qC) (by decide) TreeCert_1_0_0_1868_1170609
      (qA 4294967296 0 627 1873 true (ps := List.drop 178 qC) (by decide) TreeCert_1_0_0_1874_1174371
      (qA 4294967296 0 627 1889 true (ps := List.drop 179 qC) (by decide) TreeCert_1_0_0_1890_1184403
      (qA 4294967296 0 627 1891 true (ps := List.drop 180 qC) (by decide) TreeCert_1_0_0_1892_1185657
      (qA 4294967296 0 627 1907 true (ps := List.drop 181 qC) (by decide) TreeCert_1_0_0_1908_1195689
      (qA 4294967296 0 627 1913 true (ps := List.drop 182 qC) (by decide) TreeCert_1_0_0_1914_1199451
      (qA 4294967296 0 627 1921 true (ps := List.drop 183 qC) (by decide) TreeCert_1_0_0_1922_1204467
      (qA 4294967296 0 627 1931 true (ps := List.drop 184 qC) (by decide) TreeCert_1_0_0_1932_1210737
      (qA 4294967296 0 627 1961 true (ps := List.drop 185 qC) (by decide) TreeCert_1_0_0_1962_1229547
      (qA 4294967296 0 627 1979 true (ps := List.drop 186 qC) (by decide) TreeCert_1_0_0_1980_1240833
      (qA 4294967296 0 627 1987 true (ps := List.drop 187 qC) (by decide) TreeCert_1_0_0_1988_1245849
      (qA 4294967296 0 627 1993 true (ps := List.drop 188 qC) (by decide) TreeCert_1_0_0_1994_1249611
      (qA 4294967296 0 627 2003 true (ps := List.drop 189 qC) (by decide) TreeCert_1_0_0_2004_1255881
      (qA 4294967296 0 627 2011 true (ps := List.drop 190 qC) (by decide) TreeCert_1_0_0_2012_1260897
      (qA 4294967296 0 627 2017 true (ps := List.drop 191 qC) (by decide) TreeCert_1_0_0_2018_1264659
      (qA 4294967296 0 627 2027 true (ps := List.drop 192 qC) (by decide) TreeCert_1_0_0_2028_1270929
      (qA 4294967296 0 627 2033 true (ps := List.drop 193 qC) (by decide) TreeCert_1_0_0_2034_1274691
      (qA 4294967296 0 627 2059 true (ps := List.drop 194 qC) (by decide) TreeCert_1_0_0_2060_1290993
      (qA 4294967296 0 627 2081 true (ps := List.drop 195 qC) (by decide) TreeCert_1_0_0_2082_1304787
      (qA 4294967296 0 627 2083 true (ps := List.drop 196 qC) (by decide) TreeCert_1_0_0_2084_1306041
      (qA 4294967296 0 627 2089 true (ps := List.drop 197 qC) (by decide) TreeCert_1_0_0_2090_1309803
      (qA 4294967296 0 627 2099 true (ps := List.drop 198 qC) (by decide) TreeCert_1_0_0_2100_1316073
      (qA 4294967296 0 627 2113 true (ps := List.drop 199 qC) (by decide) TreeCert_1_0_0_2114_1324851
      (qA 4294967296 0 627 2129 true (ps := List.drop 200 qC) (by decide) TreeCert_1_0_0_2130_1334883
      (qA 4294967296 0 627 2131 true (ps := List.drop 201 qC) (by decide) TreeCert_1_0_0_2132_1336137
      (qA 4294967296 0 627 2137 true (ps := List.drop 202 qC) (by decide) TreeCert_1_0_0_2138_1339899
      (qA 4294967296 0 627 2147 true (ps := List.drop 203 qC) (by decide) TreeCert_1_0_0_2148_1346169
      (qA 4294967296 0 627 2153 true (ps := List.drop 204 qC) (by decide) TreeCert_1_0_0_2154_1349931
      (qA 4294967296 0 627 2161 true (ps := List.drop 205 qC) (by decide) TreeCert_1_0_0_2162_1354947
      (qA 4294967296 0 627 2179 true (ps := List.drop 206 qC) (by decide) TreeCert_1_0_0_2180_1366233
      (qA 4294967296 0 627 2201 true (ps := List.drop 207 qC) (by decide) TreeCert_1_0_0_2202_1380027
      (qA 4294967296 0 627 2203 true (ps := List.drop 208 qC) (by decide) TreeCert_1_0_0_2204_1381281
      (qA 4294967296 0 627 2209 true (ps := List.drop 209 qC) (by decide) TreeCert_1_0_0_2210_1385043
      (qA 4294967296 0 627 2227 true (ps := List.drop 210 qC) (by decide) TreeCert_1_0_0_2228_1396329
      (qA 4294967296 0 627 2243 true (ps := List.drop 211 qC) (by decide) TreeCert_1_0_0_2244_1406361
      (qA 4294967296 0 627 2251 true (ps := List.drop 212 qC) (by decide) TreeCert_1_0_0_2252_1411377
      (qA 4294967296 0 627 2257 true (ps := List.drop 213 qC) (by decide) TreeCert_1_0_0_2258_1415139
      (qA 4294967296 0 627 2267 true (ps := List.drop 214 qC) (by decide) TreeCert_1_0_0_2268_1421409
      (qA 4294967296 0 627 2273 true (ps := List.drop 215 qC) (by decide) TreeCert_1_0_0_2274_1425171
      (qA 4294967296 0 627 2281 true (ps := List.drop 216 qC) (by decide) TreeCert_1_0_0_2282_1430187
      (qA 4294967296 0 627 2291 true (ps := List.drop 217 qC) (by decide) TreeCert_1_0_0_2292_1436457
      (qA 4294967296 0 627 2297 true (ps := List.drop 218 qC) (by decide) TreeCert_1_0_0_2298_1440219
      (qA 4294967296 0 627 2323 true (ps := List.drop 219 qC) (by decide) TreeCert_1_0_0_2324_1456521
      (qA 4294967296 0 627 2329 true (ps := List.drop 220 qC) (by decide) TreeCert_1_0_0_2330_1460283
      (qA 4294967296 0 627 2339 true (ps := List.drop 221 qC) (by decide) TreeCert_1_0_0_2340_1466553
      (qA 4294967296 0 627 2347 true (ps := List.drop 222 qC) (by decide) TreeCert_1_0_0_2348_1471569
      (qA 4294967296 0 627 2363 true (ps := List.drop 223 qC) (by decide) TreeCert_1_0_0_2364_1481601
      (qA 4294967296 0 627 2369 true (ps := List.drop 224 qC) (by decide) TreeCert_1_0_0_2370_1485363
      (qA 4294967296 0 627 2371 true (ps := List.drop 225 qC) (by decide) TreeCert_1_0_0_2372_1486617
      (qA 4294967296 0 627 2377 true (ps := List.drop 226 qC) (by decide) TreeCert_1_0_0_2378_1490379
      (qA 4294967296 0 627 2393 true (ps := List.drop 227 qC) (by decide) TreeCert_1_0_0_2394_1500411
      (qA 4294967296 0 627 2411 true (ps := List.drop 228 qC) (by decide) TreeCert_1_0_0_2412_1511697
      (qA 4294967296 0 627 2417 true (ps := List.drop 229 qC) (by decide) TreeCert_1_0_0_2418_1515459
      (qA 4294967296 0 627 2419 true (ps := List.drop 230 qC) (by decide) TreeCert_1_0_0_2420_1516713
      (qA 4294967296 0 627 2441 true (ps := List.drop 231 qC) (by decide) TreeCert_1_0_0_2442_1530507
      (qA 4294967296 0 627 2449 true (ps := List.drop 232 qC) (by decide) TreeCert_1_0_0_2450_1535523
      (qA 4294967296 0 627 2459 true (ps := List.drop 233 qC) (by decide) TreeCert_1_0_0_2460_1541793
      (qA 4294967296 0 627 2467 true (ps := List.drop 234 qC) (by decide) TreeCert_1_0_0_2468_1546809
      (qA 4294967296 0 627 2473 true (ps := List.drop 235 qC) (by decide) TreeCert_1_0_0_2474_1550571
      (qA 4294967296 0 627 2489 true (ps := List.drop 236 qC) (by decide) TreeCert_1_0_0_2490_1560603
      (qA 4294967296 0 627 2491 true (ps := List.drop 237 qC) (by decide) TreeCert_1_0_0_2492_1561857
      (qA 4294967296 0 627 2507 true (ps := List.drop 238 qC) (by decide) TreeCert_1_0_0_2508_1571889
      (qA 4294967296 0 627 2521 true (ps := List.drop 239 qC) (by decide) TreeCert_1_0_0_2522_1580667
      (qA 4294967296 0 627 2531 true (ps := List.drop 240 qC) (by decide) TreeCert_1_0_0_2532_1586937
      (qA 4294967296 0 627 2537 true (ps := List.drop 241 qC) (by decide) TreeCert_1_0_0_2538_1590699
      (qA 4294967296 0 627 2539 true (ps := List.drop 242 qC) (by decide) TreeCert_1_0_0_2540_1591953
      (qA 4294967296 0 627 2579 true (ps := List.drop 243 qC) (by decide) TreeCert_1_0_0_2580_1617033
      (qA 4294967296 0 627 2593 true (ps := List.drop 244 qC) (by decide) TreeCert_1_0_0_2594_1625811
      (qA 4294967296 0 627 2603 true (ps := List.drop 245 qC) (by decide) TreeCert_1_0_0_2604_1632081
      (qA 4294967296 0 627 2609 true (ps := List.drop 246 qC) (by decide) TreeCert_1_0_0_2610_1635843
      (qA 4294967296 0 627 2617 true (ps := List.drop 247 qC) (by decide) TreeCert_1_0_0_2618_1640859
      rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_1353 : tree 4294967296 true (leaf 4294967296) 1 42 1353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_1419 : tree 4294967296 true (leaf 4294967296) 1 44 1419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_1947 : tree 4294967296 true (leaf 4294967296) 1 60 1947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_2211 : tree 4294967296 true (leaf 4294967296) 1 68 2211 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_2409 : tree 4294967296 true (leaf 4294967296) 1 74 2409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_2739 : tree 4294967296 true (leaf 4294967296) 1 84 2739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_2937 : tree 4294967296 true (leaf 4294967296) 1 90 2937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_3201 : tree 4294967296 true (leaf 4294967296) 1 98 3201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_3531 : tree 4294967296 true (leaf 4294967296) 1 108 3531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_3729 : tree 4294967296 true (leaf 4294967296) 1 114 3729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_4323 : tree 4294967296 true (leaf 4294967296) 1 132 4323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_4521 : tree 4294967296 true (leaf 4294967296) 1 138 4521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_4587 : tree 4294967296 true (leaf 4294967296) 1 140 4587 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_5379 : tree 4294967296 true (leaf 4294967296) 1 164 5379 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_5907 : tree 4294967296 true (leaf 4294967296) 1 180 5907 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_6369 : tree 4294967296 true (leaf 4294967296) 1 194 6369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_6963 : tree 4294967296 true (leaf 4294967296) 1 212 6963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_7491 : tree 4294967296 true (leaf 4294967296) 1 228 7491 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_7689 : tree 4294967296 true (leaf 4294967296) 1 234 7689 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_7953 : tree 4294967296 true (leaf 4294967296) 1 242 7953 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_8283 : tree 4294967296 true (leaf 4294967296) 1 252 8283 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_8481 : tree 4294967296 true (leaf 4294967296) 1 258 8481 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_9273 : tree 4294967296 true (leaf 4294967296) 1 282 9273 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_9339 : tree 4294967296 true (leaf 4294967296) 1 284 9339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_9537 : tree 4294967296 true (leaf 4294967296) 1 290 9537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_10131 : tree 4294967296 true (leaf 4294967296) 1 308 10131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_10329 : tree 4294967296 true (leaf 4294967296) 1 314 10329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_10659 : tree 4294967296 true (leaf 4294967296) 1 324 10659 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_10923 : tree 4294967296 true (leaf 4294967296) 1 332 10923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_11121 : tree 4294967296 true (leaf 4294967296) 1 338 11121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_11451 : tree 4294967296 true (leaf 4294967296) 1 348 11451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_11649 : tree 4294967296 true (leaf 4294967296) 1 354 11649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_11913 : tree 4294967296 true (leaf 4294967296) 1 362 11913 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_12507 : tree 4294967296 true (leaf 4294967296) 1 380 12507 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_13233 : tree 4294967296 true (leaf 4294967296) 1 402 13233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_13497 : tree 4294967296 true (leaf 4294967296) 1 410 13497 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_13827 : tree 4294967296 true (leaf 4294967296) 1 420 13827 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_434_14289 : tree 4294967296 true (leaf 4294967296) 1 434 14289 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_444_14619 : tree 4294967296 true (leaf 4294967296) 1 444 14619 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_450_14817 : tree 4294967296 true (leaf 4294967296) 1 450 14817 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_458_15081 : tree 4294967296 true (leaf 4294967296) 1 458 15081 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_468_15411 : tree 4294967296 true (leaf 4294967296) 1 468 15411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_492_16203 : tree 4294967296 true (leaf 4294967296) 1 492 16203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_500_16467 : tree 4294967296 true (leaf 4294967296) 1 500 16467 = true := by
  decide +kernel

def qD : List Nat := [17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_12_33 : tree 4294967296 true (leaf 4294967296) 2 12 33 = true := by
  exact qL 4294967296 true 1 2 12 33 qD
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 1 33 17 true (ps := List.drop 1 qD) (by decide) TreeCert_1_0_1_18_561
      (qA 4294967296 1 33 19 true (ps := List.drop 2 qD) (by decide) TreeCert_1_0_1_20_627
      (qA 4294967296 1 33 41 true (ps := List.drop 3 qD) (by decide) TreeCert_1_0_1_42_1353
      (qA 4294967296 1 33 43 true (ps := List.drop 4 qD) (by decide) TreeCert_1_0_1_44_1419
      (qA 4294967296 1 33 59 true (ps := List.drop 5 qD) (by decide) TreeCert_1_0_1_60_1947
      (qA 4294967296 1 33 67 true (ps := List.drop 6 qD) (by decide) TreeCert_1_0_1_68_2211
      (qA 4294967296 1 33 73 true (ps := List.drop 7 qD) (by decide) TreeCert_1_0_1_74_2409
      (qA 4294967296 1 33 83 true (ps := List.drop 8 qD) (by decide) TreeCert_1_0_1_84_2739
      (qA 4294967296 1 33 89 true (ps := List.drop 9 qD) (by decide) TreeCert_1_0_1_90_2937
      (qA 4294967296 1 33 97 true (ps := List.drop 10 qD) (by decide) TreeCert_1_0_1_98_3201
      (qA 4294967296 1 33 107 true (ps := List.drop 11 qD) (by decide) TreeCert_1_0_1_108_3531
      (qA 4294967296 1 33 113 true (ps := List.drop 12 qD) (by decide) TreeCert_1_0_1_114_3729
      (qA 4294967296 1 33 131 true (ps := List.drop 13 qD) (by decide) TreeCert_1_0_1_132_4323
      (qA 4294967296 1 33 137 true (ps := List.drop 14 qD) (by decide) TreeCert_1_0_1_138_4521
      (qA 4294967296 1 33 139 true (ps := List.drop 15 qD) (by decide) TreeCert_1_0_1_140_4587
      (qA 4294967296 1 33 163 true (ps := List.drop 16 qD) (by decide) TreeCert_1_0_1_164_5379
      (qA 4294967296 1 33 179 true (ps := List.drop 17 qD) (by decide) TreeCert_1_0_1_180_5907
      (qA 4294967296 1 33 193 true (ps := List.drop 18 qD) (by decide) TreeCert_1_0_1_194_6369
      (qA 4294967296 1 33 211 true (ps := List.drop 19 qD) (by decide) TreeCert_1_0_1_212_6963
      (qA 4294967296 1 33 227 true (ps := List.drop 20 qD) (by decide) TreeCert_1_0_1_228_7491
      (qA 4294967296 1 33 233 true (ps := List.drop 21 qD) (by decide) TreeCert_1_0_1_234_7689
      (qA 4294967296 1 33 241 true (ps := List.drop 22 qD) (by decide) TreeCert_1_0_1_242_7953
      (qA 4294967296 1 33 251 true (ps := List.drop 23 qD) (by decide) TreeCert_1_0_1_252_8283
      (qA 4294967296 1 33 257 true (ps := List.drop 24 qD) (by decide) TreeCert_1_0_1_258_8481
      (qA 4294967296 1 33 281 true (ps := List.drop 25 qD) (by decide) TreeCert_1_0_1_282_9273
      (qA 4294967296 1 33 283 true (ps := List.drop 26 qD) (by decide) TreeCert_1_0_1_284_9339
      (qA 4294967296 1 33 289 true (ps := List.drop 27 qD) (by decide) TreeCert_1_0_1_290_9537
      (qA 4294967296 1 33 307 true (ps := List.drop 28 qD) (by decide) TreeCert_1_0_1_308_10131
      (qA 4294967296 1 33 313 true (ps := List.drop 29 qD) (by decide) TreeCert_1_0_1_314_10329
      (qA 4294967296 1 33 323 true (ps := List.drop 30 qD) (by decide) TreeCert_1_0_1_324_10659
      (qA 4294967296 1 33 331 true (ps := List.drop 31 qD) (by decide) TreeCert_1_0_1_332_10923
      (qA 4294967296 1 33 337 true (ps := List.drop 32 qD) (by decide) TreeCert_1_0_1_338_11121
      (qA 4294967296 1 33 347 true (ps := List.drop 33 qD) (by decide) TreeCert_1_0_1_348_11451
      (qA 4294967296 1 33 353 true (ps := List.drop 34 qD) (by decide) TreeCert_1_0_1_354_11649
      (qA 4294967296 1 33 361 true (ps := List.drop 35 qD) (by decide) TreeCert_1_0_1_362_11913
      (qA 4294967296 1 33 379 true (ps := List.drop 36 qD) (by decide) TreeCert_1_0_1_380_12507
      (qA 4294967296 1 33 401 true (ps := List.drop 37 qD) (by decide) TreeCert_1_0_1_402_13233
      (qA 4294967296 1 33 409 true (ps := List.drop 38 qD) (by decide) TreeCert_1_0_1_410_13497
      (qA 4294967296 1 33 419 true (ps := List.drop 39 qD) (by decide) TreeCert_1_0_1_420_13827
      (qA 4294967296 1 33 433 true (ps := List.drop 40 qD) (by decide) TreeCert_1_0_1_434_14289
      (qA 4294967296 1 33 443 true (ps := List.drop 41 qD) (by decide) TreeCert_1_0_1_444_14619
      (qA 4294967296 1 33 449 true (ps := List.drop 42 qD) (by decide) TreeCert_1_0_1_450_14817
      (qA 4294967296 1 33 457 true (ps := List.drop 43 qD) (by decide) TreeCert_1_0_1_458_15081
      (qA 4294967296 1 33 467 true (ps := List.drop 44 qD) (by decide) TreeCert_1_0_1_468_15411
      (qA 4294967296 1 33 491 true (ps := List.drop 45 qD) (by decide) TreeCert_1_0_1_492_16203
      (qA 4294967296 1 33 499 true (ps := List.drop 46 qD) (by decide) TreeCert_1_0_1_500_16467
      rfl))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_20_969 : tree 4294967296 true (leaf 4294967296) 1 20 969 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_2091 : tree 4294967296 true (leaf 4294967296) 1 42 2091 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_2193 : tree 4294967296 true (leaf 4294967296) 1 44 2193 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_3009 : tree 4294967296 true (leaf 4294967296) 1 60 3009 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_3417 : tree 4294967296 true (leaf 4294967296) 1 68 3417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_3723 : tree 4294967296 true (leaf 4294967296) 1 74 3723 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_4233 : tree 4294967296 true (leaf 4294967296) 1 84 4233 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_4539 : tree 4294967296 true (leaf 4294967296) 1 90 4539 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_4947 : tree 4294967296 true (leaf 4294967296) 1 98 4947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_5457 : tree 4294967296 true (leaf 4294967296) 1 108 5457 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_5763 : tree 4294967296 true (leaf 4294967296) 1 114 5763 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_6681 : tree 4294967296 true (leaf 4294967296) 1 132 6681 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_6987 : tree 4294967296 true (leaf 4294967296) 1 138 6987 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_7089 : tree 4294967296 true (leaf 4294967296) 1 140 7089 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_8313 : tree 4294967296 true (leaf 4294967296) 1 164 8313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_9129 : tree 4294967296 true (leaf 4294967296) 1 180 9129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_9843 : tree 4294967296 true (leaf 4294967296) 1 194 9843 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_10761 : tree 4294967296 true (leaf 4294967296) 1 212 10761 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_11577 : tree 4294967296 true (leaf 4294967296) 1 228 11577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_11883 : tree 4294967296 true (leaf 4294967296) 1 234 11883 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_12291 : tree 4294967296 true (leaf 4294967296) 1 242 12291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_12801 : tree 4294967296 true (leaf 4294967296) 1 252 12801 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_13107 : tree 4294967296 true (leaf 4294967296) 1 258 13107 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_14331 : tree 4294967296 true (leaf 4294967296) 1 282 14331 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_14433 : tree 4294967296 true (leaf 4294967296) 1 284 14433 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_14739 : tree 4294967296 true (leaf 4294967296) 1 290 14739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_15657 : tree 4294967296 true (leaf 4294967296) 1 308 15657 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_15963 : tree 4294967296 true (leaf 4294967296) 1 314 15963 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_16473 : tree 4294967296 true (leaf 4294967296) 1 324 16473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_16881 : tree 4294967296 true (leaf 4294967296) 1 332 16881 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_17187 : tree 4294967296 true (leaf 4294967296) 1 338 17187 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_17697 : tree 4294967296 true (leaf 4294967296) 1 348 17697 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_18003 : tree 4294967296 true (leaf 4294967296) 1 354 18003 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_18411 : tree 4294967296 true (leaf 4294967296) 1 362 18411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_19329 : tree 4294967296 true (leaf 4294967296) 1 380 19329 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_20451 : tree 4294967296 true (leaf 4294967296) 1 402 20451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_20859 : tree 4294967296 true (leaf 4294967296) 1 410 20859 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_21369 : tree 4294967296 true (leaf 4294967296) 1 420 21369 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_434_22083 : tree 4294967296 true (leaf 4294967296) 1 434 22083 = true := by
  decide +kernel

def qE : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_18_51 : tree 4294967296 true (leaf 4294967296) 2 18 51 = true := by
  exact qL 4294967296 true 1 2 18 51 qE
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 1 51 19 true (ps := List.drop 1 qE) (by decide) TreeCert_1_0_1_20_969
      (qA 4294967296 1 51 41 true (ps := List.drop 2 qE) (by decide) TreeCert_1_0_1_42_2091
      (qA 4294967296 1 51 43 true (ps := List.drop 3 qE) (by decide) TreeCert_1_0_1_44_2193
      (qA 4294967296 1 51 59 true (ps := List.drop 4 qE) (by decide) TreeCert_1_0_1_60_3009
      (qA 4294967296 1 51 67 true (ps := List.drop 5 qE) (by decide) TreeCert_1_0_1_68_3417
      (qA 4294967296 1 51 73 true (ps := List.drop 6 qE) (by decide) TreeCert_1_0_1_74_3723
      (qA 4294967296 1 51 83 true (ps := List.drop 7 qE) (by decide) TreeCert_1_0_1_84_4233
      (qA 4294967296 1 51 89 true (ps := List.drop 8 qE) (by decide) TreeCert_1_0_1_90_4539
      (qA 4294967296 1 51 97 true (ps := List.drop 9 qE) (by decide) TreeCert_1_0_1_98_4947
      (qA 4294967296 1 51 107 true (ps := List.drop 10 qE) (by decide) TreeCert_1_0_1_108_5457
      (qA 4294967296 1 51 113 true (ps := List.drop 11 qE) (by decide) TreeCert_1_0_1_114_5763
      (qA 4294967296 1 51 131 true (ps := List.drop 12 qE) (by decide) TreeCert_1_0_1_132_6681
      (qA 4294967296 1 51 137 true (ps := List.drop 13 qE) (by decide) TreeCert_1_0_1_138_6987
      (qA 4294967296 1 51 139 true (ps := List.drop 14 qE) (by decide) TreeCert_1_0_1_140_7089
      (qA 4294967296 1 51 163 true (ps := List.drop 15 qE) (by decide) TreeCert_1_0_1_164_8313
      (qA 4294967296 1 51 179 true (ps := List.drop 16 qE) (by decide) TreeCert_1_0_1_180_9129
      (qA 4294967296 1 51 193 true (ps := List.drop 17 qE) (by decide) TreeCert_1_0_1_194_9843
      (qA 4294967296 1 51 211 true (ps := List.drop 18 qE) (by decide) TreeCert_1_0_1_212_10761
      (qA 4294967296 1 51 227 true (ps := List.drop 19 qE) (by decide) TreeCert_1_0_1_228_11577
      (qA 4294967296 1 51 233 true (ps := List.drop 20 qE) (by decide) TreeCert_1_0_1_234_11883
      (qA 4294967296 1 51 241 true (ps := List.drop 21 qE) (by decide) TreeCert_1_0_1_242_12291
      (qA 4294967296 1 51 251 true (ps := List.drop 22 qE) (by decide) TreeCert_1_0_1_252_12801
      (qA 4294967296 1 51 257 true (ps := List.drop 23 qE) (by decide) TreeCert_1_0_1_258_13107
      (qA 4294967296 1 51 281 true (ps := List.drop 24 qE) (by decide) TreeCert_1_0_1_282_14331
      (qA 4294967296 1 51 283 true (ps := List.drop 25 qE) (by decide) TreeCert_1_0_1_284_14433
      (qA 4294967296 1 51 289 true (ps := List.drop 26 qE) (by decide) TreeCert_1_0_1_290_14739
      (qA 4294967296 1 51 307 true (ps := List.drop 27 qE) (by decide) TreeCert_1_0_1_308_15657
      (qA 4294967296 1 51 313 true (ps := List.drop 28 qE) (by decide) TreeCert_1_0_1_314_15963
      (qA 4294967296 1 51 323 true (ps := List.drop 29 qE) (by decide) TreeCert_1_0_1_324_16473
      (qA 4294967296 1 51 331 true (ps := List.drop 30 qE) (by decide) TreeCert_1_0_1_332_16881
      (qA 4294967296 1 51 337 true (ps := List.drop 31 qE) (by decide) TreeCert_1_0_1_338_17187
      (qA 4294967296 1 51 347 true (ps := List.drop 32 qE) (by decide) TreeCert_1_0_1_348_17697
      (qA 4294967296 1 51 353 true (ps := List.drop 33 qE) (by decide) TreeCert_1_0_1_354_18003
      (qA 4294967296 1 51 361 true (ps := List.drop 34 qE) (by decide) TreeCert_1_0_1_362_18411
      (qA 4294967296 1 51 379 true (ps := List.drop 35 qE) (by decide) TreeCert_1_0_1_380_19329
      (qA 4294967296 1 51 401 true (ps := List.drop 36 qE) (by decide) TreeCert_1_0_1_402_20451
      (qA 4294967296 1 51 409 true (ps := List.drop 37 qE) (by decide) TreeCert_1_0_1_410_20859
      (qA 4294967296 1 51 419 true (ps := List.drop 38 qE) (by decide) TreeCert_1_0_1_420_21369
      (qA 4294967296 1 51 433 true (ps := List.drop 39 qE) (by decide) TreeCert_1_0_1_434_22083
      rfl)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_42_2337 : tree 4294967296 true (leaf 4294967296) 1 42 2337 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_44_2451 : tree 4294967296 true (leaf 4294967296) 1 44 2451 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_60_3363 : tree 4294967296 true (leaf 4294967296) 1 60 3363 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_68_3819 : tree 4294967296 true (leaf 4294967296) 1 68 3819 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_74_4161 : tree 4294967296 true (leaf 4294967296) 1 74 4161 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_84_4731 : tree 4294967296 true (leaf 4294967296) 1 84 4731 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_90_5073 : tree 4294967296 true (leaf 4294967296) 1 90 5073 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_98_5529 : tree 4294967296 true (leaf 4294967296) 1 98 5529 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_108_6099 : tree 4294967296 true (leaf 4294967296) 1 108 6099 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_114_6441 : tree 4294967296 true (leaf 4294967296) 1 114 6441 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_132_7467 : tree 4294967296 true (leaf 4294967296) 1 132 7467 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_138_7809 : tree 4294967296 true (leaf 4294967296) 1 138 7809 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_140_7923 : tree 4294967296 true (leaf 4294967296) 1 140 7923 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_164_9291 : tree 4294967296 true (leaf 4294967296) 1 164 9291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_180_10203 : tree 4294967296 true (leaf 4294967296) 1 180 10203 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_194_11001 : tree 4294967296 true (leaf 4294967296) 1 194 11001 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_212_12027 : tree 4294967296 true (leaf 4294967296) 1 212 12027 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_228_12939 : tree 4294967296 true (leaf 4294967296) 1 228 12939 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_234_13281 : tree 4294967296 true (leaf 4294967296) 1 234 13281 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_242_13737 : tree 4294967296 true (leaf 4294967296) 1 242 13737 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_252_14307 : tree 4294967296 true (leaf 4294967296) 1 252 14307 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_258_14649 : tree 4294967296 true (leaf 4294967296) 1 258 14649 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_282_16017 : tree 4294967296 true (leaf 4294967296) 1 282 16017 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_284_16131 : tree 4294967296 true (leaf 4294967296) 1 284 16131 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_290_16473 : tree 4294967296 true (leaf 4294967296) 1 290 16473 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_308_17499 : tree 4294967296 true (leaf 4294967296) 1 308 17499 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_314_17841 : tree 4294967296 true (leaf 4294967296) 1 314 17841 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_324_18411 : tree 4294967296 true (leaf 4294967296) 1 324 18411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_332_18867 : tree 4294967296 true (leaf 4294967296) 1 332 18867 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_338_19209 : tree 4294967296 true (leaf 4294967296) 1 338 19209 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_348_19779 : tree 4294967296 true (leaf 4294967296) 1 348 19779 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_354_20121 : tree 4294967296 true (leaf 4294967296) 1 354 20121 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_362_20577 : tree 4294967296 true (leaf 4294967296) 1 362 20577 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_380_21603 : tree 4294967296 true (leaf 4294967296) 1 380 21603 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_402_22857 : tree 4294967296 true (leaf 4294967296) 1 402 22857 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_410_23313 : tree 4294967296 true (leaf 4294967296) 1 410 23313 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_420_23883 : tree 4294967296 true (leaf 4294967296) 1 420 23883 = true := by
  decide +kernel

def qG : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_20_57 : tree 4294967296 true (leaf 4294967296) 2 20 57 = true := by
  exact qL 4294967296 true 1 2 20 57 qG
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 1 57 41 true (ps := List.drop 1 qG) (by decide) TreeCert_1_0_1_42_2337
      (qA 4294967296 1 57 43 true (ps := List.drop 2 qG) (by decide) TreeCert_1_0_1_44_2451
      (qA 4294967296 1 57 59 true (ps := List.drop 3 qG) (by decide) TreeCert_1_0_1_60_3363
      (qA 4294967296 1 57 67 true (ps := List.drop 4 qG) (by decide) TreeCert_1_0_1_68_3819
      (qA 4294967296 1 57 73 true (ps := List.drop 5 qG) (by decide) TreeCert_1_0_1_74_4161
      (qA 4294967296 1 57 83 true (ps := List.drop 6 qG) (by decide) TreeCert_1_0_1_84_4731
      (qA 4294967296 1 57 89 true (ps := List.drop 7 qG) (by decide) TreeCert_1_0_1_90_5073
      (qA 4294967296 1 57 97 true (ps := List.drop 8 qG) (by decide) TreeCert_1_0_1_98_5529
      (qA 4294967296 1 57 107 true (ps := List.drop 9 qG) (by decide) TreeCert_1_0_1_108_6099
      (qA 4294967296 1 57 113 true (ps := List.drop 10 qG) (by decide) TreeCert_1_0_1_114_6441
      (qA 4294967296 1 57 131 true (ps := List.drop 11 qG) (by decide) TreeCert_1_0_1_132_7467
      (qA 4294967296 1 57 137 true (ps := List.drop 12 qG) (by decide) TreeCert_1_0_1_138_7809
      (qA 4294967296 1 57 139 true (ps := List.drop 13 qG) (by decide) TreeCert_1_0_1_140_7923
      (qA 4294967296 1 57 163 true (ps := List.drop 14 qG) (by decide) TreeCert_1_0_1_164_9291
      (qA 4294967296 1 57 179 true (ps := List.drop 15 qG) (by decide) TreeCert_1_0_1_180_10203
      (qA 4294967296 1 57 193 true (ps := List.drop 16 qG) (by decide) TreeCert_1_0_1_194_11001
      (qA 4294967296 1 57 211 true (ps := List.drop 17 qG) (by decide) TreeCert_1_0_1_212_12027
      (qA 4294967296 1 57 227 true (ps := List.drop 18 qG) (by decide) TreeCert_1_0_1_228_12939
      (qA 4294967296 1 57 233 true (ps := List.drop 19 qG) (by decide) TreeCert_1_0_1_234_13281
      (qA 4294967296 1 57 241 true (ps := List.drop 20 qG) (by decide) TreeCert_1_0_1_242_13737
      (qA 4294967296 1 57 251 true (ps := List.drop 21 qG) (by decide) TreeCert_1_0_1_252_14307
      (qA 4294967296 1 57 257 true (ps := List.drop 22 qG) (by decide) TreeCert_1_0_1_258_14649
      (qA 4294967296 1 57 281 true (ps := List.drop 23 qG) (by decide) TreeCert_1_0_1_282_16017
      (qA 4294967296 1 57 283 true (ps := List.drop 24 qG) (by decide) TreeCert_1_0_1_284_16131
      (qA 4294967296 1 57 289 true (ps := List.drop 25 qG) (by decide) TreeCert_1_0_1_290_16473
      (qA 4294967296 1 57 307 true (ps := List.drop 26 qG) (by decide) TreeCert_1_0_1_308_17499
      (qA 4294967296 1 57 313 true (ps := List.drop 27 qG) (by decide) TreeCert_1_0_1_314_17841
      (qA 4294967296 1 57 323 true (ps := List.drop 28 qG) (by decide) TreeCert_1_0_1_324_18411
      (qA 4294967296 1 57 331 true (ps := List.drop 29 qG) (by decide) TreeCert_1_0_1_332_18867
      (qA 4294967296 1 57 337 true (ps := List.drop 30 qG) (by decide) TreeCert_1_0_1_338_19209
      (qA 4294967296 1 57 347 true (ps := List.drop 31 qG) (by decide) TreeCert_1_0_1_348_19779
      (qA 4294967296 1 57 353 true (ps := List.drop 32 qG) (by decide) TreeCert_1_0_1_354_20121
      (qA 4294967296 1 57 361 true (ps := List.drop 33 qG) (by decide) TreeCert_1_0_1_362_20577
      (qA 4294967296 1 57 379 true (ps := List.drop 34 qG) (by decide) TreeCert_1_0_1_380_21603
      (qA 4294967296 1 57 401 true (ps := List.drop 35 qG) (by decide) TreeCert_1_0_1_402_22857
      (qA 4294967296 1 57 409 true (ps := List.drop 36 qG) (by decide) TreeCert_1_0_1_410_23313
      (qA 4294967296 1 57 419 true (ps := List.drop 37 qG) (by decide) TreeCert_1_0_1_420_23883
      rfl)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_42_123 : tree 4294967296 true (leaf 4294967296) 2 42 123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_44_129 : tree 4294967296 true (leaf 4294967296) 2 44 129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_60_177 : tree 4294967296 true (leaf 4294967296) 2 60 177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_68_201 : tree 4294967296 true (leaf 4294967296) 2 68 201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_74_219 : tree 4294967296 true (leaf 4294967296) 2 74 219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_84_249 : tree 4294967296 true (leaf 4294967296) 2 84 249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_90_267 : tree 4294967296 true (leaf 4294967296) 2 90 267 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_98_291 : tree 4294967296 true (leaf 4294967296) 2 98 291 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_108_321 : tree 4294967296 true (leaf 4294967296) 2 108 321 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_114_339 : tree 4294967296 true (leaf 4294967296) 2 114 339 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_132_393 : tree 4294967296 true (leaf 4294967296) 2 132 393 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_138_411 : tree 4294967296 true (leaf 4294967296) 2 138 411 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_140_417 : tree 4294967296 true (leaf 4294967296) 2 140 417 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_164_489 : tree 4294967296 true (leaf 4294967296) 2 164 489 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_180_537 : tree 4294967296 true (leaf 4294967296) 2 180 537 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_194_579 : tree 4294967296 true (leaf 4294967296) 2 194 579 = true := by
  decide +kernel

def qI : List Nat := [11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_4_3 : tree 4294967296 true (leaf 4294967296) 3 4 3 = true := by
  exact qL 4294967296 true 2 3 4 3 qI
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 2 3 11 true (ps := List.drop 1 qI) (by decide) TreeCert_1_0_2_12_33
      (qA 4294967296 2 3 17 true (ps := List.drop 2 qI) (by decide) TreeCert_1_0_2_18_51
      (qA 4294967296 2 3 19 true (ps := List.drop 3 qI) (by decide) TreeCert_1_0_2_20_57
      (qA 4294967296 2 3 41 true (ps := List.drop 4 qI) (by decide) TreeCert_1_0_2_42_123
      (qA 4294967296 2 3 43 true (ps := List.drop 5 qI) (by decide) TreeCert_1_0_2_44_129
      (qA 4294967296 2 3 59 true (ps := List.drop 6 qI) (by decide) TreeCert_1_0_2_60_177
      (qA 4294967296 2 3 67 true (ps := List.drop 7 qI) (by decide) TreeCert_1_0_2_68_201
      (qA 4294967296 2 3 73 true (ps := List.drop 8 qI) (by decide) TreeCert_1_0_2_74_219
      (qA 4294967296 2 3 83 true (ps := List.drop 9 qI) (by decide) TreeCert_1_0_2_84_249
      (qA 4294967296 2 3 89 true (ps := List.drop 10 qI) (by decide) TreeCert_1_0_2_90_267
      (qA 4294967296 2 3 97 true (ps := List.drop 11 qI) (by decide) TreeCert_1_0_2_98_291
      (qA 4294967296 2 3 107 true (ps := List.drop 12 qI) (by decide) TreeCert_1_0_2_108_321
      (qA 4294967296 2 3 113 true (ps := List.drop 13 qI) (by decide) TreeCert_1_0_2_114_339
      (qA 4294967296 2 3 131 true (ps := List.drop 14 qI) (by decide) TreeCert_1_0_2_132_393
      (qA 4294967296 2 3 137 true (ps := List.drop 15 qI) (by decide) TreeCert_1_0_2_138_411
      (qA 4294967296 2 3 139 true (ps := List.drop 16 qI) (by decide) TreeCert_1_0_2_140_417
      (qA 4294967296 2 3 163 true (ps := List.drop 17 qI) (by decide) TreeCert_1_0_2_164_489
      (qA 4294967296 2 3 179 true (ps := List.drop 18 qI) (by decide) TreeCert_1_0_2_180_537
      (qA 4294967296 2 3 193 true (ps := List.drop 19 qI) (by decide) TreeCert_1_0_2_194_579
      rfl)))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_12_11 : tree 4294967296 true (leaf 4294967296) 3 12 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_18_17 : tree 4294967296 true (leaf 4294967296) 3 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_20_19 : tree 4294967296 true (leaf 4294967296) 3 20 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_42_41 : tree 4294967296 true (leaf 4294967296) 3 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_44_43 : tree 4294967296 true (leaf 4294967296) 3 44 43 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_60_59 : tree 4294967296 true (leaf 4294967296) 3 60 59 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_68_67 : tree 4294967296 true (leaf 4294967296) 3 68 67 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_74_73 : tree 4294967296 true (leaf 4294967296) 3 74 73 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_84_83 : tree 4294967296 true (leaf 4294967296) 3 84 83 = true := by
  decide +kernel

def qN : List Nat := [3, 11, 17, 19, 41, 43, 59, 67, 73, 83]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_4_0_1 : tree 4294967296 true (leaf 4294967296) 4 0 1 = true := by
  exact qL 4294967296 true 3 4 0 1 qN
    rfl (by decide +kernel) (by decide +kernel)
    (qA 4294967296 3 1 3 true (ps := List.drop 1 qN) (by decide) TreeCert_1_0_3_4_3
      (qA 4294967296 3 1 11 true (ps := List.drop 2 qN) (by decide) TreeCert_1_0_3_12_11
      (qA 4294967296 3 1 17 true (ps := List.drop 3 qN) (by decide) TreeCert_1_0_3_18_17
      (qA 4294967296 3 1 19 true (ps := List.drop 4 qN) (by decide) TreeCert_1_0_3_20_19
      (qA 4294967296 3 1 41 true (ps := List.drop 5 qN) (by decide) TreeCert_1_0_3_42_41
      (qA 4294967296 3 1 43 true (ps := List.drop 6 qN) (by decide) TreeCert_1_0_3_44_43
      (qA 4294967296 3 1 59 true (ps := List.drop 7 qN) (by decide) TreeCert_1_0_3_60_59
      (qA 4294967296 3 1 67 true (ps := List.drop 8 qN) (by decide) TreeCert_1_0_3_68_67
      (qA 4294967296 3 1 73 true (ps := List.drop 9 qN) (by decide) TreeCert_1_0_3_74_73
      (qA 4294967296 3 1 83 true (ps := List.drop 10 qN) (by decide) TreeCert_1_0_3_84_83
      rfl))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_1_5_0_1 : tree 17179869184 false (leaf 17179869184) 5 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_18_561 : tree 17179869184 true (leaf 17179869184) 2 18 561 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_20_627 : tree 17179869184 true (leaf 17179869184) 2 20 627 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_42_1353 : tree 17179869184 true (leaf 17179869184) 2 42 1353 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_44_1419 : tree 17179869184 true (leaf 17179869184) 2 44 1419 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_60_1947 : tree 17179869184 true (leaf 17179869184) 2 60 1947 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_68_2211 : tree 17179869184 true (leaf 17179869184) 2 68 2211 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_74_2409 : tree 17179869184 true (leaf 17179869184) 2 74 2409 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_84_2739 : tree 17179869184 true (leaf 17179869184) 2 84 2739 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_90_2937 : tree 17179869184 true (leaf 17179869184) 2 90 2937 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_98_3201 : tree 17179869184 true (leaf 17179869184) 2 98 3201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_108_3531 : tree 17179869184 true (leaf 17179869184) 2 108 3531 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_114_3729 : tree 17179869184 true (leaf 17179869184) 2 114 3729 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_132_4323 : tree 17179869184 true (leaf 17179869184) 2 132 4323 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_138_4521 : tree 17179869184 true (leaf 17179869184) 2 138 4521 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_2_140_4587 : tree 17179869184 true (leaf 17179869184) 2 140 4587 = true := by
  decide +kernel

def qJ : List Nat := [17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_12_33 : tree 17179869184 true (leaf 17179869184) 3 12 33 = true := by
  exact qL 17179869184 true 2 3 12 33 qJ
    rfl (by decide +kernel) (by decide +kernel)
    (qA 17179869184 2 33 17 true (ps := List.drop 1 qJ) (by decide) TreeCert_1_1_2_18_561
      (qA 17179869184 2 33 19 true (ps := List.drop 2 qJ) (by decide) TreeCert_1_1_2_20_627
      (qA 17179869184 2 33 41 true (ps := List.drop 3 qJ) (by decide) TreeCert_1_1_2_42_1353
      (qA 17179869184 2 33 43 true (ps := List.drop 4 qJ) (by decide) TreeCert_1_1_2_44_1419
      (qA 17179869184 2 33 59 true (ps := List.drop 5 qJ) (by decide) TreeCert_1_1_2_60_1947
      (qA 17179869184 2 33 67 true (ps := List.drop 6 qJ) (by decide) TreeCert_1_1_2_68_2211
      (qA 17179869184 2 33 73 true (ps := List.drop 7 qJ) (by decide) TreeCert_1_1_2_74_2409
      (qA 17179869184 2 33 83 true (ps := List.drop 8 qJ) (by decide) TreeCert_1_1_2_84_2739
      (qA 17179869184 2 33 89 true (ps := List.drop 9 qJ) (by decide) TreeCert_1_1_2_90_2937
      (qA 17179869184 2 33 97 true (ps := List.drop 10 qJ) (by decide) TreeCert_1_1_2_98_3201
      (qA 17179869184 2 33 107 true (ps := List.drop 11 qJ) (by decide) TreeCert_1_1_2_108_3531
      (qA 17179869184 2 33 113 true (ps := List.drop 12 qJ) (by decide) TreeCert_1_1_2_114_3729
      (qA 17179869184 2 33 131 true (ps := List.drop 13 qJ) (by decide) TreeCert_1_1_2_132_4323
      (qA 17179869184 2 33 137 true (ps := List.drop 14 qJ) (by decide) TreeCert_1_1_2_138_4521
      (qA 17179869184 2 33 139 true (ps := List.drop 15 qJ) (by decide) TreeCert_1_1_2_140_4587
      rfl)))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_18_51 : tree 17179869184 true (leaf 17179869184) 3 18 51 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_20_57 : tree 17179869184 true (leaf 17179869184) 3 20 57 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_42_123 : tree 17179869184 true (leaf 17179869184) 3 42 123 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_44_129 : tree 17179869184 true (leaf 17179869184) 3 44 129 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_60_177 : tree 17179869184 true (leaf 17179869184) 3 60 177 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_68_201 : tree 17179869184 true (leaf 17179869184) 3 68 201 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_74_219 : tree 17179869184 true (leaf 17179869184) 3 74 219 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_84_249 : tree 17179869184 true (leaf 17179869184) 3 84 249 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_3_90_267 : tree 17179869184 true (leaf 17179869184) 3 90 267 = true := by
  decide +kernel

def qM : List Nat := [11, 17, 19, 41, 43, 59, 67, 73, 83, 89]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_4_3 : tree 17179869184 true (leaf 17179869184) 4 4 3 = true := by
  exact qL 17179869184 true 3 4 4 3 qM
    rfl (by decide +kernel) (by decide +kernel)
    (qA 17179869184 3 3 11 true (ps := List.drop 1 qM) (by decide) TreeCert_1_1_3_12_33
      (qA 17179869184 3 3 17 true (ps := List.drop 2 qM) (by decide) TreeCert_1_1_3_18_51
      (qA 17179869184 3 3 19 true (ps := List.drop 3 qM) (by decide) TreeCert_1_1_3_20_57
      (qA 17179869184 3 3 41 true (ps := List.drop 4 qM) (by decide) TreeCert_1_1_3_42_123
      (qA 17179869184 3 3 43 true (ps := List.drop 5 qM) (by decide) TreeCert_1_1_3_44_129
      (qA 17179869184 3 3 59 true (ps := List.drop 6 qM) (by decide) TreeCert_1_1_3_60_177
      (qA 17179869184 3 3 67 true (ps := List.drop 7 qM) (by decide) TreeCert_1_1_3_68_201
      (qA 17179869184 3 3 73 true (ps := List.drop 8 qM) (by decide) TreeCert_1_1_3_74_219
      (qA 17179869184 3 3 83 true (ps := List.drop 9 qM) (by decide) TreeCert_1_1_3_84_249
      (qA 17179869184 3 3 89 true (ps := List.drop 10 qM) (by decide) TreeCert_1_1_3_90_267
      rfl))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_12_11 : tree 17179869184 true (leaf 17179869184) 4 12 11 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_18_17 : tree 17179869184 true (leaf 17179869184) 4 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_20_19 : tree 17179869184 true (leaf 17179869184) 4 20 19 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_42_41 : tree 17179869184 true (leaf 17179869184) 4 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_4_44_43 : tree 17179869184 true (leaf 17179869184) 4 44 43 = true := by
  decide +kernel

def qP : List Nat := [3, 11, 17, 19, 41, 43]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_1_5_0_1 : tree 17179869184 true (leaf 17179869184) 5 0 1 = true := by
  exact qL 17179869184 true 4 5 0 1 qP
    rfl (by decide +kernel) (by decide +kernel)
    (qA 17179869184 4 1 3 true (ps := List.drop 1 qP) (by decide) TreeCert_1_1_4_4_3
      (qA 17179869184 4 1 11 true (ps := List.drop 2 qP) (by decide) TreeCert_1_1_4_12_11
      (qA 17179869184 4 1 17 true (ps := List.drop 3 qP) (by decide) TreeCert_1_1_4_18_17
      (qA 17179869184 4 1 19 true (ps := List.drop 4 qP) (by decide) TreeCert_1_1_4_20_19
      (qA 17179869184 4 1 41 true (ps := List.drop 5 qP) (by decide) TreeCert_1_1_4_42_41
      (qA 17179869184 4 1 43 true (ps := List.drop 6 qP) (by decide) TreeCert_1_1_4_44_43
      rfl))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_2_6_0_1 : tree 68719476736 false (leaf 68719476736) 6 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_2_6_0_1 : tree 68719476736 true (leaf 68719476736) 6 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_3_7_0_1 : tree 549755813888 false (leaf 549755813888) 7 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_3_7_0_1 : tree 549755813888 true (leaf 549755813888) 7 0 1 = true := by
  decide +kernel

abbrev complete_tree_checks : qV := by
  intro f ⟨j,hj⟩
  cases j with
  | zero =>
    cases f with
    | false => exact qQ false _ 4294967296 4 rfl rfl TreeCert_0_0_4_0_1
    | true => exact qQ true _ 4294967296 4 rfl rfl TreeCert_1_0_4_0_1
  | succ j =>
    cases j with
    | zero =>
      cases f with
      | false => exact qQ false _ 17179869184 5 rfl rfl TreeCert_0_1_5_0_1
      | true => exact qQ true _ 17179869184 5 rfl rfl TreeCert_1_1_5_0_1
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | false => exact qQ false _ 68719476736 6 rfl rfl TreeCert_0_2_6_0_1
        | true => exact qQ true _ 68719476736 6 rfl rfl TreeCert_1_2_6_0_1
      | succ j =>
        cases j with
        | zero =>
          cases f with
          | false => exact qQ false _ 549755813888 7 rfl rfl TreeCert_0_3_7_0_1
          | true => exact qQ true _ 549755813888 7 rfl rfl TreeCert_1_3_7_0_1
        | succ j =>
          omega

end A004432FactorSieve

/-! The rank-four lift and two algebraic lemmas are reproduced from the checked
checkpoint so this file only needs the designated import. -/

namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

end A004432Congruence

namespace OMA.S_oeis_a004432

end OMA.S_oeis_a004432

namespace A004432Neighbors

open OMA.S_oeis_a004432

section
variable {K : Type*} [Field K]

end

structure Vec (R : Type*) where
  x : R
  y : R
  z : R

private abbrev Vec.extensional {R : Type*} {v w : Vec R}
    (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

set_option maxHeartbeats 4000000 in
instance {R : Type*} [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

@[simp] private theorem zero_x {R} [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] private theorem zero_y {R} [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] private theorem zero_z {R} [Zero R] : (0 : Vec R).z = 0 := rfl

set_option maxHeartbeats 4000000 in
private def scale {R} [Mul R] (a : R) (v : Vec R) : Vec R :=
  ⟨a*v.x, a*v.y, a*v.z⟩

set_option maxHeartbeats 4000000 in
def dot {R} [CommRing R] (v w : Vec R) : R :=
  v.x*w.x + v.y*w.y + v.z*w.z

set_option maxHeartbeats 4000000 in
def red (p : ℕ) (v : Vec ℤ) : Vec (ZMod p) := ⟨v.x, v.y, v.z⟩

@[simp] private theorem scale_zero_left {R} [CommRing R] (v : Vec R) : scale 0 v = 0 := by
  apply Vec.extensional <;> simp [scale] <;> rfl

@[simp] private theorem scale_one_left {R} [CommRing R] (v : Vec R) : scale 1 v = v := by
  apply Vec.extensional <;> simp [scale]

@[simp] private theorem red_zero (p : ℕ) : red p 0 = 0 := by
  apply Vec.extensional <;> simp [red]

set_option maxHeartbeats 4000000 in
/-- The transpose of the integral quaternion conjugation matrix. -/
private def turn {R} [CommRing R] (r s t u : R) (v : Vec R) : Vec R :=
  ⟨(r^2+s^2-t^2-u^2)*v.x + 2*(s*t+r*u)*v.y + 2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x + (r^2-s^2+t^2-u^2)*v.y + 2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x + 2*(t*u-r*s)*v.y + (r^2-s^2-t^2+u^2)*v.z⟩

@[simp] private theorem turn_zero {R} [CommRing R] (r s t u : R) :
    turn r s t u 0 = 0 := by apply Vec.extensional <;> simp [turn]

/-- The map has integral coefficients, multiplies inner products by p², is
invertible modulo each other prime, and has kernel l-perp modulo p. -/
private structure Rotation (p : ℕ) (l : Vec (ZMod p)) where
  act : Vec ℤ → Vec ℤ
  inner_eq : ∀ v w, dot (act v) (act w) = (p:ℤ)^2 * dot v w
  kernel_at : ∀ v, red p (act v) = 0 ↔ dot l (red p v) = 0
  away : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, red q (act v) = 0 → red q v = 0

end A004432Neighbors

namespace A004432Neighbors

open OMA.S_oeis_a004432

end A004432Neighbors

namespace A004432Neighbors

open OMA.S_oeis_a004432

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 4*d.p^2 < 131072 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxHeartbeats 4000000 in
private def remaining : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,0,0,0), (2,0,0,0), (3,0,0,0), (5,0,0,0), (6,0,0,0),
   (9,0,0,0), (10,0,0,0), (11,0,0,0), (13,0,0,0), (14,1,2,3),
   (17,0,0,0), (18,0,0,0), (19,0,0,0), (21,1,2,4), (22,0,0,0),
   (25,0,0,0), (26,1,3,4), (27,0,0,0), (29,2,3,4), (30,1,2,5),
   (33,0,0,0), (34,0,0,0), (35,1,3,5), (37,0,0,0), (42,1,4,5),
   (43,0,0,0), (45,2,4,5), (46,1,3,6), (49,2,3,6), (51,0,0,0),
   (54,1,2,7), (57,0,0,0), (58,0,0,0), (61,3,4,6), (66,1,4,7),
   (67,0,0,0), (69,1,2,8), (70,3,5,6), (73,0,0,0), (75,1,5,7),
   (78,2,5,7), (81,1,4,8), (82,0,0,0), (85,0,0,0), (90,1,5,8),
   (91,1,3,9), (93,2,5,8), (94,2,3,9), (97,0,0,0), (99,0,0,0),
   (102,0,0,0), (105,1,2,10), (115,3,5,9), (117,1,4,10), (118,1,6,9),
   (123,0,0,0), (130,0,0,0), (133,4,6,9), (138,1,4,11), (142,5,6,9),
   (145,3,6,10), (147,1,5,11), (150,1,7,10), (153,2,7,10), (157,2,3,12),
   (162,4,5,11), (163,0,0,0), (165,1,8,10), (177,0,0,0), (178,3,5,12),
   (187,0,0,0), (190,3,9,10), (193,0,0,0), (195,1,5,13), (198,2,5,13),
   (205,5,6,12), (210,4,5,13), (217,3,8,12), (225,2,5,14), (235,1,3,15),
   (238,2,3,15), (253,3,10,12), (267,0,0,0), (270,1,10,13), (273,1,4,16),
   (277,4,6,15), (282,1,5,16), (298,3,8,15), (310,2,9,15), (315,1,5,17),
   (322,3,12,13), (330,4,5,17), (333,4,11,14), (337,2,3,18), (345,5,8,16),
   (357,1,10,16), (358,3,5,18), (373,2,12,15), (378,1,4,19), (382,3,7,18),
   (385,4,12,15), (387,1,5,19), (393,2,10,17), (403,3,13,15), (417,1,4,20),
   (427,9,11,15), (435,5,7,19), (438,7,10,17), (442,3,12,17), (445,3,6,20),
   (450,1,7,20), (457,6,14,15), (462,1,10,19), (477,3,12,18), (478,1,6,21),
   (483,1,11,19), (498,4,11,19), (522,1,11,20), (550,1,15,18), (553,2,15,18),
   (555,1,5,23), (562,9,15,16), (595,3,15,19), (597,1,14,20), (603,5,7,23),
   (610,3,5,24), (625,9,12,20), (627,0,0,0), (630,1,2,25), (658,1,9,24),
   (697,0,0,0), (702,1,5,26), (715,3,9,25), (730,8,15,21), (793,6,9,26),
   (795,1,13,25), (837,2,7,28), (858,1,4,29), (918,2,17,25), (925,3,4,30),
   (973,3,8,30), (982,1,9,30), (1038,1,14,29), (1045,1,12,30), (1138,3,20,27),
   (1155,1,23,25), (1170,4,23,25), (1285,6,15,32), (1302,1,25,26), (1365,2,20,31),
   (1422,1,14,35), (1435,9,25,27), (1450,9,12,35), (1467,1,25,29), (1593,7,10,38),
   (1677,8,13,38), (1710,1,22,35), (1890,1,17,40), (1995,1,25,37), (2737,6,10,51),
   (2842,3,23,48), (2893,6,16,51), (2907,1,35,41), (2970,1,37,40), (3003,5,13,53),
   (3315,1,17,55), (4075,5,9,63), (4158,1,26,59), (5377,6,21,70), (5413,2,15,72),
   (7065,7,46,70)]

set_option maxHeartbeats 4000000 in
private def entryOK (d : ℕ × ℕ × ℕ × ℕ) : Prop :=
  d.1 ∈ exceptions ∨
    0 < d.2.1 ∧ d.2.1 < d.2.2.1 ∧ d.2.2.1 < d.2.2.2 ∧
    d.1 = d.2.1^2 + d.2.2.1^2 + d.2.2.2^2

set_option maxHeartbeats 4000000 in
private instance (d) : Decidable (entryOK d) := by unfold entryOK; infer_instance

set_option maxHeartbeats 4000000 in
private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (4*d.p^2 < n) && !(d.mask.testBit (n % d.p))

set_option maxHeartbeats 4000000 in
private def lowOK (n : ℕ) : Prop :=
  n % 4 = 0 ∨ n % 8 = 7 ∨ rows.any (hit n) = true ∨ n ∈ remaining.map Prod.fst

set_option maxHeartbeats 4000000 in
private instance (n) : Decidable (lowOK n) := by unfold lowOK; infer_instance

end A004432Neighbors

namespace A004432RationalDescent

open OMA.S_oeis_a004432

end A004432RationalDescent



namespace A004432Neighbors

open OMA.S_oeis_a004432

end A004432Neighbors

namespace A004432Norm

end A004432Norm

namespace A004432Spacing

end A004432Spacing

namespace A004432Spacing

end A004432Spacing

namespace A004432Spacing

end A004432Spacing

namespace A004432Spacing

end A004432Spacing

namespace A004432Spacing

open Real Finset MeasureTheory

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

end field

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

end poly

variable (q R : ℕ)

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

variable (q R : ℕ)

end A004432Det.Divisibility

namespace A004432Det

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

end A004432Det.Primes

end

namespace A004432Det

end A004432Det

namespace A004432PrimeObstructions

open OMA.S_oeis_a004432

end A004432PrimeObstructions

namespace A004432DetComparison

open Real

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

end A004432PrimeMass

namespace A004432DetEnd

open OMA.S_oeis_a004432 A004432PrimeMass Real

end A004432DetEnd

theorem OMA.solution : OMA.R_oeis_a004432_R2.H4 := by
  intro s hl hu hf
  exact A004432FactorSieve.coverage_of_trees A004432FactorSieve.complete_tree_checks hl hu true hf
