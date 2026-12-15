import OMAStatements.S_mo_361410

/-!
# Proof of mo-361410: Automorphisms of `k[x, y, z]` over `k[x]`

Purely constructive proof (axioms: `[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace OMA.P_mo_361410

open OMA.S_mo_361410

private abbrev RFO (k : Type) [Field k] := ratFuncRingOps k
private abbrev P1O (k : Type) [Field k] := poly1RingOps k
private abbrev bcPoly {k : Type} [Field k] := @Poly2Aut.baseChangePoly k _

/-! ## Section 1: Field helpers, `finSum` lemmas, and `Poly1 k` algebra -/

private theorem field_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  rcases exists_pair_ne k with ⟨a, b, hab⟩
  apply hab
  have ha : a = 0 := by rw [← mul_one a, h, mul_zero]
  have hb : b = 0 := by rw [← mul_one b, h, mul_zero]
  rw [ha, hb]

private theorem field_mul_ne_zero {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro hab
  apply hb
  have h1 : a⁻¹ * (a * b) = 0 := by rw [hab, mul_zero]
  rw [← mul_assoc, mul_comm a⁻¹ a, Field.mul_inv_cancel a ha, one_mul] at h1
  exact h1

private theorem field_neg_add {k : Type} [Field k] (a b : k) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private theorem finSum_congr_k {k : Type} [Field k] {f g : Nat → k} :
    ∀ m, (∀ i, i < m → f i = g i) → finSum (0 : k) (· + ·) f m = finSum (0 : k) (· + ·) g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [finSum]
    rw [finSum_congr_k m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem finSum_zero_k {k : Type} [Field k] {f : Nat → k} :
    ∀ m, (∀ i, i < m → f i = 0) → finSum (0 : k) (· + ·) f m = 0
  | 0, _ => rfl
  | m + 1, hf => by
    simp only [finSum]
    rw [finSum_zero_k m (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), add_zero]

private theorem finSum_add_k {k : Type} [Field k] (f g : Nat → k) :
    ∀ m, finSum (0 : k) (· + ·) (fun i => f i + g i) m =
      finSum (0 : k) (· + ·) f m + finSum (0 : k) (· + ·) g m
  | 0 => (add_zero 0).symm
  | m + 1 => by
    simp only [finSum]
    rw [finSum_add_k f g m, add_assoc, add_assoc, ← add_assoc (finSum 0 (· + ·) g m),
        add_comm (finSum 0 (· + ·) g m) (f m), add_assoc]

private theorem finSum_neg_k {k : Type} [Field k] (f : Nat → k) :
    ∀ m, finSum (0 : k) (· + ·) (fun i => -(f i)) m = -(finSum (0 : k) (· + ·) f m)
  | 0 => neg_zero.symm
  | m + 1 => by simp only [finSum]; rw [finSum_neg_k f m, ← field_neg_add]

private theorem finSum_mul_left_k {k : Type} [Field k] (c : k) (f : Nat → k) :
    ∀ m, finSum (0 : k) (· + ·) (fun i => c * f i) m = c * finSum (0 : k) (· + ·) f m
  | 0 => (mul_zero c).symm
  | m + 1 => by simp only [finSum]; rw [finSum_mul_left_k c f m, left_distrib]

private theorem finSum_mul_right_k {k : Type} [Field k] (c : k) (f : Nat → k) :
    ∀ m, finSum (0 : k) (· + ·) (fun i => f i * c) m = finSum (0 : k) (· + ·) f m * c
  | 0 => (zero_mul c).symm
  | m + 1 => by simp only [finSum]; rw [finSum_mul_right_k c f m, right_distrib]

private theorem finSum_swap_k {k : Type} [Field k] (f : Nat → Nat → k) :
    ∀ m n, finSum (0 : k) (· + ·) (fun i => finSum (0 : k) (· + ·) (fun j => f i j) n) m =
      finSum (0 : k) (· + ·) (fun j => finSum (0 : k) (· + ·) (fun i => f i j) m) n
  | 0, n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [finSum] at ih ⊢; rw [← ih, add_zero]
  | m + 1, n => by simp only [finSum]; rw [finSum_swap_k f m n, ← finSum_add_k]

private theorem finSum_single_k {k : Type} [Field k] (f : Nat → k) (idx : Nat) :
    ∀ m, (∀ i, i < m → i ≠ idx → f i = 0) →
      finSum (0 : k) (· + ·) f m = if idx < m then f idx else 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [finSum]
    rw [finSum_single_k f idx m (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne)]
    by_cases hlt : idx < m
    · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), h m (Nat.lt_succ_self m) (by omega), add_zero]
    · by_cases heq : idx = m
      · subst heq; rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), zero_add]
      · rw [if_neg hlt, if_neg (by omega), h m (Nat.lt_succ_self m) (by omega), add_zero]

/-! ### `Poly1` basic coefficient lemmas -/

private theorem zo {k : Type} [Field k] (i : Nat) :
    (Poly1.zero : Poly1 k).coeff i = 0 := by
  unfold Poly1.coeff Poly1.zero; split <;> rfl

private theorem p1_coeff_const {k : Type} [Field k] (c : k) (i : Nat) :
    (Poly1.const c).coeff i = if i = 0 then c else 0 := by
  unfold Poly1.coeff Poly1.const
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

private theorem p1_coeff_one {k : Type} [Field k] (i : Nat) :
    (Poly1.one : Poly1 k).coeff i = if i = 0 then 1 else 0 :=
  p1_coeff_const 1 i

private theorem p1_coeff_X {k : Type} [Field k] (i : Nat) :
    (Poly1.X : Poly1 k).coeff i = if i = 1 then 1 else 0 := by
  unfold Poly1.coeff Poly1.X
  by_cases hi : i = 1
  · subst hi; simp
  · by_cases hle : i ≤ 1 <;> simp [hi, hle]

private theorem p1_coeff_vanish {k : Type} [Field k] (p : Poly1 k) {i : Nat} (hi : p.bound < i) :
    p.coeff i = 0 := by
  unfold Poly1.coeff; rw [if_neg (by omega)]

private theorem zT {k : Type} [Field k] (p q : Poly1 k) (i : Nat) :
    (Poly1.add p q).coeff i = p.coeff i + q.coeff i := by
  change (if i ≤ max p.bound q.bound then p.coeff i + q.coeff i else 0) = p.coeff i + q.coeff i
  by_cases hle : i ≤ max p.bound q.bound
  · rw [if_pos hle]
  · rw [if_neg hle]
    have hp : p.coeff i = 0 := p1_coeff_vanish p (by omega)
    have hq : q.coeff i = 0 := p1_coeff_vanish q (by omega)
    rw [hp, hq, add_zero]

private theorem p1_coeff_neg {k : Type} [Field k] (p : Poly1 k) (i : Nat) :
    (Poly1.neg p).coeff i = -(p.coeff i) := by
  change (if i ≤ p.bound then -(p.coeff i) else 0) = -(p.coeff i)
  by_cases hle : i ≤ p.bound
  · rw [if_pos hle]
  · rw [if_neg hle, p1_coeff_vanish p (by omega), neg_zero]

private theorem zG {k : Type} [Field k] (p q : Poly1 k) (n : Nat) :
    (Poly1.mul p q).coeff n =
      finSum (0 : k) (· + ·) (fun i => p.coeff i * q.coeff (n - i)) (n + 1) := by
  change (if n ≤ p.bound + q.bound then
      finSum (0 : k) (· + ·) (fun i => p.coeff i * q.coeff (n - i)) (n + 1) else 0) = _
  by_cases hle : n ≤ p.bound + q.bound
  · rw [if_pos hle]
  · rw [if_neg hle]
    symm
    apply finSum_zero_k
    intro i _
    by_cases hp : p.bound < i
    · rw [p1_coeff_vanish p hp, zero_mul]
    · rw [p1_coeff_vanish q (by omega), mul_zero]

private theorem ql {k : Type} [Field k] (p : Poly1 k) : Poly1.Eq p p :=
  fun _ => rfl

private theorem qb {k : Type} [Field k] {p q : Poly1 k} (h : Poly1.Eq p q) : Poly1.Eq q p :=
  fun i => (h i).symm

private theorem qR {k : Type} [Field k] {p q r : Poly1 k}
    (h1 : Poly1.Eq p q) (h2 : Poly1.Eq q r) : Poly1.Eq p r :=
  fun i => (h1 i).trans (h2 i)

private theorem zP {k : Type} [Field k] {p₁ p₂ q₁ q₂ : Poly1 k}
    (hp : Poly1.Eq p₁ p₂) (hq : Poly1.Eq q₁ q₂) : Poly1.Eq (Poly1.add p₁ q₁) (Poly1.add p₂ q₂) :=
  fun i => by rw [zT, zT, hp i, hq i]

private theorem p1_neg_congr {k : Type} [Field k] {p q : Poly1 k}
    (hp : Poly1.Eq p q) : Poly1.Eq (Poly1.neg p) (Poly1.neg q) :=
  fun i => by rw [p1_coeff_neg, p1_coeff_neg, hp i]

private theorem qa {k : Type} [Field k] {p₁ p₂ q₁ q₂ : Poly1 k}
    (hp : Poly1.Eq p₁ p₂) (hq : Poly1.Eq q₁ q₂) : Poly1.Eq (Poly1.mul p₁ q₁) (Poly1.mul p₂ q₂) :=
  fun n => by
    rw [zG, zG]
    apply finSum_congr_k
    intro i _; rw [hp i, hq (n - i)]

private theorem p1_add_comm {k : Type} [Field k] (p q : Poly1 k) :
    Poly1.Eq (Poly1.add p q) (Poly1.add q p) :=
  fun i => by rw [zT, zT, add_comm]

private theorem p1_add_assoc {k : Type} [Field k] (p q r : Poly1 k) :
    Poly1.Eq (Poly1.add (Poly1.add p q) r) (Poly1.add p (Poly1.add q r)) :=
  fun i => by rw [zT, zT, zT, zT, add_assoc]

private theorem p1_add_zero {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.add p Poly1.zero) p :=
  fun i => by rw [zT, zo, add_zero]

private theorem p1_zero_add {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.add Poly1.zero p) p :=
  fun i => by rw [zT, zo, zero_add]

private theorem p1_add_neg {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.add p (Poly1.neg p)) Poly1.zero :=
  fun i => by rw [zT, p1_coeff_neg, zo, add_neg_cancel]

private theorem qt {k : Type} [Field k] (p q : Poly1 k) :
    Poly1.Eq (Poly1.mul p q) (Poly1.mul q p) := by
  intro n
  rw [zG, zG]
  have hshift : ∀ r (g : Nat → k),
      finSum (0 : k) (· + ·) g (r + 1) = g 0 + finSum (0 : k) (· + ·) (fun i => g (i + 1)) r := by
    intro r
    induction r with
    | zero => intro g; simp [finSum]
    | succ r ihr =>
      intro g
      change finSum (0 : k) (· + ·) g (r + 1) + g (r + 1) =
        g 0 + (finSum (0 : k) (· + ·) (fun i => g (i + 1)) r + g (r + 1))
      rw [ihr g, add_assoc]
  have hrev : ∀ m (f : Nat → k), finSum (0 : k) (· + ·) f m =
      finSum (0 : k) (· + ·) (fun i => f (m - 1 - i)) m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      rw [hshift m (fun i => f (m + 1 - 1 - i))]
      have h0 : m + 1 - 1 - 0 = m := by omega
      have hsub : (fun i => f (m + 1 - 1 - (i + 1))) = (fun i => f (m - 1 - i)) := by
        funext i; congr 1; omega
      rw [h0, hsub, ← ih f, add_comm]
      rfl
  rw [hrev (n + 1)]
  apply finSum_congr_k
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

private theorem p1_left_distrib {k : Type} [Field k] (p q r : Poly1 k) :
    Poly1.Eq (Poly1.mul p (Poly1.add q r)) (Poly1.add (Poly1.mul p q) (Poly1.mul p r)) := by
  intro n
  rw [zG, zT, zG, zG, ← finSum_add_k]
  apply finSum_congr_k
  intro i _
  rw [zT, left_distrib]

private theorem zv {k : Type} [Field k] (p q r : Poly1 k) :
    Poly1.Eq (Poly1.mul (Poly1.add p q) r) (Poly1.add (Poly1.mul p r) (Poly1.mul q r)) :=
  qR (qt _ _)
    (qR (p1_left_distrib r p q)
      (zP (qt r p) (qt r q)))

private theorem qk {k : Type} [Field k] (p q r : Poly1 k) :
    Poly1.Eq (Poly1.mul (Poly1.mul p q) r) (Poly1.mul p (Poly1.mul q r)) := by
  intro n
  rw [zG, zG]
  have hL : finSum (0 : k) (· + ·) (fun i => (Poly1.mul p q).coeff i * r.coeff (n - i)) (n + 1) =
      finSum (0 : k) (· + ·) (fun i => finSum (0 : k) (· + ·) (fun j => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (n - i) else 0) (n + 1)) (n + 1) := by
    apply finSum_congr_k
    intro i hi
    rw [zG, ← finSum_mul_right_k]
    have hsplit : ∀ m, i < m → finSum (0 : k) (· + ·) (fun j => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (n - i) else 0) m =
        finSum (0 : k) (· + ·) (fun j => p.coeff j * q.coeff (i - j) * r.coeff (n - i)) (i + 1) := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        intro him
        by_cases hm : m = i
        · subst hm; apply finSum_congr_k; intro j hj; rw [if_pos (by omega)]
        · change finSum (0 : k) (· + ·) (fun j => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (n - i) else 0) m +
              (if m ≤ i then p.coeff m * q.coeff (i - m) * r.coeff (n - i) else 0) = _
          rw [ih (by omega), if_neg (by omega), add_zero]
    rw [hsplit (n + 1) hi]
  have hR : finSum (0 : k) (· + ·) (fun j => p.coeff j * (Poly1.mul q r).coeff (n - j)) (n + 1) =
      finSum (0 : k) (· + ·) (fun j => finSum (0 : k) (· + ·) (fun i => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (n - i) else 0) (n + 1)) (n + 1) := by
    apply finSum_congr_k
    intro j hj
    rw [zG, ← finSum_mul_left_k]
    have hshift : ∀ m, j + m ≤ n + 1 →
        finSum (0 : k) (· + ·) (fun i => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (n - i) else 0) (j + m) =
        finSum (0 : k) (· + ·) (fun t => p.coeff j * (q.coeff t * r.coeff (n - j - t))) m := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.add_zero]
        apply finSum_zero_k; intro i hi; rw [if_neg (by omega)]
      | succ m ihm =>
        intro hjm
        rw [show j + (m + 1) = (j + m) + 1 by omega]
        simp only [finSum]
        rw [ihm (by omega), if_pos (by omega)]
        have h1 : j + m - j = m := by omega
        have h2 : n - (j + m) = n - j - m := by omega
        rw [h1, h2, mul_assoc]
    have hjn : j + (n - j + 1) = n + 1 := by omega
    rw [← hjn, hshift (n - j + 1) (by omega)]
  rw [hL, hR, finSum_swap_k]

private theorem zA {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.mul p Poly1.one) p := by
  intro n
  rw [zG]
  rw [finSum_single_k _ n (n + 1)]
  · rw [if_pos (Nat.lt_succ_self n), Nat.sub_self, p1_coeff_one, if_pos rfl, mul_one]
  · intro i hi hne
    rw [p1_coeff_one, if_neg (by omega), mul_zero]

private theorem p1_one_mul {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.mul Poly1.one p) p :=
  qR (qt _ _) (zA p)

private theorem zX {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.mul Poly1.zero p) Poly1.zero := by
  intro n; rw [zG, zo]
  apply finSum_zero_k; intro i _; rw [zo, zero_mul]

private theorem p1_mul_zero {k : Type} [Field k] (p : Poly1 k) :
    Poly1.Eq (Poly1.mul p Poly1.zero) Poly1.zero :=
  qR (qt _ _) (zX p)

private theorem p1_neg_mul {k : Type} [Field k] (p q : Poly1 k) :
    Poly1.Eq (Poly1.mul (Poly1.neg p) q) (Poly1.neg (Poly1.mul p q)) := by
  intro n; rw [zG, p1_coeff_neg, zG, ← finSum_neg_k]
  apply finSum_congr_k; intro i _; rw [p1_coeff_neg, neg_mul]

/-! ### Constructive degree and integral domain property for `Poly1 k` -/

private def findDegK {k : Type} [Field k] [DecidableEq k] (f : Nat → k) : Nat → Nat
  | 0 => 0
  | n + 1 => if f (n + 1) = 0 then findDegK f n else n + 1

private theorem findDegK_vanish {k : Type} [Field k] [DecidableEq k] (f : Nat → k) :
    ∀ n i, findDegK f n < i → i ≤ n → f i = 0
  | 0, _, h1, h2 => by omega
  | n + 1, i, h1, h2 => by
    unfold findDegK at h1
    split at h1
    · rename_i htop
      by_cases hi : i = n + 1
      · subst hi; exact htop
      · exact findDegK_vanish f n i h1 (by omega)
    · omega

private theorem findDegK_exact {k : Type} [Field k] [DecidableEq k] (f : Nat → k) :
    ∀ n, findDegK f n = 0 ∨ f (findDegK f n) ≠ 0
  | 0 => Or.inl rfl
  | n + 1 => by
    unfold findDegK; split
    · exact findDegK_exact f n
    · rename_i hne; exact Or.inr hne

private def p1Deg {k : Type} [Field k] [DecidableEq k] (p : Poly1 k) : Nat :=
  findDegK p.coeff p.bound

private theorem p1Deg_vanish {k : Type} [Field k] [DecidableEq k] (p : Poly1 k) {i : Nat}
    (hi : p1Deg p < i) : p.coeff i = 0 := by
  by_cases hle : i ≤ p.bound
  · exact findDegK_vanish p.coeff p.bound i hi hle
  · exact p1_coeff_vanish p (by omega)

private theorem p1Deg_top_ne_zero {k : Type} [Field k] [DecidableEq k] {p : Poly1 k}
    (hp : ¬ Poly1.Eq p Poly1.zero) : p.coeff (p1Deg p) ≠ 0 := by
  rcases findDegK_exact p.coeff p.bound with h0 | hne
  · intro hz
    apply hp
    intro i
    rw [zo]
    by_cases hi : i = 0
    · subst hi; rw [← h0]; exact hz
    · exact p1Deg_vanish p (by unfold p1Deg; omega)
  · exact hne

private theorem p1Deg_eq {k : Type} [Field k] [DecidableEq k] {p q : Poly1 k}
    (h : Poly1.Eq p q) : p1Deg p = p1Deg q := by
  by_cases hlt : p1Deg p < p1Deg q
  · exfalso
    rcases findDegK_exact q.coeff q.bound with hq0 | hqne
    · unfold p1Deg at hlt; omega
    · have hp0 := p1Deg_vanish p hlt
      rw [h (p1Deg q)] at hp0
      exact hqne hp0
  · by_cases hgt : p1Deg q < p1Deg p
    · exfalso
      rcases findDegK_exact p.coeff p.bound with hp0 | hpne
      · unfold p1Deg at hgt; omega
      · have hq0 := p1Deg_vanish q hgt
        rw [← h (p1Deg p)] at hq0
        exact hpne hq0
    · omega

private theorem p1_mul_top_coeff {k : Type} [Field k] [DecidableEq k] (p q : Poly1 k) :
    (Poly1.mul p q).coeff (p1Deg p + p1Deg q) = p.coeff (p1Deg p) * q.coeff (p1Deg q) := by
  rw [zG, finSum_single_k _ (p1Deg p) (p1Deg p + p1Deg q + 1)]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left]
  · intro i _ hne
    by_cases h1 : p1Deg p < i
    · rw [p1Deg_vanish p h1, zero_mul]
    · rw [p1Deg_vanish q (by omega), mul_zero]

private theorem p1_mul_ne_zero {k : Type} [Field k] [DecidableEq k] {p q : Poly1 k}
    (hp : ¬ Poly1.Eq p Poly1.zero) (hq : ¬ Poly1.Eq q Poly1.zero) :
    ¬ Poly1.Eq (Poly1.mul p q) Poly1.zero := by
  intro hmz
  have h0 : (Poly1.mul p q).coeff (p1Deg p + p1Deg q) = 0 := by
    rw [hmz (p1Deg p + p1Deg q), zo]
  rw [p1_mul_top_coeff] at h0
  exact field_mul_ne_zero (p1Deg_top_ne_zero hp) (p1Deg_top_ne_zero hq) h0

private theorem p1_mul_deg {k : Type} [Field k] [DecidableEq k] {p q : Poly1 k}
    (hp : ¬ Poly1.Eq p Poly1.zero) (hq : ¬ Poly1.Eq q Poly1.zero) :
    p1Deg (Poly1.mul p q) = p1Deg p + p1Deg q := by
  have hne : (Poly1.mul p q).coeff (p1Deg p + p1Deg q) ≠ 0 := by
    rw [p1_mul_top_coeff]
    exact field_mul_ne_zero (p1Deg_top_ne_zero hp) (p1Deg_top_ne_zero hq)
  have hge : p1Deg p + p1Deg q ≤ p1Deg (Poly1.mul p q) := by
    by_cases hlt : p1Deg (Poly1.mul p q) < p1Deg p + p1Deg q
    · exact False.elim (hne (p1Deg_vanish _ hlt))
    · omega
  have hle : p1Deg (Poly1.mul p q) ≤ p1Deg p + p1Deg q := by
    by_cases hgt : p1Deg p + p1Deg q < p1Deg (Poly1.mul p q)
    · exfalso
      have htop := p1Deg_top_ne_zero (p1_mul_ne_zero hp hq)
      apply htop
      rw [zG]
      apply finSum_zero_k
      intro i _
      by_cases h1 : p1Deg p < i
      · rw [p1Deg_vanish p h1, zero_mul]
      · rw [p1Deg_vanish q (by omega), mul_zero]
    · omega
  omega

private theorem p1_mul_right_cancel {k : Type} [Field k] [DecidableEq k] {p q r : Poly1 k}
    (hr : ¬ Poly1.Eq r Poly1.zero) (h : Poly1.Eq (Poly1.mul p r) (Poly1.mul q r)) :
    Poly1.Eq p q := by
  have hsub : Poly1.Eq (Poly1.mul (Poly1.add p (Poly1.neg q)) r) Poly1.zero := by
    apply qR (zv p (Poly1.neg q) r)
    apply qR (zP h (p1_neg_mul q r))
    exact p1_add_neg (Poly1.mul q r)
  have hdiff : Poly1.Eq (Poly1.add p (Poly1.neg q)) Poly1.zero := by
    by_cases hz : Poly1.Eq (Poly1.add p (Poly1.neg q)) Poly1.zero
    · exact hz
    · exact False.elim (p1_mul_ne_zero hz hr hsub)
  intro i
  have hi := hdiff i
  rw [zT, p1_coeff_neg, zo] at hi
  have h2 : p.coeff i + (-q.coeff i + q.coeff i) = 0 + q.coeff i := by
    rw [← add_assoc, hi]
  rw [neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private theorem p1_one_ne_zero {k : Type} [Field k] : ¬ Poly1.Eq (Poly1.one : Poly1 k) Poly1.zero := by
  intro h
  have h0 := h 0
  rw [p1_coeff_one, zo, if_pos rfl] at h0
  exact field_one_ne_zero h0

private theorem p1_X_pow_coeff {k : Type} [Field k] (m : Nat) :
    ∀ i, (Poly1.pow (Poly1.X : Poly1 k) m).coeff i = if i = m then 1 else 0 := by
  induction m with
  | zero => intro i; exact p1_coeff_one i
  | succ m ih =>
    intro i
    change (Poly1.mul (Poly1.pow (Poly1.X : Poly1 k) m) Poly1.X).coeff i = _
    rw [zG]
    by_cases hi : i = m + 1
    · subst hi
      rw [if_pos rfl, finSum_single_k _ m (m + 1 + 1)]
      · rw [if_pos (by omega), ih m, if_pos rfl, Nat.add_sub_cancel_left, p1_coeff_X, if_pos rfl, mul_one]
      · intro j _ hne; rw [ih j, if_neg hne, zero_mul]
    · rw [if_neg hi]
      apply finSum_zero_k
      intro j _
      by_cases hj : j = m
      · subst hj; rw [p1_coeff_X, if_neg (by omega), mul_zero]
      · rw [ih j, if_neg hj, zero_mul]

private theorem p1_X_pow_ne_zero {k : Type} [Field k] (m : Nat) :
    ¬ Poly1.Eq (Poly1.pow (Poly1.X : Poly1 k) m) Poly1.zero := by
  intro h
  have hm := h m
  rw [p1_X_pow_coeff, if_pos rfl, zo] at hm
  exact field_one_ne_zero hm

private theorem p1_mul_X_pow_coeff_zero {k : Type} [Field k] (p : Poly1 k) {m : Nat} (hm : 1 ≤ m) :
    (Poly1.mul p (Poly1.pow Poly1.X m)).coeff 0 = 0 := by
  rw [zG]
  simp only [finSum, Nat.sub_zero, p1_X_pow_coeff, if_neg (show 0 ≠ m by omega), mul_zero, add_zero]

private theorem p1_unit_is_const {k : Type} [Field k] [DecidableEq k] {p : Poly1 k}
    (hu : Poly2Aut.IsUnit (P1O k) p) :
    ∃ c : k, c ≠ 0 ∧ Poly1.Eq p (Poly1.const c) := by
  rcases hu with ⟨_, q, _, hpq, _⟩
  have hp : ¬ Poly1.Eq p Poly1.zero := by
    intro h0
    exact p1_one_ne_zero (qR (qb hpq) (qR (qa h0 (ql q)) (zX q)))
  have hq : ¬ Poly1.Eq q Poly1.zero := by
    intro h0
    exact p1_one_ne_zero (qR (qb hpq) (qR (qa (ql p) h0) (p1_mul_zero p)))
  have hdeg : p1Deg p + p1Deg q = 0 := by
    have hpq' : Poly1.Eq (Poly1.mul p q) Poly1.one := hpq
    rw [← p1_mul_deg hp hq, p1Deg_eq hpq']
    rfl
  have hp0 : p1Deg p = 0 := by omega
  refine ⟨p.coeff 0, ?_, ?_⟩
  · have htop := p1Deg_top_ne_zero hp
    rw [hp0] at htop; exact htop
  · intro i
    rw [p1_coeff_const]
    by_cases hi : i = 0
    · subst hi; simp
    · rw [if_neg hi]; exact p1Deg_vanish p (by omega)

private theorem p1_const_mul {k : Type} [Field k] (a b : k) :
    Poly1.Eq (Poly1.mul (Poly1.const a) (Poly1.const b)) (Poly1.const (a * b)) := by
  intro n
  rw [zG, p1_coeff_const]
  by_cases hn : n = 0
  · subst hn
    simp [finSum, p1_coeff_const]
  · rw [if_neg hn]
    apply finSum_zero_k
    intro i _
    by_cases hi : i = 0
    · subst hi
      rw [Nat.sub_zero, p1_coeff_const b n, if_neg hn, mul_zero]
    · rw [p1_coeff_const a i, if_neg hi, zero_mul]

private def decPoly1Eq {k : Type} [Field k] [DecidableEq k] (p q : Poly1 k) :
    Decidable (Poly1.Eq p q) :=
  let B := max p.bound q.bound
  let check : Bool := (List.range (B + 1)).all (fun i => decide (p.coeff i = q.coeff i))
  if hc : check = true then
    isTrue (fun i => by
      by_cases hi : i ≤ B
      · have hmem : i ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
        have hall := List.all_eq_true.mp hc i hmem
        exact of_decide_eq_true hall
      · rw [p1_coeff_vanish p (by omega), p1_coeff_vanish q (by omega)])
  else
    isFalse (fun heq => by
      apply hc
      rw [List.all_eq_true]
      intro i _
      exact decide_eq_true (heq i))

/-! ## Section 2: `RatFunc k` field algebra and obstruction lemma -/

private theorem zZ {k : Type} [Field k] (a : RatFunc k) : RatFunc.Eq a a :=
  ql _

private theorem rf_eq_symm {k : Type} [Field k] {a b : RatFunc k} (h : RatFunc.Eq a b) :
    RatFunc.Eq b a :=
  qb h

private theorem zQ {k : Type} [Field k] [DecidableEq k] {a b c : RatFunc k}
    (hb : RatFunc.Valid b) (h1 : RatFunc.Eq a b) (h2 : RatFunc.Eq b c) : RatFunc.Eq a c := by
  apply p1_mul_right_cancel hb
  have s1 : Poly1.Eq (Poly1.mul (Poly1.mul a.num c.den) b.den) (Poly1.mul (Poly1.mul a.num b.den) c.den) :=
    qR (qk _ _ _) (qR (qa (ql _) (qt _ _)) (qb (qk _ _ _)))
  have s2 : Poly1.Eq (Poly1.mul (Poly1.mul a.num b.den) c.den) (Poly1.mul (Poly1.mul b.num a.den) c.den) :=
    qa h1 (ql _)
  have s3 : Poly1.Eq (Poly1.mul (Poly1.mul b.num a.den) c.den) (Poly1.mul (Poly1.mul b.num c.den) a.den) :=
    qR (qk _ _ _) (qR (qa (ql _) (qt _ _)) (qb (qk _ _ _)))
  have s4 : Poly1.Eq (Poly1.mul (Poly1.mul b.num c.den) a.den) (Poly1.mul (Poly1.mul c.num b.den) a.den) :=
    qa h2 (ql _)
  have s5 : Poly1.Eq (Poly1.mul (Poly1.mul c.num b.den) a.den) (Poly1.mul (Poly1.mul c.num a.den) b.den) :=
    qR (qk _ _ _) (qR (qa (ql _) (qt _ _)) (qb (qk _ _ _)))
  exact qR s1 (qR s2 (qR s3 (qR s4 s5)))

private theorem qJ {k : Type} [Field k] (p : Poly1 k) :
    RatFunc.Valid (RatFunc.ofPoly p) :=
  p1_one_ne_zero

private theorem rf_valid_zero {k : Type} [Field k] : RatFunc.Valid (RatFunc.zero : RatFunc k) :=
  p1_one_ne_zero

private theorem rf_valid_one {k : Type} [Field k] : RatFunc.Valid (RatFunc.one : RatFunc k) :=
  p1_one_ne_zero

private theorem rf_valid_add {k : Type} [Field k] [DecidableEq k] {a b : RatFunc k}
    (ha : RatFunc.Valid a) (hb : RatFunc.Valid b) : RatFunc.Valid (RatFunc.add a b) :=
  p1_mul_ne_zero ha hb

private theorem rf_valid_neg {k : Type} [Field k] {a : RatFunc k}
    (ha : RatFunc.Valid a) : RatFunc.Valid (RatFunc.neg a) :=
  ha

private theorem zh {k : Type} [Field k] [DecidableEq k] {a b : RatFunc k}
    (ha : RatFunc.Valid a) (hb : RatFunc.Valid b) : RatFunc.Valid (RatFunc.mul a b) :=
  p1_mul_ne_zero ha hb

private theorem p1_mul_swap23 {k : Type} [Field k] (a b c d : Poly1 k) :
    Poly1.Eq (Poly1.mul (Poly1.mul a b) (Poly1.mul c d))
             (Poly1.mul (Poly1.mul a c) (Poly1.mul b d)) := by
  have h1 := qk a b (Poly1.mul c d)
  have h2 := qa (ql a) (qb (qk b c d))
  have h3 := qa (ql a) (qa (qt b c) (ql d))
  have h4 := qa (ql a) (qk c b d)
  have h5 := qb (qk a c (Poly1.mul b d))
  exact qR h1 (qR h2 (qR h3 (qR h4 h5)))

private theorem rf_add_congr {k : Type} [Field k] {a₁ a₂ b₁ b₂ : RatFunc k}
    (ha : RatFunc.Eq a₁ a₂) (hb : RatFunc.Eq b₁ b₂) :
    RatFunc.Eq (RatFunc.add a₁ b₁) (RatFunc.add a₂ b₂) := by
  show Poly1.Eq (Poly1.mul (Poly1.add (Poly1.mul a₁.num b₁.den) (Poly1.mul b₁.num a₁.den)) (Poly1.mul a₂.den b₂.den))
                (Poly1.mul (Poly1.add (Poly1.mul a₂.num b₂.den) (Poly1.mul b₂.num a₂.den)) (Poly1.mul a₁.den b₁.den))
  apply qR (zv _ _ _)
  apply qR _ (qb (zv _ _ _))
  apply zP
  · have h1 := p1_mul_swap23 a₁.num b₁.den a₂.den b₂.den
    have h2 := p1_mul_swap23 a₂.num b₂.den a₁.den b₁.den
    have h3 := qa ha (qt b₁.den b₂.den)
    exact qR h1 (qR h3 (qb h2))
  · have h1 := qR (qa (ql _) (qt a₂.den b₂.den))
                           (p1_mul_swap23 b₁.num a₁.den b₂.den a₂.den)
    have h2 := qR (qa (ql _) (qt a₁.den b₁.den))
                           (p1_mul_swap23 b₂.num a₂.den b₁.den a₁.den)
    have h3 := qa hb (qt a₁.den a₂.den)
    exact qR h1 (qR h3 (qb h2))

private theorem rf_neg_congr {k : Type} [Field k] {a b : RatFunc k} (h : RatFunc.Eq a b) :
    RatFunc.Eq (RatFunc.neg a) (RatFunc.neg b) :=
  qR (p1_neg_mul _ _) (qR (p1_neg_congr h) (qb (p1_neg_mul _ _)))

private theorem rf_mul_congr {k : Type} [Field k] {a₁ a₂ b₁ b₂ : RatFunc k}
    (ha : RatFunc.Eq a₁ a₂) (hb : RatFunc.Eq b₁ b₂) :
    RatFunc.Eq (RatFunc.mul a₁ b₁) (RatFunc.mul a₂ b₂) := by
  show Poly1.Eq (Poly1.mul (Poly1.mul a₁.num b₁.num) (Poly1.mul a₂.den b₂.den))
                (Poly1.mul (Poly1.mul a₂.num b₂.num) (Poly1.mul a₁.den b₁.den))
  have h1 : Poly1.Eq (Poly1.mul (Poly1.mul a₁.num b₁.num) (Poly1.mul a₂.den b₂.den))
                     (Poly1.mul (Poly1.mul a₁.num a₂.den) (Poly1.mul b₁.num b₂.den)) := by
    apply qR (qk _ _ _)
    apply qR (qa (ql _) (qR (qb (qk _ _ _))
      (qR (qa (qt _ _) (ql _)) (qk _ _ _))))
    exact qb (qk _ _ _)
  have h2 : Poly1.Eq (Poly1.mul (Poly1.mul a₂.num b₂.num) (Poly1.mul a₁.den b₁.den))
                     (Poly1.mul (Poly1.mul a₂.num a₁.den) (Poly1.mul b₂.num b₁.den)) := by
    apply qR (qk _ _ _)
    apply qR (qa (ql _) (qR (qb (qk _ _ _))
      (qR (qa (qt _ _) (ql _)) (qk _ _ _))))
    exact qb (qk _ _ _)
  exact qR h1 (qR (qa ha hb) (qb h2))

private theorem rf_add_comm {k : Type} [Field k] (a b : RatFunc k) :
    RatFunc.Eq (RatFunc.add a b) (RatFunc.add b a) :=
  qa (p1_add_comm _ _) (qt _ _)

private theorem rf_add_assoc {k : Type} [Field k] (a b c : RatFunc k) :
    RatFunc.Eq (RatFunc.add (RatFunc.add a b) c) (RatFunc.add a (RatFunc.add b c)) := by
  show Poly1.Eq
    (Poly1.mul (Poly1.add (Poly1.mul (Poly1.add (Poly1.mul a.num b.den) (Poly1.mul b.num a.den)) c.den)
                          (Poly1.mul c.num (Poly1.mul a.den b.den)))
               (Poly1.mul a.den (Poly1.mul b.den c.den)))
    (Poly1.mul (Poly1.add (Poly1.mul a.num (Poly1.mul b.den c.den))
                          (Poly1.mul (Poly1.add (Poly1.mul b.num c.den) (Poly1.mul c.num b.den)) a.den))
               (Poly1.mul (Poly1.mul a.den b.den) c.den))
  apply qa
  · apply qR (zP (zv _ _ _) (ql _))
    apply qR (p1_add_assoc _ _ _)
    apply zP (qk _ _ _)
    apply qR _ (qb (zv _ _ _))
    apply zP
    · exact qR (qk _ _ _) (qR (qa (ql _) (qt _ _)) (qb (qk _ _ _)))
    · exact qR (qa (ql _) (qt _ _)) (qb (qk _ _ _))
  · exact qb (qk _ _ _)

private theorem rf_add_zero {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.add a RatFunc.zero) a := by
  show Poly1.Eq (Poly1.mul (Poly1.add (Poly1.mul a.num Poly1.one) (Poly1.mul Poly1.zero a.den)) a.den)
                (Poly1.mul a.num (Poly1.mul a.den Poly1.one))
  exact qa
    (qR (zP (zA _) (zX _)) (p1_add_zero _))
    (qb (zA _))

private theorem rf_zero_add {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.add RatFunc.zero a) a := by
  show Poly1.Eq (Poly1.mul (Poly1.add (Poly1.mul Poly1.zero a.den) (Poly1.mul a.num Poly1.one)) a.den)
                (Poly1.mul a.num (Poly1.mul Poly1.one a.den))
  exact qa
    (qR (zP (zX _) (zA _)) (p1_zero_add _))
    (qb (p1_one_mul _))

private theorem rf_add_neg {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.add a (RatFunc.neg a)) RatFunc.zero := by
  show Poly1.Eq (Poly1.mul (Poly1.add (Poly1.mul a.num a.den) (Poly1.mul (Poly1.neg a.num) a.den)) Poly1.one)
                (Poly1.mul Poly1.zero (Poly1.mul a.den a.den))
  apply qR (zA _)
  apply qR (zP (ql _) (p1_neg_mul _ _))
  exact qR (p1_add_neg _) (qb (zX _))

private theorem rf_mul_comm {k : Type} [Field k] (a b : RatFunc k) :
    RatFunc.Eq (RatFunc.mul a b) (RatFunc.mul b a) :=
  qa (qt _ _) (qt _ _)

private theorem rf_mul_assoc {k : Type} [Field k] (a b c : RatFunc k) :
    RatFunc.Eq (RatFunc.mul (RatFunc.mul a b) c) (RatFunc.mul a (RatFunc.mul b c)) :=
  qa (qk _ _ _) (qb (qk _ _ _))

private theorem rf_mul_one {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul a RatFunc.one) a :=
  qa (zA _) (qb (zA _))

private theorem rf_one_mul {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul RatFunc.one a) a :=
  qa (p1_one_mul _) (qb (p1_one_mul _))

private theorem rf_zero_mul {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul RatFunc.zero a) RatFunc.zero :=
  qR (qa (zX _) (ql _))
    (qR (zX _) (qb (zX _)))

private theorem rf_mul_zero {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul a RatFunc.zero) RatFunc.zero :=
  qR (qa (p1_mul_zero _) (ql _))
    (qR (zX _) (qb (zX _)))

private theorem rf_left_distrib {k : Type} [Field k] (a b c : RatFunc k) :
    RatFunc.Eq (RatFunc.mul a (RatFunc.add b c)) (RatFunc.add (RatFunc.mul a b) (RatFunc.mul a c)) := by
  show Poly1.Eq
    (Poly1.mul (Poly1.mul a.num (Poly1.add (Poly1.mul b.num c.den) (Poly1.mul c.num b.den)))
               (Poly1.mul (Poly1.mul a.den b.den) (Poly1.mul a.den c.den)))
    (Poly1.mul (Poly1.add (Poly1.mul (Poly1.mul a.num b.num) (Poly1.mul a.den c.den))
                          (Poly1.mul (Poly1.mul a.num c.num) (Poly1.mul a.den b.den)))
               (Poly1.mul a.den (Poly1.mul b.den c.den)))
  apply qR (qa (p1_left_distrib _ _ _) (ql _))
  apply qR (zv _ _ _)
  apply qR _ (qb (zv _ _ _))
  apply zP
  · have s1 := qa (qb (qk a.num b.num c.den)) (qt (Poly1.mul a.den b.den) (Poly1.mul a.den c.den))
    have s2 := p1_mul_swap23 (Poly1.mul a.num b.num) c.den (Poly1.mul a.den c.den) (Poly1.mul a.den b.den)
    have s3 := qa (ql (Poly1.mul (Poly1.mul a.num b.num) (Poly1.mul a.den c.den)))
      (qR (qt c.den (Poly1.mul a.den b.den)) (qk a.den b.den c.den))
    exact qR s1 (qR s2 s3)
  · have s1 := qa (qb (qk a.num c.num b.den))
      (ql (Poly1.mul (Poly1.mul a.den b.den) (Poly1.mul a.den c.den)))
    have s2 := p1_mul_swap23 (Poly1.mul a.num c.num) b.den (Poly1.mul a.den b.den) (Poly1.mul a.den c.den)
    have s3 := qa (ql (Poly1.mul (Poly1.mul a.num c.num) (Poly1.mul a.den b.den)))
      (qR (qb (qk b.den a.den c.den))
        (qR (qa (qt b.den a.den) (ql c.den)) (qk a.den b.den c.den)))
    exact qR s1 (qR s2 s3)

private theorem rf_right_distrib {k : Type} [Field k] [DecidableEq k] (a b c : RatFunc k)
    (ha : RatFunc.Valid a) (hb : RatFunc.Valid b) (hc : RatFunc.Valid c) :
    RatFunc.Eq (RatFunc.mul (RatFunc.add a b) c) (RatFunc.add (RatFunc.mul a c) (RatFunc.mul b c)) :=
  zQ (zh hc (rf_valid_add ha hb)) (rf_mul_comm _ _)
    (zQ (rf_valid_add (zh hc ha) (zh hc hb)) (rf_left_distrib c a b)
      (rf_add_congr (rf_mul_comm c a) (rf_mul_comm c b)))

private theorem rf_eq_zero_iff {k : Type} [Field k] {a : RatFunc k} :
    RatFunc.Eq a RatFunc.zero ↔ Poly1.Eq a.num Poly1.zero := by
  constructor
  · intro h
    exact qR (qb (zA a.num)) (qR h (zX a.den))
  · intro h
    exact qR (zA a.num) (qR h (qb (zX a.den)))

private theorem rf_mul_ne_zero {k : Type} [Field k] [DecidableEq k] {a b : RatFunc k}
    (ha : ¬ RatFunc.Eq a RatFunc.zero) (hb : ¬ RatFunc.Eq b RatFunc.zero) :
    ¬ RatFunc.Eq (RatFunc.mul a b) RatFunc.zero := by
  rw [rf_eq_zero_iff] at ha hb ⊢
  exact p1_mul_ne_zero ha hb

private def rfInv {k : Type} (a : RatFunc k) : RatFunc k :=
  ⟨a.den, a.num⟩

private theorem rf_valid_inv {k : Type} [Field k] {a : RatFunc k}
    (ha : ¬ RatFunc.Eq a RatFunc.zero) : RatFunc.Valid (rfInv a) := by
  intro h; exact ha (rf_eq_zero_iff.mpr h)

private theorem rf_mul_inv {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul a (rfInv a)) RatFunc.one := by
  show Poly1.Eq (Poly1.mul (Poly1.mul a.num a.den) Poly1.one) (Poly1.mul Poly1.one (Poly1.mul a.den a.num))
  exact qR (zA _) (qR (qt _ _) (qb (p1_one_mul _)))

private theorem rf_inv_mul {k : Type} [Field k] (a : RatFunc k) :
    RatFunc.Eq (RatFunc.mul (rfInv a) a) RatFunc.one := by
  show Poly1.Eq (Poly1.mul (Poly1.mul a.den a.num) Poly1.one) (Poly1.mul Poly1.one (Poly1.mul a.num a.den))
  exact qR (zA _) (qR (qt _ _) (qb (p1_one_mul _)))

private theorem zO {k : Type} [Field k] {p q : Poly1 k} :
    RatFunc.Eq (RatFunc.ofPoly p) (RatFunc.ofPoly q) ↔ Poly1.Eq p q := by
  constructor
  · intro h; exact qR (qb (zA p)) (qR h (zA q))
  · intro h; exact qR (zA p) (qR h (qb (zA q)))

private theorem rf_ofPoly_add {k : Type} [Field k] (p q : Poly1 k) :
    RatFunc.Eq (RatFunc.ofPoly (Poly1.add p q)) (RatFunc.add (RatFunc.ofPoly p) (RatFunc.ofPoly q)) := by
  show Poly1.Eq (Poly1.mul (Poly1.add p q) (Poly1.mul Poly1.one Poly1.one))
                (Poly1.mul (Poly1.add (Poly1.mul p Poly1.one) (Poly1.mul q Poly1.one)) Poly1.one)
  apply qR (qa (ql _) (zA _))
  apply qR (zA _)
  exact qb (qR (zA _) (zP (zA _) (zA _)))

private theorem rf_ofPoly_neg {k : Type} [Field k] (p : Poly1 k) :
    RatFunc.Eq (RatFunc.ofPoly (Poly1.neg p)) (RatFunc.neg (RatFunc.ofPoly p)) :=
  zZ _

private theorem rf_ofPoly_mul {k : Type} [Field k] (p q : Poly1 k) :
    RatFunc.Eq (RatFunc.ofPoly (Poly1.mul p q)) (RatFunc.mul (RatFunc.ofPoly p) (RatFunc.ofPoly q)) := by
  show Poly1.Eq (Poly1.mul (Poly1.mul p q) (Poly1.mul Poly1.one Poly1.one))
                (Poly1.mul (Poly1.mul p q) Poly1.one)
  exact qa (ql _) (zA _)

private theorem rf_inv_X_pow_not_poly {k : Type} [Field k] {c : k} (hc : c ≠ 0)
    {m : Nat} (hm : 1 ≤ m) (p : Poly1 k) :
    ¬ RatFunc.Eq ⟨Poly1.const c, Poly1.pow Poly1.X m⟩ (RatFunc.ofPoly p) := by
  intro h
  have h0 := (qR (qb (zA (Poly1.const c))) h) 0
  change c = (Poly1.mul p (Poly1.pow Poly1.X m)).coeff 0 at h0
  rw [p1_mul_X_pow_coeff_zero p hm] at h0
  exact hc h0

private def decRatFuncEq {k : Type} [Field k] [DecidableEq k] (a b : RatFunc k) :
    Decidable (RatFunc.Eq a b) :=
  decPoly1Eq (Poly1.mul a.num b.den) (Poly1.mul b.num a.den)

/-! ## Section 3: Generic `CRing` interface and `Poly2 S` algebra + `subst` homomorphism -/

private structure CRing {S : Type} (R : RingOps S) where
  eq_refl : ∀ a, R.eq a a
  eq_symm : ∀ {a b}, R.eq a b → R.eq b a
  eq_trans : ∀ {a b c}, R.valid b → R.eq a b → R.eq b c → R.eq a c
  valid_zero : R.valid R.zero
  valid_one : R.valid R.one
  valid_add : ∀ {a b}, R.valid a → R.valid b → R.valid (R.add a b)
  valid_neg : ∀ {a}, R.valid a → R.valid (R.neg a)
  valid_mul : ∀ {a b}, R.valid a → R.valid b → R.valid (R.mul a b)
  add_congr : ∀ {a₁ a₂ b₁ b₂}, R.eq a₁ a₂ → R.eq b₁ b₂ → R.eq (R.add a₁ b₁) (R.add a₂ b₂)
  neg_congr : ∀ {a b}, R.eq a b → R.eq (R.neg a) (R.neg b)
  mul_congr : ∀ {a₁ a₂ b₁ b₂}, R.eq a₁ a₂ → R.eq b₁ b₂ → R.eq (R.mul a₁ b₁) (R.mul a₂ b₂)
  add_comm : ∀ a b, R.eq (R.add a b) (R.add b a)
  add_assoc : ∀ a b c, R.eq (R.add (R.add a b) c) (R.add a (R.add b c))
  add_zero : ∀ a, R.eq (R.add a R.zero) a
  zero_add : ∀ a, R.eq (R.add R.zero a) a
  add_neg : ∀ a, R.eq (R.add a (R.neg a)) R.zero
  mul_comm : ∀ a b, R.eq (R.mul a b) (R.mul b a)
  mul_assoc : ∀ a b c, R.eq (R.mul (R.mul a b) c) (R.mul a (R.mul b c))
  mul_one : ∀ a, R.eq (R.mul a R.one) a
  one_mul : ∀ a, R.eq (R.mul R.one a) a
  zero_mul : ∀ a, R.eq (R.mul R.zero a) R.zero
  mul_zero : ∀ a, R.eq (R.mul a R.zero) R.zero
  left_distrib : ∀ a b c, R.eq (R.mul a (R.add b c)) (R.add (R.mul a b) (R.mul a c))
  right_distrib : ∀ a b c, R.valid a → R.valid b → R.valid c →
    R.eq (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c))

private theorem zs (k : Type) [Field k] : CRing (P1O k) where
  eq_refl := ql
  eq_symm := qb
  eq_trans := fun _ => qR
  valid_zero := trivial
  valid_one := trivial
  valid_add := fun _ _ => trivial
  valid_neg := fun _ => trivial
  valid_mul := fun _ _ => trivial
  add_congr := zP
  neg_congr := p1_neg_congr
  mul_congr := qa
  add_comm := p1_add_comm
  add_assoc := p1_add_assoc
  add_zero := p1_add_zero
  zero_add := p1_zero_add
  add_neg := p1_add_neg
  mul_comm := qt
  mul_assoc := qk
  mul_one := zA
  one_mul := p1_one_mul
  zero_mul := zX
  mul_zero := p1_mul_zero
  left_distrib := p1_left_distrib
  right_distrib := fun a b c _ _ _ => zv a b c

private theorem qH (k : Type) [Field k] [DecidableEq k] : CRing (RFO k) where
  eq_refl := zZ
  eq_symm := rf_eq_symm
  eq_trans := zQ
  valid_zero := rf_valid_zero
  valid_one := rf_valid_one
  valid_add := rf_valid_add
  valid_neg := rf_valid_neg
  valid_mul := zh
  add_congr := rf_add_congr
  neg_congr := rf_neg_congr
  mul_congr := rf_mul_congr
  add_comm := rf_add_comm
  add_assoc := rf_add_assoc
  add_zero := rf_add_zero
  zero_add := rf_zero_add
  add_neg := rf_add_neg
  mul_comm := rf_mul_comm
  mul_assoc := rf_mul_assoc
  mul_one := rf_mul_one
  one_mul := rf_one_mul
  zero_mul := rf_zero_mul
  mul_zero := rf_mul_zero
  left_distrib := rf_left_distrib
  right_distrib := rf_right_distrib

/-! ### Generic `finSum` over `CRing R` -/

private theorem qO {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) → R.valid (finSum R.zero R.add f m)
  | 0, _ => C.valid_zero
  | m + 1, hf => C.valid_add (qO C m (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

private theorem qi {S : Type} {R : RingOps S} (C : CRing R) {f g : Nat → S} :
    ∀ m, (∀ i, i < m → R.eq (f i) (g i)) →
      R.eq (finSum R.zero R.add f m) (finSum R.zero R.add g m)
  | 0, _ => C.eq_refl _
  | m + 1, h => C.add_congr (qi C m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m))

private theorem qw {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.eq (f i) R.zero) → R.eq (finSum R.zero R.add f m) R.zero
  | 0, _ => C.eq_refl _
  | m + 1, h =>
    C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
      (C.add_congr (qw C m (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h m (Nat.lt_succ_self m)))
      (C.add_zero R.zero)

private theorem finSum_add_CR {S : Type} {R : RingOps S} (C : CRing R) {f g : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) → (∀ i, i < m → R.valid (g i)) →
      R.eq (finSum R.zero R.add (fun i => R.add (f i) (g i)) m)
           (R.add (finSum R.zero R.add f m) (finSum R.zero R.add g m))
  | 0, _, _ => C.eq_symm (C.add_zero R.zero)
  | m + 1, hf, hg => by
    have hfm := hf m (Nat.lt_succ_self m)
    have hgm := hg m (Nat.lt_succ_self m)
    have hsf := qO C m (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hsg := qO C m (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have ih := finSum_add_CR C m (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    simp only [finSum]
    apply C.eq_trans (C.valid_add (C.valid_add hsf hsg) (C.valid_add hfm hgm)) (C.add_congr ih (C.eq_refl _))
    apply C.eq_trans (C.valid_add hsf (C.valid_add hsg (C.valid_add hfm hgm))) (C.add_assoc _ _ _)
    apply C.eq_trans (C.valid_add hsf (C.valid_add (C.valid_add hsg hfm) hgm))
      (C.add_congr (C.eq_refl _) (C.eq_symm (C.add_assoc _ _ _)))
    apply C.eq_trans (C.valid_add hsf (C.valid_add (C.valid_add hfm hsg) hgm))
      (C.add_congr (C.eq_refl _) (C.add_congr (C.add_comm _ _) (C.eq_refl _)))
    apply C.eq_trans (C.valid_add hsf (C.valid_add hfm (C.valid_add hsg hgm)))
      (C.add_congr (C.eq_refl _) (C.add_assoc _ _ _))
    exact C.eq_symm (C.add_assoc _ _ _)

private theorem finSum_mul_left_CR {S : Type} {R : RingOps S} (C : CRing R) (c : S) (hc : R.valid c)
    {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) →
      R.eq (finSum R.zero R.add (fun i => R.mul c (f i)) m) (R.mul c (finSum R.zero R.add f m))
  | 0, _ => C.eq_symm (C.mul_zero c)
  | m + 1, hf => by
    have hsf := qO C m (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfm := hf m (Nat.lt_succ_self m)
    simp only [finSum]
    exact C.eq_trans (C.valid_add (C.valid_mul hc hsf) (C.valid_mul hc hfm))
      (C.add_congr (finSum_mul_left_CR C c hc m (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (C.eq_refl _))
      (C.eq_symm (C.left_distrib c _ _))

private theorem finSum_mul_right_CR {S : Type} {R : RingOps S} (C : CRing R) (c : S) (hc : R.valid c)
    {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) →
      R.eq (finSum R.zero R.add (fun i => R.mul (f i) c) m) (R.mul (finSum R.zero R.add f m) c)
  | 0, _ => C.eq_symm (C.zero_mul c)
  | m + 1, hf => by
    have hsf := qO C m (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfm := hf m (Nat.lt_succ_self m)
    simp only [finSum]
    exact C.eq_trans (C.valid_add (C.valid_mul hsf hc) (C.valid_mul hfm hc))
      (C.add_congr (finSum_mul_right_CR C c hc m (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (C.eq_refl _))
      (C.eq_symm (C.right_distrib _ _ c hsf hfm hc))

private theorem zJ {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → S} (idx : Nat) :
    ∀ m, (∀ i, i < m → R.valid (f i)) → (∀ i, i < m → i ≠ idx → R.eq (f i) R.zero) →
      R.eq (finSum R.zero R.add f m) (if idx < m then f idx else R.zero)
  | 0, _, _ => C.eq_refl _
  | m + 1, hv, hz => by
    simp only [finSum]
    have ih := zJ C idx m (fun i hi => hv i (Nat.lt_succ_of_lt hi))
      (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
    by_cases hlt : idx < m
    · rw [if_pos hlt] at ih
      rw [if_pos (Nat.lt_succ_of_lt hlt)]
      exact C.eq_trans (C.valid_add (hv idx (Nat.lt_succ_of_lt hlt)) C.valid_zero)
        (C.add_congr ih (hz m (Nat.lt_succ_self m) (by omega))) (C.add_zero _)
    · by_cases heq : idx = m
      · subst heq
        rw [if_neg (Nat.lt_irrefl _)] at ih
        rw [if_pos (Nat.lt_succ_self _)]
        exact C.eq_trans (C.valid_add C.valid_zero (hv idx (Nat.lt_succ_self idx)))
          (C.add_congr ih (C.eq_refl _)) (C.zero_add _)
      · rw [if_neg hlt] at ih
        rw [if_neg (by omega)]
        exact C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.add_congr ih (hz m (Nat.lt_succ_self m) (by omega))) (C.add_zero _)

private theorem finSum_swap_CR {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → Nat → S} :
    ∀ m n, (∀ i j, i < m → j < n → R.valid (f i j)) →
      R.eq (finSum R.zero R.add (fun i => finSum R.zero R.add (fun j => f i j) n) m)
           (finSum R.zero R.add (fun j => finSum R.zero R.add (fun i => f i j) m) n)
  | 0, n, _ => C.eq_symm (qw C n (fun _ _ => C.eq_refl _))
  | m + 1, n, hv => by
    simp only [finSum]
    have h1 : ∀ j, j < n → R.valid (finSum R.zero R.add (fun i => f i j) m) :=
      fun j hj => qO C m (fun i hi => hv i j (Nat.lt_succ_of_lt hi) hj)
    have h2 : ∀ j, j < n → R.valid (f m j) :=
      fun j hj => hv m j (Nat.lt_succ_self m) hj
    have ih := finSum_swap_CR C m n (fun i j hi hj => hv i j (Nat.lt_succ_of_lt hi) hj)
    exact C.eq_trans (C.valid_add (qO C n h1) (qO C n h2))
      (C.add_congr ih (C.eq_refl _))
      (C.eq_symm (finSum_add_CR C n h1 h2))

/-! ## Section 3B: `Poly2 S` commutative ring algebra, `subst` homomorphism, and `baseChangePoly` -/

private theorem zm {S : Type} {R : RingOps S} (C : CRing R) :
    R.eq (R.neg R.zero) R.zero :=
  C.eq_trans (C.valid_add C.valid_zero (C.valid_neg C.valid_zero))
    (C.eq_symm (C.zero_add (R.neg R.zero))) (C.add_neg R.zero)

private theorem cr_neg_mul {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : R.valid a) (hb : R.valid b) :
    R.eq (R.mul (R.neg a) b) (R.neg (R.mul a b)) := by
  have h1 : R.eq (R.add (R.mul a b) (R.mul (R.neg a) b)) R.zero :=
    C.eq_trans (C.valid_mul (C.valid_add ha (C.valid_neg ha)) hb)
      (C.eq_symm (C.right_distrib a (R.neg a) b ha (C.valid_neg ha) hb))
      (C.eq_trans (C.valid_mul C.valid_zero hb) (C.mul_congr (C.add_neg a) (C.eq_refl b)) (C.zero_mul b))
  have h2 : R.eq (R.add (R.neg (R.mul a b)) (R.add (R.mul a b) (R.mul (R.neg a) b)))
                 (R.add (R.neg (R.mul a b)) R.zero) :=
    C.add_congr (C.eq_refl _) h1
  have h3 : R.eq (R.add (R.neg (R.mul a b)) (R.add (R.mul a b) (R.mul (R.neg a) b)))
                 (R.mul (R.neg a) b) := by
    apply C.eq_trans (C.valid_add (C.valid_add (C.valid_neg (C.valid_mul ha hb)) (C.valid_mul ha hb)) (C.valid_mul (C.valid_neg ha) hb))
      (C.eq_symm (C.add_assoc _ _ _))
    apply C.eq_trans (C.valid_add C.valid_zero (C.valid_mul (C.valid_neg ha) hb))
      (C.add_congr (C.eq_trans (C.valid_add (C.valid_mul ha hb) (C.valid_neg (C.valid_mul ha hb)))
        (C.add_comm _ _) (C.add_neg _)) (C.eq_refl _))
    exact C.zero_add _
  exact C.eq_trans (C.valid_add (C.valid_neg (C.valid_mul ha hb)) (C.valid_add (C.valid_mul ha hb) (C.valid_mul (C.valid_neg ha) hb)))
    (C.eq_symm h3)
    (C.eq_trans (C.valid_add (C.valid_neg (C.valid_mul ha hb)) C.valid_zero) h2 (C.add_zero _))

private theorem cr_mul_neg {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : R.valid a) (hb : R.valid b) :
    R.eq (R.mul a (R.neg b)) (R.neg (R.mul a b)) :=
  C.eq_trans (C.valid_mul (C.valid_neg hb) ha) (C.mul_comm _ _)
    (C.eq_trans (C.valid_neg (C.valid_mul hb ha)) (cr_neg_mul C hb ha) (C.neg_congr (C.mul_comm b a)))

private theorem cr_neg_add {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : R.valid a) (hb : R.valid b) :
    R.eq (R.neg (R.add a b)) (R.add (R.neg a) (R.neg b)) := by
  have h1 : R.eq (R.add (R.add a b) (R.add (R.neg a) (R.neg b))) R.zero := by
    apply C.eq_trans (C.valid_add ha (C.valid_add hb (C.valid_add (C.valid_neg ha) (C.valid_neg hb)))) (C.add_assoc _ _ _)
    apply C.eq_trans (C.valid_add ha (C.valid_add (C.valid_add hb (C.valid_neg ha)) (C.valid_neg hb)))
      (C.add_congr (C.eq_refl a) (C.eq_symm (C.add_assoc _ _ _)))
    apply C.eq_trans (C.valid_add ha (C.valid_add (C.valid_add (C.valid_neg ha) hb) (C.valid_neg hb)))
      (C.add_congr (C.eq_refl a) (C.add_congr (C.add_comm b (R.neg a)) (C.eq_refl _)))
    apply C.eq_trans (C.valid_add ha (C.valid_add (C.valid_neg ha) (C.valid_add hb (C.valid_neg hb))))
      (C.add_congr (C.eq_refl a) (C.add_assoc _ _ _))
    apply C.eq_trans (C.valid_add ha (C.valid_add (C.valid_neg ha) C.valid_zero))
      (C.add_congr (C.eq_refl a) (C.add_congr (C.eq_refl _) (C.add_neg b)))
    apply C.eq_trans (C.valid_add ha (C.valid_neg ha))
      (C.add_congr (C.eq_refl a) (C.add_zero _))
    exact C.add_neg a
  have h2 := C.add_congr (C.eq_refl (R.neg (R.add a b))) h1
  have h3 : R.eq (R.add (R.neg (R.add a b)) (R.add (R.add a b) (R.add (R.neg a) (R.neg b))))
                 (R.add (R.neg a) (R.neg b)) := by
    apply C.eq_trans (C.valid_add (C.valid_add (C.valid_neg (C.valid_add ha hb)) (C.valid_add ha hb)) (C.valid_add (C.valid_neg ha) (C.valid_neg hb)))
      (C.eq_symm (C.add_assoc _ _ _))
    apply C.eq_trans (C.valid_add C.valid_zero (C.valid_add (C.valid_neg ha) (C.valid_neg hb)))
      (C.add_congr (C.eq_trans (C.valid_add (C.valid_add ha hb) (C.valid_neg (C.valid_add ha hb)))
        (C.add_comm _ _) (C.add_neg _)) (C.eq_refl _))
    exact C.zero_add _
  exact C.eq_symm (C.eq_trans (C.valid_add (C.valid_neg (C.valid_add ha hb)) (C.valid_add (C.valid_add ha hb) (C.valid_add (C.valid_neg ha) (C.valid_neg hb))))
    (C.eq_symm h3)
    (C.eq_trans (C.valid_add (C.valid_neg (C.valid_add ha hb)) C.valid_zero) h2 (C.add_zero _)))

private theorem cr_neg_neg {S : Type} {R : RingOps S} (C : CRing R) {a : S} (ha : R.valid a) :
    R.eq (R.neg (R.neg a)) a := by
  have h1 : R.eq (R.add (R.neg a) a) R.zero :=
    C.eq_trans (C.valid_add ha (C.valid_neg ha)) (C.add_comm _ _) (C.add_neg a)
  have h2 := C.add_congr (C.eq_refl (R.neg (R.neg a))) h1
  have h3 : R.eq (R.add (R.neg (R.neg a)) (R.add (R.neg a) a)) a := by
    apply C.eq_trans (C.valid_add (C.valid_add (C.valid_neg (C.valid_neg ha)) (C.valid_neg ha)) ha)
      (C.eq_symm (C.add_assoc _ _ _))
    apply C.eq_trans (C.valid_add C.valid_zero ha)
      (C.add_congr (C.eq_trans (C.valid_add (C.valid_neg ha) (C.valid_neg (C.valid_neg ha)))
        (C.add_comm _ _) (C.add_neg _)) (C.eq_refl a))
    exact C.zero_add a
  exact C.eq_symm (C.eq_trans (C.valid_add (C.valid_neg (C.valid_neg ha)) (C.valid_add (C.valid_neg ha) ha))
    (C.eq_symm h3)
    (C.eq_trans (C.valid_add (C.valid_neg (C.valid_neg ha)) C.valid_zero) h2 (C.add_zero _)))

private theorem finSum_neg_CR {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) →
      R.eq (finSum R.zero R.add (fun i => R.neg (f i)) m) (R.neg (finSum R.zero R.add f m))
  | 0, _ => C.eq_symm (zm C)
  | m + 1, hv => by
    have hsf := qO C m (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    have hfm := hv m (Nat.lt_succ_self m)
    simp only [finSum]
    exact C.eq_trans (C.valid_add (C.valid_neg hsf) (C.valid_neg hfm))
      (C.add_congr (finSum_neg_CR C m (fun i hi => hv i (Nat.lt_succ_of_lt hi))) (C.eq_refl _))
      (C.eq_symm (cr_neg_add C hsf hfm))

/-! ### `Poly2` coefficient lemmas -/

private theorem zp {S : Type} {R : RingOps S} (P : Poly2 S) {i j : Nat}
    (h : P.bound < i + j) : P.coeff R i j = R.zero := by
  unfold Poly2.coeff; rw [if_neg (by omega)]

private theorem zW {S : Type} {R : RingOps S} (i j : Nat) :
    (Poly2.zero R).coeff R i j = R.zero := by
  unfold Poly2.coeff Poly2.zero; split <;> rfl

private theorem qY {S : Type} {R : RingOps S} (c : S) (i j : Nat) :
    (Poly2.const R c).coeff R i j = if i = 0 ∧ j = 0 then c else R.zero := by
  unfold Poly2.coeff Poly2.const
  by_cases h : i = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · by_cases hle : i + j ≤ 0
    · exfalso; omega
    · simp [h, hle]

private theorem p2_coeff_one {S : Type} {R : RingOps S} (i j : Nat) :
    (Poly2.one R).coeff R i j = if i = 0 ∧ j = 0 then R.one else R.zero :=
  qY R.one i j

private theorem qo {S : Type} {R : RingOps S} (i j : Nat) :
    (Poly2.Y R).coeff R i j = if i = 1 ∧ j = 0 then R.one else R.zero := by
  unfold Poly2.coeff Poly2.Y
  by_cases h : i = 1 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · by_cases hle : i + j ≤ 1 <;> simp [h, hle]

private theorem zH {S : Type} {R : RingOps S} (i j : Nat) :
    (Poly2.Z R).coeff R i j = if i = 0 ∧ j = 1 then R.one else R.zero := by
  unfold Poly2.coeff Poly2.Z
  by_cases h : i = 0 ∧ j = 1
  · rcases h with ⟨rfl, rfl⟩; simp
  · by_cases hle : i + j ≤ 1 <;> simp [h, hle]

private theorem qZ {S : Type} {R : RingOps S} (C : CRing R) (P Q : Poly2 S) (i j : Nat) :
    R.eq ((Poly2.add R P Q).coeff R i j) (R.add (P.coeff R i j) (Q.coeff R i j)) := by
  change R.eq (if i + j ≤ max P.bound Q.bound then R.add (P.coeff R i j) (Q.coeff R i j) else R.zero) _
  by_cases hle : i + j ≤ max P.bound Q.bound
  · rw [if_pos hle]; exact C.eq_refl _
  · rw [if_neg hle, zp P (by omega), zp Q (by omega)]
    exact C.eq_symm (C.add_zero R.zero)

private theorem p2_coeff_neg {S : Type} {R : RingOps S} (C : CRing R) (P : Poly2 S) (i j : Nat) :
    R.eq ((Poly2.neg R P).coeff R i j) (R.neg (P.coeff R i j)) := by
  change R.eq (if i + j ≤ P.bound then R.neg (P.coeff R i j) else R.zero) _
  by_cases hle : i + j ≤ P.bound
  · rw [if_pos hle]; exact C.eq_refl _
  · rw [if_neg hle, zp P (by omega)]
    exact C.eq_symm (zm C)

private theorem qx {S : Type} {R : RingOps S} (C : CRing R) (P Q : Poly2 S) (i j : Nat) :
    R.eq ((Poly2.mul R P Q).coeff R i j)
      (finSum R.zero R.add (fun p =>
        finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) := by
  change R.eq (if i + j ≤ P.bound + Q.bound then
    finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)
    else R.zero) _
  by_cases hle : i + j ≤ P.bound + Q.bound
  · rw [if_pos hle]; exact C.eq_refl _
  · rw [if_neg hle]
    apply C.eq_symm
    apply qw C
    intro p _
    apply qw C
    intro q _
    by_cases hp : P.bound < p + q
    · rw [zp P hp]; exact C.zero_mul _
    · rw [zp Q (by omega)]; exact C.mul_zero _

/-! ### `Poly2` validity and `CRing` structure -/

private theorem qI {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Valid R (Poly2.zero R) := fun i j => by rw [zW]; exact C.valid_zero

private theorem qA {S : Type} {R : RingOps S} (C : CRing R) {c : S} (hc : R.valid c) :
    Poly2.Valid R (Poly2.const R c) := fun i j => by
  rw [qY]; split; exact hc; exact C.valid_zero

private theorem qU {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Valid R (Poly2.one R) := qA C C.valid_one

private theorem qM {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Valid R (Poly2.Y R) := fun i j => by rw [qo]; split; exact C.valid_one; exact C.valid_zero

private theorem qL {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Valid R (Poly2.Z R) := fun i j => by rw [zH]; split; exact C.valid_one; exact C.valid_zero

private theorem qE {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) : Poly2.Valid R (Poly2.add R P Q) := by
  intro i j
  change R.valid (if i + j ≤ max P.bound Q.bound then R.add (P.coeff R i j) (Q.coeff R i j) else R.zero)
  split
  · exact C.valid_add (hP i j) (hQ i j)
  · exact C.valid_zero

private theorem qn {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Valid R (Poly2.neg R P) := by
  intro i j
  change R.valid (if i + j ≤ P.bound then R.neg (P.coeff R i j) else R.zero)
  split
  · exact C.valid_neg (hP i j)
  · exact C.valid_zero

private theorem zb {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) : Poly2.Valid R (Poly2.sub R P Q) :=
  qE C hP (qn C hQ)

private theorem qB {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) : Poly2.Valid R (Poly2.mul R P Q) := by
  intro i j
  change R.valid (if i + j ≤ P.bound + Q.bound then
    finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)
    else R.zero)
  split
  · apply qO C; intro p _; apply qO C; intro q _; exact C.valid_mul (hP p q) (hQ (i - p) (j - q))
  · exact C.valid_zero

private theorem qG {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : ∀ n, Poly2.Valid R (Poly2.pow R P n)
  | 0 => qU C
  | n + 1 => qB C (qG C hP n) hP

private theorem qF {S : Type} {R : RingOps S} (C : CRing R) (P : Poly2 S) :
    Poly2.Eq R P P := fun _ _ => C.eq_refl _

private theorem qK {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (h : Poly2.Eq R P Q) : Poly2.Eq R Q P := fun i j => C.eq_symm (h i j)

private theorem qD {S : Type} {R : RingOps S} (C : CRing R) {P Q T : Poly2 S}
    (hQ : Poly2.Valid R Q) (h1 : Poly2.Eq R P Q) (h2 : Poly2.Eq R Q T) : Poly2.Eq R P T :=
  fun i j => C.eq_trans (hQ i j) (h1 i j) (h2 i j)

private theorem qP {S : Type} {R : RingOps S} (C : CRing R) {P₁ P₂ Q₁ Q₂ : Poly2 S}
    (hP₁ : Poly2.Valid R P₁) (hQ₁ : Poly2.Valid R Q₁) (hP₂ : Poly2.Valid R P₂) (hQ₂ : Poly2.Valid R Q₂)
    (hP : Poly2.Eq R P₁ P₂) (hQ : Poly2.Eq R Q₁ Q₂) :
    Poly2.Eq R (Poly2.add R P₁ Q₁) (Poly2.add R P₂ Q₂) := fun i j =>
  C.eq_trans (C.valid_add (hP₁ i j) (hQ₁ i j)) (qZ C P₁ Q₁ i j)
    (C.eq_trans (C.valid_add (hP₂ i j) (hQ₂ i j)) (C.add_congr (hP i j) (hQ i j))
      (C.eq_symm (qZ C P₂ Q₂ i j)))

private theorem p2_neg_congr {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (h : Poly2.Eq R P Q) :
    Poly2.Eq R (Poly2.neg R P) (Poly2.neg R Q) := fun i j =>
  C.eq_trans (C.valid_neg (hP i j)) (p2_coeff_neg C P i j)
    (C.eq_trans (C.valid_neg (hQ i j)) (C.neg_congr (h i j)) (C.eq_symm (p2_coeff_neg C Q i j)))

private theorem qN {S : Type} {R : RingOps S} (C : CRing R) {P₁ P₂ Q₁ Q₂ : Poly2 S}
    (hP₁ : Poly2.Valid R P₁) (hQ₁ : Poly2.Valid R Q₁) (hP₂ : Poly2.Valid R P₂) (hQ₂ : Poly2.Valid R Q₂)
    (hP : Poly2.Eq R P₁ P₂) (hQ : Poly2.Eq R Q₁ Q₂) :
    Poly2.Eq R (Poly2.mul R P₁ Q₁) (Poly2.mul R P₂ Q₂) := fun i j => by
  have hv1 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P₁.coeff R p q) (Q₁.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP₁ p q) (hQ₁ (i - p) (j - q))))
  have hv2 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P₂.coeff R p q) (Q₂.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP₂ p q) (hQ₂ (i - p) (j - q))))
  apply C.eq_trans hv1 (qx C P₁ Q₁ i j)
  apply C.eq_trans hv2 _ (C.eq_symm (qx C P₂ Q₂ i j))
  apply qi C; intro p _; apply qi C; intro q _
  exact C.mul_congr (hP p q) (hQ (i - p) (j - q))

private theorem p2_pow_congr {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (h : Poly2.Eq R P Q) :
    ∀ n, Poly2.Eq R (Poly2.pow R P n) (Poly2.pow R Q n)
  | 0 => qF C _
  | n + 1 => qN C (qG C hP n) hP (qG C hQ n) hQ (p2_pow_congr C hP hQ h n) h

private theorem p2_add_comm {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) :
    Poly2.Eq R (Poly2.add R P Q) (Poly2.add R Q P) := fun i j =>
  C.eq_trans (C.valid_add (hP i j) (hQ i j)) (qZ C P Q i j)
    (C.eq_trans (C.valid_add (hQ i j) (hP i j)) (C.add_comm _ _) (C.eq_symm (qZ C Q P i j)))

private theorem qz {S : Type} {R : RingOps S} (C : CRing R) {P Q T : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (hT : Poly2.Valid R T) :
    Poly2.Eq R (Poly2.add R (Poly2.add R P Q) T) (Poly2.add R P (Poly2.add R Q T)) := fun i j => by
  have h1 := qZ C (Poly2.add R P Q) T i j
  have h2 := C.add_congr (qZ C P Q i j) (C.eq_refl (T.coeff R i j))
  have h3 := C.add_assoc (P.coeff R i j) (Q.coeff R i j) (T.coeff R i j)
  have h4 := C.add_congr (C.eq_refl (P.coeff R i j)) (C.eq_symm (qZ C Q T i j))
  have h5 := C.eq_symm (qZ C P (Poly2.add R Q T) i j)
  exact C.eq_trans (C.valid_add (qE C hP hQ i j) (hT i j)) h1
    (C.eq_trans (C.valid_add (C.valid_add (hP i j) (hQ i j)) (hT i j)) h2
      (C.eq_trans (C.valid_add (hP i j) (C.valid_add (hQ i j) (hT i j))) h3
        (C.eq_trans (C.valid_add (hP i j) (qE C hQ hT i j)) h4 h5)))

private theorem qr {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.add R P (Poly2.zero R)) P := fun i j =>
  C.eq_trans (C.valid_add (hP i j) C.valid_zero)
    (by rw [← zW (R := R) i j]; exact qZ C P (Poly2.zero R) i j)
    (C.add_zero _)

private theorem zl {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.add R (Poly2.zero R) P) P :=
  qD C (qE C hP (qI C)) (p2_add_comm C (qI C) hP) (qr C hP)

private theorem p2_add_neg {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.add R P (Poly2.neg R P)) (Poly2.zero R) := fun i j => by
  rw [zW]
  exact C.eq_trans (C.valid_add (hP i j) (qn C hP i j)) (qZ C P (Poly2.neg R P) i j)
    (C.eq_trans (C.valid_add (hP i j) (C.valid_neg (hP i j)))
      (C.add_congr (C.eq_refl _) (p2_coeff_neg C P i j)) (C.add_neg _))

private theorem finSum_rev_CR {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → S} :
    ∀ m, (∀ i, i < m → R.valid (f i)) →
      R.eq (finSum R.zero R.add f m) (finSum R.zero R.add (fun i => f (m - 1 - i)) m)
  | 0, _ => C.eq_refl _
  | m + 1, hv => by
    have hshift : ∀ r (g : Nat → S), (∀ i, i < r + 1 → R.valid (g i)) →
        R.eq (finSum R.zero R.add g (r + 1)) (R.add (g 0) (finSum R.zero R.add (fun i => g (i + 1)) r)) := by
      intro r
      induction r with
      | zero =>
        intro g hg
        simp only [finSum]
        exact C.eq_trans (hg 0 (by omega)) (C.zero_add _) (C.eq_symm (C.add_zero _))
      | succ r ihr =>
        intro g hg
        have h1 := ihr g (fun i hi => hg i (Nat.lt_succ_of_lt hi))
        have hsr := qO C r (fun i hi => hg (i + 1) (by omega))
        have hg0 := hg 0 (by omega)
        have hgr := hg (r + 1) (by omega)
        change R.eq (R.add (finSum R.zero R.add g (r + 1)) (g (r + 1)))
                    (R.add (g 0) (R.add (finSum R.zero R.add (fun i => g (i + 1)) r) (g (r + 1))))
        exact C.eq_trans (C.valid_add (C.valid_add hg0 hsr) hgr)
          (C.add_congr h1 (C.eq_refl _)) (C.add_assoc _ _ _)
    have h1 := hshift m (fun i => f (m + 1 - 1 - i)) (fun i hi => hv (m + 1 - 1 - i) (by omega))
    have h0 : m + 1 - 1 - 0 = m := by omega
    have hsub : ∀ i, i < m → R.eq (f (m + 1 - 1 - (i + 1))) (f (m - 1 - i)) := fun i _ => by
      have : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
      rw [this]; exact C.eq_refl _
    have hfm := hv m (Nat.lt_succ_self m)
    have hsf := qO C m (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    have hsfr := qO C m (fun i hi => hv (m - 1 - i) (by omega))
    have ih := finSum_rev_CR C m (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    have hstep1 : R.eq (finSum R.zero R.add f (m + 1)) (R.add (f m) (finSum R.zero R.add (fun i => f (m - 1 - i)) m)) :=
      C.eq_trans (C.valid_add hsfr hfm) (C.add_congr ih (C.eq_refl _)) (C.add_comm _ _)
    have hstep2 : R.eq (R.add (f m) (finSum R.zero R.add (fun i => f (m - 1 - i)) m))
                       (R.add (f (m + 1 - 1 - 0)) (finSum R.zero R.add (fun i => f (m + 1 - 1 - (i + 1))) m)) := by
      rw [h0]
      exact C.add_congr (C.eq_refl _) (C.eq_symm (qi C m hsub))
    exact C.eq_trans (C.valid_add hfm hsfr) hstep1
      (C.eq_trans (C.valid_add (hv (m + 1 - 1 - 0) (by omega)) (qO C m (fun i hi => hv (m + 1 - 1 - (i + 1)) (by omega))))
        hstep2 (C.eq_symm h1))

private theorem ze {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) :
    Poly2.Eq R (Poly2.mul R P Q) (Poly2.mul R Q P) := fun i j => by
  have hv1 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ (i - p) (j - q))))
  have hv2 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (Q.coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hQ p q) (hP (i - p) (j - q))))
  apply C.eq_trans hv1 (qx C P Q i j)
  apply C.eq_trans hv2 _ (C.eq_symm (qx C Q P i j))
  have hrev1 := finSum_rev_CR C (i + 1) (f := fun p =>
    finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1))
    (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ (i - p) (j - q))))
  have hvr1 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R (i + 1 - 1 - p) q) (Q.coeff R (i - (i + 1 - 1 - p)) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP _ q) (hQ _ (j - q))))
  apply C.eq_trans hvr1 hrev1
  apply qi C; intro p hp
  have hrev2 := finSum_rev_CR C (j + 1) (f := fun q => R.mul (P.coeff R (i + 1 - 1 - p) q) (Q.coeff R (i - (i + 1 - 1 - p)) (j - q)))
    (fun q _ => C.valid_mul (hP _ q) (hQ _ (j - q)))
  have hvr2 : R.valid (finSum R.zero R.add (fun q =>
      R.mul (P.coeff R (i + 1 - 1 - p) (j + 1 - 1 - q)) (Q.coeff R (i - (i + 1 - 1 - p)) (j - (j + 1 - 1 - q)))) (j + 1)) :=
    qO C _ (fun q _ => C.valid_mul (hP _ _) (hQ _ _))
  apply C.eq_trans hvr2 hrev2
  apply qi C; intro q hq
  have hp1 : i + 1 - 1 - p = i - p := by omega
  have hp2 : i - (i - p) = p := by omega
  have hq1 : j + 1 - 1 - q = j - q := by omega
  have hq2 : j - (j - q) = q := by omega
  rw [hp1, hp2, hq1, hq2]
  exact C.mul_comm _ _

private theorem zV {S : Type} {R : RingOps S} (C : CRing R) {P Q T : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (hT : Poly2.Valid R T) :
    Poly2.Eq R (Poly2.mul R P (Poly2.add R Q T)) (Poly2.add R (Poly2.mul R P Q) (Poly2.mul R P T)) := fun i j => by
  have hsumL : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) ((Poly2.add R Q T).coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (qE C hQ hT (i - p) (j - q))))
  have hsum1 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ (i - p) (j - q))))
  have hsum2 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hT (i - p) (j - q))))
  apply C.eq_trans hsumL (qx C P (Poly2.add R Q T) i j)
  apply C.eq_trans (C.valid_add hsum1 hsum2) _
    (C.eq_trans (C.valid_add (qB C hP hQ i j) (qB C hP hT i j))
      (C.add_congr (C.eq_symm (qx C P Q i j)) (C.eq_symm (qx C P T i j)))
      (C.eq_symm (qZ C (Poly2.mul R P Q) (Poly2.mul R P T) i j)))
  have hmid : R.eq
      (finSum R.zero R.add (fun p =>
        finSum R.zero R.add (fun q => R.mul (P.coeff R p q) ((Poly2.add R Q T).coeff R (i - p) (j - q))) (j + 1)) (i + 1))
      (finSum R.zero R.add (fun p =>
        R.add (finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1))
              (finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1))) (i + 1)) := by
    apply qi C; intro p _
    have hvA : R.valid (finSum R.zero R.add (fun q =>
        R.add (R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (R.mul (P.coeff R p q) (T.coeff R (i - p) (j - q)))) (j + 1)) :=
      qO C _ (fun q _ => C.valid_add (C.valid_mul (hP p q) (hQ _ _)) (C.valid_mul (hP p q) (hT _ _)))
    apply C.eq_trans hvA
    · apply qi C; intro q _
      exact C.eq_trans (C.valid_mul (hP p q) (C.valid_add (hQ _ _) (hT _ _)))
        (C.mul_congr (C.eq_refl _) (qZ C Q T (i - p) (j - q)))
        (C.left_distrib _ _ _)
    · exact finSum_add_CR C (j + 1) (fun q _ => C.valid_mul (hP p q) (hQ _ _)) (fun q _ => C.valid_mul (hP p q) (hT _ _))
  have hvMid : R.valid (finSum R.zero R.add (fun p =>
      R.add (finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1))
            (finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1))) (i + 1)) :=
    qO C _ (fun p _ => C.valid_add
      (qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _)))
      (qO C _ (fun q _ => C.valid_mul (hP p q) (hT _ _))))
  exact C.eq_trans hvMid hmid
    (finSum_add_CR C (i + 1)
      (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _)))
      (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hT _ _))))

private theorem zu {S : Type} {R : RingOps S} (C : CRing R) {P Q T : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (hT : Poly2.Valid R T) :
    Poly2.Eq R (Poly2.mul R (Poly2.add R P Q) T) (Poly2.add R (Poly2.mul R P T) (Poly2.mul R Q T)) :=
  qD C (qB C hT (qE C hP hQ)) (ze C (qE C hP hQ) hT)
    (qD C (qE C (qB C hT hP) (qB C hT hQ)) (zV C hT hP hQ)
      (qP C (qB C hT hP) (qB C hT hQ) (qB C hP hT) (qB C hQ hT)
        (ze C hT hP) (ze C hT hQ)))

private theorem p2_mul_one {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.mul R P (Poly2.one R)) P := fun i j => by
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) ((Poly2.one R).coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (qU C _ _)))
  apply C.eq_trans hv (qx C P (Poly2.one R) i j)
  have h1 := zJ C i (i + 1)
    (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (qU C _ _)))
    (fun p hp hne => qw C (j + 1) (fun q _ => by
      rw [p2_coeff_one, if_neg (show ¬ (i - p = 0 ∧ j - q = 0) by omega)]; exact C.mul_zero _))
  rw [if_pos (Nat.lt_succ_self i)] at h1
  have hv_i : R.valid (finSum R.zero R.add (fun q => R.mul (P.coeff R i q) ((Poly2.one R).coeff R (i - i) (j - q))) (j + 1)) :=
    qO C _ (fun q _ => C.valid_mul (hP i q) (qU C _ _))
  apply C.eq_trans hv_i h1
  rw [Nat.sub_self]
  have h2 := zJ C j (j + 1)
    (fun q _ => C.valid_mul (hP i q) (qU C 0 (j - q)))
    (fun q hq hne => by rw [p2_coeff_one, if_neg (show ¬ (0 = 0 ∧ j - q = 0) by omega)]; exact C.mul_zero _)
  rw [if_pos (Nat.lt_succ_self j), Nat.sub_self, p2_coeff_one, if_pos ⟨rfl, rfl⟩] at h2
  exact C.eq_trans (C.valid_mul (hP i j) C.valid_one) h2 (C.mul_one _)

private theorem zK {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.mul R (Poly2.one R) P) P :=
  qD C (qB C hP (qU C)) (ze C (qU C) hP) (p2_mul_one C hP)

private theorem zI {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.mul R (Poly2.zero R) P) (Poly2.zero R) := fun i j => by
  rw [zW]
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.zero R).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qI C p q) (hP _ _)))
  apply C.eq_trans hv (qx C (Poly2.zero R) P i j)
  apply qw C; intro p _; apply qw C; intro q _
  rw [zW]; exact C.zero_mul _

private theorem p2_mul_zero {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.mul R P (Poly2.zero R)) (Poly2.zero R) :=
  qD C (qB C (qI C) hP) (ze C hP (qI C)) (zI C hP)

private theorem p2_mul_assoc_1d {S : Type} {R : RingOps S} (C : CRing R)
    (f : Nat → Nat → S) (n : Nat) (hf : ∀ a b, a ≤ n → b ≤ n → R.valid (f a b)) :
    R.eq (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => f a p) (p + 1)) (n + 1))
         (finSum R.zero R.add (fun a => finSum R.zero R.add (fun t => f a (a + t)) (n - a + 1)) (n + 1)) := by
  have h1 : R.eq
      (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => f a p) (p + 1)) (n + 1))
      (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => if a ≤ p then f a p else R.zero) (n + 1)) (n + 1)) := by
    apply qi C; intro p hp
    have hsplit : ∀ m, p < m → m ≤ n + 1 →
        R.eq (finSum R.zero R.add (fun a => if a ≤ p then f a p else R.zero) m)
             (finSum R.zero R.add (fun a => f a p) (p + 1)) := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        intro hpm hmn
        by_cases hm : m = p
        · subst hm; apply qi C; intro a ha; rw [if_pos (by omega)]; exact C.eq_refl _
        · change R.eq (R.add (finSum R.zero R.add (fun a => if a ≤ p then f a p else R.zero) m)
                             (if m ≤ p then f m p else R.zero)) _
          rw [if_neg (by omega)]
          exact C.eq_trans (C.valid_add (qO C (p + 1) (fun a ha => hf a p (by omega) (by omega))) C.valid_zero)
            (C.add_congr (ih (by omega) (by omega)) (C.eq_refl _)) (C.add_zero _)
    exact C.eq_symm (hsplit (n + 1) hp (Nat.le_refl _))
  have h2 : R.eq
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun p => if a ≤ p then f a p else R.zero) (n + 1)) (n + 1))
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun t => f a (a + t)) (n - a + 1)) (n + 1)) := by
    apply qi C; intro a ha
    have hshift : ∀ m, a + m ≤ n + 1 →
        R.eq (finSum R.zero R.add (fun p => if a ≤ p then f a p else R.zero) (a + m))
             (finSum R.zero R.add (fun t => f a (a + t)) m) := by
      intro m
      induction m with
      | zero =>
        intro _; simp only [Nat.add_zero]
        apply qw C; intro p hp; rw [if_neg (by omega)]; exact C.eq_refl _
      | succ m ihm =>
        intro ham
        rw [show a + (m + 1) = (a + m) + 1 by omega]
        simp only [finSum]
        rw [if_pos (by omega)]
        exact C.add_congr (ihm (by omega)) (C.eq_refl _)
    have han : a + (n - a + 1) = n + 1 := by omega
    rw [← han]; exact hshift (n - a + 1) (by omega)
  have hvm : R.valid (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => if a ≤ p then f a p else R.zero) (n + 1)) (n + 1)) :=
    qO C _ (fun p hp => qO C _ (fun a ha => by split; exact hf a p (by omega) (by omega); exact C.valid_zero))
  have hvs : R.valid (finSum R.zero R.add (fun a => finSum R.zero R.add (fun p => if a ≤ p then f a p else R.zero) (n + 1)) (n + 1)) :=
    qO C _ (fun a ha => qO C _ (fun p hp => by split; exact hf a p (by omega) (by omega); exact C.valid_zero))
  exact C.eq_trans hvm h1
    (C.eq_trans hvs (finSum_swap_CR C (n + 1) (n + 1) (fun p a hp ha => by split; exact hf a p (by omega) (by omega); exact C.valid_zero)) h2)

private theorem qh {S : Type} {R : RingOps S} (C : CRing R) {P Q T : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) (hT : Poly2.Valid R T) :
    Poly2.Eq R (Poly2.mul R (Poly2.mul R P Q) T) (Poly2.mul R P (Poly2.mul R Q T)) := fun i j => by
  have hvL0 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.mul R P Q).coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qB C hP hQ p q) (hT _ _)))
  have hvR0 : R.valid (finSum R.zero R.add (fun a =>
      finSum R.zero R.add (fun b => R.mul (P.coeff R a b) ((Poly2.mul R Q T).coeff R (i - a) (j - b))) (j + 1)) (i + 1)) :=
    qO C _ (fun a _ => qO C _ (fun b _ => C.valid_mul (hP a b) (qB C hQ hT _ _)))
  apply C.eq_trans hvL0 (qx C (Poly2.mul R P Q) T i j)
  apply C.eq_trans hvR0 _ (C.eq_symm (qx C P (Poly2.mul R Q T) i j))
  let G : Nat → Nat → Nat → Nat → S := fun a p b q =>
    R.mul (R.mul (P.coeff R a b) (Q.coeff R (p - a) (q - b))) (T.coeff R (i - p) (j - q))
  have hGv : ∀ a p b q, R.valid (G a p b q) := fun a p b q =>
    C.valid_mul (C.valid_mul (hP a b) (hQ _ _)) (hT _ _)
  have hL1 : R.eq
      (finSum R.zero R.add (fun p => finSum R.zero R.add (fun q => R.mul ((Poly2.mul R P Q).coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1)) (i + 1))
      (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a p b q) (q + 1)) (j + 1)) (p + 1)) (i + 1)) := by
    apply qi C; intro p _
    have hq_exp : R.eq
        (finSum R.zero R.add (fun q => R.mul ((Poly2.mul R P Q).coeff R p q) (T.coeff R (i - p) (j - q))) (j + 1))
        (finSum R.zero R.add (fun q => finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => G a p b q) (q + 1)) (p + 1)) (j + 1)) := by
      apply qi C; intro q _
      have hv1 : R.valid (R.mul (finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => R.mul (P.coeff R a b) (Q.coeff R (p - a) (q - b))) (q + 1)) (p + 1)) (T.coeff R (i - p) (j - q))) :=
        C.valid_mul (qO C _ (fun a _ => qO C _ (fun b _ => C.valid_mul (hP a b) (hQ _ _)))) (hT _ _)
      apply C.eq_trans hv1 (C.mul_congr (qx C P Q p q) (C.eq_refl _))
      have hv2 : R.valid (finSum R.zero R.add (fun a => R.mul (finSum R.zero R.add (fun b => R.mul (P.coeff R a b) (Q.coeff R (p - a) (q - b))) (q + 1)) (T.coeff R (i - p) (j - q))) (p + 1)) :=
        qO C _ (fun a _ => C.valid_mul (qO C _ (fun b _ => C.valid_mul (hP a b) (hQ _ _))) (hT _ _))
      apply C.eq_trans hv2 (C.eq_symm (finSum_mul_right_CR C _ (hT _ _) (p + 1) (fun a _ => qO C _ (fun b _ => C.valid_mul (hP a b) (hQ _ _)))))
      apply qi C; intro a _
      exact C.eq_symm (finSum_mul_right_CR C _ (hT _ _) (q + 1) (fun b _ => C.valid_mul (hP a b) (hQ _ _)))
    have hq_v : R.valid (finSum R.zero R.add (fun q => finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => G a p b q) (q + 1)) (p + 1)) (j + 1)) :=
      qO C _ (fun q _ => qO C _ (fun a _ => qO C _ (fun b _ => hGv a p b q)))
    exact C.eq_trans hq_v hq_exp (finSum_swap_CR C (j + 1) (p + 1) (fun q a _ _ => qO C _ (fun b _ => hGv a p b q)))
  have hL2 := p2_mul_assoc_1d C (fun a p => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a p b q) (q + 1)) (j + 1)) i
    (fun a p _ _ => qO C _ (fun q _ => qO C _ (fun b _ => hGv a p b q)))
  have hL3 : R.eq
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun t => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a (a + t) b q) (q + 1)) (j + 1)) (i - a + 1)) (i + 1))
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (i - a + 1)) (j + 1)) (i + 1)) := by
    apply qi C; intro a _
    have hinner : R.eq
        (finSum R.zero R.add (fun t => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a (a + t) b q) (q + 1)) (j + 1)) (i - a + 1))
        (finSum R.zero R.add (fun t => finSum R.zero R.add (fun b => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (j + 1)) (i - a + 1)) := by
      apply qi C; intro t _
      exact p2_mul_assoc_1d C (fun b q => G a (a + t) b q) j (fun b q _ _ => hGv a (a + t) b q)
    have hvi : R.valid (finSum R.zero R.add (fun t => finSum R.zero R.add (fun b => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (j + 1)) (i - a + 1)) :=
      qO C _ (fun t _ => qO C _ (fun b _ => qO C _ (fun s _ => hGv a (a + t) b (b + s))))
    exact C.eq_trans hvi hinner (finSum_swap_CR C (i - a + 1) (j + 1) (fun t b _ _ => qO C _ (fun s _ => hGv a (a + t) b (b + s))))
  have hR1 : R.eq
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (i - a + 1)) (j + 1)) (i + 1))
      (finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => R.mul (P.coeff R a b) ((Poly2.mul R Q T).coeff R (i - a) (j - b))) (j + 1)) (i + 1)) := by
    apply qi C; intro a ha
    apply qi C; intro b hb
    have hassoc : R.eq
        (finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (i - a + 1))
        (finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => R.mul (P.coeff R a b) (R.mul (Q.coeff R t s) (T.coeff R (i - a - t) (j - b - s)))) (j - b + 1)) (i - a + 1)) := by
      apply qi C; intro t _
      apply qi C; intro s _
      show R.eq (R.mul (R.mul (P.coeff R a b) (Q.coeff R (a + t - a) (b + s - b))) (T.coeff R (i - (a + t)) (j - (b + s)))) _
      have h1 : a + t - a = t := by omega
      have h2 : b + s - b = s := by omega
      have h3 : i - (a + t) = i - a - t := by omega
      have h4 : j - (b + s) = j - b - s := by omega
      rw [h1, h2, h3, h4]
      exact C.mul_assoc _ _ _
    have hvA : R.valid (finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => R.mul (P.coeff R a b) (R.mul (Q.coeff R t s) (T.coeff R (i - a - t) (j - b - s)))) (j - b + 1)) (i - a + 1)) :=
      qO C _ (fun t _ => qO C _ (fun s _ => C.valid_mul (hP a b) (C.valid_mul (hQ t s) (hT _ _))))
    apply C.eq_trans hvA hassoc
    have hvB : R.valid (finSum R.zero R.add (fun t => R.mul (P.coeff R a b) (finSum R.zero R.add (fun s => R.mul (Q.coeff R t s) (T.coeff R (i - a - t) (j - b - s))) (j - b + 1))) (i - a + 1)) :=
      qO C _ (fun t _ => C.valid_mul (hP a b) (qO C _ (fun s _ => C.valid_mul (hQ t s) (hT _ _))))
    apply C.eq_trans hvB
    · apply qi C; intro t _
      exact finSum_mul_left_CR C (P.coeff R a b) (hP a b) (j - b + 1) (fun s _ => C.valid_mul (hQ t s) (hT _ _))
    · have hvC : R.valid (R.mul (P.coeff R a b) (finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => R.mul (Q.coeff R t s) (T.coeff R (i - a - t) (j - b - s))) (j - b + 1)) (i - a + 1))) :=
        C.valid_mul (hP a b) (qO C _ (fun t _ => qO C _ (fun s _ => C.valid_mul (hQ t s) (hT _ _))))
      exact C.eq_trans hvC
        (finSum_mul_left_CR C (P.coeff R a b) (hP a b) (i - a + 1) (fun t _ => qO C _ (fun s _ => C.valid_mul (hQ t s) (hT _ _))))
        (C.mul_congr (C.eq_refl _) (C.eq_symm (qx C Q T (i - a) (j - b))))
  have hv1 : R.valid (finSum R.zero R.add (fun p => finSum R.zero R.add (fun a => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a p b q) (q + 1)) (j + 1)) (p + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun a _ => qO C _ (fun q _ => qO C _ (fun b _ => hGv a p b q))))
  have hv2 : R.valid (finSum R.zero R.add (fun a => finSum R.zero R.add (fun t => finSum R.zero R.add (fun q => finSum R.zero R.add (fun b => G a (a + t) b q) (q + 1)) (j + 1)) (i - a + 1)) (i + 1)) :=
    qO C _ (fun a _ => qO C _ (fun t _ => qO C _ (fun q _ => qO C _ (fun b _ => hGv a (a + t) b q))))
  have hv3 : R.valid (finSum R.zero R.add (fun a => finSum R.zero R.add (fun b => finSum R.zero R.add (fun t => finSum R.zero R.add (fun s => G a (a + t) b (b + s)) (j - b + 1)) (i - a + 1)) (j + 1)) (i + 1)) :=
    qO C _ (fun a _ => qO C _ (fun b _ => qO C _ (fun t _ => qO C _ (fun s _ => hGv a (a + t) b (b + s)))))
  exact C.eq_trans hv1 hL1 (C.eq_trans hv2 hL2 (C.eq_trans hv3 hL3 hR1))

/-! ## Section 3C: `Poly2` `finSum` helpers, `subst` homomorphism, and `baseChangePoly` -/

private theorem qV {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) → Poly2.Valid R (finSum (Poly2.zero R) (Poly2.add R) f m)
  | 0, _ => qI C
  | m + 1, hf => qE C (qV C m (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

private theorem zB {S : Type} {R : RingOps S} (C : CRing R) {f g : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) → (∀ i, i < m → Poly2.Valid R (g i)) →
      (∀ i, i < m → Poly2.Eq R (f i) (g i)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) f m) (finSum (Poly2.zero R) (Poly2.add R) g m)
  | 0, _, _, _ => qF C _
  | m + 1, hfv, hgv, h =>
    qP C
      (qV C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))) (hfv m (Nat.lt_succ_self m))
      (qV C m (fun i hi => hgv i (Nat.lt_succ_of_lt hi))) (hgv m (Nat.lt_succ_self m))
      (zB C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi)) (fun i hi => hgv i (Nat.lt_succ_of_lt hi))
        (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h m (Nat.lt_succ_self m))

private theorem p2_finSum_zero {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) → (∀ i, i < m → Poly2.Eq R (f i) (Poly2.zero R)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) f m) (Poly2.zero R)
  | 0, _, _ => qF C _
  | m + 1, hfv, h =>
    qD C (qE C (qI C) (qI C))
      (qP C (qV C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))) (hfv m (Nat.lt_succ_self m))
        (qI C) (qI C)
        (p2_finSum_zero C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi)) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h m (Nat.lt_succ_self m)))
      (qr C (qI C))

private theorem p2_finSum_add {S : Type} {R : RingOps S} (C : CRing R) {f g : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) → (∀ i, i < m → Poly2.Valid R (g i)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.add R (f i) (g i)) m)
                 (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) f m) (finSum (Poly2.zero R) (Poly2.add R) g m))
  | 0, _, _ => qK C (qr C (qI C))
  | m + 1, hfv, hgv => by
    have hsf := qV C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))
    have hsg := qV C m (fun i hi => hgv i (Nat.lt_succ_of_lt hi))
    have hfm := hfv m (Nat.lt_succ_self m)
    have hgm := hgv m (Nat.lt_succ_self m)
    have ih := p2_finSum_add C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi)) (fun i hi => hgv i (Nat.lt_succ_of_lt hi))
    simp only [finSum]
    apply qD C (qE C (qE C hsf hsg) (qE C hfm hgm))
      (qP C (qV C m (fun i hi => qE C (hfv i (Nat.lt_succ_of_lt hi)) (hgv i (Nat.lt_succ_of_lt hi))))
        (qE C hfm hgm) (qE C hsf hsg) (qE C hfm hgm) ih (qF C _))
    apply qD C (qE C hsf (qE C hsg (qE C hfm hgm))) (qz C hsf hsg (qE C hfm hgm))
    apply qD C (qE C hsf (qE C (qE C hsg hfm) hgm))
      (qP C hsf (qE C hsg (qE C hfm hgm)) hsf (qE C (qE C hsg hfm) hgm)
        (qF C _) (qK C (qz C hsg hfm hgm)))
    apply qD C (qE C hsf (qE C (qE C hfm hsg) hgm))
      (qP C hsf (qE C (qE C hsg hfm) hgm) hsf (qE C (qE C hfm hsg) hgm)
        (qF C _) (qP C (qE C hsg hfm) hgm (qE C hfm hsg) hgm (p2_add_comm C hsg hfm) (qF C _)))
    apply qD C (qE C hsf (qE C hfm (qE C hsg hgm)))
      (qP C hsf (qE C (qE C hfm hsg) hgm) hsf (qE C hfm (qE C hsg hgm))
        (qF C _) (qz C hfm hsg hgm))
    exact qK C (qz C hsf hfm (qE C hsg hgm))

private theorem zt {S : Type} {R : RingOps S} (C : CRing R) {A : Poly2 S}
    (hA : Poly2.Valid R A) {f : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.mul R A (f i)) m)
                 (Poly2.mul R A (finSum (Poly2.zero R) (Poly2.add R) f m))
  | 0, _ => qK C (p2_mul_zero C hA)
  | m + 1, hfv => by
    have hsf := qV C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))
    have hfm := hfv m (Nat.lt_succ_self m)
    simp only [finSum]
    exact qD C (qE C (qB C hA hsf) (qB C hA hfm))
      (qP C (qV C m (fun i hi => qB C hA (hfv i (Nat.lt_succ_of_lt hi))))
        (qB C hA hfm) (qB C hA hsf) (qB C hA hfm)
        (zt C hA m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))) (qF C _))
      (qK C (zV C hA hsf hfm))

private theorem p2_finSum_mul_right {S : Type} {R : RingOps S} (C : CRing R) {A : Poly2 S}
    (hA : Poly2.Valid R A) {f : Nat → Poly2 S} :
    ∀ m, (∀ i, i < m → Poly2.Valid R (f i)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.mul R (f i) A) m)
                 (Poly2.mul R (finSum (Poly2.zero R) (Poly2.add R) f m) A)
  | 0, _ => qK C (zI C hA)
  | m + 1, hfv => by
    have hsf := qV C m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))
    have hfm := hfv m (Nat.lt_succ_self m)
    simp only [finSum]
    exact qD C (qE C (qB C hsf hA) (qB C hfm hA))
      (qP C (qV C m (fun i hi => qB C (hfv i (Nat.lt_succ_of_lt hi)) hA))
        (qB C hfm hA) (qB C hsf hA) (qB C hfm hA)
        (p2_finSum_mul_right C hA m (fun i hi => hfv i (Nat.lt_succ_of_lt hi))) (qF C _))
      (qK C (zu C hsf hfm hA))

private theorem p2_finSum_coeff {S : Type} {R : RingOps S} (C : CRing R) {f : Nat → Poly2 S}
    (i j : Nat) :
    ∀ m, (∀ t, t < m → Poly2.Valid R (f t)) →
      R.eq ((finSum (Poly2.zero R) (Poly2.add R) f m).coeff R i j)
           (finSum R.zero R.add (fun t => (f t).coeff R i j) m)
  | 0, _ => by rw [finSum, finSum, zW]; exact C.eq_refl _
  | m + 1, hv => by
    have hsf := qV C m (fun t ht => hv t (Nat.lt_succ_of_lt ht))
    have hfm := hv m (Nat.lt_succ_self m)
    have hsf_c := qO C m (fun t ht => hv t (Nat.lt_succ_of_lt ht) i j)
    simp only [finSum]
    exact C.eq_trans (C.valid_add (hsf i j) (hfm i j))
      (qZ C _ _ i j)
      (C.add_congr (p2_finSum_coeff C i j m (fun t ht => hv t (Nat.lt_succ_of_lt ht))) (C.eq_refl _))

private theorem qf {S : Type} {R : RingOps S} (C : CRing R) {a b : S} (h : R.eq a b) :
    Poly2.Eq R (Poly2.const R a) (Poly2.const R b) := fun i j => by
  rw [qY, qY]; split; exact h; exact C.eq_refl _

private theorem qp {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Eq R (Poly2.const R R.zero) (Poly2.zero R) := fun i j => by
  rw [qY, zW]; split <;> exact C.eq_refl _

private theorem qW {S : Type} {R : RingOps S} (C : CRing R) {c : S} (hc : R.valid c)
    {P : Poly2 S} (hP : Poly2.Valid R P) (i j : Nat) :
    R.eq ((Poly2.mul R (Poly2.const R c) P).coeff R i j) (R.mul c (P.coeff R i j)) := by
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.const R c).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qA C hc p q) (hP _ _)))
  apply C.eq_trans hv (qx C (Poly2.const R c) P i j)
  have h1 := zJ C (f := fun p => finSum R.zero R.add (fun q => R.mul ((Poly2.const R c).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) 0 (i + 1)
    (fun p _ => qO C (j + 1) (fun q _ => C.valid_mul (qA C hc p q) (hP (i - p) (j - q))))
    (fun p _ hne => qw C (j + 1) (fun q _ => by
      rw [qY, if_neg (show ¬ (p = 0 ∧ q = 0) by omega)]; exact C.zero_mul _))
  rw [if_pos (Nat.zero_lt_succ i)] at h1
  have hv0 : R.valid (finSum R.zero R.add (fun q => R.mul ((Poly2.const R c).coeff R 0 q) (P.coeff R (i - 0) (j - q))) (j + 1)) :=
    qO C _ (fun q _ => C.valid_mul (qA C hc 0 q) (hP _ _))
  apply C.eq_trans hv0 h1
  have h2 := zJ C (f := fun q => R.mul ((Poly2.const R c).coeff R 0 q) (P.coeff R (i - 0) (j - q))) 0 (j + 1)
    (fun q _ => C.valid_mul (qA C hc 0 q) (hP (i - 0) (j - q)))
    (fun q _ hne => by rw [qY, if_neg (show ¬ (0 = 0 ∧ q = 0) by omega)]; exact C.zero_mul _)
  rw [if_pos (Nat.zero_lt_succ j), Nat.sub_zero, Nat.sub_zero, qY, if_pos ⟨rfl, rfl⟩] at h2
  exact h2

private theorem zN {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : R.valid a) (hb : R.valid b) :
    Poly2.Eq R (Poly2.const R (R.mul a b)) (Poly2.mul R (Poly2.const R a) (Poly2.const R b)) := fun i j => by
  apply C.eq_symm
  apply C.eq_trans (C.valid_mul ha (qA C hb i j)) (qW C ha (qA C hb) i j)
  rw [qY, qY]
  split
  · exact C.eq_refl _
  · exact C.mul_zero a

private theorem zf {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : R.valid a) (hb : R.valid b) :
    Poly2.Eq R (Poly2.const R (R.add a b)) (Poly2.add R (Poly2.const R a) (Poly2.const R b)) := fun i j => by
  apply C.eq_symm
  apply C.eq_trans (C.valid_add (qA C ha i j) (qA C hb i j)) (qZ C _ _ i j)
  rw [qY, qY, qY]
  split
  · exact C.eq_refl _
  · exact C.add_zero R.zero

private theorem p2_neg_mul {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) :
    Poly2.Eq R (Poly2.mul R (Poly2.neg R P) Q) (Poly2.neg R (Poly2.mul R P Q)) := fun i j => by
  have hv1 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.neg R P).coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qn C hP p q) (hQ _ _)))
  have hv2 : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.neg (R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q)))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_neg (C.valid_mul (hP p q) (hQ _ _))))
  have hv3 : R.valid (finSum R.zero R.add (fun p =>
      R.neg (finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1))) (i + 1)) :=
    qO C _ (fun p _ => C.valid_neg (qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _))))
  have hv4 : R.valid (R.neg (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul (P.coeff R p q) (Q.coeff R (i - p) (j - q))) (j + 1)) (i + 1))) :=
    C.valid_neg (qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _))))
  apply C.eq_trans hv1 (qx C (Poly2.neg R P) Q i j)
  apply C.eq_trans hv2
  · apply qi C; intro p _; apply qi C; intro q _
    exact C.eq_trans (C.valid_mul (C.valid_neg (hP p q)) (hQ _ _))
      (C.mul_congr (p2_coeff_neg C P p q) (C.eq_refl _)) (cr_neg_mul C (hP p q) (hQ _ _))
  apply C.eq_trans hv3
  · apply qi C; intro p _
    exact finSum_neg_CR C (j + 1) (fun q _ => C.valid_mul (hP p q) (hQ _ _))
  apply C.eq_trans hv4 (finSum_neg_CR C (i + 1) (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _))))
  exact C.eq_trans (C.valid_neg (qB C hP hQ i j))
    (C.neg_congr (C.eq_symm (qx C P Q i j)))
    (C.eq_symm (p2_coeff_neg C (Poly2.mul R P Q) i j))

private theorem qS {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) (d : Nat) :
    Poly2.Valid R (Poly2.substLayer R f g P d) :=
  qV C (d + 1) (fun i _ =>
    qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))

private theorem qC {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    Poly2.Valid R (Poly2.subst R f g P) :=
  qV C (P.bound + 1) (fun d _ => qS C hf hg hP d)

private theorem p2_subst_extend {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    ∀ B, P.bound ≤ B →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) (fun d => Poly2.substLayer R f g P d) (B + 1))
                 (Poly2.subst R f g P)
  | 0, hle => by
    have hb : P.bound = 0 := by omega
    unfold Poly2.subst; rw [hb]; exact qF C _
  | B + 1, hle => by
    by_cases heq : P.bound = B + 1
    · unfold Poly2.subst; rw [heq]; exact qF C _
    · simp only [finSum]
      have hlayer : Poly2.Eq R (Poly2.substLayer R f g P (B + 1)) (Poly2.zero R) := by
        apply p2_finSum_zero C (B + 2)
        · intro i _; exact qB C (qA C (hP i (B + 1 - i))) (qB C (qG C hf i) (qG C hg (B + 1 - i)))
        · intro i hi
          have hv : P.coeff R i (B + 1 - i) = R.zero := zp P (by omega)
          rw [hv]
          exact qD C (qB C (qI C) (qB C (qG C hf i) (qG C hg (B + 1 - i))))
            (qN C (qA C C.valid_zero) (qB C (qG C hf i) (qG C hg (B + 1 - i)))
              (qI C) (qB C (qG C hf i) (qG C hg (B + 1 - i)))
              (qp C) (qF C _))
            (zI C (qB C (qG C hf i) (qG C hg (B + 1 - i))))
      have hvs := qV C (B + 1) (fun d _ => qS C hf hg hP d)
      exact qD C (qE C hvs (qI C))
        (qP C hvs (qS C hf hg hP (B + 1)) hvs (qI C) (qF C _) hlayer)
        (qD C hvs (qr C hvs) (p2_subst_extend C hf hg hP B (by omega)))

private theorem qT {S : Type} {R : RingOps S} (C : CRing R)
    {f₁ f₂ g₁ g₂ P₁ P₂ : Poly2 S}
    (hf₁ : Poly2.Valid R f₁) (hg₁ : Poly2.Valid R g₁) (hP₁ : Poly2.Valid R P₁)
    (hf₂ : Poly2.Valid R f₂) (hg₂ : Poly2.Valid R g₂) (hP₂ : Poly2.Valid R P₂)
    (hf : Poly2.Eq R f₁ f₂) (hg : Poly2.Eq R g₁ g₂) (hP : Poly2.Eq R P₁ P₂) :
    Poly2.Eq R (Poly2.subst R f₁ g₁ P₁) (Poly2.subst R f₂ g₂ P₂) := by
  let B := max P₁.bound P₂.bound
  have h1 := p2_subst_extend C hf₁ hg₁ hP₁ B (Nat.le_max_left _ _)
  have h2 := p2_subst_extend C hf₂ hg₂ hP₂ B (Nat.le_max_right _ _)
  have hv1 := qV C (B + 1) (fun d _ => qS C hf₁ hg₁ hP₁ d)
  have hv2 := qV C (B + 1) (fun d _ => qS C hf₂ hg₂ hP₂ d)
  apply qD C hv1 (qK C h1)
  apply qD C hv2 _ h2
  apply zB C (B + 1) (fun d _ => qS C hf₁ hg₁ hP₁ d)
    (fun d _ => qS C hf₂ hg₂ hP₂ d)
  intro d _
  apply zB C (d + 1)
  · intro i _; exact qB C (qA C (hP₁ i (d - i))) (qB C (qG C hf₁ i) (qG C hg₁ (d - i)))
  · intro i _; exact qB C (qA C (hP₂ i (d - i))) (qB C (qG C hf₂ i) (qG C hg₂ (d - i)))
  · intro i _
    exact qN C
      (qA C (hP₁ i (d - i))) (qB C (qG C hf₁ i) (qG C hg₁ (d - i)))
      (qA C (hP₂ i (d - i))) (qB C (qG C hf₂ i) (qG C hg₂ (d - i)))
      (qf C (hP i (d - i)))
      (qN C (qG C hf₁ i) (qG C hg₁ (d - i))
        (qG C hf₂ i) (qG C hg₂ (d - i))
        (p2_pow_congr C hf₁ hf₂ hf i) (p2_pow_congr C hg₁ hg₂ hg (d - i)))

private theorem zn {S : Type} {R : RingOps S} (C : CRing R) {f g : Poly2 S}
    (_hf : Poly2.Valid R f) (_hg : Poly2.Valid R g) {c : S} (hc : R.valid c) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.const R c)) (Poly2.const R c) := by
  unfold Poly2.subst Poly2.substLayer
  simp only [Poly2.const, finSum, Nat.sub_zero, Poly2.pow]
  have h1 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.const R c).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))) (Poly2.const R c) := by
    rw [qY, if_pos ⟨rfl, rfl⟩]
    exact qD C (qB C (qA C hc) (qU C))
      (qN C (qA C hc) (qB C (qU C) (qU C))
        (qA C hc) (qU C) (qF C _) (p2_mul_one C (qU C)))
      (p2_mul_one C (qA C hc))
  exact qD C (qE C (qI C) (qA C hc))
    (qP C (qI C) (qE C (qI C) (qB C (qA C hc) (qB C (qU C) (qU C))))
      (qI C) (qA C hc) (qF C _)
      (qD C (qB C (qA C hc) (qB C (qU C) (qU C)))
        (zl C (qB C (qA C hc) (qB C (qU C) (qU C)))) h1))
    (zl C (qA C hc))

private theorem qq {S : Type} {R : RingOps S} (C : CRing R) {f g : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.Y R)) f := by
  unfold Poly2.subst Poly2.substLayer
  simp only [Poly2.Y, finSum, Nat.sub_zero, Nat.sub_self, Poly2.pow]
  have hY00 : (Poly2.Y R).coeff R 0 0 = R.zero := by rw [qo]; simp
  have hY01 : (Poly2.Y R).coeff R 0 1 = R.zero := by rw [qo]; simp
  have hY10 : (Poly2.Y R).coeff R 1 0 = R.one := by rw [qo]; simp
  have h11 := qB C (qU C) (qU C)
  have h1g := qB C (qU C) (qB C (qU C) hg)
  have h00 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))) (Poly2.zero R) := by
    rw [hY00]
    exact qD C (qB C (qI C) h11)
      (qN C (qA C C.valid_zero) h11 (qI C) h11 (qp C) (qF C _))
      (zI C h11)
  have h01 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 0 1)) (Poly2.mul R (Poly2.one R) (Poly2.mul R (Poly2.one R) g))) (Poly2.zero R) := by
    rw [hY01]
    exact qD C (qB C (qI C) h1g)
      (qN C (qA C C.valid_zero) h1g (qI C) h1g (qp C) (qF C _))
      (zI C h1g)
  have h10 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 1 0)) (Poly2.mul R (Poly2.mul R (Poly2.one R) f) (Poly2.one R))) f := by
    rw [hY10]
    exact qD C (qB C (qB C (qU C) hf) (qU C))
      (zK C (qB C (qB C (qU C) hf) (qU C)))
      (qD C (qB C (qU C) hf) (p2_mul_one C (qB C (qU C) hf)) (zK C hf))
  have hv00 := qB C (qA C (qM C 0 0)) h11
  have hv01 := qB C (qA C (qM C 0 1)) h1g
  have hv10 := qB C (qA C (qM C 1 0)) (qB C (qB C (qU C) hf) (qU C))
  have hL0 : Poly2.Eq R (Poly2.add R (Poly2.zero R) (Poly2.add R (Poly2.zero R) (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))))) (Poly2.zero R) :=
    qD C (qE C (qI C) (qI C))
      (qP C (qI C) (qE C (qI C) hv00) (qI C) (qI C) (qF C _)
        (qD C (qE C (qI C) (qI C))
          (qP C (qI C) hv00 (qI C) (qI C) (qF C _) h00)
          (qr C (qI C))))
      (qr C (qI C))
  have hL1 : Poly2.Eq R (Poly2.add R (Poly2.add R (Poly2.zero R) (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 0 1)) (Poly2.mul R (Poly2.one R) (Poly2.mul R (Poly2.one R) g))))
      (Poly2.mul R (Poly2.const R ((Poly2.Y R).coeff R 1 0)) (Poly2.mul R (Poly2.mul R (Poly2.one R) f) (Poly2.one R)))) f :=
    qD C (qE C (qI C) hf)
      (qP C (qE C (qI C) hv01) hv10 (qI C) hf
        (qD C (qE C (qI C) (qI C))
          (qP C (qI C) hv01 (qI C) (qI C) (qF C _) h01)
          (qr C (qI C)))
        h10)
      (zl C hf)
  exact qD C (qE C (qI C) hf)
    (qP C (qE C (qI C) (qE C (qI C) hv00))
      (qE C (qE C (qI C) hv01) hv10) (qI C) hf hL0 hL1)
    (zl C hf)

private theorem qs {S : Type} {R : RingOps S} (C : CRing R) {f g : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.Z R)) g := by
  unfold Poly2.subst Poly2.substLayer
  simp only [Poly2.Z, finSum, Nat.sub_zero, Nat.sub_self, Poly2.pow]
  have hZ00 : (Poly2.Z R).coeff R 0 0 = R.zero := by rw [zH]; simp
  have hZ01 : (Poly2.Z R).coeff R 0 1 = R.one := by rw [zH]; simp
  have hZ10 : (Poly2.Z R).coeff R 1 0 = R.zero := by rw [zH]; simp
  have h11 := qB C (qU C) (qU C)
  have hf1 := qB C (qB C (qU C) hf) (qU C)
  have h00 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))) (Poly2.zero R) := by
    rw [hZ00]
    exact qD C (qB C (qI C) h11)
      (qN C (qA C C.valid_zero) h11 (qI C) h11 (qp C) (qF C _))
      (zI C h11)
  have h01 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 0 1)) (Poly2.mul R (Poly2.one R) (Poly2.mul R (Poly2.one R) g))) g := by
    rw [hZ01]
    exact qD C (qB C (qU C) (qB C (qU C) hg))
      (zK C (qB C (qU C) (qB C (qU C) hg)))
      (qD C (qB C (qU C) hg) (zK C (qB C (qU C) hg)) (zK C hg))
  have h10 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 1 0)) (Poly2.mul R (Poly2.mul R (Poly2.one R) f) (Poly2.one R))) (Poly2.zero R) := by
    rw [hZ10]
    exact qD C (qB C (qI C) hf1)
      (qN C (qA C C.valid_zero) hf1 (qI C) hf1 (qp C) (qF C _))
      (zI C hf1)
  have hv00 := qB C (qA C (qL C 0 0)) h11
  have hv01 := qB C (qA C (qL C 0 1)) (qB C (qU C) (qB C (qU C) hg))
  have hv10 := qB C (qA C (qL C 1 0)) hf1
  have hL0 : Poly2.Eq R (Poly2.add R (Poly2.zero R) (Poly2.add R (Poly2.zero R) (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))))) (Poly2.zero R) :=
    qD C (qE C (qI C) (qI C))
      (qP C (qI C) (qE C (qI C) hv00) (qI C) (qI C) (qF C _)
        (qD C (qE C (qI C) (qI C))
          (qP C (qI C) hv00 (qI C) (qI C) (qF C _) h00)
          (qr C (qI C))))
      (qr C (qI C))
  have hL1 : Poly2.Eq R (Poly2.add R (Poly2.add R (Poly2.zero R) (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 0 1)) (Poly2.mul R (Poly2.one R) (Poly2.mul R (Poly2.one R) g))))
      (Poly2.mul R (Poly2.const R ((Poly2.Z R).coeff R 1 0)) (Poly2.mul R (Poly2.mul R (Poly2.one R) f) (Poly2.one R)))) g :=
    qD C (qE C hg (qI C))
      (qP C (qE C (qI C) hv01) hv10 hg (qI C)
        (qD C (qE C (qI C) hg)
          (qP C (qI C) hv01 (qI C) hg (qF C _) h01)
          (zl C hg))
        h10)
      (qr C hg)
  exact qD C (qE C (qI C) hg)
    (qP C (qE C (qI C) (qE C (qI C) hv00))
      (qE C (qE C (qI C) hv01) hv10) (qI C) hg hL0 hL1)
    (zl C hg)

private theorem zC {S : Type} {R : RingOps S} (C : CRing R) {f g P Q : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.add R P Q))
               (Poly2.add R (Poly2.subst R f g P) (Poly2.subst R f g Q)) := by
  let B := max P.bound Q.bound
  have hP' := p2_subst_extend C hf hg hP B (Nat.le_max_left _ _)
  have hQ' := p2_subst_extend C hf hg hQ B (Nat.le_max_right _ _)
  have hPQ : (Poly2.add R P Q).bound = B := rfl
  have hvP := qV C (B + 1) (fun d _ => qS C hf hg hP d)
  have hvQ := qV C (B + 1) (fun d _ => qS C hf hg hQ d)
  have hvPQ := qV C (B + 1) (fun d _ => qE C (qS C hf hg hP d) (qS C hf hg hQ d))
  apply qD C hvPQ
  · unfold Poly2.subst; rw [hPQ]
    apply zB C (B + 1)
      (fun d _ => qS C hf hg (qE C hP hQ) d)
      (fun d _ => qE C (qS C hf hg hP d) (qS C hf hg hQ d))
    intro d _
    unfold Poly2.substLayer
    have hsum : Poly2.Eq R
        (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.mul R (Poly2.const R ((Poly2.add R P Q).coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i)))) (d + 1))
        (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.add R (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))))
                                                                   (Poly2.mul R (Poly2.const R (Q.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))))) (d + 1)) := by
      apply zB C (d + 1)
      · intro i _; exact qB C (qA C (qE C hP hQ i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))
      · intro i _; exact qE C (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
                                        (qB C (qA C (hQ i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
      · intro i _
        have hm := qB C (qG C hf i) (qG C hg (d - i))
        have hc : Poly2.Eq R (Poly2.const R ((Poly2.add R P Q).coeff R i (d - i)))
                             (Poly2.add R (Poly2.const R (P.coeff R i (d - i))) (Poly2.const R (Q.coeff R i (d - i)))) :=
          qD C (qA C (C.valid_add (hP i (d - i)) (hQ i (d - i))))
            (qf C (qZ C P Q i (d - i)))
            (zf C (hP i (d - i)) (hQ i (d - i)))
        exact qD C (qB C (qE C (qA C (hP i (d - i))) (qA C (hQ i (d - i)))) hm)
          (qN C (qA C (qE C hP hQ i (d - i))) hm
            (qE C (qA C (hP i (d - i))) (qA C (hQ i (d - i)))) hm hc (qF C _))
          (zu C (qA C (hP i (d - i))) (qA C (hQ i (d - i))) hm)
    exact qD C (qV C (d + 1) (fun i _ => qE C
        (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
        (qB C (qA C (hQ i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))))
      hsum
      (p2_finSum_add C (d + 1)
        (fun i _ => qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
        (fun i _ => qB C (qA C (hQ i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))))
  · exact qD C (qE C hvP hvQ)
      (p2_finSum_add C (B + 1) (fun d _ => qS C hf hg hP d) (fun d _ => qS C hf hg hQ d))
      (qP C hvP hvQ (qC C hf hg hP) (qC C hf hg hQ) hP' hQ')

private theorem p2_subst_zero {S : Type} {R : RingOps S} (C : CRing R) {f g : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.zero R)) (Poly2.zero R) :=
  qD C (qC C hf hg (qA C C.valid_zero))
    (qT C hf hg (qI C) hf hg (qA C C.valid_zero)
      (qF C _) (qF C _) (qK C (qp C)))
    (qD C (qA C C.valid_zero) (zn C hf hg C.valid_zero) (qp C))

private theorem qg {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) {c : S} (hc : R.valid c) (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.mul R (Poly2.const R c) P))
               (Poly2.mul R (Poly2.const R c) (Poly2.subst R f g P)) := by
  have hB : (Poly2.mul R (Poly2.const R c) P).bound = P.bound := Nat.zero_add P.bound
  unfold Poly2.subst
  rw [hB]
  apply qD C (qV C (P.bound + 1) (fun d _ => qB C (qA C hc) (qS C hf hg hP d)))
  · apply zB C (P.bound + 1)
      (fun d _ => qS C hf hg (qB C (qA C hc) hP) d)
      (fun d _ => qB C (qA C hc) (qS C hf hg hP d))
    intro d _
    unfold Poly2.substLayer
    apply qD C (qV C (d + 1) (fun i _ => qB C (qA C hc)
        (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))))
    · apply zB C (d + 1)
      · intro i _; exact qB C (qA C (qB C (qA C hc) hP i (d - i)))
          (qB C (qG C hf i) (qG C hg (d - i)))
      · intro i _; exact qB C (qA C hc)
          (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
      · intro i _
        have hm := qB C (qG C hf i) (qG C hg (d - i))
        have hcc : Poly2.Eq R (Poly2.const R ((Poly2.mul R (Poly2.const R c) P).coeff R i (d - i)))
                              (Poly2.mul R (Poly2.const R c) (Poly2.const R (P.coeff R i (d - i)))) :=
          qD C (qA C (C.valid_mul hc (hP i (d - i))))
            (qf C (qW C hc hP i (d - i)))
            (zN C hc (hP i (d - i)))
        exact qD C (qB C (qB C (qA C hc) (qA C (hP i (d - i)))) hm)
          (qN C (qA C (qB C (qA C hc) hP i (d - i))) hm
            (qB C (qA C hc) (qA C (hP i (d - i)))) hm hcc (qF C _))
          (qh C (qA C hc) (qA C (hP i (d - i))) hm)
    · exact zt C (qA C hc) (d + 1)
        (fun i _ => qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
  · exact zt C (qA C hc) (P.bound + 1) (fun d _ => qS C hf hg hP d)

private theorem p2_Y_mul_coeff {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) (i j : Nat) :
    R.eq ((Poly2.mul R (Poly2.Y R) P).coeff R i j) (if 0 < i then P.coeff R (i - 1) j else R.zero) := by
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.Y R).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qM C p q) (hP _ _)))
  apply C.eq_trans hv (qx C (Poly2.Y R) P i j)
  have h1 := zJ C (f := fun p => finSum R.zero R.add (fun q => R.mul ((Poly2.Y R).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) 1 (i + 1)
    (fun p _ => qO C (j + 1) (fun q _ => C.valid_mul (qM C p q) (hP (i - p) (j - q))))
    (fun p _ hne => qw C (j + 1) (fun q _ => by
      rw [qo, if_neg (show ¬ (p = 1 ∧ q = 0) by omega)]; exact C.zero_mul _))
  by_cases hi : 0 < i
  · rw [if_pos (by omega)] at h1
    rw [if_pos hi]
    have hv1 : R.valid (finSum R.zero R.add (fun q => R.mul ((Poly2.Y R).coeff R 1 q) (P.coeff R (i - 1) (j - q))) (j + 1)) :=
      qO C _ (fun q _ => C.valid_mul (qM C 1 q) (hP _ _))
    apply C.eq_trans hv1 h1
    have h2 := zJ C (f := fun q => R.mul ((Poly2.Y R).coeff R 1 q) (P.coeff R (i - 1) (j - q))) 0 (j + 1)
      (fun q _ => C.valid_mul (qM C 1 q) (hP (i - 1) (j - q)))
      (fun q _ hne => by rw [qo, if_neg (show ¬ (1 = 1 ∧ q = 0) by omega)]; exact C.zero_mul _)
    rw [if_pos (Nat.zero_lt_succ j), Nat.sub_zero, qo, if_pos ⟨rfl, rfl⟩] at h2
    exact C.eq_trans (C.valid_mul C.valid_one (hP (i - 1) j)) h2 (C.one_mul _)
  · rw [if_neg (by omega)] at h1
    rw [if_neg hi]
    exact h1

private theorem p2_Z_mul_coeff {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) (i j : Nat) :
    R.eq ((Poly2.mul R (Poly2.Z R) P).coeff R i j) (if 0 < j then P.coeff R i (j - 1) else R.zero) := by
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q => R.mul ((Poly2.Z R).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (qL C p q) (hP _ _)))
  apply C.eq_trans hv (qx C (Poly2.Z R) P i j)
  have h1 := zJ C (f := fun p => finSum R.zero R.add (fun q => R.mul ((Poly2.Z R).coeff R p q) (P.coeff R (i - p) (j - q))) (j + 1)) 0 (i + 1)
    (fun p _ => qO C (j + 1) (fun q _ => C.valid_mul (qL C p q) (hP (i - p) (j - q))))
    (fun p _ hne => qw C (j + 1) (fun q _ => by
      rw [zH, if_neg (show ¬ (p = 0 ∧ q = 1) by omega)]; exact C.zero_mul _))
  rw [if_pos (Nat.zero_lt_succ i)] at h1
  have hv0 : R.valid (finSum R.zero R.add (fun q => R.mul ((Poly2.Z R).coeff R 0 q) (P.coeff R (i - 0) (j - q))) (j + 1)) :=
    qO C _ (fun q _ => C.valid_mul (qL C 0 q) (hP _ _))
  apply C.eq_trans hv0 h1
  have h2 := zJ C (f := fun q => R.mul ((Poly2.Z R).coeff R 0 q) (P.coeff R (i - 0) (j - q))) 1 (j + 1)
    (fun q _ => C.valid_mul (qL C 0 q) (hP (i - 0) (j - q)))
    (fun q _ hne => by rw [zH, if_neg (show ¬ (0 = 0 ∧ q = 1) by omega)]; exact C.zero_mul _)
  by_cases hj : 0 < j
  · rw [if_pos (by omega), Nat.sub_zero, zH, if_pos ⟨rfl, rfl⟩] at h2
    rw [if_pos hj]
    exact C.eq_trans (C.valid_mul C.valid_one (hP i (j - 1))) h2 (C.one_mul _)
  · rw [if_neg (by omega)] at h2
    rw [if_neg hj]
    exact h2

private theorem p2_subst_Y_mul {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.mul R (Poly2.Y R) P))
               (Poly2.mul R f (Poly2.subst R f g P)) := by
  have hYP := qB C (qM C) hP
  have hB : (Poly2.mul R (Poly2.Y R) P).bound = P.bound + 1 := Nat.add_comm 1 P.bound
  have hlayer0 : Poly2.Eq R (Poly2.substLayer R f g (Poly2.mul R (Poly2.Y R) P) 0) (Poly2.zero R) := by
    unfold Poly2.substLayer
    simp only [finSum, Nat.sub_zero, Poly2.pow]
    have hc0 : R.eq ((Poly2.mul R (Poly2.Y R) P).coeff R 0 0) R.zero := by
      have h := p2_Y_mul_coeff C hP 0 0; simp at h; exact h
    have h11 := qB C (qU C) (qU C)
    have ht0 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Y R) P).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))) (Poly2.zero R) :=
      qD C (qB C (qI C) h11)
        (qN C (qA C (hYP 0 0)) h11 (qI C) h11
          (qD C (qA C C.valid_zero) (qf C hc0) (qp C)) (qF C _))
        (zI C h11)
    exact qD C (qE C (qI C) (qI C))
      (qP C (qI C) (qB C (qA C (hYP 0 0)) h11) (qI C) (qI C) (qF C _) ht0)
      (qr C (qI C))
  have hlayer_succ : ∀ d, Poly2.Eq R (Poly2.substLayer R f g (Poly2.mul R (Poly2.Y R) P) (d + 1))
      (Poly2.mul R f (Poly2.substLayer R f g P d)) := by
    intro d
    unfold Poly2.substLayer
    have hshift : ∀ r (F : Nat → Poly2 S), (∀ i, i < r + 1 → Poly2.Valid R (F i)) →
        Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1))
                   (Poly2.add R (F 0) (finSum (Poly2.zero R) (Poly2.add R) (fun i => F (i + 1)) r)) := by
      intro r
      induction r with
      | zero =>
        intro F hF; simp only [finSum]
        exact qD C (hF 0 (by omega)) (zl C (hF 0 (by omega))) (qK C (qr C (hF 0 (by omega))))
      | succ r ihr =>
        intro F hF
        have ih := ihr F (fun i hi => hF i (Nat.lt_succ_of_lt hi))
        have hsr := qV C r (fun i hi => hF (i + 1) (by omega))
        change Poly2.Eq R (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1)) (F (r + 1)))
                          (Poly2.add R (F 0) (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) (fun i => F (i + 1)) r) (F (r + 1))))
        exact qD C (qE C (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)))
          (qP C (qV C (r + 1) (fun i hi => hF i (Nat.lt_succ_of_lt hi))) (hF (r + 1) (by omega))
          (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)) ih (qF C _))
          (qz C (hF 0 (by omega)) hsr (hF (r + 1) (by omega)))
    let F : Nat → Poly2 S := fun i =>
      Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Y R) P).coeff R i (d + 1 - i)))
        (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d + 1 - i)))
    have hFv : ∀ i, i < d + 2 → Poly2.Valid R (F i) := fun i _ =>
      qB C (qA C (hYP i (d + 1 - i))) (qB C (qG C hf i) (qG C hg (d + 1 - i)))
    have hF0 : Poly2.Eq R (F 0) (Poly2.zero R) := by
      have hc0 : R.eq ((Poly2.mul R (Poly2.Y R) P).coeff R 0 (d + 1 - 0)) R.zero := by
        have h := p2_Y_mul_coeff C hP 0 (d + 1 - 0); simp at h; exact h
      have hfg0 := qB C (qG C hf 0) (qG C hg (d + 1 - 0))
      exact qD C (qB C (qI C) hfg0)
        (qN C (qA C (hYP 0 (d + 1 - 0))) hfg0 (qI C) hfg0
          (qD C (qA C C.valid_zero) (qf C hc0) (qp C)) (qF C _))
        (zI C hfg0)
    have hFsucc : ∀ i, i < d + 1 → Poly2.Eq R (F (i + 1))
        (Poly2.mul R f (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))))) := by
      intro i _
      have hsub : d + 1 - (i + 1) = d - i := by omega
      have hci : R.eq ((Poly2.mul R (Poly2.Y R) P).coeff R (i + 1) (d - i)) (P.coeff R i (d - i)) := by
        have h := p2_Y_mul_coeff C hP (i + 1) (d - i); simp at h; exact h
      show Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Y R) P).coeff R (i + 1) (d + 1 - (i + 1))))
        (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) f) (Poly2.pow R g (d + 1 - (i + 1))))) _
      rw [hsub]
      have hpc := qA C (hP i (d - i))
      have hfi := qG C hf i
      have hgd := qG C hg (d - i)
      have s1 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Y R) P).coeff R (i + 1) (d - i))) (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) f) (Poly2.pow R g (d - i))))
                           (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) f) (Poly2.pow R g (d - i)))) :=
        qN C (qA C (hYP (i + 1) (d - i))) (qB C (qB C hfi hf) hgd)
          hpc (qB C (qB C hfi hf) hgd) (qf C hci) (qF C _)
      have s2 : Poly2.Eq R (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) f) (Poly2.pow R g (d - i)))
                           (Poly2.mul R f (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i)))) :=
        qD C (qB C (qB C hf hfi) hgd)
          (qN C (qB C hfi hf) hgd (qB C hf hfi) hgd (ze C hfi hf) (qF C _))
          (qh C hf hfi hgd)
      have s3 : Poly2.Eq R (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R f (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i)))))
                           (Poly2.mul R f (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))))) :=
        qD C (qB C (qB C hpc hf) (qB C hfi hgd))
          (qK C (qh C hpc hf (qB C hfi hgd)))
          (qD C (qB C (qB C hf hpc) (qB C hfi hgd))
            (qN C (qB C hpc hf) (qB C hfi hgd) (qB C hf hpc) (qB C hfi hgd)
              (ze C hpc hf) (qF C _))
            (qh C hf hpc (qB C hfi hgd)))
      exact qD C (qB C hpc (qB C (qB C hfi hf) hgd)) s1
        (qD C (qB C hpc (qB C hf (qB C hfi hgd)))
          (qN C hpc (qB C (qB C hfi hf) hgd) hpc (qB C hf (qB C hfi hgd)) (qF C _) s2) s3)
    have hrestv := qV C (d + 1) (fun i hi => hFv (i + 1) (by omega))
    have hmulv := qV C (d + 1) (fun i _ => qB C hf
      (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))))
    apply qD C (qE C (hFv 0 (by omega)) hrestv) (hshift (d + 1) F hFv)
    apply qD C (qE C (qI C) hrestv) (qP C (hFv 0 (by omega)) hrestv (qI C) hrestv hF0 (qF C _))
    apply qD C hrestv (zl C hrestv)
    apply qD C hmulv (zB C (d + 1) (fun i hi => hFv (i + 1) (by omega))
      (fun i _ => qB C hf (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))) hFsucc)
    exact zt C hf (d + 1) (fun i _ => qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
  unfold Poly2.subst
  rw [hB]
  have hshift : ∀ r (F : Nat → Poly2 S), (∀ d, d < r + 1 → Poly2.Valid R (F d)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1))
                 (Poly2.add R (F 0) (finSum (Poly2.zero R) (Poly2.add R) (fun d => F (d + 1)) r)) := by
    intro r
    induction r with
    | zero =>
      intro F hF; simp only [finSum]
      exact qD C (hF 0 (by omega)) (zl C (hF 0 (by omega))) (qK C (qr C (hF 0 (by omega))))
    | succ r ihr =>
      intro F hF
      have ih := ihr F (fun d hd => hF d (Nat.lt_succ_of_lt hd))
      have hsr := qV C r (fun d hd => hF (d + 1) (by omega))
      change Poly2.Eq R (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1)) (F (r + 1)))
                        (Poly2.add R (F 0) (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) (fun d => F (d + 1)) r) (F (r + 1))))
      exact qD C (qE C (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)))
        (qP C (qV C (r + 1) (fun i hi => hF i (Nat.lt_succ_of_lt hi))) (hF (r + 1) (by omega))
          (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)) ih (qF C _))
        (qz C (hF 0 (by omega)) hsr (hF (r + 1) (by omega)))
  have hrestv := qV C (P.bound + 1) (fun d _ => qS C hf hg hYP (d + 1))
  have hmulv := qV C (P.bound + 1) (fun d _ => qB C hf (qS C hf hg hP d))
  apply qD C (qE C (qS C hf hg hYP 0) hrestv)
    (hshift (P.bound + 1) (fun d => Poly2.substLayer R f g (Poly2.mul R (Poly2.Y R) P) d) (fun d _ => qS C hf hg hYP d))
  apply qD C (qE C (qI C) hrestv)
    (qP C (qS C hf hg hYP 0) hrestv (qI C) hrestv hlayer0 (qF C _))
  apply qD C hrestv (zl C hrestv)
  apply qD C hmulv (zB C (P.bound + 1)
    (fun d _ => qS C hf hg hYP (d + 1))
    (fun d _ => qB C hf (qS C hf hg hP d))
    (fun d _ => hlayer_succ d))
  exact zt C hf (P.bound + 1) (fun d _ => qS C hf hg hP d)

private theorem p2_subst_Z_mul {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.mul R (Poly2.Z R) P))
               (Poly2.mul R g (Poly2.subst R f g P)) := by
  have hZP := qB C (qL C) hP
  have hB : (Poly2.mul R (Poly2.Z R) P).bound = P.bound + 1 := Nat.add_comm 1 P.bound
  have hlayer0 : Poly2.Eq R (Poly2.substLayer R f g (Poly2.mul R (Poly2.Z R) P) 0) (Poly2.zero R) := by
    unfold Poly2.substLayer
    simp only [finSum, Nat.sub_zero, Poly2.pow]
    have hc0 : R.eq ((Poly2.mul R (Poly2.Z R) P).coeff R 0 0) R.zero := by
      have h := p2_Z_mul_coeff C hP 0 0; simp at h; exact h
    have h11 := qB C (qU C) (qU C)
    have ht0 : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Z R) P).coeff R 0 0)) (Poly2.mul R (Poly2.one R) (Poly2.one R))) (Poly2.zero R) :=
      qD C (qB C (qI C) h11)
        (qN C (qA C (hZP 0 0)) h11 (qI C) h11
          (qD C (qA C C.valid_zero) (qf C hc0) (qp C)) (qF C _))
        (zI C h11)
    exact qD C (qE C (qI C) (qI C))
      (qP C (qI C) (qB C (qA C (hZP 0 0)) h11) (qI C) (qI C) (qF C _) ht0)
      (qr C (qI C))
  have hlayer_succ : ∀ d, Poly2.Eq R (Poly2.substLayer R f g (Poly2.mul R (Poly2.Z R) P) (d + 1))
      (Poly2.mul R g (Poly2.substLayer R f g P d)) := by
    intro d
    unfold Poly2.substLayer
    change Poly2.Eq R
      (Poly2.add R
        (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Z R) P).coeff R i (d + 1 - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d + 1 - i)))) (d + 1))
        (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Z R) P).coeff R (d + 1) (d + 1 - (d + 1)))) (Poly2.mul R (Poly2.pow R f (d + 1)) (Poly2.pow R g (d + 1 - (d + 1))))))
      (Poly2.mul R g (finSum (Poly2.zero R) (Poly2.add R) (fun i => Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i)))) (d + 1)))
    rw [Nat.sub_self]
    have hlast : Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Z R) P).coeff R (d + 1) 0))
        (Poly2.mul R (Poly2.pow R f (d + 1)) (Poly2.pow R g 0))) (Poly2.zero R) := by
      have hc0 : R.eq ((Poly2.mul R (Poly2.Z R) P).coeff R (d + 1) 0) R.zero := by
        have h := p2_Z_mul_coeff C hP (d + 1) 0; simp at h; exact h
      have hfg1 := qB C (qG C hf (d + 1)) (qG C hg 0)
      exact qD C (qB C (qI C) hfg1)
        (qN C (qA C (hZP (d + 1) 0)) hfg1 (qI C) hfg1
          (qD C (qA C C.valid_zero) (qf C hc0) (qp C)) (qF C _))
        (zI C hfg1)
    have hvfront := qV C (d + 1) (fun i _ => qB C (qA C (hZP i (d + 1 - i)))
      (qB C (qG C hf i) (qG C hg (d + 1 - i))))
    have hmulv := qV C (d + 1) (fun i _ => qB C hg
      (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))))
    have hvlast := qB C (qA C (hZP (d + 1) 0)) (qB C (qG C hf (d + 1)) (qG C hg 0))
    apply qD C (qE C hvfront (qI C)) (qP C hvfront hvlast hvfront (qI C) (qF C _) hlast)
    apply qD C hvfront (qr C hvfront)
    apply qD C hmulv
    · apply zB C (d + 1)
        (fun i _ => qB C (qA C (hZP i (d + 1 - i))) (qB C (qG C hf i) (qG C hg (d + 1 - i))))
        (fun i _ => qB C hg (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))))
      intro i hi
      have hsub : d + 1 - i = (d - i) + 1 := by omega
      rw [hsub]
      have hci : R.eq ((Poly2.mul R (Poly2.Z R) P).coeff R i ((d - i) + 1)) (P.coeff R i (d - i)) := by
        have h := p2_Z_mul_coeff C hP i ((d - i) + 1); simp at h; exact h
      have hpc := qA C (hP i (d - i))
      have hfi := qG C hf i
      have hgd := qG C hg (d - i)
      show Poly2.Eq R (Poly2.mul R (Poly2.const R ((Poly2.mul R (Poly2.Z R) P).coeff R i ((d - i) + 1)))
        (Poly2.mul R (Poly2.pow R f i) (Poly2.mul R (Poly2.pow R g (d - i)) g))) _
      have s1 := qN C (qA C (hZP i ((d - i) + 1))) (qB C hfi (qB C hgd hg))
        hpc (qB C hfi (qB C hgd hg)) (qf C hci) (qF C _)
      have s2 : Poly2.Eq R (Poly2.mul R (Poly2.pow R f i) (Poly2.mul R (Poly2.pow R g (d - i)) g))
                           (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))) g) :=
        qK C (qh C hfi hgd hg)
      have s3 : Poly2.Eq R (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))) g))
                           (Poly2.mul R g (Poly2.mul R (Poly2.const R (P.coeff R i (d - i))) (Poly2.mul R (Poly2.pow R f i) (Poly2.pow R g (d - i))))) :=
        qD C (qB C (qB C hpc (qB C hfi hgd)) hg)
          (qK C (qh C hpc (qB C hfi hgd) hg))
          (ze C (qB C hpc (qB C hfi hgd)) hg)
      exact qD C (qB C hpc (qB C hfi (qB C hgd hg))) s1
        (qD C (qB C hpc (qB C (qB C hfi hgd) hg))
          (qN C hpc (qB C hfi (qB C hgd hg)) hpc (qB C (qB C hfi hgd) hg) (qF C _) s2) s3)
    · exact zt C hg (d + 1) (fun i _ => qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
  unfold Poly2.subst
  rw [hB]
  have hshift : ∀ r (F : Nat → Poly2 S), (∀ d, d < r + 1 → Poly2.Valid R (F d)) →
      Poly2.Eq R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1))
                 (Poly2.add R (F 0) (finSum (Poly2.zero R) (Poly2.add R) (fun d => F (d + 1)) r)) := by
    intro r
    induction r with
    | zero =>
      intro F hF; simp only [finSum]
      exact qD C (hF 0 (by omega)) (zl C (hF 0 (by omega))) (qK C (qr C (hF 0 (by omega))))
    | succ r ihr =>
      intro F hF
      have ih := ihr F (fun d hd => hF d (Nat.lt_succ_of_lt hd))
      have hsr := qV C r (fun d hd => hF (d + 1) (by omega))
      change Poly2.Eq R (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) F (r + 1)) (F (r + 1)))
                        (Poly2.add R (F 0) (Poly2.add R (finSum (Poly2.zero R) (Poly2.add R) (fun d => F (d + 1)) r) (F (r + 1))))
      exact qD C (qE C (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)))
        (qP C (qV C (r + 1) (fun i hi => hF i (Nat.lt_succ_of_lt hi))) (hF (r + 1) (by omega))
          (qE C (hF 0 (by omega)) hsr) (hF (r + 1) (by omega)) ih (qF C _))
        (qz C (hF 0 (by omega)) hsr (hF (r + 1) (by omega)))
  have hrestv := qV C (P.bound + 1) (fun d _ => qS C hf hg hZP (d + 1))
  have hmulv := qV C (P.bound + 1) (fun d _ => qB C hg (qS C hf hg hP d))
  apply qD C (qE C (qS C hf hg hZP 0) hrestv)
    (hshift (P.bound + 1) (fun d => Poly2.substLayer R f g (Poly2.mul R (Poly2.Z R) P) d) (fun d _ => qS C hf hg hZP d))
  apply qD C (qE C (qI C) hrestv)
    (qP C (qS C hf hg hZP 0) hrestv (qI C) hrestv hlayer0 (qF C _))
  apply qD C hrestv (zl C hrestv)
  apply qD C hmulv (zB C (P.bound + 1)
    (fun d _ => qS C hf hg hZP (d + 1))
    (fun d _ => qB C hg (qS C hf hg hP d))
    (fun d _ => hlayer_succ d))
  exact zt C hg (P.bound + 1) (fun d _ => qS C hf hg hP d)

private theorem p2_subst_Y_pow_mul {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    ∀ n, Poly2.Eq R (Poly2.subst R f g (Poly2.mul R (Poly2.pow R (Poly2.Y R) n) P))
                    (Poly2.mul R (Poly2.pow R f n) (Poly2.subst R f g P))
  | 0 => qD C (qC C hf hg hP)
      (qT C hf hg (qB C (qU C) hP) hf hg hP (qF C _) (qF C _) (zK C hP))
      (qK C (zK C (qC C hf hg hP)))
  | n + 1 => by
    have hYn := qG C (qM C) n
    have hfn := qG C hf n
    have hsP := qC C hf hg hP
    have h1 := qT C hf hg (qB C (qB C hYn (qM C)) hP)
      hf hg (qB C hYn (qB C (qM C) hP))
      (qF C _) (qF C _) (qh C hYn (qM C) hP)
    have h2 := p2_subst_Y_pow_mul C hf hg (qB C (qM C) hP) n
    have h3 := qN C hfn (qC C hf hg (qB C (qM C) hP))
      hfn (qB C hf hsP) (qF C _) (p2_subst_Y_mul C hf hg hP)
    exact qD C (qC C hf hg (qB C hYn (qB C (qM C) hP))) h1
      (qD C (qB C hfn (qC C hf hg (qB C (qM C) hP))) h2
        (qD C (qB C hfn (qB C hf hsP)) h3 (qK C (qh C hfn hf hsP))))

private theorem p2_subst_Z_pow_mul {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    ∀ n, Poly2.Eq R (Poly2.subst R f g (Poly2.mul R (Poly2.pow R (Poly2.Z R) n) P))
                    (Poly2.mul R (Poly2.pow R g n) (Poly2.subst R f g P))
  | 0 => qD C (qC C hf hg hP)
      (qT C hf hg (qB C (qU C) hP) hf hg hP (qF C _) (qF C _) (zK C hP))
      (qK C (zK C (qC C hf hg hP)))
  | n + 1 => by
    have hZn := qG C (qL C) n
    have hgn := qG C hg n
    have hsP := qC C hf hg hP
    have h1 := qT C hf hg (qB C (qB C hZn (qL C)) hP)
      hf hg (qB C hZn (qB C (qL C) hP))
      (qF C _) (qF C _) (qh C hZn (qL C) hP)
    have h2 := p2_subst_Z_pow_mul C hf hg (qB C (qL C) hP) n
    have h3 := qN C hgn (qC C hf hg (qB C (qL C) hP))
      hgn (qB C hg hsP) (qF C _) (p2_subst_Z_mul C hf hg hP)
    exact qD C (qC C hf hg (qB C hZn (qB C (qL C) hP))) h1
      (qD C (qB C hgn (qC C hf hg (qB C (qL C) hP))) h2
        (qD C (qB C hgn (qB C hg hsP)) h3 (qK C (qh C hgn hg hsP))))

private theorem p2_monomial_coeff {S : Type} {R : RingOps S} (C : CRing R) (a b i j : Nat) :
    R.eq ((Poly2.mul R (Poly2.pow R (Poly2.Y R) a) (Poly2.pow R (Poly2.Z R) b)).coeff R i j)
         (if i = a ∧ j = b then R.one else R.zero) := by
  induction a generalizing i with
  | zero =>
    induction b generalizing j with
    | zero =>
      apply C.eq_trans (qU C i j) (zK C (qU C) i j)
      rw [p2_coeff_one]; exact C.eq_refl _
    | succ b ihb =>
      have hZb := qG C (qL C) b
      have hcomm : Poly2.Eq R (Poly2.mul R (Poly2.one R) (Poly2.mul R (Poly2.pow R (Poly2.Z R) b) (Poly2.Z R)))
                              (Poly2.mul R (Poly2.Z R) (Poly2.mul R (Poly2.one R) (Poly2.pow R (Poly2.Z R) b))) :=
        qD C (qB C hZb (qL C)) (zK C (qB C hZb (qL C)))
          (qD C (qB C (qL C) hZb) (ze C hZb (qL C))
            (qN C (qL C) hZb (qL C) (qB C (qU C) hZb)
              (qF C _) (qK C (zK C hZb))))
      apply C.eq_trans (qB C (qL C) (qB C (qU C) hZb) i j) (hcomm i j)
      apply C.eq_trans (by split; exact qB C (qU C) hZb i (j - 1); exact C.valid_zero)
        (p2_Z_mul_coeff C (qB C (qU C) hZb) i j)
      by_cases hj : 0 < j
      · rw [if_pos hj]
        have h := ihb (j - 1)
        by_cases hcond : i = 0 ∧ j = b + 1
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [Nat.add_sub_cancel, ↓reduceIte, and_self] at h ⊢; exact h
        · rw [if_neg hcond]
          have hcond' : ¬ (i = 0 ∧ j - 1 = b) := by omega
          rw [if_neg hcond'] at h; exact h
      · rw [if_neg hj, if_neg (by omega)]; exact C.eq_refl _
  | succ a iha =>
    have hYa := qG C (qM C) a
    have hZb := qG C (qL C) b
    have hcomm : Poly2.Eq R (Poly2.mul R (Poly2.mul R (Poly2.pow R (Poly2.Y R) a) (Poly2.Y R)) (Poly2.pow R (Poly2.Z R) b))
                            (Poly2.mul R (Poly2.Y R) (Poly2.mul R (Poly2.pow R (Poly2.Y R) a) (Poly2.pow R (Poly2.Z R) b))) :=
      qD C (qB C (qB C (qM C) hYa) hZb)
        (qN C (qB C hYa (qM C)) hZb (qB C (qM C) hYa) hZb
          (ze C hYa (qM C)) (qF C _))
        (qh C (qM C) hYa hZb)
    apply C.eq_trans (qB C (qM C) (qB C hYa hZb) i j) (hcomm i j)
    apply C.eq_trans (by split; exact qB C hYa hZb (i - 1) j; exact C.valid_zero)
      (p2_Y_mul_coeff C (qB C hYa hZb) i j)
    by_cases hi : 0 < i
    · rw [if_pos hi]
      have h := iha (i - 1)
      by_cases hcond : i = a + 1 ∧ j = b
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [Nat.add_sub_cancel, ↓reduceIte, and_self] at h ⊢; exact h
      · rw [if_neg hcond]
        have hcond' : ¬ (i - 1 = a ∧ j = b) := by omega
        rw [if_neg hcond'] at h; exact h
    · rw [if_neg hi, if_neg (by omega)]; exact C.eq_refl _

private theorem p2_subst_id {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S}
    (hP : Poly2.Valid R P) : Poly2.Eq R (Poly2.subst R (Poly2.Y R) (Poly2.Z R) P) P := by
  intro i j
  unfold Poly2.subst
  have hv := fun d (_ : d < P.bound + 1) => qS C (qM C) (qL C) hP d
  apply C.eq_trans (qO C (P.bound + 1) (fun d hd => hv d hd i j)) (p2_finSum_coeff C i j (P.bound + 1) hv)
  have hlayer : ∀ d, R.eq ((Poly2.substLayer R (Poly2.Y R) (Poly2.Z R) P d).coeff R i j)
      (if i + j = d then P.coeff R i j else R.zero) := by
    intro d
    unfold Poly2.substLayer
    have hvt := fun a (_ : a < d + 1) => qB C (qA C (hP a (d - a)))
      (qB C (qG C (qM C) a) (qG C (qL C) (d - a)))
    apply C.eq_trans (qO C (d + 1) (fun a ha => hvt a ha i j)) (p2_finSum_coeff C i j (d + 1) hvt)
    have hterm : ∀ a, a < d + 1 → R.eq ((Poly2.mul R (Poly2.const R (P.coeff R a (d - a)))
        (Poly2.mul R (Poly2.pow R (Poly2.Y R) a) (Poly2.pow R (Poly2.Z R) (d - a)))).coeff R i j)
        (if i = a ∧ j = d - a then P.coeff R a (d - a) else R.zero) := by
      intro a _
      have hm := qB C (qG C (qM C) a) (qG C (qL C) (d - a))
      apply C.eq_trans (C.valid_mul (hP a (d - a)) (hm i j)) (qW C (hP a (d - a)) hm i j)
      apply C.eq_trans (C.valid_mul (hP a (d - a)) (by split; exact C.valid_one; exact C.valid_zero))
        (C.mul_congr (C.eq_refl _) (p2_monomial_coeff C a (d - a) i j))
      split
      · exact C.mul_one _
      · exact C.mul_zero _
    have hvf : ∀ a, a < d + 1 → R.valid (if i = a ∧ j = d - a then P.coeff R a (d - a) else R.zero) := by
      intro a _; split; exact hP a (d - a); exact C.valid_zero
    apply C.eq_trans (qO C (d + 1) hvf) (qi C (d + 1) hterm)
    by_cases hd : i + j = d
    · rw [if_pos hd]
      have hs := zJ C i (d + 1) hvf (fun a _ hne => by rw [if_neg (by omega)]; exact C.eq_refl _)
      rw [if_pos (by omega)] at hs
      have hsub : d - i = j := by omega
      rw [hsub, if_pos ⟨rfl, rfl⟩] at hs
      exact hs
    · rw [if_neg hd]
      apply qw C (d + 1); intro a ha; rw [if_neg (by omega)]; exact C.eq_refl _
  have hvd : ∀ d, d < P.bound + 1 → R.valid (if i + j = d then P.coeff R i j else R.zero) := by
    intro d _; split; exact hP i j; exact C.valid_zero
  apply C.eq_trans (qO C (P.bound + 1) hvd) (qi C (P.bound + 1) (fun d _ => hlayer d))
  by_cases hle : i + j ≤ P.bound
  · have hs := zJ C (i + j) (P.bound + 1) hvd (fun d _ hne => by rw [if_neg (by omega)]; exact C.eq_refl _)
    rw [if_pos (by omega), if_pos rfl] at hs
    exact hs
  · rw [zp P (by omega)]
    apply qw C (P.bound + 1); intro d hd; rw [if_neg (by omega)]; exact C.eq_refl _

private theorem p2_subst_finSum {S : Type} {R : RingOps S} (C : CRing R) {f g : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) {F : Nat → Poly2 S} :
    ∀ m, (∀ t, t < m → Poly2.Valid R (F t)) →
      Poly2.Eq R (Poly2.subst R f g (finSum (Poly2.zero R) (Poly2.add R) F m))
                 (finSum (Poly2.zero R) (Poly2.add R) (fun t => Poly2.subst R f g (F t)) m)
  | 0, _ => p2_subst_zero C hf hg
  | m + 1, hF => by
    have hsf := qV C m (fun t ht => hF t (Nat.lt_succ_of_lt ht))
    have hfm := hF m (Nat.lt_succ_self m)
    simp only [finSum]
    exact qD C (qE C (qC C hf hg hsf) (qC C hf hg hfm))
      (zC C hf hg hsf hfm)
      (qP C (qC C hf hg hsf) (qC C hf hg hfm)
        (qV C m (fun t ht => qC C hf hg (hF t (Nat.lt_succ_of_lt ht)))) (qC C hf hg hfm)
        (p2_subst_finSum C hf hg m (fun t ht => hF t (Nat.lt_succ_of_lt ht))) (qF C _))

private theorem p2_subst_mul {S : Type} {R : RingOps S} (C : CRing R) {f g P Q : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q) :
    Poly2.Eq R (Poly2.subst R f g (Poly2.mul R P Q))
               (Poly2.mul R (Poly2.subst R f g P) (Poly2.subst R f g Q)) := by
  have hPQ : Poly2.Eq R (Poly2.mul R P Q)
      (Poly2.mul R (Poly2.subst R (Poly2.Y R) (Poly2.Z R) P) Q) :=
    qN C hP hQ (qC C (qM C) (qL C) hP) hQ (qK C (p2_subst_id C hP)) (qF C _)
  have h1 := qT C hf hg (qB C hP hQ)
    hf hg (qB C (qC C (qM C) (qL C) hP) hQ)
    (qF C _) (qF C _) hPQ
  apply qD C (qC C hf hg (qB C (qC C (qM C) (qL C) hP) hQ)) h1
  unfold Poly2.subst
  have hvL := fun d (_ : d < P.bound + 1) => qS C (qM C) (qL C) hP d
  have hdist := qK C (p2_finSum_mul_right C hQ (P.bound + 1) hvL)
  have hvM := qV C (P.bound + 1) (fun d _ => qB C (qS C (qM C) (qL C) hP d) hQ)
  apply qD C (qC C hf hg hvM)
    (qT C hf hg (qB C (qV C (P.bound + 1) hvL) hQ) hf hg hvM (qF C _) (qF C _) hdist)
  have hvS := qV C (P.bound + 1) (fun d _ => qC C hf hg (qB C (qS C (qM C) (qL C) hP d) hQ))
  apply qD C hvS (p2_subst_finSum C hf hg (P.bound + 1) (fun d _ => qB C (qS C (qM C) (qL C) hP d) hQ))
  have hsQ := qC C hf hg hQ
  have hvR := qV C (P.bound + 1) (fun d _ => qB C (qS C hf hg hP d) hsQ)
  apply qD C hvR _ (p2_finSum_mul_right C hsQ (P.bound + 1) (fun d _ => qS C hf hg hP d))
  apply zB C (P.bound + 1)
    (fun d _ => qC C hf hg (qB C (qS C (qM C) (qL C) hP d) hQ))
    (fun d _ => qB C (qS C hf hg hP d) hsQ)
  intro d _
  unfold Poly2.substLayer
  have hvt := fun i (_ : i < d + 1) => qB C (qA C (hP i (d - i)))
    (qB C (qG C (qM C) i) (qG C (qL C) (d - i)))
  have hdist2 := qK C (p2_finSum_mul_right C hQ (d + 1) hvt)
  have hvM2 := qV C (d + 1) (fun i hi => qB C (hvt i hi) hQ)
  apply qD C (qC C hf hg hvM2)
    (qT C hf hg (qB C (qV C (d + 1) hvt) hQ) hf hg hvM2 (qF C _) (qF C _) hdist2)
  have hvS2 := qV C (d + 1) (fun i hi => qC C hf hg (qB C (hvt i hi) hQ))
  apply qD C hvS2 (p2_subst_finSum C hf hg (d + 1) (fun i hi => qB C (hvt i hi) hQ))
  have hvR2 := qV C (d + 1) (fun i _ => qB C (qB C (qA C (hP i (d - i)))
      (qB C (qG C hf i) (qG C hg (d - i)))) hsQ)
  apply qD C hvR2 _ (p2_finSum_mul_right C hsQ (d + 1) (fun i _ => qB C (qA C (hP i (d - i)))
      (qB C (qG C hf i) (qG C hg (d - i)))))
  apply zB C (d + 1)
    (fun i hi => qC C hf hg (qB C (hvt i hi) hQ))
    (fun i _ => qB C (qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))) hsQ)
  intro i _
  have hc := qA C (hP i (d - i))
  have hYi := qG C (qM C) i
  have hZd := qG C (qL C) (d - i)
  have hfi := qG C hf i
  have hgd := qG C hg (d - i)
  have ha1 := qh C hc (qB C hYi hZd) hQ
  have ha2 := qN C hc (qB C (qB C hYi hZd) hQ) hc (qB C hYi (qB C hZd hQ))
    (qF C _) (qh C hYi hZd hQ)
  have hreassoc := qD C (qB C hc (qB C (qB C hYi hZd) hQ)) ha1 ha2
  apply qD C (qC C hf hg (qB C hc (qB C hYi (qB C hZd hQ))))
    (qT C hf hg (qB C (qB C hc (qB C hYi hZd)) hQ)
      hf hg (qB C hc (qB C hYi (qB C hZd hQ))) (qF C _) (qF C _) hreassoc)
  apply qD C (qB C hc (qC C hf hg (qB C hYi (qB C hZd hQ))))
    (qg C hf hg (hP i (d - i)) (qB C hYi (qB C hZd hQ)))
  apply qD C (qB C hc (qB C hfi (qC C hf hg (qB C hZd hQ))))
    (qN C hc (qC C hf hg (qB C hYi (qB C hZd hQ))) hc (qB C hfi (qC C hf hg (qB C hZd hQ)))
      (qF C _) (p2_subst_Y_pow_mul C hf hg (qB C hZd hQ) i))
  apply qD C (qB C hc (qB C hfi (qB C hgd hsQ)))
    (qN C hc (qB C hfi (qC C hf hg (qB C hZd hQ))) hc (qB C hfi (qB C hgd hsQ))
      (qF C _) (qN C hfi (qC C hf hg (qB C hZd hQ)) hfi (qB C hgd hsQ) (qF C _) (p2_subst_Z_pow_mul C hf hg hQ (d - i))))
  exact qD C (qB C hc (qB C (qB C hfi hgd) hsQ))
    (qN C hc (qB C hfi (qB C hgd hsQ)) hc (qB C (qB C hfi hgd) hsQ) (qF C _) (qK C (qh C hfi hgd hsQ)))
    (qK C (qh C hc (qB C hfi hgd) hsQ))

private theorem p2_subst_pow {S : Type} {R : RingOps S} (C : CRing R) {f g P : Poly2 S}
    (hf : Poly2.Valid R f) (hg : Poly2.Valid R g) (hP : Poly2.Valid R P) :
    ∀ n, Poly2.Eq R (Poly2.subst R f g (Poly2.pow R P n)) (Poly2.pow R (Poly2.subst R f g P) n)
  | 0 => zn C hf hg C.valid_one
  | n + 1 =>
    qD C (qB C (qC C hf hg (qG C hP n)) (qC C hf hg hP))
      (p2_subst_mul C hf hg (qG C hP n) hP)
      (qN C (qC C hf hg (qG C hP n)) (qC C hf hg hP) (qG C (qC C hf hg hP) n) (qC C hf hg hP)
        (p2_subst_pow C hf hg hP n) (qF C _))

private theorem qy {S : Type} {R : RingOps S} (C : CRing R) {f₁ g₁ f₂ g₂ P : Poly2 S}
    (hf₁ : Poly2.Valid R f₁) (hg₁ : Poly2.Valid R g₁)
    (hf₂ : Poly2.Valid R f₂) (hg₂ : Poly2.Valid R g₂) (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.subst R f₁ g₁ (Poly2.subst R f₂ g₂ P))
               (Poly2.subst R (Poly2.subst R f₁ g₁ f₂) (Poly2.subst R f₁ g₁ g₂) P) := by
  have hsf₂ := qC C hf₁ hg₁ hf₂
  have hsg₂ := qC C hf₁ hg₁ hg₂
  unfold Poly2.subst
  apply qD C (qV C (P.bound + 1) (fun d _ => qC C hf₁ hg₁ (qS C hf₂ hg₂ hP d)))
    (p2_subst_finSum C hf₁ hg₁ (P.bound + 1) (fun d _ => qS C hf₂ hg₂ hP d))
  apply zB C (P.bound + 1)
    (fun d _ => qC C hf₁ hg₁ (qS C hf₂ hg₂ hP d))
    (fun d _ => qS C hsf₂ hsg₂ hP d)
  intro d _
  unfold Poly2.substLayer
  apply qD C (qV C (d + 1) (fun i _ => qC C hf₁ hg₁
      (qB C (qA C (hP i (d - i))) (qB C (qG C hf₂ i) (qG C hg₂ (d - i))))))
    (p2_subst_finSum C hf₁ hg₁ (d + 1) (fun i _ =>
      qB C (qA C (hP i (d - i))) (qB C (qG C hf₂ i) (qG C hg₂ (d - i)))))
  apply zB C (d + 1)
  · intro i _; exact qC C hf₁ hg₁ (qB C (qA C (hP i (d - i))) (qB C (qG C hf₂ i) (qG C hg₂ (d - i))))
  · intro i _; exact qB C (qA C (hP i (d - i))) (qB C (qG C hsf₂ i) (qG C hsg₂ (d - i)))
  · intro i _
    have hc := qA C (hP i (d - i))
    have hfi := qG C hf₂ i
    have hgd := qG C hg₂ (d - i)
    apply qD C (qB C hc (qC C hf₁ hg₁ (qB C hfi hgd)))
      (qg C hf₁ hg₁ (hP i (d - i)) (qB C hfi hgd))
    apply qN C hc (qC C hf₁ hg₁ (qB C hfi hgd)) hc (qB C (qG C hsf₂ i) (qG C hsg₂ (d - i))) (qF C _)
    apply qD C (qB C (qC C hf₁ hg₁ hfi) (qC C hf₁ hg₁ hgd))
      (p2_subst_mul C hf₁ hg₁ hfi hgd)
    exact qN C (qC C hf₁ hg₁ hfi) (qC C hf₁ hg₁ hgd) (qG C hsf₂ i) (qG C hsg₂ (d - i))
      (p2_subst_pow C hf₁ hg₁ hf₂ i) (p2_subst_pow C hf₁ hg₁ hg₂ (d - i))

/-! ### `baseChangePoly` homomorphism laws -/

private theorem zj {k : Type} [Field k] (P : Poly2 (Poly1 k)) (i j : Nat) :
    (bcPoly P).coeff (RFO k) i j =
      RatFunc.ofPoly (P.coeff (P1O k) i j) := by
  unfold bcPoly Poly2Aut.baseChangePoly Poly2.mapCoeff Poly2.coeff
  split <;> rfl

private theorem qQ {k : Type} [Field k] (P : Poly2 (Poly1 k)) :
    Poly2.Valid (RFO k) (bcPoly P) := fun i j => by
  rw [zj]; exact qJ _

private theorem zS {k : Type} [Field k] {P Q : Poly2 (Poly1 k)} :
    Poly2.Eq (RFO k) (bcPoly P) (bcPoly Q) ↔
      Poly2.Eq (P1O k) P Q := by
  constructor
  · intro h i j
    have hij := h i j
    rw [zj, zj] at hij
    exact zO.mp hij
  · intro h i j
    rw [zj, zj]
    exact zO.mpr (h i j)

private theorem bc_const {k : Type} [Field k] (c : Poly1 k) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.const (P1O k) c))
      (Poly2.const (RFO k) (RatFunc.ofPoly c)) := fun i j => by
  rw [zj, qY, qY]; split <;> exact zZ _

private theorem bc_Y {k : Type} [Field k] :
    Poly2.Eq (RFO k) (bcPoly (Poly2.Y (P1O k)))
      (Poly2.Y (RFO k)) := fun i j => by
  rw [zj, qo, qo]; split <;> exact zZ _

private theorem bc_Z {k : Type} [Field k] :
    Poly2.Eq (RFO k) (bcPoly (Poly2.Z (P1O k)))
      (Poly2.Z (RFO k)) := fun i j => by
  rw [zj, zH, zH]; split <;> exact zZ _

private theorem bc_add {k : Type} [Field k] [DecidableEq k] (P Q : Poly2 (Poly1 k)) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.add (P1O k) P Q))
      (Poly2.add (RFO k) (bcPoly P) (bcPoly Q)) := fun i j => by
  have C := qH k
  rw [zj]
  have h1 := zO.mpr (qZ (zs k) P Q i j)
  have h2 := rf_ofPoly_add (P.coeff (P1O k) i j) (Q.coeff (P1O k) i j)
  have h3 := C.eq_symm (qZ C (bcPoly P) (bcPoly Q) i j)
  rw [zj, zj] at h3
  exact C.eq_trans (qJ _) h1 (C.eq_trans (rf_valid_add (qJ _) (qJ _)) h2 h3)

private theorem bc_neg {k : Type} [Field k] [DecidableEq k] (P : Poly2 (Poly1 k)) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.neg (P1O k) P))
      (Poly2.neg (RFO k) (bcPoly P)) := fun i j => by
  have C := qH k
  rw [zj]
  have h1 := zO.mpr (p2_coeff_neg (zs k) P i j)
  have h2 := rf_ofPoly_neg (P.coeff (P1O k) i j)
  have h3 := C.eq_symm (p2_coeff_neg C (bcPoly P) i j)
  rw [zj] at h3
  exact C.eq_trans (qJ _) h1 (C.eq_trans (rf_valid_neg (qJ _)) h2 h3)

private theorem bc_finSum_ofPoly {k : Type} [Field k] [DecidableEq k] (f : Nat → Poly1 k) :
    ∀ m, RatFunc.Eq (RatFunc.ofPoly (finSum Poly1.zero Poly1.add f m))
                    (finSum RatFunc.zero RatFunc.add (fun i => RatFunc.ofPoly (f i)) m)
  | 0 => zZ _
  | m + 1 => by
    simp only [finSum]
    exact zQ (rf_valid_add (qJ _) (qJ _))
      (rf_ofPoly_add _ _) (rf_add_congr (bc_finSum_ofPoly f m) (zZ _))

private theorem bc_mul {k : Type} [Field k] [DecidableEq k] (P Q : Poly2 (Poly1 k)) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.mul (P1O k) P Q))
      (Poly2.mul (RFO k) (bcPoly P) (bcPoly Q)) := fun i j => by
  have C := qH k
  rw [zj]
  have h1 := zO.mpr (qx (zs k) P Q i j)
  have h2 := bc_finSum_ofPoly (fun p => finSum Poly1.zero Poly1.add (fun q =>
    Poly1.mul (P.coeff (P1O k) p q) (Q.coeff (P1O k) (i - p) (j - q))) (j + 1)) (i + 1)
  have h3 : RatFunc.Eq
      (finSum RatFunc.zero RatFunc.add (fun p => RatFunc.ofPoly (finSum Poly1.zero Poly1.add (fun q =>
        Poly1.mul (P.coeff (P1O k) p q) (Q.coeff (P1O k) (i - p) (j - q))) (j + 1))) (i + 1))
      (finSum RatFunc.zero RatFunc.add (fun p => finSum RatFunc.zero RatFunc.add (fun q =>
        RatFunc.mul ((bcPoly P).coeff (RFO k) p q)
                    ((bcPoly Q).coeff (RFO k) (i - p) (j - q))) (j + 1)) (i + 1)) := by
    apply qi C; intro p _
    apply C.eq_trans (qO C (j + 1) (fun q _ => qJ _))
      (bc_finSum_ofPoly (fun q => Poly1.mul (P.coeff (P1O k) p q) (Q.coeff (P1O k) (i - p) (j - q))) (j + 1))
    apply qi C; intro q _
    rw [zj, zj]
    exact rf_ofPoly_mul _ _
  have hv2 := qO C (f := fun p => RatFunc.ofPoly (finSum Poly1.zero Poly1.add (fun q =>
    Poly1.mul (P.coeff (P1O k) p q) (Q.coeff (P1O k) (i - p) (j - q))) (j + 1))) (i + 1) (fun p _ => qJ _)
  have hv3 := qO C (f := fun p => finSum RatFunc.zero RatFunc.add (fun q =>
        RatFunc.mul ((bcPoly P).coeff (RFO k) p q)
                    ((bcPoly Q).coeff (RFO k) (i - p) (j - q))) (j + 1)) (i + 1)
    (fun p _ => qO C (j + 1) (fun q _ => zh (qQ P p q) (qQ Q (i - p) (j - q))))
  exact C.eq_trans (qJ _) h1
    (C.eq_trans hv2 h2 (C.eq_trans hv3 h3 (C.eq_symm (qx C (bcPoly P) (bcPoly Q) i j))))

private theorem bc_pow {k : Type} [Field k] [DecidableEq k] (P : Poly2 (Poly1 k)) :
    ∀ n, Poly2.Eq (RFO k) (bcPoly (Poly2.pow (P1O k) P n))
      (Poly2.pow (RFO k) (bcPoly P) n)
  | 0 => bc_const Poly1.one
  | n + 1 => by
    have C := qH k
    exact qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qG C (qQ P) n) (qQ P)
        (bc_pow P n) (qF C _))

private theorem bc_finSum_p2 {k : Type} [Field k] [DecidableEq k] (F : Nat → Poly2 (Poly1 k)) :
    ∀ m, Poly2.Eq (RFO k)
      (bcPoly (finSum (Poly2.zero (P1O k)) (Poly2.add (P1O k)) F m))
      (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k)) (fun t => bcPoly (F t)) m)
  | 0 => fun i j => by rw [finSum, finSum, zj, zW, zW]; exact zZ _
  | m + 1 => by
    have C := qH k
    simp only [finSum]
    exact qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _)
        (qV C m (fun t _ => qQ (F t))) (qQ (F m))
        (bc_finSum_p2 F m) (qF C _))

private theorem bc_subst {k : Type} [Field k] [DecidableEq k] (f g P : Poly2 (Poly1 k)) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.subst (P1O k) f g P))
      (Poly2.subst (RFO k) (bcPoly f) (bcPoly g) (bcPoly P)) := by
  have C := qH k
  unfold Poly2.subst
  have hB : (bcPoly P).bound = P.bound := rfl
  rw [hB]
  apply qD C (qV C (P.bound + 1) (fun d _ => qQ _))
    (bc_finSum_p2 (fun d => Poly2.substLayer (P1O k) f g P d) (P.bound + 1))
  apply zB C (P.bound + 1)
    (fun d _ => qQ _)
    (fun d _ => qS C (qQ f) (qQ g) (qQ P) d)
  intro d _
  unfold Poly2.substLayer
  apply qD C (qV C (d + 1) (fun i _ => qQ _))
    (bc_finSum_p2 (fun i => Poly2.mul (P1O k) (Poly2.const (P1O k) (P.coeff (P1O k) i (d - i)))
      (Poly2.mul (P1O k) (Poly2.pow (P1O k) f i) (Poly2.pow (P1O k) g (d - i)))) (d + 1))
  apply zB C (d + 1)
  · intro i _; exact qQ _
  · intro i _; exact qB C (qA C (qQ P i (d - i)))
      (qB C (qG C (qQ f) i) (qG C (qQ g) (d - i)))
  · intro i _
    rw [zj]
    apply qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
    apply qN C (qQ _) (qQ _)
      (qA C (qJ _))
      (qB C (qG C (qQ f) i) (qG C (qQ g) (d - i)))
      (bc_const _)
    exact qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qG C (qQ f) i) (qG C (qQ g) (d - i))
        (bc_pow f i) (bc_pow g (d - i)))

/-! ## Section 4: Total Degree over `K = k(x)` and Amalgamated Free Product Injectivity (Part 1) -/

private def rfIsZero {k : Type} [Field k] [DecidableEq k] (a : RatFunc k) : Bool :=
  @decide (RatFunc.Eq a RatFunc.zero) (decRatFuncEq a RatFunc.zero)

private theorem rfIsZero_eq_true {k : Type} [Field k] [DecidableEq k] {a : RatFunc k} :
    rfIsZero a = true ↔ RatFunc.Eq a RatFunc.zero := by
  unfold rfIsZero
  exact ⟨@of_decide_eq_true _ (decRatFuncEq a RatFunc.zero), @decide_eq_true _ (decRatFuncEq a RatFunc.zero)⟩

private theorem rfIsZero_eq_false {k : Type} [Field k] [DecidableEq k] {a : RatFunc k} :
    rfIsZero a = false ↔ ¬ RatFunc.Eq a RatFunc.zero := by
  unfold rfIsZero
  exact ⟨@of_decide_eq_false _ (decRatFuncEq a RatFunc.zero), @decide_eq_false _ (decRatFuncEq a RatFunc.zero)⟩

private def layerHasNZ {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (d : Nat) : Nat → Bool
  | 0 => !rfIsZero (P.coeff (RFO k) 0 d)
  | i + 1 => (!rfIsZero (P.coeff (RFO k) (i + 1) (d - (i + 1)))) || layerHasNZ P d i

private theorem layerHasNZ_eq_true {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (d : Nat) :
    ∀ m, layerHasNZ P d m = true ↔
      ∃ i, i ≤ m ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i (d - i)) RatFunc.zero
  | 0 => by
    simp only [layerHasNZ, Bool.not_eq_true', rfIsZero_eq_false]
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, h⟩
    · rintro ⟨i, hi, hne⟩
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hne
  | m + 1 => by
    simp only [layerHasNZ, Bool.or_eq_true, Bool.not_eq_true', rfIsZero_eq_false]
    rw [layerHasNZ_eq_true P d m]
    constructor
    · rintro (h | ⟨i, hi, hne⟩)
      · exact ⟨m + 1, Nat.le_refl _, h⟩
      · exact ⟨i, by omega, hne⟩
    · rintro ⟨i, hi, hne⟩
      by_cases h : i = m + 1
      · subst h; exact Or.inl hne
      · exact Or.inr ⟨i, by omega, hne⟩

private def tdegAux {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) : Nat → Nat
  | 0 => 0
  | d + 1 => if layerHasNZ P (d + 1) (d + 1) then d + 1 else tdegAux P d

private def tdeg {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) : Nat :=
  tdegAux P P.bound

private theorem tdegAux_le {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) : ∀ B, tdegAux P B ≤ B
  | 0 => Nat.le_refl 0
  | B + 1 => by
    simp only [tdegAux]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (tdegAux_le P B) (Nat.le_succ B)

private theorem tdegAux_vanish {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) :
    ∀ B i j, tdegAux P B < i + j → i + j ≤ B →
      RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero
  | 0, i, j, h1, h2 => by omega
  | B + 1, i, j, h1, h2 => by
    simp only [tdegAux] at h1
    split at h1
    · omega
    · rename_i hfls
      by_cases htop : i + j = B + 1
      · have hj : j = B + 1 - i := by omega
        rw [hj]
        cases hz : rfIsZero (P.coeff (RFO k) i (B + 1 - i))
        · exfalso
          have ht : layerHasNZ P (B + 1) (B + 1) = true :=
            (layerHasNZ_eq_true P (B + 1) (B + 1)).mpr ⟨i, by omega, rfIsZero_eq_false.mp hz⟩
          exact hfls ht
        · exact rfIsZero_eq_true.mp hz
      · exact tdegAux_vanish P B i j h1 (by omega)

private theorem zk {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) {i j : Nat} (h : tdeg P < i + j) :
    RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero := by
  by_cases hle : i + j ≤ P.bound
  · exact tdegAux_vanish P P.bound i j h hle
  · rw [zp P (by omega)]; exact zZ _

private theorem tdeg_ge_of_ne {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) {i j : Nat}
    (hne : ¬ RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero) :
    i + j ≤ tdeg P := by
  exact Nat.le_of_not_lt (fun hlt => hne (zk P hlt))

private theorem tdegAux_le_of_vanish {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (d : Nat)
    (hv : ∀ i j, d < i + j → RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero) :
    ∀ B, tdegAux P B ≤ d
  | 0 => Nat.zero_le d
  | B + 1 => by
    simp only [tdegAux]
    by_cases hle : B + 1 ≤ d
    · split
      · exact hle
      · exact tdegAux_le_of_vanish P d hv B
    · have hfls : layerHasNZ P (B + 1) (B + 1) = false := by
        cases h : layerHasNZ P (B + 1) (B + 1)
        · rfl
        · exfalso
          rcases (layerHasNZ_eq_true P (B + 1) (B + 1)).mp h with ⟨i, hi, hne⟩
          have hsum : i + (B + 1 - i) = B + 1 := by omega
          exact hne (hv i (B + 1 - i) (by omega))
      rw [hfls]; exact tdegAux_le_of_vanish P d hv B

private theorem za {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) {d : Nat}
    (hv : ∀ i j, d < i + j → RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero) :
    tdeg P ≤ d :=
  tdegAux_le_of_vanish P d hv P.bound

private theorem zD {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q) (heq : Poly2.Eq (RFO k) P Q) :
    tdeg P = tdeg Q := by
  apply Nat.le_antisymm
  · apply za
    intro i j hij
    exact zQ (hQ i j) (heq i j) (zk Q hij)
  · apply za
    intro i j hij
    exact zQ (hP i j) (rf_eq_symm (heq i j)) (zk P hij)

private theorem tdegAux_pos_exists {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) :
    ∀ B, 0 < tdegAux P B →
      ∃ i j, i + j = tdegAux P B ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero
  | 0, h => by simp [tdegAux] at h
  | B + 1, h => by
    simp only [tdegAux] at h ⊢
    cases hnz : layerHasNZ P (B + 1) (B + 1)
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact tdegAux_pos_exists P B h
    · simp only [↓reduceIte]
      rcases (layerHasNZ_eq_true P (B + 1) (B + 1)).mp hnz with ⟨i, hi, hne⟩
      exact ⟨i, B + 1 - i, by omega, hne⟩

private theorem tdeg_pos_exists {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (h : 0 < tdeg P) :
    ∃ i j, i + j = tdeg P ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero :=
  tdegAux_pos_exists P P.bound h

private theorem tdeg_nonzero_exists {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (_hP : Poly2.Valid (RFO k) P)
    (hne : ¬ Poly2.Eq (RFO k) P (Poly2.zero (RFO k))) :
    ∃ i j, i + j = tdeg P ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero := by
  by_cases hpos : 0 < tdeg P
  · exact tdeg_pos_exists P hpos
  · have ht0 : tdeg P = 0 := by omega
    refine ⟨0, 0, by omega, ?_⟩
    intro h00
    apply hne
    intro i j
    rw [zW]
    by_cases hij : i + j = 0
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; exact h00
    · exact zk P (by omega)

private theorem tdeg_zero {k : Type} [Field k] [DecidableEq k] :
    tdeg (Poly2.zero (RFO k)) = 0 := by
  have h := za (Poly2.zero (RFO k)) (d := 0) (fun i j _ => by rw [zW]; exact zZ _)
  omega

private theorem zd {k : Type} [Field k] [DecidableEq k] (c : RatFunc k) :
    tdeg (Poly2.const (RFO k) c) = 0 := by
  have h := za (Poly2.const (RFO k) c) (d := 0) (fun i j hij => by
    rw [qY, if_neg (by omega)]; exact zZ _)
  omega

private theorem rf_one_ne_zero {k : Type} [Field k] :
    ¬ RatFunc.Eq (RatFunc.one : RatFunc k) RatFunc.zero := by
  rw [rf_eq_zero_iff]; exact p1_one_ne_zero

private theorem tdeg_Y {k : Type} [Field k] [DecidableEq k] :
    tdeg (Poly2.Y (RFO k)) = 1 := by
  apply Nat.le_antisymm
  · exact za _ (fun i j hij => by rw [qo, if_neg (by omega)]; exact zZ _)
  · exact tdeg_ge_of_ne _ (i := 1) (j := 0) (by rw [qo, if_pos ⟨rfl, rfl⟩]; exact rf_one_ne_zero)

private theorem tdeg_Z {k : Type} [Field k] [DecidableEq k] :
    tdeg (Poly2.Z (RFO k)) = 1 := by
  apply Nat.le_antisymm
  · exact za _ (fun i j hij => by rw [zH, if_neg (by omega)]; exact zZ _)
  · exact tdeg_ge_of_ne _ (i := 0) (j := 1) (by rw [zH, if_pos ⟨rfl, rfl⟩]; exact rf_one_ne_zero)

private theorem tdeg_add_le {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q) :
    tdeg (Poly2.add (RFO k) P Q) ≤ max (tdeg P) (tdeg Q) := by
  have C := qH k
  apply za
  intro i j hij
  have hp := zk P (i := i) (j := j) (by omega)
  have hq := zk Q (i := i) (j := j) (by omega)
  exact C.eq_trans (C.valid_add (hP i j) (hQ i j)) (qZ C P Q i j)
    (C.eq_trans (C.valid_add C.valid_zero C.valid_zero) (C.add_congr hp hq) (C.add_zero _))

private theorem tdeg_add_eq_left {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q) (hlt : tdeg Q < tdeg P) :
    tdeg (Poly2.add (RFO k) P Q) = tdeg P := by
  have C := qH k
  apply Nat.le_antisymm
  · exact Nat.le_trans (tdeg_add_le hP hQ) (by omega)
  · rcases tdeg_pos_exists P (by omega) with ⟨i, j, hij, hne⟩
    have hq : RatFunc.Eq (Q.coeff (RFO k) i j) RatFunc.zero := zk Q (by omega)
    rw [← hij]
    apply tdeg_ge_of_ne
    intro h0
    apply hne
    have h1 : RatFunc.Eq (P.coeff (RFO k) i j)
        (RatFunc.add (P.coeff (RFO k) i j) (Q.coeff (RFO k) i j)) :=
      C.eq_trans (C.valid_add (hP i j) C.valid_zero) (C.eq_symm (C.add_zero _))
        (C.add_congr (C.eq_refl _) (C.eq_symm hq))
    exact C.eq_trans (C.valid_add (hP i j) (hQ i j)) h1
      (C.eq_trans (qE C hP hQ i j) (C.eq_symm (qZ C P Q i j)) h0)

private theorem tdeg_add_eq_right {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q) (hlt : tdeg P < tdeg Q) :
    tdeg (Poly2.add (RFO k) P Q) = tdeg Q := by
  have C := qH k
  rw [zD (qE C hP hQ) (qE C hQ hP) (p2_add_comm C hP hQ)]
  exact tdeg_add_eq_left hQ hP hlt

private theorem tdeg_const_mul {k : Type} [Field k] [DecidableEq k]
    {c : RatFunc k} (hc : RatFunc.Valid c) (hcnz : ¬ RatFunc.Eq c RatFunc.zero)
    {P : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P) :
    tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) c) P) = tdeg P := by
  have C := qH k
  apply Nat.le_antisymm
  · apply za
    intro i j hij
    exact C.eq_trans (C.valid_mul hc (hP i j)) (qW C hc hP i j)
      (C.eq_trans (C.valid_mul hc C.valid_zero) (C.mul_congr (C.eq_refl _) (zk P hij)) (C.mul_zero _))
  · by_cases hpos : 0 < tdeg P
    · rcases tdeg_pos_exists P hpos with ⟨i, j, hij, hne⟩
      rw [← hij]
      apply tdeg_ge_of_ne
      intro h0
      exact rf_mul_ne_zero hcnz hne (C.eq_trans (qB C (qA C hc) hP i j)
        (C.eq_symm (qW C hc hP i j)) h0)
    · omega

private theorem tdeg_mul_le {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q) :
    tdeg (Poly2.mul (RFO k) P Q) ≤ tdeg P + tdeg Q := by
  have C := qH k
  apply za
  intro i j hij
  have hv : RatFunc.Valid (finSum RatFunc.zero RatFunc.add (fun p =>
      finSum RatFunc.zero RatFunc.add (fun q =>
        RatFunc.mul (P.coeff (RFO k) p q) (Q.coeff (RFO k) (i - p) (j - q))) (j + 1)) (i + 1)) :=
    qO C _ (fun p _ => qO C _ (fun q _ => C.valid_mul (hP p q) (hQ _ _)))
  apply C.eq_trans hv (qx C P Q i j)
  apply qw C (i + 1); intro p hp
  apply qw C (j + 1); intro q hq
  by_cases h1 : tdeg P < p + q
  · exact C.eq_trans (C.valid_mul C.valid_zero (hQ _ _)) (C.mul_congr (zk P h1) (C.eq_refl _)) (C.zero_mul _)
  · have h2 : tdeg Q < (i - p) + (j - q) := by omega
    exact C.eq_trans (C.valid_mul (hP p q) C.valid_zero) (C.mul_congr (C.eq_refl _) (zk Q h2)) (C.mul_zero _)

private def maxYOnLayer {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (d : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if !rfIsZero (P.coeff (RFO k) (i + 1) (d - (i + 1))) then i + 1 else maxYOnLayer P d i

private theorem maxYOnLayer_spec {k : Type} [Field k] [DecidableEq k]
    (P : Poly2 (RatFunc k)) (d : Nat) :
    ∀ m, (∃ i, i ≤ m ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i (d - i)) RatFunc.zero) →
      maxYOnLayer P d m ≤ m ∧
      ¬ RatFunc.Eq (P.coeff (RFO k) (maxYOnLayer P d m) (d - maxYOnLayer P d m)) RatFunc.zero ∧
      (∀ i, maxYOnLayer P d m < i → i ≤ m → RatFunc.Eq (P.coeff (RFO k) i (d - i)) RatFunc.zero)
  | 0, ⟨i, hi, hne⟩ => by
    have : i = 0 := by omega
    subst this
    exact ⟨Nat.le_refl 0, hne, fun _ h1 h2 => by omega⟩
  | m + 1, hex => by
    simp only [maxYOnLayer]
    cases hz : rfIsZero (P.coeff (RFO k) (m + 1) (d - (m + 1)))
    · simp only [Bool.not_false, ↓reduceIte]
      exact ⟨Nat.le_refl _, rfIsZero_eq_false.mp hz, fun _ h1 h2 => by omega⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hm1 := rfIsZero_eq_true.mp hz
      have hex' : ∃ i, i ≤ m ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i (d - i)) RatFunc.zero := by
        rcases hex with ⟨i, hi, hne⟩
        by_cases he : i = m + 1
        · subst he; exact absurd hm1 hne
        · exact ⟨i, by omega, hne⟩
      rcases maxYOnLayer_spec P d m hex' with ⟨hle, hne, hgt⟩
      refine ⟨by omega, hne, fun i hi1 hi2 => ?_⟩
      by_cases he : i = m + 1
      · subst he; exact hm1
      · exact hgt i hi1 (by omega)

private theorem tdeg_mul_top_ne_zero {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q)
    (dP dQ i₁ j₁ i₂ j₂ : Nat)
    (hsumP : i₁ + j₁ = dP) (hsumQ : i₂ + j₂ = dQ)
    (hPvan : ∀ p q, dP < p + q → RatFunc.Eq (P.coeff (RFO k) p q) RatFunc.zero)
    (hQvan : ∀ p q, dQ < p + q → RatFunc.Eq (Q.coeff (RFO k) p q) RatFunc.zero)
    (hPnz : ¬ RatFunc.Eq (P.coeff (RFO k) i₁ j₁) RatFunc.zero)
    (hQnz : ¬ RatFunc.Eq (Q.coeff (RFO k) i₂ j₂) RatFunc.zero)
    (hPmax : ∀ p, i₁ < p → p ≤ dP → RatFunc.Eq (P.coeff (RFO k) p (dP - p)) RatFunc.zero)
    (hQmax : ∀ p, i₂ < p → p ≤ dQ → RatFunc.Eq (Q.coeff (RFO k) p (dQ - p)) RatFunc.zero) :
    ¬ RatFunc.Eq ((Poly2.mul (RFO k) P Q).coeff (RFO k) (i₁ + i₂) (j₁ + j₂)) RatFunc.zero := by
  let R := ratFuncRingOps k
  have C := qH k
  intro h0
  have hv : R.valid (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q =>
        R.mul (P.coeff R p q) (Q.coeff R (i₁ + i₂ - p) (j₁ + j₂ - q))) (j₁ + j₂ + 1)) (i₁ + i₂ + 1)) :=
    qO C (i₁ + i₂ + 1) (fun p _ => qO C (j₁ + j₂ + 1) (fun q _ => C.valid_mul (hP p q) (hQ (i₁ + i₂ - p) (j₁ + j₂ - q))))
  have hm : R.eq (finSum R.zero R.add (fun p =>
      finSum R.zero R.add (fun q =>
        R.mul (P.coeff R p q) (Q.coeff R (i₁ + i₂ - p) (j₁ + j₂ - q))) (j₁ + j₂ + 1)) (i₁ + i₂ + 1)) R.zero :=
    C.eq_trans (qB C hP hQ (i₁ + i₂) (j₁ + j₂)) (C.eq_symm (qx C P Q (i₁ + i₂) (j₁ + j₂))) h0
  have h1 := zJ C (f := fun p => finSum R.zero R.add (fun q =>
      R.mul (P.coeff R p q) (Q.coeff R (i₁ + i₂ - p) (j₁ + j₂ - q))) (j₁ + j₂ + 1)) i₁ (i₁ + i₂ + 1)
    (fun p _ => qO C (j₁ + j₂ + 1) (fun q _ => C.valid_mul (hP p q) (hQ (i₁ + i₂ - p) (j₁ + j₂ - q))))
    (fun p hp hne => qw C (j₁ + j₂ + 1) (fun q hq => by
      by_cases hgtP : dP < p + q
      · exact C.eq_trans (C.valid_mul C.valid_zero (hQ (i₁ + i₂ - p) (j₁ + j₂ - q))) (C.mul_congr (hPvan p q hgtP) (C.eq_refl _)) (C.zero_mul _)
      · by_cases hgtQ : dQ < (i₁ + i₂ - p) + (j₁ + j₂ - q)
        · exact C.eq_trans (C.valid_mul (hP p q) C.valid_zero) (C.mul_congr (C.eq_refl _) (hQvan (i₁ + i₂ - p) (j₁ + j₂ - q) hgtQ)) (C.mul_zero _)
        · by_cases hpi : i₁ < p
          · have hqeq : q = dP - p := by omega
            rw [hqeq]
            exact C.eq_trans (C.valid_mul C.valid_zero (hQ (i₁ + i₂ - p) (j₁ + j₂ - (dP - p)))) (C.mul_congr (hPmax p hpi (by omega)) (C.eq_refl _)) (C.zero_mul _)
          · have hqi : i₂ < i₁ + i₂ - p := by omega
            have hqeq : j₁ + j₂ - q = dQ - (i₁ + i₂ - p) := by omega
            rw [hqeq]
            exact C.eq_trans (C.valid_mul (hP p q) C.valid_zero) (C.mul_congr (C.eq_refl _) (hQmax (i₁ + i₂ - p) hqi (by omega))) (C.mul_zero _)))
  rw [if_pos (by omega)] at h1
  have hv1 : R.valid (finSum R.zero R.add (fun q =>
      R.mul (P.coeff R i₁ q) (Q.coeff R (i₁ + i₂ - i₁) (j₁ + j₂ - q))) (j₁ + j₂ + 1)) :=
    qO C (j₁ + j₂ + 1) (fun q _ => C.valid_mul (hP i₁ q) (hQ (i₁ + i₂ - i₁) (j₁ + j₂ - q)))
  have hm1 := C.eq_trans hv (C.eq_symm h1) hm
  have h2 := zJ C (f := fun q =>
      R.mul (P.coeff R i₁ q) (Q.coeff R (i₁ + i₂ - i₁) (j₁ + j₂ - q))) j₁ (j₁ + j₂ + 1)
    (fun q _ => C.valid_mul (hP i₁ q) (hQ (i₁ + i₂ - i₁) (j₁ + j₂ - q)))
    (fun q hq hne => by
      by_cases hgtP : dP < i₁ + q
      · exact C.eq_trans (C.valid_mul C.valid_zero (hQ (i₁ + i₂ - i₁) (j₁ + j₂ - q))) (C.mul_congr (hPvan i₁ q hgtP) (C.eq_refl _)) (C.zero_mul _)
      · have hgtQ : dQ < (i₁ + i₂ - i₁) + (j₁ + j₂ - q) := by omega
        exact C.eq_trans (C.valid_mul (hP i₁ q) C.valid_zero) (C.mul_congr (C.eq_refl _) (hQvan (i₁ + i₂ - i₁) (j₁ + j₂ - q) hgtQ)) (C.mul_zero _))
  rw [if_pos (by omega)] at h2
  have hprod0 := C.eq_trans hv1 (C.eq_symm h2) hm1
  have hsub1 : i₁ + i₂ - i₁ = i₂ := by omega
  have hsub2 : j₁ + j₂ - j₁ = j₂ := by omega
  rw [hsub1, hsub2] at hprod0
  exact rf_mul_ne_zero hPnz hQnz hprod0

private theorem tdeg_mul {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q)
    (hPnz : ¬ Poly2.Eq (RFO k) P (Poly2.zero (RFO k)))
    (hQnz : ¬ Poly2.Eq (RFO k) Q (Poly2.zero (RFO k))) :
    tdeg (Poly2.mul (RFO k) P Q) = tdeg P + tdeg Q := by
  apply Nat.le_antisymm (tdeg_mul_le hP hQ)
  rcases tdeg_nonzero_exists P hP hPnz with ⟨ip, jp, hijp, hnep⟩
  rcases tdeg_nonzero_exists Q hQ hQnz with ⟨iq, jq, hijq, hneq⟩
  have hexP : ∃ i, i ≤ tdeg P ∧ ¬ RatFunc.Eq (P.coeff (RFO k) i (tdeg P - i)) RatFunc.zero := by
    refine ⟨ip, by omega, ?_⟩
    have hjp : tdeg P - ip = jp := by omega
    rw [hjp]; exact hnep
  have hexQ : ∃ i, i ≤ tdeg Q ∧ ¬ RatFunc.Eq (Q.coeff (RFO k) i (tdeg Q - i)) RatFunc.zero := by
    refine ⟨iq, by omega, ?_⟩
    have hjq : tdeg Q - iq = jq := by omega
    rw [hjq]; exact hneq
  rcases maxYOnLayer_spec P (tdeg P) (tdeg P) hexP with ⟨hP1, hP2, hP3⟩
  rcases maxYOnLayer_spec Q (tdeg Q) (tdeg Q) hexQ with ⟨hQ1, hQ2, hQ3⟩
  have hne := tdeg_mul_top_ne_zero hP hQ (tdeg P) (tdeg Q)
    (maxYOnLayer P (tdeg P) (tdeg P)) (tdeg P - maxYOnLayer P (tdeg P) (tdeg P))
    (maxYOnLayer Q (tdeg Q) (tdeg Q)) (tdeg Q - maxYOnLayer Q (tdeg Q) (tdeg Q))
    (by omega) (by omega)
    (fun p q h => zk P h) (fun p q h => zk Q h)
    hP2 hQ2 hP3 hQ3
  have hge := tdeg_ge_of_ne (Poly2.mul (RFO k) P Q) hne
  omega

private theorem p2_mul_ne_zero_rf {k : Type} [Field k] [DecidableEq k]
    {P Q : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hQ : Poly2.Valid (RFO k) Q)
    (hPnz : ¬ Poly2.Eq (RFO k) P (Poly2.zero (RFO k)))
    (hQnz : ¬ Poly2.Eq (RFO k) Q (Poly2.zero (RFO k))) :
    ¬ Poly2.Eq (RFO k) (Poly2.mul (RFO k) P Q) (Poly2.zero (RFO k)) := by
  have htd := tdeg_mul hP hQ hPnz hQnz
  intro h0
  by_cases hpos : 0 < tdeg P + tdeg Q
  · have htd0 := zD (qB (qH k) hP hQ) (qI (qH k)) h0
    rw [tdeg_zero, htd] at htd0; omega
  · rcases tdeg_nonzero_exists P hP hPnz with ⟨ip, jp, hijp, hnep⟩
    rcases tdeg_nonzero_exists Q hQ hQnz with ⟨iq, jq, hijq, hneq⟩
    have hip : ip = 0 := by omega
    have hjp : jp = 0 := by omega
    have hiq : iq = 0 := by omega
    have hjq : jq = 0 := by omega
    subst hip; subst hjp; subst hiq; subst hjq
    have h00 := h0 0 0
    rw [zW] at h00
    have C := qH k
    have hc := qx C P Q 0 0
    simp only [finSum, Nat.sub_zero] at hc
    have hz1 := C.zero_add (RatFunc.mul (P.coeff (RFO k) 0 0) (Q.coeff (RFO k) 0 0))
    have hz2 := C.zero_add (RatFunc.add RatFunc.zero (RatFunc.mul (P.coeff (RFO k) 0 0) (Q.coeff (RFO k) 0 0)))
    have hmul0 := C.eq_trans (C.valid_add C.valid_zero (C.valid_mul (hP 0 0) (hQ 0 0))) (C.eq_symm hz1)
      (C.eq_trans (C.valid_add C.valid_zero (C.valid_add C.valid_zero (C.valid_mul (hP 0 0) (hQ 0 0)))) (C.eq_symm hz2)
        (C.eq_trans (qB C hP hQ 0 0) (C.eq_symm hc) h00))
    exact rf_mul_ne_zero hnep hneq hmul0

private theorem tdeg_pow {k : Type} [Field k] [DecidableEq k]
    {P : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P)
    (hPnz : ¬ Poly2.Eq (RFO k) P (Poly2.zero (RFO k))) :
    ∀ n, tdeg (Poly2.pow (RFO k) P n) = n * tdeg P ∧
         ¬ Poly2.Eq (RFO k) (Poly2.pow (RFO k) P n) (Poly2.zero (RFO k))
  | 0 => by
    refine ⟨by simp only [Poly2.pow, Poly2.one, zd, Nat.zero_mul], ?_⟩
    intro h0
    have h00 := h0 0 0
    simp only [Poly2.pow] at h00
    rw [p2_coeff_one, if_pos ⟨rfl, rfl⟩, zW] at h00
    exact rf_one_ne_zero h00
  | n + 1 => by
    rcases tdeg_pow hP hPnz n with ⟨htd, hnz⟩
    have C := qH k
    refine ⟨?_, p2_mul_ne_zero_rf (qG C hP n) hP hnz hPnz⟩
    show tdeg (Poly2.mul (RFO k) (Poly2.pow (RFO k) P n) P) = (n + 1) * tdeg P
    rw [tdeg_mul (qG C hP n) hP hnz hPnz, htd, Nat.succ_mul]

private theorem tdeg_pos_ne_zero {k : Type} [Field k] [DecidableEq k]
    {P : Poly2 (RatFunc k)} (hP : Poly2.Valid (RFO k) P) (h : 0 < tdeg P) :
    ¬ Poly2.Eq (RFO k) P (Poly2.zero (RFO k)) := by
  intro h0
  have htd := zD hP (qI (qH k)) h0
  rw [tdeg_zero] at htd; omega

private theorem tdeg_finSum_le {k : Type} [Field k] [DecidableEq k]
    {F : Nat → Poly2 (RatFunc k)} (d : Nat) :
    ∀ m, (∀ i, i < m → Poly2.Valid (RFO k) (F i)) →
      (∀ i, i < m → tdeg (F i) ≤ d) →
      tdeg (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k)) F m) ≤ d
  | 0, _, _ => by simp only [finSum, tdeg_zero]; exact Nat.zero_le d
  | m + 1, hFv, hFt => by
    have C := qH k
    simp only [finSum]
    have h1 := tdeg_finSum_le d m (fun i hi => hFv i (Nat.lt_succ_of_lt hi)) (fun i hi => hFt i (Nat.lt_succ_of_lt hi))
    have h2 := hFt m (Nat.lt_succ_self m)
    have h3 := tdeg_add_le (qV C m (fun i hi => hFv i (Nat.lt_succ_of_lt hi))) (hFv m (Nat.lt_succ_self m))
    omega

private theorem tdeg_subst_univariate {k : Type} [Field k] [DecidableEq k]
    {f g P : Poly2 (RatFunc k)}
    (hf : Poly2.Valid (RFO k) f) (hg : Poly2.Valid (RFO k) g)
    (hP : Poly2.Valid (RFO k) P)
    (huni : ∀ i j, 0 < j → RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero)
    (hft : 1 ≤ tdeg f) (hPt : 1 ≤ tdeg P) :
    tdeg (Poly2.subst (RFO k) f g P) = tdeg P * tdeg f := by
  have C := qH k
  have hfnz := tdeg_pos_ne_zero hf (by omega)
  have hlayer : ∀ d, Poly2.Eq (RFO k)
      (Poly2.substLayer (RFO k) f g P d)
      (Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) d 0)) (Poly2.pow (RFO k) f d)) := by
    intro d
    unfold Poly2.substLayer
    change Poly2.Eq (RFO k)
      (Poly2.add (RFO k)
        (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k))
          (fun i => Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) i (d - i)))
            (Poly2.mul (RFO k) (Poly2.pow (RFO k) f i) (Poly2.pow (RFO k) g (d - i)))) d)
        (Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) d (d - d)))
          (Poly2.mul (RFO k) (Poly2.pow (RFO k) f d) (Poly2.pow (RFO k) g (d - d)))))
      _
    rw [Nat.sub_self]
    have hfront : Poly2.Eq (RFO k)
        (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k))
          (fun i => Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) i (d - i)))
            (Poly2.mul (RFO k) (Poly2.pow (RFO k) f i) (Poly2.pow (RFO k) g (d - i)))) d)
        (Poly2.zero (RFO k)) := by
      apply p2_finSum_zero C d
      · intro i _; exact qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i)))
      · intro i hi
        have hcz := huni i (d - i) (by omega)
        have hm := qB C (qG C hf i) (qG C hg (d - i))
        exact qD C (qB C (qI C) hm)
          (qN C (qA C (hP i (d - i))) hm (qI C) hm
            (qD C (qA C C.valid_zero) (qf C hcz) (qp C)) (qF C _))
          (zI C hm)
    have hlast : Poly2.Eq (RFO k)
        (Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) d 0))
          (Poly2.mul (RFO k) (Poly2.pow (RFO k) f d) (Poly2.pow (RFO k) g 0)))
        (Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) d 0)) (Poly2.pow (RFO k) f d)) :=
      qN C (qA C (hP d 0)) (qB C (qG C hf d) (qU C))
        (qA C (hP d 0)) (qG C hf d) (qF C _) (p2_mul_one C (qG C hf d))
    have hvf := qV C d (fun i _ => qB C (qA C (hP i (d - i))) (qB C (qG C hf i) (qG C hg (d - i))))
    have hvl := qB C (qA C (hP d 0)) (qB C (qG C hf d) (qU C))
    have hvr := qB C (qA C (hP d 0)) (qG C hf d)
    exact qD C (qE C (qI C) hvr)
      (qP C hvf hvl (qI C) hvr hfront hlast)
      (zl C hvr)
  have htop_nz : ¬ RatFunc.Eq (P.coeff (RFO k) (tdeg P) 0) RatFunc.zero := by
    rcases tdeg_pos_exists P (by omega) with ⟨i, j, hij, hne⟩
    have hj : j = 0 := by
      cases j with
      | zero => rfl
      | succ j' => exact absurd (huni i (j' + 1) (Nat.zero_lt_succ j')) hne
    subst hj
    have hi : i = tdeg P := by omega
    subst hi; exact hne
  have hle_b : tdeg P ≤ P.bound := tdegAux_le P P.bound
  have htrunc : ∀ B, tdeg P ≤ B →
      Poly2.Eq (RFO k)
        (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k)) (fun d => Poly2.substLayer (RFO k) f g P d) (B + 1))
        (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k)) (fun d => Poly2.substLayer (RFO k) f g P d) (tdeg P + 1)) := by
    intro B
    induction B with
    | zero => intro h; exfalso; omega
    | succ B ihB =>
      intro hle
      by_cases he : tdeg P = B + 1
      · rw [he]; exact qF C _
      · simp only [finSum]
        have hcz := zk P (i := B + 1) (j := 0) (by omega)
        have hL0 : Poly2.Eq (RFO k) (Poly2.substLayer (RFO k) f g P (B + 1)) (Poly2.zero (RFO k)) :=
          qD C (qB C (qA C (hP (B + 1) 0)) (qG C hf (B + 1))) (hlayer (B + 1))
            (qD C (qB C (qI C) (qG C hf (B + 1)))
              (qN C (qA C (hP (B + 1) 0)) (qG C hf (B + 1)) (qI C) (qG C hf (B + 1))
                (qD C (qA C C.valid_zero) (qf C hcz) (qp C)) (qF C _))
              (zI C (qG C hf (B + 1))))
        have hvs := qV C (B + 1) (fun d _ => qS C hf hg hP d)
        exact qD C (qE C hvs (qI C))
          (qP C hvs (qS C hf hg hP (B + 1)) hvs (qI C) (qF C _) hL0)
          (qD C hvs (qr C hvs) (ihB (by omega)))
  have hsub_eq := htrunc P.bound hle_b
  rw [zD (qC C hf hg hP)
    (qV C (tdeg P + 1) (fun d _ => qS C hf hg hP d)) hsub_eq]
  change tdeg (Poly2.add (RFO k)
    (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k)) (fun d => Poly2.substLayer (RFO k) f g P d) (tdeg P))
    (Poly2.substLayer (RFO k) f g P (tdeg P))) = tdeg P * tdeg f
  have htop_deg : tdeg (Poly2.substLayer (RFO k) f g P (tdeg P)) = tdeg P * tdeg f := by
    rw [zD (qS C hf hg hP (tdeg P))
      (qB C (qA C (hP (tdeg P) 0)) (qG C hf (tdeg P))) (hlayer (tdeg P))]
    rw [tdeg_const_mul (hP (tdeg P) 0) htop_nz (qG C hf (tdeg P))]
    exact (tdeg_pow hf hfnz (tdeg P)).1
  have hlow_deg : tdeg (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k))
      (fun d => Poly2.substLayer (RFO k) f g P d) (tdeg P)) ≤ (tdeg P - 1) * tdeg f := by
    apply tdeg_finSum_le ((tdeg P - 1) * tdeg f) (tdeg P) (fun d _ => qS C hf hg hP d)
    intro d hd
    rw [zD (qS C hf hg hP d)
      (qB C (qA C (hP d 0)) (qG C hf d)) (hlayer d)]
    have h1 := tdeg_mul_le (qA C (hP d 0)) (qG C hf d)
    rw [zd, Nat.zero_add, (tdeg_pow hf hfnz d).1] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right (tdeg f) (by omega))
  have hlt : (tdeg P - 1) * tdeg f < tdeg P * tdeg f := by
    have h2 : (tdeg P - 1) + 1 = tdeg P := by omega
    have h1 : tdeg P * tdeg f = (tdeg P - 1) * tdeg f + tdeg f := by
      calc tdeg P * tdeg f = ((tdeg P - 1) + 1) * tdeg f := by rw [h2]
        _ = (tdeg P - 1) * tdeg f + tdeg f := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlt2 : tdeg (finSum (Poly2.zero (RFO k)) (Poly2.add (RFO k))
      (fun d => Poly2.substLayer (RFO k) f g P d) (tdeg P)) <
      tdeg (Poly2.substLayer (RFO k) f g P (tdeg P)) :=
    Nat.lt_of_le_of_lt hlow_deg (htop_deg ▸ hlt)
  rw [tdeg_add_eq_right (qV C (tdeg P) (fun d _ => qS C hf hg hP d))
    (qS C hf hg hP (tdeg P)) hlt2]
  exact htop_deg

/-! ### `Poly2Aut` basic group operations and `EvalWord` associativity -/

private def autId {S : Type} {R : RingOps S} (C : CRing R) : Poly2Aut R where
  f := Poly2.Y R
  g := Poly2.Z R
  invF := Poly2.Y R
  invG := Poly2.Z R
  valid_f := qM C
  valid_g := qL C
  valid_invF := qM C
  valid_invG := qL C
  left_y := qq C (qM C) (qL C)
  left_z := qs C (qM C) (qL C)
  right_y := qq C (qM C) (qL C)
  right_z := qs C (qM C) (qL C)

private def autComp {S : Type} {R : RingOps S} (C : CRing R)
    (φ ψ : Poly2Aut R) : Poly2Aut R where
  f := Poly2.subst R φ.f φ.g ψ.f
  g := Poly2.subst R φ.f φ.g ψ.g
  invF := Poly2.subst R ψ.invF ψ.invG φ.invF
  invG := Poly2.subst R ψ.invF ψ.invG φ.invG
  valid_f := qC C φ.valid_f φ.valid_g ψ.valid_f
  valid_g := qC C φ.valid_f φ.valid_g ψ.valid_g
  valid_invF := qC C ψ.valid_invF ψ.valid_invG φ.valid_invF
  valid_invG := qC C ψ.valid_invF ψ.valid_invG φ.valid_invG
  left_y := by
    have h1 := qy C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF)
      (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f φ.valid_g ψ.valid_f
    have h2 := qK C (qy C ψ.valid_invF ψ.valid_invG φ.valid_invF φ.valid_invG φ.valid_f)
    have h3 := qK C (qy C ψ.valid_invF ψ.valid_invG φ.valid_invF φ.valid_invG φ.valid_g)
    have h4 : Poly2.Eq R (Poly2.subst R (Poly2.subst R ψ.invF ψ.invG φ.invF) (Poly2.subst R ψ.invF ψ.invG φ.invG) φ.f) ψ.invF :=
      qD C (qC C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_f)) h2
        (qD C (qC C ψ.valid_invF ψ.valid_invG (qM C))
          (qT C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_f)
            ψ.valid_invF ψ.valid_invG (qM C) (qF C _) (qF C _) φ.left_y)
          (qq C ψ.valid_invF ψ.valid_invG))
    have h5 : Poly2.Eq R (Poly2.subst R (Poly2.subst R ψ.invF ψ.invG φ.invF) (Poly2.subst R ψ.invF ψ.invG φ.invG) φ.g) ψ.invG :=
      qD C (qC C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_g)) h3
        (qD C (qC C ψ.valid_invF ψ.valid_invG (qL C))
          (qT C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_g)
            ψ.valid_invF ψ.valid_invG (qL C) (qF C _) (qF C _) φ.left_z)
          (qs C ψ.valid_invF ψ.valid_invG))
    exact qD C (qC C (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f)
        (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_g) ψ.valid_f) h1
      (qD C (qC C ψ.valid_invF ψ.valid_invG ψ.valid_f)
        (qT C (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f)
          (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_g)
          ψ.valid_f ψ.valid_invF ψ.valid_invG ψ.valid_f h4 h5 (qF C _)) ψ.left_y)
  left_z := by
    have h1 := qy C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF)
      (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f φ.valid_g ψ.valid_g
    have h2 := qK C (qy C ψ.valid_invF ψ.valid_invG φ.valid_invF φ.valid_invG φ.valid_f)
    have h3 := qK C (qy C ψ.valid_invF ψ.valid_invG φ.valid_invF φ.valid_invG φ.valid_g)
    have h4 : Poly2.Eq R (Poly2.subst R (Poly2.subst R ψ.invF ψ.invG φ.invF) (Poly2.subst R ψ.invF ψ.invG φ.invG) φ.f) ψ.invF :=
      qD C (qC C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_f)) h2
        (qD C (qC C ψ.valid_invF ψ.valid_invG (qM C))
          (qT C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_f)
            ψ.valid_invF ψ.valid_invG (qM C) (qF C _) (qF C _) φ.left_y)
          (qq C ψ.valid_invF ψ.valid_invG))
    have h5 : Poly2.Eq R (Poly2.subst R (Poly2.subst R ψ.invF ψ.invG φ.invF) (Poly2.subst R ψ.invF ψ.invG φ.invG) φ.g) ψ.invG :=
      qD C (qC C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_g)) h3
        (qD C (qC C ψ.valid_invF ψ.valid_invG (qL C))
          (qT C ψ.valid_invF ψ.valid_invG (qC C φ.valid_invF φ.valid_invG φ.valid_g)
            ψ.valid_invF ψ.valid_invG (qL C) (qF C _) (qF C _) φ.left_z)
          (qs C ψ.valid_invF ψ.valid_invG))
    exact qD C (qC C (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f)
        (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_g) ψ.valid_g) h1
      (qD C (qC C ψ.valid_invF ψ.valid_invG ψ.valid_g)
        (qT C (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_f)
          (qC C (qC C ψ.valid_invF ψ.valid_invG φ.valid_invF) (qC C ψ.valid_invF ψ.valid_invG φ.valid_invG) φ.valid_g)
          ψ.valid_g ψ.valid_invF ψ.valid_invG ψ.valid_g h4 h5 (qF C _)) ψ.left_z)
  right_y := by
    have h1 := qy C (qC C φ.valid_f φ.valid_g ψ.valid_f)
      (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF ψ.valid_invG φ.valid_invF
    have h2 := qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invF)
    have h3 := qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invG)
    have h4 : Poly2.Eq R (Poly2.subst R (Poly2.subst R φ.f φ.g ψ.f) (Poly2.subst R φ.f φ.g ψ.g) ψ.invF) φ.f :=
      qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF)) h2
        (qD C (qC C φ.valid_f φ.valid_g (qM C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF)
            φ.valid_f φ.valid_g (qM C) (qF C _) (qF C _) ψ.right_y)
          (qq C φ.valid_f φ.valid_g))
    have h5 : Poly2.Eq R (Poly2.subst R (Poly2.subst R φ.f φ.g ψ.f) (Poly2.subst R φ.f φ.g ψ.g) ψ.invG) φ.g :=
      qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG)) h3
        (qD C (qC C φ.valid_f φ.valid_g (qL C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG)
            φ.valid_f φ.valid_g (qL C) (qF C _) (qF C _) ψ.right_z)
          (qs C φ.valid_f φ.valid_g))
    exact qD C (qC C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF)
        (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invG) φ.valid_invF) h1
      (qD C (qC C φ.valid_f φ.valid_g φ.valid_invF)
        (qT C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF)
          (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invG)
          φ.valid_invF φ.valid_f φ.valid_g φ.valid_invF h4 h5 (qF C _)) φ.right_y)
  right_z := by
    have h1 := qy C (qC C φ.valid_f φ.valid_g ψ.valid_f)
      (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF ψ.valid_invG φ.valid_invG
    have h2 := qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invF)
    have h3 := qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invG)
    have h4 : Poly2.Eq R (Poly2.subst R (Poly2.subst R φ.f φ.g ψ.f) (Poly2.subst R φ.f φ.g ψ.g) ψ.invF) φ.f :=
      qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF)) h2
        (qD C (qC C φ.valid_f φ.valid_g (qM C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF)
            φ.valid_f φ.valid_g (qM C) (qF C _) (qF C _) ψ.right_y)
          (qq C φ.valid_f φ.valid_g))
    have h5 : Poly2.Eq R (Poly2.subst R (Poly2.subst R φ.f φ.g ψ.f) (Poly2.subst R φ.f φ.g ψ.g) ψ.invG) φ.g :=
      qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG)) h3
        (qD C (qC C φ.valid_f φ.valid_g (qL C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG)
            φ.valid_f φ.valid_g (qL C) (qF C _) (qF C _) ψ.right_z)
          (qs C φ.valid_f φ.valid_g))
    exact qD C (qC C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF)
        (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invG) φ.valid_invG) h1
      (qD C (qC C φ.valid_f φ.valid_g φ.valid_invG)
        (qT C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF)
          (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f) (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invG)
          φ.valid_invG φ.valid_f φ.valid_g φ.valid_invG h4 h5 (qF C _)) φ.right_z)

private theorem qe {S : Type} {R : RingOps S} (C : CRing R) (φ ψ : Poly2Aut R) :
    Poly2Aut.IsComp φ ψ (autComp C φ ψ) :=
  ⟨qF C _, qF C _⟩

private theorem qc {S : Type} {R : RingOps S} (C : CRing R) (φ : Poly2Aut R) :
    Poly2Aut.sameMap φ φ := ⟨qF C _, qF C _⟩

private theorem zM {S : Type} {R : RingOps S} (C : CRing R) {φ ψ : Poly2Aut R}
    (h : Poly2Aut.sameMap φ ψ) : Poly2Aut.sameMap ψ φ :=
  ⟨qK C h.1, qK C h.2⟩

private theorem qj {S : Type} {R : RingOps S} (C : CRing R) {φ ψ χ : Poly2Aut R}
    (h1 : Poly2Aut.sameMap φ ψ) (h2 : Poly2Aut.sameMap ψ χ) : Poly2Aut.sameMap φ χ :=
  ⟨qD C ψ.valid_f h1.1 h2.1, qD C ψ.valid_g h1.2 h2.2⟩

private theorem isComp_congr {S : Type} {R : RingOps S} (C : CRing R)
    {φ₁ φ₂ ψ₁ ψ₂ χ₁ χ₂ : Poly2Aut R}
    (hφ : Poly2Aut.sameMap φ₁ φ₂) (hψ : Poly2Aut.sameMap ψ₁ ψ₂) (hχ : Poly2Aut.sameMap χ₁ χ₂)
    (hc : Poly2Aut.IsComp φ₁ ψ₁ χ₁) : Poly2Aut.IsComp φ₂ ψ₂ χ₂ :=
  ⟨qD C χ₁.valid_f (qK C hχ.1)
    (qD C (qC C φ₁.valid_f φ₁.valid_g ψ₁.valid_f) hc.1
      (qT C φ₁.valid_f φ₁.valid_g ψ₁.valid_f φ₂.valid_f φ₂.valid_g ψ₂.valid_f hφ.1 hφ.2 hψ.1)),
   qD C χ₁.valid_g (qK C hχ.2)
    (qD C (qC C φ₁.valid_f φ₁.valid_g ψ₁.valid_g) hc.2
      (qT C φ₁.valid_f φ₁.valid_g ψ₁.valid_g φ₂.valid_f φ₂.valid_g ψ₂.valid_g hφ.1 hφ.2 hψ.2))⟩

private theorem evalWord_sameMap {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ (w : List (Poly2Aut R)) {χ₁ χ₂ : Poly2Aut R},
      Poly2Aut.EvalWord w χ₁ → Poly2Aut.sameMap χ₁ χ₂ → Poly2Aut.EvalWord w χ₂
  | [], χ₁, _, h, hs => ⟨qD C χ₁.valid_f (qK C hs.1) h.1, qD C χ₁.valid_g (qK C hs.2) h.2⟩
  | [_], _, _, h, hs => qj C h hs
  | _ :: _ :: _, _, _, ⟨ψ, hew, hc⟩, hs => ⟨ψ, hew, isComp_congr C (qc C _) (qc C _) hs hc⟩

private theorem zr {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ (w₁ w₂ : List (Poly2Aut R)) {ψ₁ ψ₂ χ : Poly2Aut R},
      Poly2Aut.EvalWord w₁ ψ₁ → Poly2Aut.EvalWord w₂ ψ₂ → Poly2Aut.IsComp ψ₁ ψ₂ χ →
      Poly2Aut.EvalWord (w₁ ++ w₂) χ
  | [], w₂, ψ₁, ψ₂, χ, h1, h2, hc => by
    have hsm : Poly2Aut.sameMap ψ₂ χ :=
      ⟨qD C (qC C (qM C) (qL C) ψ₂.valid_f)
        (qK C (p2_subst_id C ψ₂.valid_f))
        (qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f)
          (qT C (qM C) (qL C) ψ₂.valid_f ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f
            (qK C h1.1) (qK C h1.2) (qF C _))
          (qK C hc.1)),
       qD C (qC C (qM C) (qL C) ψ₂.valid_g)
        (qK C (p2_subst_id C ψ₂.valid_g))
        (qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g)
          (qT C (qM C) (qL C) ψ₂.valid_g ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g
            (qK C h1.1) (qK C h1.2) (qF C _))
          (qK C hc.2))⟩
    exact evalWord_sameMap C w₂ h2 hsm
  | [φ], [], ψ₁, ψ₂, χ, h1, h2, hc => by
    simp only [List.singleton_append]
    have hsm : Poly2Aut.sameMap φ χ :=
      ⟨qD C ψ₁.valid_f h1.1
        (qD C (qC C ψ₁.valid_f ψ₁.valid_g (qM C))
          (qK C (qq C ψ₁.valid_f ψ₁.valid_g))
          (qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f)
            (qT C ψ₁.valid_f ψ₁.valid_g (qM C) ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f
              (qF C _) (qF C _) (qK C h2.1))
            (qK C hc.1))),
       qD C ψ₁.valid_g h1.2
        (qD C (qC C ψ₁.valid_f ψ₁.valid_g (qL C))
          (qK C (qs C ψ₁.valid_f ψ₁.valid_g))
          (qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g)
            (qT C ψ₁.valid_f ψ₁.valid_g (qL C) ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g
              (qF C _) (qF C _) (qK C h2.2))
            (qK C hc.2)))⟩
    exact hsm
  | [φ], a :: w₂', ψ₁, ψ₂, χ, h1, h2, hc =>
    ⟨ψ₂, h2, isComp_congr C (zM C h1) (qc C _) (qc C _) hc⟩
  | φ :: b :: rest, w₂, ψ₁, ψ₂, χ, ⟨η, hew, hc1⟩, h2, hc => by
    let η₂ := autComp C η ψ₂
    have hew2 : Poly2Aut.EvalWord ((b :: rest) ++ w₂) η₂ :=
      zr C (b :: rest) w₂ hew h2 (qe C η ψ₂)
    have hc2 : Poly2Aut.IsComp φ η₂ χ :=
      ⟨qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f) hc.1
        (qD C (qC C (qC C φ.valid_f φ.valid_g η.valid_f) (qC C φ.valid_f φ.valid_g η.valid_g) ψ₂.valid_f)
          (qT C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f (qC C φ.valid_f φ.valid_g η.valid_f) (qC C φ.valid_f φ.valid_g η.valid_g) ψ₂.valid_f hc1.1 hc1.2 (qF C _))
          (qK C (qy C φ.valid_f φ.valid_g η.valid_f η.valid_g ψ₂.valid_f))),
       qD C (qC C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g) hc.2
        (qD C (qC C (qC C φ.valid_f φ.valid_g η.valid_f) (qC C φ.valid_f φ.valid_g η.valid_g) ψ₂.valid_g)
          (qT C ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g (qC C φ.valid_f φ.valid_g η.valid_f) (qC C φ.valid_f φ.valid_g η.valid_g) ψ₂.valid_g hc1.1 hc1.2 (qF C _))
          (qK C (qy C φ.valid_f φ.valid_g η.valid_f η.valid_g ψ₂.valid_g)))⟩
    exact ⟨η₂, hew2, hc2⟩

private theorem evalWord_exists {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ (w : List (Poly2Aut R)), ∃ χ : Poly2Aut R, Poly2Aut.EvalWord w χ
  | [] => ⟨autId C, qF C _, qF C _⟩
  | [φ] => ⟨φ, qc C φ⟩
  | φ :: a :: rest => by
    rcases evalWord_exists C (a :: rest) with ⟨ψ, hψ⟩
    exact ⟨autComp C φ ψ, ψ, hψ, qe C φ ψ⟩

private theorem evalWord_unique {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ (w : List (Poly2Aut R)) {χ₁ χ₂ : Poly2Aut R},
      Poly2Aut.EvalWord w χ₁ → Poly2Aut.EvalWord w χ₂ → Poly2Aut.sameMap χ₁ χ₂
  | [], _, _, h1, h2 => ⟨qD C (qM C) h1.1 (qK C h2.1), qD C (qL C) h1.2 (qK C h2.2)⟩
  | [_], _, _, h1, h2 => qj C (zM C h1) h2
  | φ :: a :: rest, χ₁, χ₂, ⟨ψ₁, he1, hc1⟩, ⟨ψ₂, he2, hc2⟩ => by
    have hψ := evalWord_unique C (a :: rest) he1 he2
    exact ⟨qD C (qC C φ.valid_f φ.valid_g ψ₁.valid_f) hc1.1
            (qD C (qC C φ.valid_f φ.valid_g ψ₂.valid_f)
              (qT C φ.valid_f φ.valid_g ψ₁.valid_f φ.valid_f φ.valid_g ψ₂.valid_f (qF C _) (qF C _) hψ.1)
              (qK C hc2.1)),
           qD C (qC C φ.valid_f φ.valid_g ψ₁.valid_g) hc1.2
            (qD C (qC C φ.valid_f φ.valid_g ψ₂.valid_g)
              (qT C φ.valid_f φ.valid_g ψ₁.valid_g φ.valid_f φ.valid_g ψ₂.valid_g (qF C _) (qF C _) hψ.2)
              (qK C hc2.2))⟩

private theorem evalWord_snoc_inv {S : Type} {R : RingOps S} (C : CRing R)
    (l : List (Poly2Aut R)) (φ χ : Poly2Aut R) (h : Poly2Aut.EvalWord (l ++ [φ]) χ) :
    ∃ ψ : Poly2Aut R, Poly2Aut.EvalWord l ψ ∧ Poly2Aut.IsComp ψ φ χ := by
  rcases evalWord_exists C l with ⟨ψ, hψ⟩
  have hχ' := zr C l [φ] hψ (qc C φ) (qe C ψ φ)
  have hsm := evalWord_unique C (l ++ [φ]) hχ' h
  exact ⟨ψ, hψ, isComp_congr C (qc C _) (qc C _) hsm (qe C ψ φ)⟩

/-! ### Degree signatures of `Aff₂(K) \ B(K)` and `Jonq₂(K) \ B(K)` -/

private theorem rf_isUnit_ne_zero {k : Type} [Field k] [DecidableEq k] {a : RatFunc k}
    (hu : Poly2Aut.IsUnit (RFO k) a) : ¬ RatFunc.Eq a RatFunc.zero := by
  rcases hu with ⟨ha, b, hb, hab, _⟩
  intro h0
  have h1 : RatFunc.Eq RatFunc.zero RatFunc.one :=
    zQ (zh ha hb)
      (rf_eq_symm (zQ (zh rf_valid_zero hb) (rf_mul_congr h0 (zZ _)) (rf_zero_mul b))) hab
  exact rf_one_ne_zero (rf_eq_symm h1)

private theorem rf_isUnit_of_ne_zero {k : Type} [Field k] [DecidableEq k] {a : RatFunc k}
    (ha : RatFunc.Valid a) (hnz : ¬ RatFunc.Eq a RatFunc.zero) :
    Poly2Aut.IsUnit (RFO k) a :=
  ⟨ha, rfInv a, rf_valid_inv hnz, rf_mul_inv a, rf_inv_mul a⟩

private theorem aff_not_borel_b_ne_zero {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (RFO k)}
    {a b c d e u : RatFunc k}
    (ha : RatFunc.Valid a) (hb : RatFunc.Valid b) (hc : RatFunc.Valid c)
    (hd : RatFunc.Valid d) (he : RatFunc.Valid e) (hu : RatFunc.Valid u)
    (hdet : Poly2Aut.IsUnit (RFO k) (RatFunc.add (RatFunc.mul a e) (RatFunc.neg (RatFunc.mul b d))))
    (hf : Poly2.Eq (RFO k) φ.f
      (Poly2.add (RFO k) (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.Y (RFO k)))
        (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k)))) (Poly2.const (RFO k) c)))
    (hg : Poly2.Eq (RFO k) φ.g
      (Poly2.add (RFO k) (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) d) (Poly2.Y (RFO k)))
        (Poly2.mul (RFO k) (Poly2.const (RFO k) e) (Poly2.Z (RFO k)))) (Poly2.const (RFO k) u)))
    (hnb : ¬ Poly2Aut.IsBorel φ) :
    ¬ RatFunc.Eq b RatFunc.zero := by
  have C := qH k
  intro hb0
  apply hnb
  refine ⟨⟨a, b, c, d, e, u, ha, hb, hc, hd, he, hu, hdet, hf, hg⟩, ?_⟩
  have hdet_ae : RatFunc.Eq (RatFunc.add (RatFunc.mul a e) (RatFunc.neg (RatFunc.mul b d))) (RatFunc.mul a e) :=
    C.eq_trans (C.valid_add (C.valid_mul ha he) (C.valid_neg C.valid_zero))
      (C.add_congr (C.eq_refl _) (C.neg_congr (C.eq_trans (C.valid_mul C.valid_zero hd) (C.mul_congr hb0 (C.eq_refl _)) (C.zero_mul _))))
      (C.eq_trans (C.valid_add (C.valid_mul ha he) C.valid_zero) (C.add_congr (C.eq_refl _) (zm C)) (C.add_zero _))
  have hae_nz : ¬ RatFunc.Eq (RatFunc.mul a e) RatFunc.zero := by
    intro h0; exact rf_isUnit_ne_zero hdet (C.eq_trans (C.valid_mul ha he) hdet_ae h0)
  have ha_nz : ¬ RatFunc.Eq a RatFunc.zero := fun h0 =>
    hae_nz (C.eq_trans (C.valid_mul C.valid_zero he) (C.mul_congr h0 (C.eq_refl _)) (C.zero_mul _))
  have he_nz : ¬ RatFunc.Eq e RatFunc.zero := fun h0 =>
    hae_nz (C.eq_trans (C.valid_mul ha C.valid_zero) (C.mul_congr (C.eq_refl _) h0) (C.mul_zero _))
  let P := Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) d) (Poly2.Y (RFO k))) (Poly2.const (RFO k) u)
  refine ⟨a, c, e, P, rf_isUnit_of_ne_zero ha ha_nz, hc, rf_isUnit_of_ne_zero he he_nz,
    qE C (qB C (qA C hd) (qM C)) (qA C hu), ?_, ?_, ?_⟩
  · intro i j hj
    apply C.eq_trans (C.valid_add (qB C (qA C hd) (qM C) i j) (qA C hu i j)) (qZ C _ _ i j)
    have h1 : RatFunc.Eq ((Poly2.mul (RFO k) (Poly2.const (RFO k) d) (Poly2.Y (RFO k))).coeff (RFO k) i j) RatFunc.zero :=
      C.eq_trans (C.valid_mul hd (qM C i j)) (qW C hd (qM C) i j)
        (by rw [qo, if_neg (by omega)]; exact C.mul_zero _)
    have h2 : RatFunc.Eq ((Poly2.const (RFO k) u).coeff (RFO k) i j) RatFunc.zero := by
      rw [qY, if_neg (by omega)]; exact C.eq_refl _
    exact C.eq_trans (C.valid_add C.valid_zero C.valid_zero) (C.add_congr h1 h2) (C.add_zero _)
  · have hbZ : Poly2.Eq (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k))) (Poly2.zero (RFO k)) :=
      qD C (qB C (qI C) (qL C))
        (qN C (qA C hb) (qL C) (qI C) (qL C)
          (qD C (qA C C.valid_zero) (qf C hb0) (qp C)) (qF C _))
        (zI C (qL C))
    have haY := qB C (qA C ha) (qM C)
    exact qD C (qE C (qE C haY (qB C (qA C hb) (qL C))) (qA C hc)) hf
      (qP C (qE C haY (qB C (qA C hb) (qL C))) (qA C hc) haY (qA C hc)
        (qD C (qE C haY (qI C))
          (qP C haY (qB C (qA C hb) (qL C)) haY (qI C) (qF C _) hbZ)
          (qr C haY))
        (qF C _))
  · have hdY := qB C (qA C hd) (qM C)
    have heZ := qB C (qA C he) (qL C)
    have hcu := qA C hu
    exact qD C (qE C (qE C hdY heZ) hcu) hg
      (qD C (qE C (qE C heZ hdY) hcu)
        (qP C (qE C hdY heZ) hcu (qE C heZ hdY) hcu (p2_add_comm C hdY heZ) (qF C _))
        (qz C heZ hdY hcu))

private theorem jonq_not_borel_tdeg_ge_two {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (RFO k)}
    {α β γ : RatFunc k} {P : Poly2 (RatFunc k)}
    (hα : Poly2Aut.IsUnit (RFO k) α) (hβ : RatFunc.Valid β)
    (hγ : Poly2Aut.IsUnit (RFO k) γ) (hP : Poly2.Valid (RFO k) P)
    (huni : ∀ i j, 0 < j → RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero)
    (hf : Poly2.Eq (RFO k) φ.f (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) α) (Poly2.Y (RFO k))) (Poly2.const (RFO k) β)))
    (hg : Poly2.Eq (RFO k) φ.g (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) γ) (Poly2.Z (RFO k))) P))
    (hnb : ¬ Poly2Aut.IsBorel φ) :
    2 ≤ tdeg P := by
  have C := qH k
  apply Nat.le_of_not_lt
  intro hlt
  apply hnb
  refine ⟨?_, ⟨α, β, γ, P, hα, hβ, hγ, hP, huni, hf, hg⟩⟩
  have hdet : Poly2Aut.IsUnit (RFO k) (RatFunc.add (RatFunc.mul α γ) (RatFunc.neg (RatFunc.mul RatFunc.zero (P.coeff (RFO k) 1 0)))) := by
    have hαnz := rf_isUnit_ne_zero hα
    have hγnz := rf_isUnit_ne_zero hγ
    have hdnz : ¬ RatFunc.Eq (RatFunc.add (RatFunc.mul α γ) (RatFunc.neg (RatFunc.mul RatFunc.zero (P.coeff (RFO k) 1 0)))) RatFunc.zero := by
      intro h0
      have h1 : RatFunc.Eq (RatFunc.add (RatFunc.mul α γ) (RatFunc.neg (RatFunc.mul RatFunc.zero (P.coeff (RFO k) 1 0)))) (RatFunc.mul α γ) :=
        C.eq_trans (C.valid_add (C.valid_mul hα.1 hγ.1) (C.valid_neg C.valid_zero))
          (C.add_congr (C.eq_refl _) (C.neg_congr (C.zero_mul _)))
          (C.eq_trans (C.valid_add (C.valid_mul hα.1 hγ.1) C.valid_zero) (C.add_congr (C.eq_refl _) (zm C)) (C.add_zero _))
      exact rf_mul_ne_zero hαnz hγnz (C.eq_trans (C.valid_add (C.valid_mul hα.1 hγ.1) (C.valid_neg (C.valid_mul C.valid_zero (hP 1 0)))) (C.eq_symm h1) h0)
    exact rf_isUnit_of_ne_zero (C.valid_add (C.valid_mul hα.1 hγ.1) (C.valid_neg (C.valid_mul C.valid_zero (hP 1 0)))) hdnz
  refine ⟨α, RatFunc.zero, β, P.coeff (RFO k) 1 0, γ, P.coeff (RFO k) 0 0,
    hα.1, C.valid_zero, hβ, hP 1 0, hγ.1, hP 0 0, hdet, ?_, ?_⟩
  · have h0Z : Poly2.Eq (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) RatFunc.zero) (Poly2.Z (RFO k))) (Poly2.zero (RFO k)) :=
      qD C (qB C (qI C) (qL C))
        (qN C (qA C C.valid_zero) (qL C) (qI C) (qL C) (qp C) (qF C _))
        (zI C (qL C))
    have hαY := qB C (qA C hα.1) (qM C)
    exact qD C (qE C hαY (qA C hβ)) hf
      (qP C hαY (qA C hβ) (qE C hαY (qB C (qA C C.valid_zero) (qL C))) (qA C hβ)
        (qK C (qD C (qE C hαY (qI C))
          (qP C hαY (qB C (qA C C.valid_zero) (qL C)) hαY (qI C) (qF C _) h0Z)
          (qr C hαY)))
        (qF C _))
  · have hPeq : Poly2.Eq (RFO k) P
        (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) (P.coeff (RFO k) 1 0)) (Poly2.Y (RFO k)))
          (Poly2.const (RFO k) (P.coeff (RFO k) 0 0))) := by
      intro i j
      apply C.eq_trans (C.valid_add (qB C (qA C (hP 1 0)) (qM C) i j) (qA C (hP 0 0) i j)) _ (C.eq_symm (qZ C _ _ i j))
      have hY := qW C (hP 1 0) (qM C) i j
      by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩
        rw [qo, if_neg (by omega)] at hY
        rw [qY, if_pos ⟨rfl, rfl⟩]
        exact C.eq_symm (C.eq_trans (C.valid_add C.valid_zero (hP 0 0))
          (C.add_congr (C.eq_trans (C.valid_mul (hP 1 0) C.valid_zero) hY (C.mul_zero _)) (C.eq_refl _)) (C.zero_add _))
      · by_cases h10 : i = 1 ∧ j = 0
        · rcases h10 with ⟨rfl, rfl⟩
          rw [qo, if_pos ⟨rfl, rfl⟩] at hY
          rw [qY, if_neg (by omega)]
          exact C.eq_symm (C.eq_trans (C.valid_add (hP 1 0) C.valid_zero)
            (C.add_congr (C.eq_trans (C.valid_mul (hP 1 0) C.valid_one) hY (C.mul_one _)) (C.eq_refl _)) (C.add_zero _))
        · have hPij : RatFunc.Eq (P.coeff (RFO k) i j) RatFunc.zero := by
            by_cases hj : 0 < j
            · exact huni i j hj
            · exact zk P (by omega)
          rw [qo, if_neg h10] at hY
          rw [qY, if_neg h00]
          exact C.eq_trans C.valid_zero hPij (C.eq_symm (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
            (C.add_congr (C.eq_trans (C.valid_mul (hP 1 0) C.valid_zero) hY (C.mul_zero _)) (C.eq_refl _)) (C.add_zero _)))
    have hγZ := qB C (qA C hγ.1) (qL C)
    have hdY := qB C (qA C (hP 1 0)) (qM C)
    have hcu := qA C (hP 0 0)
    exact qD C (qE C hγZ hP) hg
      (qD C (qE C hγZ (qE C hdY hcu))
        (qP C hγZ hP hγZ (qE C hdY hcu) (qF C _) hPeq)
        (qD C (qE C (qE C hγZ hdY) hcu)
          (qK C (qz C hγZ hdY hcu))
          (qP C (qE C hγZ hdY) hcu (qE C hdY hγZ) hcu (p2_add_comm C hγZ hdY) (qF C _))))

private theorem zE {S : Type} {R : RingOps S} :
    ∀ (l : List (Poly2Aut R)) (φ : Poly2Aut R),
      Poly2Aut.IsReducedWord (l ++ [φ]) →
      Poly2Aut.IsReducedWord l ∧
      ((Poly2Aut.IsAffine φ ∧ ¬ Poly2Aut.IsBorel φ) ∨ (Poly2Aut.IsJonq φ ∧ ¬ Poly2Aut.IsBorel φ)) ∧
      (∀ (l' : List (Poly2Aut R)) (ψ : Poly2Aut R), l = l' ++ [ψ] →
        (Poly2Aut.IsAffine ψ ∧ Poly2Aut.IsJonq φ) ∨ (Poly2Aut.IsJonq ψ ∧ Poly2Aut.IsAffine φ))
  | [], φ, h => by
    simp only [List.nil_append] at h
    cases h with
    | single_aff ha hnb => exact ⟨.nil, Or.inl ⟨ha, hnb⟩, fun l' ψ he => by cases l' <;> simp at he⟩
    | single_jonq hj hnb => exact ⟨.nil, Or.inr ⟨hj, hnb⟩, fun l' ψ he => by cases l' <;> simp at he⟩
  | [ψ], φ, h => by
    simp only [List.singleton_append] at h
    cases h with
    | cons_aff ha hnb hj hnbj _ =>
      refine ⟨.single_aff ha hnb, Or.inr ⟨hj, hnbj⟩, fun l' ψ' he => ?_⟩
      have hψ : ψ' = ψ := by
        cases l' with
        | nil => simpa using he.symm
        | cons x xs => simp at he
      subst hψ; exact Or.inl ⟨ha, hj⟩
    | cons_jonq hj hnb ha hnba _ =>
      refine ⟨.single_jonq hj hnb, Or.inl ⟨ha, hnba⟩, fun l' ψ' he => ?_⟩
      have hψ : ψ' = ψ := by
        cases l' with
        | nil => simpa using he.symm
        | cons x xs => simp at he
      subst hψ; exact Or.inr ⟨hj, ha⟩
  | a :: b :: rest, φ, h => by
    simp only [List.cons_append] at h
    cases h with
    | cons_aff ha hnb hj hnbj htail =>
      rcases zE (b :: rest) φ htail with ⟨hred, hφ, halt⟩
      refine ⟨.cons_aff ha hnb hj hnbj hred, hφ, fun l' ψ he => ?_⟩
      cases l' with
      | nil => simp at he
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact halt xs ψ he.2
    | cons_jonq hj hnb ha hnba htail =>
      rcases zE (b :: rest) φ htail with ⟨hred, hφ, halt⟩
      refine ⟨.cons_jonq hj hnb ha hnba hred, hφ, fun l' ψ he => ?_⟩
      cases l' with
      | nil => simp at he
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact halt xs ψ he.2

private theorem aff_step_deg {k : Type} [Field k] [DecidableEq k]
    {ψ φ χ : Poly2Aut (RFO k)}
    (ha : Poly2Aut.IsAffine φ) (hnb : ¬ Poly2Aut.IsBorel φ)
    (hc : Poly2Aut.IsComp ψ φ χ)
    (h1 : 1 ≤ tdeg ψ.f) (h2 : tdeg ψ.f < tdeg ψ.g) :
    2 ≤ tdeg χ.f ∧ tdeg χ.g ≤ tdeg χ.f := by
  have C := qH k
  rcases ha with ⟨a, b, c, d, e, u, ha, hb, hc', hd, he, hu, hdet, hff, hfg⟩
  have hbnz := aff_not_borel_b_ne_zero ha hb hc' hd he hu hdet hff hfg hnb
  have hχf : Poly2.Eq (RFO k) χ.f
      (Poly2.add (RFO k)
        (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) ψ.f)
          (Poly2.mul (RFO k) (Poly2.const (RFO k) b) ψ.g))
        (Poly2.const (RFO k) c)) := by
    have haY := qB C (qA C ha) (qM C)
    have hbZ := qB C (qA C hb) (qL C)
    have s1 := qT C ψ.valid_f ψ.valid_g φ.valid_f ψ.valid_f ψ.valid_g
      (qE C (qE C haY hbZ) (qA C hc')) (qF C _) (qF C _) hff
    have s2 := zC C ψ.valid_f ψ.valid_g (qE C haY hbZ) (qA C hc')
    have s3 := zC C ψ.valid_f ψ.valid_g haY hbZ
    have s4 := qD C (qB C (qA C ha) (qC C ψ.valid_f ψ.valid_g (qM C)))
      (qg C ψ.valid_f ψ.valid_g ha (qM C))
      (qN C (qA C ha) (qC C ψ.valid_f ψ.valid_g (qM C)) (qA C ha) ψ.valid_f (qF C _) (qq C ψ.valid_f ψ.valid_g))
    have s5 := qD C (qB C (qA C hb) (qC C ψ.valid_f ψ.valid_g (qL C)))
      (qg C ψ.valid_f ψ.valid_g hb (qL C))
      (qN C (qA C hb) (qC C ψ.valid_f ψ.valid_g (qL C)) (qA C hb) ψ.valid_g (qF C _) (qs C ψ.valid_f ψ.valid_g))
    have s6 := zn C ψ.valid_f ψ.valid_g hc'
    have hvf := qB C (qA C ha) ψ.valid_f
    have hvg := qB C (qA C hb) ψ.valid_g
    exact qD C (qC C ψ.valid_f ψ.valid_g φ.valid_f) hc.1
      (qD C (qC C ψ.valid_f ψ.valid_g (qE C (qE C haY hbZ) (qA C hc'))) s1
        (qD C (qE C (qC C ψ.valid_f ψ.valid_g (qE C haY hbZ)) (qC C ψ.valid_f ψ.valid_g (qA C hc'))) s2
          (qP C (qC C ψ.valid_f ψ.valid_g (qE C haY hbZ)) (qC C ψ.valid_f ψ.valid_g (qA C hc'))
            (qE C hvf hvg) (qA C hc')
            (qD C (qE C (qC C ψ.valid_f ψ.valid_g haY) (qC C ψ.valid_f ψ.valid_g hbZ)) s3
              (qP C (qC C ψ.valid_f ψ.valid_g haY) (qC C ψ.valid_f ψ.valid_g hbZ) hvf hvg s4 s5))
            s6)))
  have hχg : Poly2.Eq (RFO k) χ.g
      (Poly2.add (RFO k)
        (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) d) ψ.f)
          (Poly2.mul (RFO k) (Poly2.const (RFO k) e) ψ.g))
        (Poly2.const (RFO k) u)) := by
    have hdY := qB C (qA C hd) (qM C)
    have heZ := qB C (qA C he) (qL C)
    have s1 := qT C ψ.valid_f ψ.valid_g φ.valid_g ψ.valid_f ψ.valid_g
      (qE C (qE C hdY heZ) (qA C hu)) (qF C _) (qF C _) hfg
    have s2 := zC C ψ.valid_f ψ.valid_g (qE C hdY heZ) (qA C hu)
    have s3 := zC C ψ.valid_f ψ.valid_g hdY heZ
    have s4 := qD C (qB C (qA C hd) (qC C ψ.valid_f ψ.valid_g (qM C)))
      (qg C ψ.valid_f ψ.valid_g hd (qM C))
      (qN C (qA C hd) (qC C ψ.valid_f ψ.valid_g (qM C)) (qA C hd) ψ.valid_f (qF C _) (qq C ψ.valid_f ψ.valid_g))
    have s5 := qD C (qB C (qA C he) (qC C ψ.valid_f ψ.valid_g (qL C)))
      (qg C ψ.valid_f ψ.valid_g he (qL C))
      (qN C (qA C he) (qC C ψ.valid_f ψ.valid_g (qL C)) (qA C he) ψ.valid_g (qF C _) (qs C ψ.valid_f ψ.valid_g))
    have s6 := zn C ψ.valid_f ψ.valid_g hu
    have hvf := qB C (qA C hd) ψ.valid_f
    have hvg := qB C (qA C he) ψ.valid_g
    exact qD C (qC C ψ.valid_f ψ.valid_g φ.valid_g) hc.2
      (qD C (qC C ψ.valid_f ψ.valid_g (qE C (qE C hdY heZ) (qA C hu))) s1
        (qD C (qE C (qC C ψ.valid_f ψ.valid_g (qE C hdY heZ)) (qC C ψ.valid_f ψ.valid_g (qA C hu))) s2
          (qP C (qC C ψ.valid_f ψ.valid_g (qE C hdY heZ)) (qC C ψ.valid_f ψ.valid_g (qA C hu))
            (qE C hvf hvg) (qA C hu)
            (qD C (qE C (qC C ψ.valid_f ψ.valid_g hdY) (qC C ψ.valid_f ψ.valid_g heZ)) s3
              (qP C (qC C ψ.valid_f ψ.valid_g hdY) (qC C ψ.valid_f ψ.valid_g heZ) hvf hvg s4 s5))
            s6)))
  have htd_af : tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) a) ψ.f) ≤ tdeg ψ.f := by
    have := tdeg_mul_le (qA C ha) ψ.valid_f; rw [zd, Nat.zero_add] at this; exact this
  have htd_bg : tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) b) ψ.g) = tdeg ψ.g :=
    tdeg_const_mul hb hbnz ψ.valid_g
  have htd_sum : tdeg (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) ψ.f)
      (Poly2.mul (RFO k) (Poly2.const (RFO k) b) ψ.g)) = tdeg ψ.g := by
    rw [tdeg_add_eq_right (qB C (qA C ha) ψ.valid_f) (qB C (qA C hb) ψ.valid_g) (by omega)]
    exact htd_bg
  have htd_f : tdeg χ.f = tdeg ψ.g := by
    rw [zD χ.valid_f (qE C (qE C (qB C (qA C ha) ψ.valid_f) (qB C (qA C hb) ψ.valid_g)) (qA C hc')) hχf]
    rw [tdeg_add_eq_left (qE C (qB C (qA C ha) ψ.valid_f) (qB C (qA C hb) ψ.valid_g)) (qA C hc') (by rw [zd, htd_sum]; omega)]
    exact htd_sum
  have htd_g : tdeg χ.g ≤ tdeg ψ.g := by
    rw [zD χ.valid_g (qE C (qE C (qB C (qA C hd) ψ.valid_f) (qB C (qA C he) ψ.valid_g)) (qA C hu)) hχg]
    have hdf := tdeg_mul_le (qA C hd) ψ.valid_f; rw [zd, Nat.zero_add] at hdf
    have heg := tdeg_mul_le (qA C he) ψ.valid_g; rw [zd, Nat.zero_add] at heg
    have hde := tdeg_add_le (qB C (qA C hd) ψ.valid_f) (qB C (qA C he) ψ.valid_g)
    have hdeu := tdeg_add_le (qE C (qB C (qA C hd) ψ.valid_f) (qB C (qA C he) ψ.valid_g)) (qA C hu)
    rw [zd] at hdeu
    omega
  exact ⟨by omega, by omega⟩

private theorem jonq_step_deg {k : Type} [Field k] [DecidableEq k]
    {ψ φ χ : Poly2Aut (RFO k)}
    (hj : Poly2Aut.IsJonq φ) (hnb : ¬ Poly2Aut.IsBorel φ)
    (hc : Poly2Aut.IsComp ψ φ χ)
    (h1 : 1 ≤ tdeg ψ.f) (h2 : tdeg ψ.g ≤ tdeg ψ.f) :
    1 ≤ tdeg χ.f ∧ tdeg χ.f < tdeg χ.g := by
  have C := qH k
  rcases hj with ⟨α, β, γ, P, hα, hβ, hγ, hP, huni, hff, hfg⟩
  have hPt := jonq_not_borel_tdeg_ge_two hα hβ hγ hP huni hff hfg hnb
  have hαnz := rf_isUnit_ne_zero hα
  have hχf : Poly2.Eq (RFO k) χ.f
      (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) α) ψ.f) (Poly2.const (RFO k) β)) := by
    have hαY := qB C (qA C hα.1) (qM C)
    have s1 := qT C ψ.valid_f ψ.valid_g φ.valid_f ψ.valid_f ψ.valid_g (qE C hαY (qA C hβ)) (qF C _) (qF C _) hff
    have s2 := zC C ψ.valid_f ψ.valid_g hαY (qA C hβ)
    have s3 := qD C (qB C (qA C hα.1) (qC C ψ.valid_f ψ.valid_g (qM C)))
      (qg C ψ.valid_f ψ.valid_g hα.1 (qM C))
      (qN C (qA C hα.1) (qC C ψ.valid_f ψ.valid_g (qM C)) (qA C hα.1) ψ.valid_f (qF C _) (qq C ψ.valid_f ψ.valid_g))
    exact qD C (qC C ψ.valid_f ψ.valid_g φ.valid_f) hc.1
      (qD C (qC C ψ.valid_f ψ.valid_g (qE C hαY (qA C hβ))) s1
        (qD C (qE C (qC C ψ.valid_f ψ.valid_g hαY) (qC C ψ.valid_f ψ.valid_g (qA C hβ))) s2
          (qP C (qC C ψ.valid_f ψ.valid_g hαY) (qC C ψ.valid_f ψ.valid_g (qA C hβ))
            (qB C (qA C hα.1) ψ.valid_f) (qA C hβ) s3 (zn C ψ.valid_f ψ.valid_g hβ))))
  have hχg : Poly2.Eq (RFO k) χ.g
      (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) γ) ψ.g) (Poly2.subst (RFO k) ψ.f ψ.g P)) := by
    have hγZ := qB C (qA C hγ.1) (qL C)
    have s1 := qT C ψ.valid_f ψ.valid_g φ.valid_g ψ.valid_f ψ.valid_g (qE C hγZ hP) (qF C _) (qF C _) hfg
    have s2 := zC C ψ.valid_f ψ.valid_g hγZ hP
    have s3 := qD C (qB C (qA C hγ.1) (qC C ψ.valid_f ψ.valid_g (qL C)))
      (qg C ψ.valid_f ψ.valid_g hγ.1 (qL C))
      (qN C (qA C hγ.1) (qC C ψ.valid_f ψ.valid_g (qL C)) (qA C hγ.1) ψ.valid_g (qF C _) (qs C ψ.valid_f ψ.valid_g))
    exact qD C (qC C ψ.valid_f ψ.valid_g φ.valid_g) hc.2
      (qD C (qC C ψ.valid_f ψ.valid_g (qE C hγZ hP)) s1
        (qD C (qE C (qC C ψ.valid_f ψ.valid_g hγZ) (qC C ψ.valid_f ψ.valid_g hP)) s2
          (qP C (qC C ψ.valid_f ψ.valid_g hγZ) (qC C ψ.valid_f ψ.valid_g hP)
            (qB C (qA C hγ.1) ψ.valid_g) (qC C ψ.valid_f ψ.valid_g hP) s3 (qF C _))))
  have htd_f : tdeg χ.f = tdeg ψ.f := by
    rw [zD χ.valid_f (qE C (qB C (qA C hα.1) ψ.valid_f) (qA C hβ)) hχf]
    have hαf := tdeg_const_mul hα.1 hαnz ψ.valid_f
    rw [tdeg_add_eq_left (qB C (qA C hα.1) ψ.valid_f) (qA C hβ) (by rw [zd, hαf]; omega)]
    exact hαf
  have htd_P : tdeg (Poly2.subst (RFO k) ψ.f ψ.g P) = tdeg P * tdeg ψ.f :=
    tdeg_subst_univariate ψ.valid_f ψ.valid_g hP huni h1 (by omega)
  have htd_γg : tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) γ) ψ.g) ≤ tdeg ψ.g := by
    have := tdeg_mul_le (qA C hγ.1) ψ.valid_g; rw [zd, Nat.zero_add] at this; exact this
  have hgt : tdeg ψ.f < tdeg P * tdeg ψ.f := by
    have := Nat.mul_le_mul_right (tdeg ψ.f) hPt; omega
  have htd_g : tdeg χ.g = tdeg P * tdeg ψ.f := by
    rw [zD χ.valid_g (qE C (qB C (qA C hγ.1) ψ.valid_g) (qC C ψ.valid_f ψ.valid_g hP)) hχg]
    rw [tdeg_add_eq_right (qB C (qA C hγ.1) ψ.valid_g) (qC C ψ.valid_f ψ.valid_g hP) (by omega)]
    exact htd_P
  exact ⟨by omega, by omega⟩

private theorem zg {α : Type} :
    ∀ (l : List α), l = [] ∨ ∃ l' x, l = l' ++ [x]
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl⟩
  | a :: b :: rest => by
    rcases zg (b :: rest) with h | ⟨l', x, h⟩
    · cases h
    · exact Or.inr ⟨a :: l', x, by simp [h]⟩

private theorem list_snoc_rec {α : Type} (P : List α → Prop)
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ w, P w := by
  suffices ∀ n w, w.length = n → P w from fun w => this w.length w rfl
  intro n
  induction n with
  | zero => intro w hw; cases w with | nil => exact hnil | cons _ _ => simp at hw
  | succ n ihn =>
    intro w hw
    rcases zg w with rfl | ⟨l, x, rfl⟩
    · simp at hw
    · apply hsnoc l x
      apply ihn l
      simp at hw; omega

private theorem reducedWord_deg_and_nonId {k : Type} [Field k] [DecidableEq k]
    (w : List (Poly2Aut (RFO k))) :
    ∀ (χ : Poly2Aut (RFO k)),
      w ≠ [] → Poly2Aut.IsReducedWord w → Poly2Aut.EvalWord w χ →
      (∀ (l : List (Poly2Aut (RFO k))) (φ : Poly2Aut (RFO k)),
        w = l ++ [φ] → Poly2Aut.IsAffine φ → 1 ≤ tdeg χ.f ∧ tdeg χ.g ≤ tdeg χ.f) ∧
      (∀ (l : List (Poly2Aut (RFO k))) (φ : Poly2Aut (RFO k)),
        w = l ++ [φ] → Poly2Aut.IsJonq φ → 1 ≤ tdeg χ.f ∧ tdeg χ.f < tdeg χ.g) ∧
      ¬ Poly2Aut.IsId χ := by
  have C := qH k
  refine list_snoc_rec (fun w => ∀ (χ : Poly2Aut (RFO k)),
      w ≠ [] → Poly2Aut.IsReducedWord w → Poly2Aut.EvalWord w χ →
      (∀ (l : List (Poly2Aut (RFO k))) (φ : Poly2Aut (RFO k)),
        w = l ++ [φ] → Poly2Aut.IsAffine φ → 1 ≤ tdeg χ.f ∧ tdeg χ.g ≤ tdeg χ.f) ∧
      (∀ (l : List (Poly2Aut (RFO k))) (φ : Poly2Aut (RFO k)),
        w = l ++ [φ] → Poly2Aut.IsJonq φ → 1 ≤ tdeg χ.f ∧ tdeg χ.f < tdeg χ.g) ∧
      ¬ Poly2Aut.IsId χ) ?_ ?_ w
  · intro χ hne; exact absurd rfl hne
  · intro l φ ih χ _ hred hew
    rcases zE l φ hred with ⟨hred_l, hφ_cases, halt⟩
    rcases zg l with rfl | ⟨l', ψ_last, rfl⟩
    ·
      simp only [List.nil_append] at hew
      have hsm : Poly2Aut.sameMap φ χ := hew
      have hf_eq := zD φ.valid_f χ.valid_f hsm.1
      have hg_eq := zD φ.valid_g χ.valid_g hsm.2
      rcases hφ_cases with ⟨ha, hnb⟩ | ⟨hj, hnb⟩
      · rcases ha with ⟨a, b, c, d, e, u, ha', hb, hc', hd, he, hu, hdet, hff, hfg⟩
        have hbnz := aff_not_borel_b_ne_zero ha' hb hc' hd he hu hdet hff hfg hnb
        have hχf01 : RatFunc.Eq (χ.f.coeff (RFO k) 0 1) b := by
          have haY := qB C (qA C ha') (qM C)
          have hbZ := qB C (qA C hb) (qL C)
          have h1 := C.eq_trans (φ.valid_f 0 1) (C.eq_symm (hsm.1 0 1)) (hff 0 1)
          have h2 := qZ C (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.Y (RFO k)))
            (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k)))) (Poly2.const (RFO k) c) 0 1
          have h3 := qZ C (Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.Y (RFO k)))
            (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k))) 0 1
          have h4 := qW C ha' (qM C) 0 1
          rw [qo, if_neg (by omega)] at h4
          have h5 := qW C hb (qL C) 0 1
          rw [zH, if_pos ⟨rfl, rfl⟩] at h5
          have h6 : RatFunc.Eq ((Poly2.const (RFO k) c).coeff (RFO k) 0 1) RatFunc.zero := by
            rw [qY, if_neg (by omega)]; exact C.eq_refl _
          have ha0 : RatFunc.Eq ((Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.Y (RFO k))).coeff (RFO k) 0 1) RatFunc.zero :=
            C.eq_trans (C.valid_mul ha' C.valid_zero) h4 (C.mul_zero _)
          have hbb : RatFunc.Eq ((Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k))).coeff (RFO k) 0 1) b :=
            C.eq_trans (C.valid_mul hb C.valid_one) h5 (C.mul_one _)
          have hsum1 := C.eq_trans (C.valid_add (haY 0 1) (hbZ 0 1)) h3
            (C.eq_trans (C.valid_add C.valid_zero hb) (C.add_congr ha0 hbb) (C.zero_add _))
          exact C.eq_trans (qE C (qE C haY hbZ) (qA C hc') 0 1) h1
            (C.eq_trans (C.valid_add (qE C haY hbZ 0 1) (qA C hc' 0 1)) h2
              (C.eq_trans (C.valid_add hb C.valid_zero) (C.add_congr hsum1 h6) (C.add_zero _)))
        have htf_ge : 1 ≤ tdeg χ.f := by
          have := tdeg_ge_of_ne χ.f (i := 0) (j := 1) (fun h0 => hbnz (C.eq_trans (χ.valid_f 0 1) (C.eq_symm hχf01) h0))
          omega
        have htg_le : tdeg χ.g ≤ 1 := by
          rw [← hg_eq, zD φ.valid_g (qE C (qE C (qB C (qA C hd) (qM C))
            (qB C (qA C he) (qL C))) (qA C hu)) hfg]
          have h1 := tdeg_mul_le (qA C hd) (qM C); rw [zd, tdeg_Y] at h1
          have h2 := tdeg_mul_le (qA C he) (qL C); rw [zd, tdeg_Z] at h2
          have h3 := tdeg_add_le (qB C (qA C hd) (qM C)) (qB C (qA C he) (qL C))
          have h4 := tdeg_add_le (qE C (qB C (qA C hd) (qM C)) (qB C (qA C he) (qL C))) (qA C hu)
          rw [zd] at h4; omega
        have hnId : ¬ Poly2Aut.IsId χ := by
          intro hId
          have h01 := hId.1 0 1
          rw [qo, if_neg (by omega)] at h01
          exact hbnz (C.eq_trans (χ.valid_f 0 1) (C.eq_symm hχf01) h01)
        refine ⟨fun l' φ' _ _ => ?_, fun l' φ' heq hj' => ?_, hnId⟩
        · exact ⟨htf_ge, by omega⟩
        · exfalso
          have hφ' : φ' = φ := by
            have := congrArg List.getLast? heq; simp at this; exact this.symm
          subst hφ'; exact hnb ⟨⟨a, b, c, d, e, u, ha', hb, hc', hd, he, hu, hdet, hff, hfg⟩, hj'⟩
      · rcases hj with ⟨α, β, γ, P, hα, hβ, hγ, hP, huni, hff, hfg⟩
        have hPt := jonq_not_borel_tdeg_ge_two hα hβ hγ hP huni hff hfg hnb
        have hαnz := rf_isUnit_ne_zero hα
        have htf : tdeg χ.f = 1 := by
          rw [← hf_eq, zD φ.valid_f (qE C (qB C (qA C hα.1) (qM C)) (qA C hβ)) hff]
          have h1 := tdeg_const_mul hα.1 hαnz (qM C); rw [tdeg_Y] at h1
          rw [tdeg_add_eq_left (qB C (qA C hα.1) (qM C)) (qA C hβ) (by rw [zd, h1]; omega)]
          exact h1
        have htg : tdeg χ.g = tdeg P := by
          rw [← hg_eq, zD φ.valid_g (qE C (qB C (qA C hγ.1) (qL C)) hP) hfg]
          have h1 := tdeg_mul_le (qA C hγ.1) (qL C); rw [zd, tdeg_Z] at h1
          rw [tdeg_add_eq_right (qB C (qA C hγ.1) (qL C)) hP (by omega)]
        have hnId : ¬ Poly2Aut.IsId χ := by
          intro hId
          have h := zD χ.valid_g (qL C) hId.2
          rw [tdeg_Z, htg] at h; omega
        refine ⟨fun l' φ' he ha' => ?_, fun l' φ' he _ => ?_, hnId⟩
        · exfalso
          have hφ' : φ' = φ := by
            have := congrArg List.getLast? he; simp at this; exact this.symm
          subst hφ'; exact hnb ⟨ha', ⟨α, β, γ, P, hα, hβ, hγ, hP, huni, hff, hfg⟩⟩
        · exact ⟨by omega, by omega⟩
    ·
      rcases evalWord_snoc_inv C (l' ++ [ψ_last]) φ χ hew with ⟨ψ, hew_l, hc⟩
      have hne_l : l' ++ [ψ_last] ≠ [] := by simp
      rcases ih ψ hne_l hred_l hew_l with ⟨ih_aff, ih_jonq, _⟩
      rcases halt l' ψ_last rfl with ⟨hψ_aff, hφ_jonq⟩ | ⟨hψ_jonq, hφ_aff⟩
      · rcases ih_aff l' ψ_last rfl hψ_aff with ⟨h1, h2⟩
        have hnb : ¬ Poly2Aut.IsBorel φ := by
          rcases hφ_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        rcases jonq_step_deg hφ_jonq hnb hc h1 h2 with ⟨hg1, hg2⟩
        have hnId : ¬ Poly2Aut.IsId χ := by
          intro hId
          have h := zD χ.valid_g (qL C) hId.2
          rw [tdeg_Z] at h; omega
        refine ⟨fun l'' φ' he ha' => ?_, fun _ _ _ _ => ⟨hg1, hg2⟩, hnId⟩
        exfalso
        have hφ' : φ' = φ := by
          have := congrArg List.getLast? he; simp at this; exact this.symm
        subst hφ'; exact hnb ⟨ha', hφ_jonq⟩
      · rcases ih_jonq l' ψ_last rfl hψ_jonq with ⟨h1, h2⟩
        have hnb : ¬ Poly2Aut.IsBorel φ := by
          rcases hφ_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        rcases aff_step_deg hφ_aff hnb hc h1 h2 with ⟨hf1, hf2⟩
        have hnId : ¬ Poly2Aut.IsId χ := by
          intro hId
          have h := zD χ.valid_f (qM C) hId.1
          rw [tdeg_Y] at h; omega
        refine ⟨fun _ _ _ _ => ⟨by omega, hf2⟩, fun l'' φ' he hj' => ?_, hnId⟩
        exfalso
        have hφ' : φ' = φ := by
          have := congrArg List.getLast? he; simp at this; exact this.symm
        subst hφ'; exact hnb ⟨hφ_aff, hj'⟩

private theorem part1_amalgamated_injectivity {k : Type} [Field k] [DecidableEq k]
    (w : List (Poly2Aut (RFO k))) (χ : Poly2Aut (RFO k))
    (hne : w ≠ []) (hred : Poly2Aut.IsReducedWord w) (hew : Poly2Aut.EvalWord w χ) :
    ¬ Poly2Aut.IsId χ :=
  (reducedWord_deg_and_nonId w χ hne hred hew).2.2

/-! ## Section 5: Faithful Base Change `Aut_{k[x]} ↪ Aut_{k(x)}` (Part 2) -/

private theorem sameMap_symm_inv {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ : Poly2Aut R} (h : Poly2Aut.sameMap φ ψ) :
    Poly2Aut.sameMap φ.symm ψ.symm := by
  have aux : ∀ (P : Poly2 S), Poly2.Valid R P →
      Poly2.Eq R (Poly2.subst R φ.invF φ.invG (Poly2.subst R ψ.f ψ.g P)) P := fun P hP =>
    qD C (qC C φ.valid_invF φ.valid_invG (qC C φ.valid_f φ.valid_g hP))
      (qT C φ.valid_invF φ.valid_invG (qC C ψ.valid_f ψ.valid_g hP)
        φ.valid_invF φ.valid_invG (qC C φ.valid_f φ.valid_g hP)
        (qF C _) (qF C _)
        (qT C ψ.valid_f ψ.valid_g hP φ.valid_f φ.valid_g hP (qK C h.1) (qK C h.2) (qF C _)))
      (qD C (qC C (qC C φ.valid_invF φ.valid_invG φ.valid_f) (qC C φ.valid_invF φ.valid_invG φ.valid_g) hP)
        (qy C φ.valid_invF φ.valid_invG φ.valid_f φ.valid_g hP)
        (qD C (qC C (qM C) (qL C) hP)
          (qT C (qC C φ.valid_invF φ.valid_invG φ.valid_f) (qC C φ.valid_invF φ.valid_invG φ.valid_g) hP
            (qM C) (qL C) hP φ.left_y φ.left_z (qF C _))
          (p2_subst_id C hP)))
  refine ⟨?_, ?_⟩
  · exact qD C (qC C φ.valid_invF φ.valid_invG (qM C))
      (qK C (qq C φ.valid_invF φ.valid_invG))
      (qD C (qC C φ.valid_invF φ.valid_invG (qC C ψ.valid_f ψ.valid_g ψ.valid_invF))
        (qT C φ.valid_invF φ.valid_invG (qM C) φ.valid_invF φ.valid_invG
          (qC C ψ.valid_f ψ.valid_g ψ.valid_invF) (qF C _) (qF C _) (qK C ψ.right_y))
        (aux ψ.invF ψ.valid_invF))
  · exact qD C (qC C φ.valid_invF φ.valid_invG (qL C))
      (qK C (qs C φ.valid_invF φ.valid_invG))
      (qD C (qC C φ.valid_invF φ.valid_invG (qC C ψ.valid_f ψ.valid_g ψ.valid_invG))
        (qT C φ.valid_invF φ.valid_invG (qL C) φ.valid_invF φ.valid_invG
          (qC C ψ.valid_f ψ.valid_g ψ.valid_invG) (qF C _) (qF C _) (qK C ψ.right_z))
        (aux ψ.invG ψ.valid_invG))

private def qd {k : Type} [Field k] [DecidableEq k]
    (φ : Poly2Aut (P1O k)) : Poly2Aut (RFO k) where
  f := bcPoly φ.f
  g := bcPoly φ.g
  invF := bcPoly φ.invF
  invG := bcPoly φ.invG
  valid_f := qQ φ.f
  valid_g := qQ φ.g
  valid_invF := qQ φ.invF
  valid_invG := qQ φ.invG
  left_y :=
    qD (qH k) (qQ _) (qK (qH k) (bc_subst φ.invF φ.invG φ.f))
      (qD (qH k) (qQ _) (zS.mpr φ.left_y) bc_Y)
  left_z :=
    qD (qH k) (qQ _) (qK (qH k) (bc_subst φ.invF φ.invG φ.g))
      (qD (qH k) (qQ _) (zS.mpr φ.left_z) bc_Z)
  right_y :=
    qD (qH k) (qQ _) (qK (qH k) (bc_subst φ.f φ.g φ.invF))
      (qD (qH k) (qQ _) (zS.mpr φ.right_y) bc_Y)
  right_z :=
    qD (qH k) (qQ _) (qK (qH k) (bc_subst φ.f φ.g φ.invG))
      (qD (qH k) (qQ _) (zS.mpr φ.right_z) bc_Z)

private theorem qX {k : Type} [Field k] [DecidableEq k]
    (φ : Poly2Aut (P1O k)) : Poly2Aut.IsBaseChange φ (qd φ) :=
  ⟨qF (qH k) _, qF (qH k) _⟩

private theorem isBaseChange_inj {k : Type} [Field k] [DecidableEq k]
    {φ₁ φ₂ : Poly2Aut (P1O k)} {ψ₁ ψ₂ : Poly2Aut (RFO k)}
    (h1 : Poly2Aut.IsBaseChange φ₁ ψ₁) (h2 : Poly2Aut.IsBaseChange φ₂ ψ₂)
    (hs : Poly2Aut.sameMap ψ₁ ψ₂) : Poly2Aut.sameMap φ₁ φ₂ := by
  have C := qH k
  exact ⟨zS.mp (qD C ψ₁.valid_f (qK C h1.1) (qD C ψ₂.valid_f hs.1 h2.1)),
         zS.mp (qD C ψ₁.valid_g (qK C h1.2) (qD C ψ₂.valid_g hs.2 h2.2))⟩

private theorem isBaseChange_comp {k : Type} [Field k] [DecidableEq k]
    {φ₁ φ₂ χ₁ : Poly2Aut (P1O k)} {ψ₁ ψ₂ χ₂ : Poly2Aut (RFO k)}
    (h1 : Poly2Aut.IsBaseChange φ₁ ψ₁) (h2 : Poly2Aut.IsBaseChange φ₂ ψ₂)
    (h3 : Poly2Aut.IsBaseChange χ₁ χ₂) (hc : Poly2Aut.IsComp φ₁ φ₂ χ₁) :
    Poly2Aut.IsComp ψ₁ ψ₂ χ₂ := by
  have C := qH k
  refine ⟨?_, ?_⟩
  · exact qD C (qQ χ₁.f) h3.1
      (qD C (qQ _) (zS.mpr hc.1)
        (qD C (qC C (qQ φ₁.f) (qQ φ₁.g) (qQ φ₂.f)) (bc_subst φ₁.f φ₁.g φ₂.f)
          (qT C (qQ φ₁.f) (qQ φ₁.g) (qQ φ₂.f) ψ₁.valid_f ψ₁.valid_g ψ₂.valid_f
            (qK C h1.1) (qK C h1.2) (qK C h2.1))))
  · exact qD C (qQ χ₁.g) h3.2
      (qD C (qQ _) (zS.mpr hc.2)
        (qD C (qC C (qQ φ₁.f) (qQ φ₁.g) (qQ φ₂.g)) (bc_subst φ₁.f φ₁.g φ₂.g)
          (qT C (qQ φ₁.f) (qQ φ₁.g) (qQ φ₂.g) ψ₁.valid_f ψ₁.valid_g ψ₂.valid_g
            (qK C h1.1) (qK C h1.2) (qK C h2.2))))

private theorem isAffine_sameMap {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ : Poly2Aut R} (hs : Poly2Aut.sameMap φ ψ) (ha : Poly2Aut.IsAffine φ) :
    Poly2Aut.IsAffine ψ := by
  rcases ha with ⟨a, b, c, d, e, u, ha, hb, hc, hd, he, hu, hdet, hff, hfg⟩
  exact ⟨a, b, c, d, e, u, ha, hb, hc, hd, he, hu, hdet,
    qD C φ.valid_f (qK C hs.1) hff,
    qD C φ.valid_g (qK C hs.2) hfg⟩

private theorem isJonq_sameMap {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ : Poly2Aut R} (hs : Poly2Aut.sameMap φ ψ) (hj : Poly2Aut.IsJonq φ) :
    Poly2Aut.IsJonq ψ := by
  rcases hj with ⟨α, β, γ, P, hα, hβ, hγ, hP, huni, hff, hfg⟩
  exact ⟨α, β, γ, P, hα, hβ, hγ, hP, huni,
    qD C φ.valid_f (qK C hs.1) hff,
    qD C φ.valid_g (qK C hs.2) hfg⟩

private theorem isBorel_sameMap {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ : Poly2Aut R} (hs : Poly2Aut.sameMap φ ψ) (hb : Poly2Aut.IsBorel φ) :
    Poly2Aut.IsBorel ψ :=
  ⟨isAffine_sameMap C hs hb.1, isJonq_sameMap C hs hb.2⟩

private theorem isUnit_ofPoly {k : Type} [Field k] [DecidableEq k] {a : Poly1 k}
    (hu : Poly2Aut.IsUnit (P1O k) a) :
    Poly2Aut.IsUnit (RFO k) (RatFunc.ofPoly a) := by
  have C := qH k
  rcases hu with ⟨_, b, _, hab, hba⟩
  refine ⟨qJ a, RatFunc.ofPoly b, qJ b, ?_, ?_⟩
  · exact C.eq_trans (qJ _) (C.eq_symm (rf_ofPoly_mul a b)) (zO.mpr hab)
  · exact C.eq_trans (qJ _) (C.eq_symm (rf_ofPoly_mul b a)) (zO.mpr hba)

private theorem zY {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} {ψ : Poly2Aut (RFO k)}
    (hbc : Poly2Aut.IsBaseChange φ ψ) (ha : Poly2Aut.IsAffine φ) :
    Poly2Aut.IsAffine ψ := by
  have C := qH k
  rcases ha with ⟨a, b, c, d, e, u, _, _, _, _, _, _, hdet, hff, hfg⟩
  have hdetK : Poly2Aut.IsUnit (RFO k) (RatFunc.add (RatFunc.mul (RatFunc.ofPoly a) (RatFunc.ofPoly e))
      (RatFunc.neg (RatFunc.mul (RatFunc.ofPoly b) (RatFunc.ofPoly d)))) := by
    have hdet' := isUnit_ofPoly hdet
    have heq : RatFunc.Eq (RatFunc.ofPoly (Poly1.add (Poly1.mul a e) (Poly1.neg (Poly1.mul b d))))
        (RatFunc.add (RatFunc.mul (RatFunc.ofPoly a) (RatFunc.ofPoly e)) (RatFunc.neg (RatFunc.mul (RatFunc.ofPoly b) (RatFunc.ofPoly d)))) :=
      C.eq_trans (C.valid_add (qJ _) (qJ _)) (rf_ofPoly_add _ _)
        (C.add_congr (rf_ofPoly_mul a e) (C.eq_trans (C.valid_neg (qJ _)) (rf_ofPoly_neg _) (C.neg_congr (rf_ofPoly_mul b d))))
    rcases hdet' with ⟨hv0, inv0, hinv0, hmul1, hmul2⟩
    refine ⟨C.valid_add (C.valid_mul (qJ _) (qJ _)) (C.valid_neg (C.valid_mul (qJ _) (qJ _))),
      inv0, hinv0, ?_, ?_⟩
    · exact C.eq_trans (C.valid_mul hv0 hinv0) (C.mul_congr (C.eq_symm heq) (C.eq_refl _)) hmul1
    · exact C.eq_trans (C.valid_mul hinv0 hv0) (C.mul_congr (C.eq_refl _) (C.eq_symm heq)) hmul2
  have lin_bc : ∀ (x y z : Poly1 k),
      Poly2.Eq (RFO k)
        (bcPoly (Poly2.add (P1O k)
          (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) x) (Poly2.Y (P1O k)))
            (Poly2.mul (P1O k) (Poly2.const (P1O k) y) (Poly2.Z (P1O k))))
          (Poly2.const (P1O k) z)))
        (Poly2.add (RFO k)
          (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.ofPoly x)) (Poly2.Y (RFO k)))
            (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.ofPoly y)) (Poly2.Z (RFO k))))
          (Poly2.const (RFO k) (RatFunc.ofPoly z))) := by
    intro x y z
    have hmx := qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qA C (qJ x)) (qM C) (bc_const x) bc_Y)
    have hmy := qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qA C (qJ y)) (qL C) (bc_const y) bc_Z)
    have hsum := qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _) (qB C (qA C (qJ x)) (qM C))
        (qB C (qA C (qJ y)) (qL C)) hmx hmy)
    exact qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _)
        (qE C (qB C (qA C (qJ x)) (qM C))
          (qB C (qA C (qJ y)) (qL C)))
        (qA C (qJ z)) hsum (bc_const z))
  exact ⟨RatFunc.ofPoly a, RatFunc.ofPoly b, RatFunc.ofPoly c, RatFunc.ofPoly d, RatFunc.ofPoly e, RatFunc.ofPoly u,
    qJ _, qJ _, qJ _, qJ _, qJ _, qJ _,
    hdetK,
    qD C (qQ φ.f) hbc.1 (qD C (qQ _) (zS.mpr hff) (lin_bc a b c)),
    qD C (qQ φ.g) hbc.2 (qD C (qQ _) (zS.mpr hfg) (lin_bc d e u))⟩

private theorem isBaseChange_jonq {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} {ψ : Poly2Aut (RFO k)}
    (hbc : Poly2Aut.IsBaseChange φ ψ) (hj : Poly2Aut.IsJonq φ) :
    Poly2Aut.IsJonq ψ := by
  have C := qH k
  rcases hj with ⟨α, β, γ, P, hα, _, hγ, _, huni, hff, hfg⟩
  refine ⟨RatFunc.ofPoly α, RatFunc.ofPoly β, RatFunc.ofPoly γ, bcPoly P,
    isUnit_ofPoly hα, qJ β, isUnit_ofPoly hγ, qQ P, ?_, ?_, ?_⟩
  · intro i j hj'; rw [zj]; exact zO.mpr (huni i j hj')
  · have h1 := qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qA C (qJ α)) (qM C) (bc_const α) bc_Y)
    have h2 := qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _) (qB C (qA C (qJ α)) (qM C))
        (qA C (qJ β)) h1 (bc_const β))
    exact qD C (qQ φ.f) hbc.1 (qD C (qQ _) (zS.mpr hff) h2)
  · have h1 := qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
      (qN C (qQ _) (qQ _) (qA C (qJ γ)) (qL C) (bc_const γ) bc_Z)
    have h2 := qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _) (qB C (qA C (qJ γ)) (qL C))
        (qQ P) h1 (qF C _))
    exact qD C (qQ φ.g) hbc.2 (qD C (qQ _) (zS.mpr hfg) h2)

private theorem zU {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} {ψ : Poly2Aut (RFO k)}
    (hbc : Poly2Aut.IsBaseChange φ ψ) (hb : Poly2Aut.IsBorel ψ) :
    Poly2Aut.IsBorel φ := by
  have CK := qH k
  have CR := zs k
  rcases hb with ⟨⟨aK, bK, cK, dK, eK, uK, haK, hbK, hcK, hdK, heK, huK, _, haffF, haffG⟩,
                  ⟨αK, βK, γK, PK, hαK, hβK, hγK, hPK, _, hjonqF, _⟩⟩
  have hf_van : ∀ i j, ¬ (i = 1 ∧ j = 0) → ¬ (i = 0 ∧ j = 0) →
      Poly1.Eq (φ.f.coeff (P1O k) i j) Poly1.zero := by
    intro i j h10 h00
    apply zO.mp
    rw [← zj]
    have h1 := CK.eq_trans (ψ.valid_f i j) (CK.eq_symm (hbc.1 i j)) (hjonqF i j)
    have hαY := qB CK (qA CK hαK.1) (qM CK)
    have h2 := qZ CK (Poly2.mul (RFO k) (Poly2.const (RFO k) αK) (Poly2.Y (RFO k)))
      (Poly2.const (RFO k) βK) i j
    have h3 := qW CK hαK.1 (qM CK) i j
    rw [qo, if_neg h10] at h3
    have h4 : RatFunc.Eq ((Poly2.const (RFO k) βK).coeff (RFO k) i j) RatFunc.zero := by
      rw [qY, if_neg h00]; exact CK.eq_refl _
    exact CK.eq_trans (qE CK hαY (qA CK hβK) i j) h1
      (CK.eq_trans (CK.valid_add (hαY i j) (qA CK hβK i j)) h2
        (CK.eq_trans (CK.valid_add CK.valid_zero CK.valid_zero)
          (CK.add_congr (CK.eq_trans (CK.valid_mul hαK.1 CK.valid_zero) h3 (CK.mul_zero _)) h4) (CK.add_zero _)))
  have hg_van : ∀ i j, ¬ (i = 1 ∧ j = 0) → ¬ (i = 0 ∧ j = 1) → ¬ (i = 0 ∧ j = 0) →
      Poly1.Eq (φ.g.coeff (P1O k) i j) Poly1.zero := by
    intro i j h10 h01 h00
    apply zO.mp
    rw [← zj]
    have h1 := CK.eq_trans (ψ.valid_g i j) (CK.eq_symm (hbc.2 i j)) (haffG i j)
    have hdY := qB CK (qA CK hdK) (qM CK)
    have heZ := qB CK (qA CK heK) (qL CK)
    have h2 := qZ CK (Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) dK) (Poly2.Y (RFO k)))
      (Poly2.mul (RFO k) (Poly2.const (RFO k) eK) (Poly2.Z (RFO k)))) (Poly2.const (RFO k) uK) i j
    have h3 := qZ CK (Poly2.mul (RFO k) (Poly2.const (RFO k) dK) (Poly2.Y (RFO k)))
      (Poly2.mul (RFO k) (Poly2.const (RFO k) eK) (Poly2.Z (RFO k))) i j
    have h4 := qW CK hdK (qM CK) i j
    rw [qo, if_neg h10] at h4
    have h5 := qW CK heK (qL CK) i j
    rw [zH, if_neg h01] at h5
    have h6 : RatFunc.Eq ((Poly2.const (RFO k) uK).coeff (RFO k) i j) RatFunc.zero := by
      rw [qY, if_neg h00]; exact CK.eq_refl _
    have hsum := CK.eq_trans (CK.valid_add (hdY i j) (heZ i j)) h3
      (CK.eq_trans (CK.valid_add CK.valid_zero CK.valid_zero)
        (CK.add_congr (CK.eq_trans (CK.valid_mul hdK CK.valid_zero) h4 (CK.mul_zero _))
          (CK.eq_trans (CK.valid_mul heK CK.valid_zero) h5 (CK.mul_zero _))) (CK.add_zero _))
    exact CK.eq_trans (qE CK (qE CK hdY heZ) (qA CK huK) i j) h1
      (CK.eq_trans (CK.valid_add (qE CK hdY heZ i j) (qA CK huK i j)) h2
        (CK.eq_trans (CK.valid_add CK.valid_zero CK.valid_zero) (CK.add_congr hsum h6) (CK.add_zero _)))
  let a := φ.f.coeff (P1O k) 1 0
  let c := φ.f.coeff (P1O k) 0 0
  let d := φ.g.coeff (P1O k) 1 0
  let e := φ.g.coeff (P1O k) 0 1
  let u := φ.g.coeff (P1O k) 0 0
  have hfeq : Poly2.Eq (P1O k) φ.f
      (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) a) (Poly2.Y (P1O k)))
        (Poly2.const (P1O k) c)) := by
    intro i j
    apply CR.eq_trans trivial _ (CR.eq_symm (qZ CR _ _ i j))
    have hY := qW CR (c := a) trivial (qM CR) i j
    by_cases h10 : i = 1 ∧ j = 0
    · rcases h10 with ⟨rfl, rfl⟩
      rw [qo, if_pos ⟨rfl, rfl⟩] at hY
      rw [qY, if_neg (by omega)]
      exact CR.eq_symm (CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_one _)) (CR.eq_refl _)) (CR.add_zero _))
    · by_cases h00 : i = 0 ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩
        rw [qo, if_neg (by omega)] at hY
        rw [qY, if_pos ⟨rfl, rfl⟩]
        exact CR.eq_symm (CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_zero _)) (CR.eq_refl _)) (CR.zero_add _))
      · rw [qo, if_neg h10] at hY
        rw [qY, if_neg h00]
        exact CR.eq_trans trivial (hf_van i j h10 h00)
          (CR.eq_symm (CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_zero _)) (CR.eq_refl _)) (CR.add_zero _)))
  have hgeq : Poly2.Eq (P1O k) φ.g
      (Poly2.add (P1O k)
        (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) d) (Poly2.Y (P1O k)))
          (Poly2.mul (P1O k) (Poly2.const (P1O k) e) (Poly2.Z (P1O k))))
        (Poly2.const (P1O k) u)) := by
    intro i j
    apply CR.eq_trans trivial _ (CR.eq_symm (qZ CR _ _ i j))
    apply CR.eq_trans trivial _ (CR.add_congr (CR.eq_symm (qZ CR _ _ i j)) (CR.eq_refl _))
    have hY := qW CR (c := d) trivial (qM CR) i j
    have hZ := qW CR (c := e) trivial (qL CR) i j
    by_cases h10 : i = 1 ∧ j = 0
    · rcases h10 with ⟨rfl, rfl⟩
      rw [qo, if_pos ⟨rfl, rfl⟩] at hY
      rw [zH, if_neg (by omega)] at hZ
      rw [qY, if_neg (by omega)]
      have s1 := CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_one _)) (CR.eq_trans trivial hZ (CR.mul_zero _))) (CR.add_zero _)
      exact CR.eq_symm (CR.eq_trans trivial (CR.add_congr s1 (CR.eq_refl _)) (CR.add_zero _))
    · by_cases h01 : i = 0 ∧ j = 1
      · rcases h01 with ⟨rfl, rfl⟩
        rw [qo, if_neg (by omega)] at hY
        rw [zH, if_pos ⟨rfl, rfl⟩] at hZ
        rw [qY, if_neg (by omega)]
        have s1 := CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_zero _)) (CR.eq_trans trivial hZ (CR.mul_one _))) (CR.zero_add _)
        exact CR.eq_symm (CR.eq_trans trivial (CR.add_congr s1 (CR.eq_refl _)) (CR.add_zero _))
      · by_cases h00 : i = 0 ∧ j = 0
        · rcases h00 with ⟨rfl, rfl⟩
          rw [qo, if_neg (by omega)] at hY
          rw [zH, if_neg (by omega)] at hZ
          rw [qY, if_pos ⟨rfl, rfl⟩]
          have s1 := CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_zero _)) (CR.eq_trans trivial hZ (CR.mul_zero _))) (CR.add_zero _)
          exact CR.eq_symm (CR.eq_trans trivial (CR.add_congr s1 (CR.eq_refl _)) (CR.zero_add _))
        · rw [qo, if_neg h10] at hY
          rw [zH, if_neg h01] at hZ
          rw [qY, if_neg h00]
          have s1 := CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial hY (CR.mul_zero _)) (CR.eq_trans trivial hZ (CR.mul_zero _))) (CR.add_zero _)
          exact CR.eq_trans trivial (hg_van i j h10 h01 h00)
            (CR.eq_symm (CR.eq_trans trivial (CR.add_congr s1 (CR.eq_refl _)) (CR.add_zero _)))
  have hsubF : Poly2.Eq (P1O k)
      (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) a) φ.invF) (Poly2.const (P1O k) c))
      (Poly2.Y (P1O k)) := by
    have s1 := qT CR φ.valid_invF φ.valid_invG φ.valid_f φ.valid_invF φ.valid_invG
      (qE CR (qB CR (qA CR trivial) (qM CR)) (qA CR trivial))
      (qF CR _) (qF CR _) hfeq
    have s2 := zC CR φ.valid_invF φ.valid_invG (qB CR (qA CR (c := a) trivial) (qM CR)) (qA CR (c := c) trivial)
    have s3 := qD CR (qB CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qM CR)))
      (qg CR φ.valid_invF φ.valid_invG (c := a) trivial (qM CR))
      (qN CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qM CR))
        (qA CR trivial) φ.valid_invF (qF CR _) (qq CR φ.valid_invF φ.valid_invG))
    have s4 := qD CR (qC CR φ.valid_invF φ.valid_invG (qE CR (qB CR (qA CR trivial) (qM CR)) (qA CR trivial))) s1
      (qD CR (qE CR (qC CR φ.valid_invF φ.valid_invG (qB CR (qA CR trivial) (qM CR)))
        (qC CR φ.valid_invF φ.valid_invG (qA CR trivial))) s2
        (qP CR (qC CR φ.valid_invF φ.valid_invG (qB CR (qA CR trivial) (qM CR)))
          (qC CR φ.valid_invF φ.valid_invG (qA CR trivial))
          (qB CR (qA CR trivial) φ.valid_invF) (qA CR trivial) s3 (zn CR φ.valid_invF φ.valid_invG trivial)))
    exact qD CR (qC CR φ.valid_invF φ.valid_invG φ.valid_f) (qK CR s4) φ.left_y
  have ha_unit : Poly2Aut.IsUnit (P1O k) a := by
    have h10 := hsubF 1 0
    rw [qo, if_pos ⟨rfl, rfl⟩] at h10
    have hadd := qZ CR (Poly2.mul (P1O k) (Poly2.const (P1O k) a) φ.invF) (Poly2.const (P1O k) c) 1 0
    have hmul := qW CR (c := a) trivial φ.valid_invF 1 0
    have hc0 : (Poly2.const (P1O k) c).coeff (P1O k) 1 0 = Poly1.zero := by rw [qY, if_neg (by omega)]; rfl
    rw [hc0] at hadd
    have hab : Poly1.Eq (Poly1.mul a (φ.invF.coeff (P1O k) 1 0)) Poly1.one :=
      qR (qb (p1_add_zero _))
        (qR (zP (qb hmul) (ql _))
          (qR (qb hadd) h10))
    exact ⟨trivial, φ.invF.coeff (P1O k) 1 0, trivial, hab, qR (qt _ _) hab⟩
  have hinvF01 : Poly1.Eq (φ.invF.coeff (P1O k) 0 1) Poly1.zero := by
    have h01 := hsubF 0 1
    rw [qo, if_neg (by omega)] at h01
    have hadd := qZ CR (Poly2.mul (P1O k) (Poly2.const (P1O k) a) φ.invF) (Poly2.const (P1O k) c) 0 1
    have hmul := qW CR (c := a) trivial φ.valid_invF 0 1
    have hc0 : (Poly2.const (P1O k) c).coeff (P1O k) 0 1 = Poly1.zero := by rw [qY, if_neg (by omega)]; rfl
    rw [hc0] at hadd
    have ha0 : Poly1.Eq (Poly1.mul a (φ.invF.coeff (P1O k) 0 1)) Poly1.zero :=
      qR (qb (p1_add_zero _))
        (qR (zP (qb hmul) (ql _))
          (qR (qb hadd) h01))
    rcases ha_unit with ⟨_, ainv, _, _, hba⟩
    exact qR (qb (p1_one_mul _))
      (qR (qa (qb hba) (ql _))
        (qR (qk ainv a _)
          (qR (qa (ql _) ha0) (p1_mul_zero ainv))))
  have hsubG : Poly2.Eq (P1O k)
      (Poly2.add (P1O k)
        (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) d) φ.invF)
          (Poly2.mul (P1O k) (Poly2.const (P1O k) e) φ.invG))
        (Poly2.const (P1O k) u))
      (Poly2.Z (P1O k)) := by
    have hdY := qB CR (qA CR (c := d) trivial) (qM CR)
    have heZ := qB CR (qA CR (c := e) trivial) (qL CR)
    have s1 := qT CR φ.valid_invF φ.valid_invG φ.valid_g φ.valid_invF φ.valid_invG
      (qE CR (qE CR hdY heZ) (qA CR trivial)) (qF CR _) (qF CR _) hgeq
    have s2 := zC CR φ.valid_invF φ.valid_invG (qE CR hdY heZ) (qA CR (c := u) trivial)
    have s3 := zC CR φ.valid_invF φ.valid_invG hdY heZ
    have s4 := qD CR (qB CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qM CR)))
      (qg CR φ.valid_invF φ.valid_invG (c := d) trivial (qM CR))
      (qN CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qM CR))
        (qA CR trivial) φ.valid_invF (qF CR _) (qq CR φ.valid_invF φ.valid_invG))
    have s5 := qD CR (qB CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qL CR)))
      (qg CR φ.valid_invF φ.valid_invG (c := e) trivial (qL CR))
      (qN CR (qA CR trivial) (qC CR φ.valid_invF φ.valid_invG (qL CR))
        (qA CR trivial) φ.valid_invG (qF CR _) (qs CR φ.valid_invF φ.valid_invG))
    have s6 := qD CR (qC CR φ.valid_invF φ.valid_invG (qE CR (qE CR hdY heZ) (qA CR trivial))) s1
      (qD CR (qE CR (qC CR φ.valid_invF φ.valid_invG (qE CR hdY heZ))
        (qC CR φ.valid_invF φ.valid_invG (qA CR trivial))) s2
        (qP CR (qC CR φ.valid_invF φ.valid_invG (qE CR hdY heZ))
          (qC CR φ.valid_invF φ.valid_invG (qA CR trivial))
          (qE CR (qB CR (qA CR trivial) φ.valid_invF) (qB CR (qA CR trivial) φ.valid_invG))
          (qA CR trivial)
          (qD CR (qE CR (qC CR φ.valid_invF φ.valid_invG hdY) (qC CR φ.valid_invF φ.valid_invG heZ)) s3
            (qP CR (qC CR φ.valid_invF φ.valid_invG hdY) (qC CR φ.valid_invF φ.valid_invG heZ)
              (qB CR (qA CR trivial) φ.valid_invF) (qB CR (qA CR trivial) φ.valid_invG) s4 s5))
          (zn CR φ.valid_invF φ.valid_invG trivial)))
    exact qD CR (qC CR φ.valid_invF φ.valid_invG φ.valid_g) (qK CR s6) φ.left_z
  have he_unit : Poly2Aut.IsUnit (P1O k) e := by
    have h01 := hsubG 0 1
    rw [zH, if_pos ⟨rfl, rfl⟩] at h01
    have hadd1 := qZ CR (Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) d) φ.invF)
      (Poly2.mul (P1O k) (Poly2.const (P1O k) e) φ.invG)) (Poly2.const (P1O k) u) 0 1
    have hadd2 := qZ CR (Poly2.mul (P1O k) (Poly2.const (P1O k) d) φ.invF)
      (Poly2.mul (P1O k) (Poly2.const (P1O k) e) φ.invG) 0 1
    have hmd := qW CR (c := d) trivial φ.valid_invF 0 1
    have hme := qW CR (c := e) trivial φ.valid_invG 0 1
    have hu0 : (Poly2.const (P1O k) u).coeff (P1O k) 0 1 = Poly1.zero := by rw [qY, if_neg (by omega)]; rfl
    rw [hu0] at hadd1
    have hd0 : Poly1.Eq ((Poly2.mul (P1O k) (Poly2.const (P1O k) d) φ.invF).coeff (P1O k) 0 1) Poly1.zero :=
      qR hmd (qR (qa (ql _) hinvF01) (p1_mul_zero d))
    have heb : Poly1.Eq (Poly1.mul e (φ.invG.coeff (P1O k) 0 1)) Poly1.one :=
      qR (qb (p1_zero_add _))
        (qR (zP (qb hd0) (qb hme))
          (qR (qb hadd2)
            (qR (qb (p1_add_zero _))
              (qR (qb hadd1) h01))))
    exact ⟨trivial, φ.invG.coeff (P1O k) 0 1, trivial, heb, qR (qt _ _) heb⟩
  refine ⟨?_, ?_⟩
  · rcases ha_unit with ⟨_, ainv, _, ha1, ha2⟩
    rcases he_unit with ⟨_, einv, _, he1, he2⟩
    have hdet : Poly2Aut.IsUnit (P1O k) (Poly1.add (Poly1.mul a e) (Poly1.neg (Poly1.mul Poly1.zero d))) := by
      have hde : Poly1.Eq (Poly1.add (Poly1.mul a e) (Poly1.neg (Poly1.mul Poly1.zero d))) (Poly1.mul a e) :=
        qR (zP (ql _) (qR (p1_neg_congr (zX d)) (zm CR))) (p1_add_zero _)
      have hprod : Poly1.Eq (Poly1.mul (Poly1.mul a e) (Poly1.mul einv ainv)) Poly1.one :=
        qR (qk a e _)
          (qR (qa (ql _) (qR (qb (qk e einv ainv))
            (qR (qa he1 (ql _)) (p1_one_mul ainv)))) ha1)
      have h1 := qR (qa hde (ql _)) hprod
      exact ⟨trivial, Poly1.mul einv ainv, trivial, h1, qR (qt _ _) h1⟩
    have h0Z : Poly2.Eq (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) Poly1.zero) (Poly2.Z (P1O k))) (Poly2.zero (P1O k)) :=
      qD CR (qB CR (qI CR) (qL CR))
        (qN CR (qA CR trivial) (qL CR) (qI CR) (qL CR) (qp CR) (qF CR _))
        (zI CR (qL CR))
    have haY := qB CR (qA CR (c := a) trivial) (qM CR)
    refine ⟨a, Poly1.zero, c, d, e, u, trivial, trivial, trivial, trivial, trivial, trivial, hdet, ?_, hgeq⟩
    exact qD CR (qE CR haY (qA CR trivial)) hfeq
      (qP CR haY (qA CR trivial) (qE CR haY (qB CR (qA CR trivial) (qL CR))) (qA CR trivial)
        (qK CR (qD CR (qE CR haY (qI CR))
          (qP CR haY (qB CR (qA CR trivial) (qL CR)) haY (qI CR) (qF CR _) h0Z)
          (qr CR haY)))
        (qF CR _))
  · let P := Poly2.add (P1O k) (Poly2.mul (P1O k) (Poly2.const (P1O k) d) (Poly2.Y (P1O k))) (Poly2.const (P1O k) u)
    refine ⟨a, c, e, P, ha_unit, trivial, he_unit, qE CR (qB CR (qA CR trivial) (qM CR)) (qA CR trivial), ?_, hfeq, ?_⟩
    · intro i j hj
      apply CR.eq_trans trivial (qZ CR _ _ i j)
      have h1 := qW CR (c := d) trivial (qM CR) i j
      rw [qo, if_neg (by omega)] at h1
      have h2 : (Poly2.const (P1O k) u).coeff (P1O k) i j = Poly1.zero := by rw [qY, if_neg (by omega)]; rfl
      rw [h2]
      exact CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial h1 (CR.mul_zero _)) (CR.eq_refl _)) (CR.add_zero _)
    · have hdY := qB CR (qA CR (c := d) trivial) (qM CR)
      have heZ := qB CR (qA CR (c := e) trivial) (qL CR)
      have hcu := qA CR (c := u) trivial
      exact qD CR (qE CR (qE CR hdY heZ) hcu) hgeq
        (qD CR (qE CR (qE CR heZ hdY) hcu)
          (qP CR (qE CR hdY heZ) hcu (qE CR heZ hdY) hcu (p2_add_comm CR hdY heZ) (qF CR _))
          (qz CR heZ hdY hcu))

private theorem isBaseChange_tame {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} (ht : Poly2Aut.IsTame φ) :
    ∀ {ψ : Poly2Aut (RFO k)}, Poly2Aut.IsBaseChange φ ψ → Poly2Aut.IsTame ψ := by
  induction ht with
  | of_affine ha => intro ψ hbc; exact .of_affine (zY hbc ha)
  | of_jonq hj => intro ψ hbc; exact .of_jonq (isBaseChange_jonq hbc hj)
  | comp _ _ hc ih1 ih2 =>
    intro ψ hbc
    exact .comp (ih1 (qX _)) (ih2 (qX _))
      (isBaseChange_comp (qX _) (qX _) hbc hc)

private theorem part2_faithful_base_change {k : Type} [Field k] [DecidableEq k] :
    (∀ φ : Poly2Aut (P1O k),
      ∃ ψ : Poly2Aut (RFO k), Poly2Aut.IsBaseChange φ ψ) ∧
    (∀ (φ₁ φ₂ : Poly2Aut (P1O k)) (ψ₁ ψ₂ : Poly2Aut (RFO k)),
      Poly2Aut.IsBaseChange φ₁ ψ₁ → Poly2Aut.IsBaseChange φ₂ ψ₂ →
      Poly2Aut.sameMap ψ₁ ψ₂ → Poly2Aut.sameMap φ₁ φ₂) ∧
    (∀ (φ : Poly2Aut (P1O k)) (ψ : Poly2Aut (RFO k)),
      Poly2Aut.IsBaseChange φ ψ →
      (Poly2Aut.IsAffine φ → Poly2Aut.IsAffine ψ) ∧
      (Poly2Aut.IsJonq φ → Poly2Aut.IsJonq ψ) ∧
      (Poly2Aut.IsBorel φ ↔ Poly2Aut.IsBorel ψ) ∧
      (Poly2Aut.IsTame φ → Poly2Aut.IsTame ψ)) :=
  ⟨fun φ => ⟨qd φ, qX φ⟩,
   fun _ _ _ _ h1 h2 hs => isBaseChange_inj h1 h2 hs,
   fun _ _ hbc =>
     ⟨zY hbc,
      isBaseChange_jonq hbc,
      ⟨fun hb => ⟨zY hbc hb.1, isBaseChange_jonq hbc hb.2⟩, zU hbc⟩,
      fun ht => isBaseChange_tame ht hbc⟩⟩

/-! ## Section 6: Group Closure, Tame Reduction over `k[x]`, and Rightmost-Jonq Uniqueness over `k(x)` -/

private theorem isUnit_mul {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : Poly2Aut.IsUnit R a) (hb : Poly2Aut.IsUnit R b) :
    Poly2Aut.IsUnit R (R.mul a b) := by
  rcases ha with ⟨hav, ainv, hainv, ha1, ha2⟩
  rcases hb with ⟨hbv, binv, hbinv, hb1, hb2⟩
  refine ⟨C.valid_mul hav hbv, R.mul binv ainv, C.valid_mul hbinv hainv, ?_, ?_⟩
  · have h1 := C.mul_assoc a b (R.mul binv ainv)
    have h2 := C.mul_congr (C.eq_refl a) (C.eq_trans (C.valid_mul (C.valid_mul hbv hbinv) hainv)
      (C.eq_symm (C.mul_assoc b binv ainv))
      (C.eq_trans (C.valid_mul C.valid_one hainv) (C.mul_congr hb1 (C.eq_refl ainv)) (C.one_mul ainv)))
    exact C.eq_trans (C.valid_mul hav (C.valid_mul hbv (C.valid_mul hbinv hainv))) h1
      (C.eq_trans (C.valid_mul hav hainv) h2 ha1)
  · have h1 := C.mul_assoc binv ainv (R.mul a b)
    have h2 := C.mul_congr (C.eq_refl binv) (C.eq_trans (C.valid_mul (C.valid_mul hainv hav) hbv)
      (C.eq_symm (C.mul_assoc ainv a b))
      (C.eq_trans (C.valid_mul C.valid_one hbv) (C.mul_congr ha2 (C.eq_refl b)) (C.one_mul b)))
    exact C.eq_trans (C.valid_mul hbinv (C.valid_mul hainv (C.valid_mul hav hbv))) h1
      (C.eq_trans (C.valid_mul hbinv hbv) h2 hb2)

private theorem isUnit_congr {S : Type} {R : RingOps S} (C : CRing R) {a b : S}
    (ha : Poly2Aut.IsUnit R a) (hbv : R.valid b) (hab : R.eq a b) :
    Poly2Aut.IsUnit R b := by
  rcases ha with ⟨hav, ainv, hainv, ha1, ha2⟩
  exact ⟨hbv, ainv, hainv,
    C.eq_trans (C.valid_mul hav hainv) (C.mul_congr (C.eq_symm hab) (C.eq_refl ainv)) ha1,
    C.eq_trans (C.valid_mul hainv hav) (C.mul_congr (C.eq_refl ainv) (C.eq_symm hab)) ha2⟩

private theorem cr_mul_neg_neg {S : Type} {R : RingOps S} (C : CRing R) {x y : S}
    (hx : R.valid x) (hy : R.valid y) :
    R.eq (R.mul (R.neg x) (R.neg y)) (R.mul x y) :=
  C.eq_trans (C.valid_neg (C.valid_mul hx (C.valid_neg hy))) (cr_neg_mul C hx (C.valid_neg hy))
    (C.eq_trans (C.valid_neg (C.valid_neg (C.valid_mul hx hy))) (C.neg_congr (cr_mul_neg C hx hy))
      (cr_neg_neg C (C.valid_mul hx hy)))

private theorem cr_add4_swap {S : Type} {R : RingOps S} (C : CRing R) {a b c d : S}
    (ha : R.valid a) (hb : R.valid b) (hc : R.valid c) (hd : R.valid d) :
    R.eq (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) := by
  have h1 := C.add_assoc a b (R.add c d)
  have h2 := C.eq_trans (C.valid_add (C.valid_add hb hc) hd) (C.eq_symm (C.add_assoc b c d))
    (C.eq_trans (C.valid_add (C.valid_add hc hb) hd) (C.add_congr (C.add_comm b c) (C.eq_refl d))
      (C.add_assoc c b d))
  exact C.eq_trans (C.valid_add ha (C.valid_add hb (C.valid_add hc hd))) h1
    (C.eq_trans (C.valid_add ha (C.valid_add hc (C.valid_add hb hd))) (C.add_congr (C.eq_refl a) h2)
      (C.eq_symm (C.add_assoc a c (R.add b d))))

private theorem cr_mul4_swap {S : Type} {R : RingOps S} (C : CRing R) {a b c d : S}
    (ha : R.valid a) (hb : R.valid b) (hc : R.valid c) (hd : R.valid d) :
    R.eq (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) := by
  have h1 := C.mul_assoc a b (R.mul c d)
  have h2 := C.eq_trans (C.valid_mul (C.valid_mul hb hc) hd) (C.eq_symm (C.mul_assoc b c d))
    (C.eq_trans (C.valid_mul (C.valid_mul hc hb) hd) (C.mul_congr (C.mul_comm b c) (C.eq_refl d))
      (C.mul_assoc c b d))
  exact C.eq_trans (C.valid_mul ha (C.valid_mul hb (C.valid_mul hc hd))) h1
    (C.eq_trans (C.valid_mul ha (C.valid_mul hc (C.valid_mul hb hd))) (C.mul_congr (C.eq_refl a) h2)
      (C.eq_symm (C.mul_assoc a c (R.mul b d))))

private theorem cr_sub_cancel_add {S : Type} {R : RingOps S} (C : CRing R) {c x y : S}
    (hc : R.valid c) (hx : R.valid x) (hy : R.valid y) :
    R.eq (R.add (R.add c x) (R.neg (R.add c y))) (R.add x (R.neg y)) := by
  have h1 := C.add_congr (C.eq_refl (R.add c x)) (cr_neg_add C hc hy)
  have h2 := cr_add4_swap C hc hx (C.valid_neg hc) (C.valid_neg hy)
  have h3 := C.add_congr (C.add_neg c) (C.eq_refl (R.add x (R.neg y)))
  exact C.eq_trans (C.valid_add (C.valid_add hc hx) (C.valid_add (C.valid_neg hc) (C.valid_neg hy))) h1
    (C.eq_trans (C.valid_add (C.valid_add hc (C.valid_neg hc)) (C.valid_add hx (C.valid_neg hy))) h2
      (C.eq_trans (C.valid_add C.valid_zero (C.valid_add hx (C.valid_neg hy))) h3
        (C.zero_add (R.add x (R.neg y)))))

private theorem cr_sub_mul_sub {S : Type} {R : RingOps S} (C : CRing R) {p q r s : S}
    (hp : R.valid p) (hq : R.valid q) (hr : R.valid r) (hs : R.valid s) :
    R.eq (R.mul (R.add p (R.neg q)) (R.add r (R.neg s)))
      (R.add (R.add (R.mul p r) (R.mul q s)) (R.neg (R.add (R.mul p s) (R.mul q r)))) := by
  have h1 := C.right_distrib p (R.neg q) (R.add r (R.neg s)) hp (C.valid_neg hq) (C.valid_add hr (C.valid_neg hs))
  have h2 := C.left_distrib p r (R.neg s)
  have h3 := C.left_distrib (R.neg q) r (R.neg s)
  have h2' := C.eq_trans (C.valid_add (C.valid_mul hp hr) (C.valid_mul hp (C.valid_neg hs))) h2
    (C.add_congr (C.eq_refl (R.mul p r)) (cr_mul_neg C hp hs))
  have h3' := C.eq_trans (C.valid_add (C.valid_mul (C.valid_neg hq) hr) (C.valid_mul (C.valid_neg hq) (C.valid_neg hs))) h3
    (C.add_congr (cr_neg_mul C hq hr) (cr_mul_neg_neg C hq hs))
  have h3'' := C.eq_trans (C.valid_add (C.valid_neg (C.valid_mul hq hr)) (C.valid_mul hq hs)) h3'
    (C.add_comm (R.neg (R.mul q r)) (R.mul q s))
  have h4 := cr_add4_swap C (C.valid_mul hp hr) (C.valid_neg (C.valid_mul hp hs))
    (C.valid_mul hq hs) (C.valid_neg (C.valid_mul hq hr))
  exact C.eq_trans (C.valid_add (C.valid_mul hp (C.valid_add hr (C.valid_neg hs)))
      (C.valid_mul (C.valid_neg hq) (C.valid_add hr (C.valid_neg hs)))) h1
    (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hp hr) (C.valid_neg (C.valid_mul hp hs)))
        (C.valid_add (C.valid_mul hq hs) (C.valid_neg (C.valid_mul hq hr)))) (C.add_congr h2' h3'')
      (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hp hr) (C.valid_mul hq hs))
          (C.valid_add (C.valid_neg (C.valid_mul hp hs)) (C.valid_neg (C.valid_mul hq hr)))) h4
        (C.add_congr (C.eq_refl _) (C.eq_symm (cr_neg_add C (C.valid_mul hp hs) (C.valid_mul hq hr))))))

private theorem cr_det_mul {S : Type} {R : RingOps S} (C : CRing R)
    {a b d e a1 b1 d1 e1 : S}
    (ha : R.valid a) (hb : R.valid b) (hd : R.valid d) (he : R.valid e)
    (ha1 : R.valid a1) (hb1 : R.valid b1) (hd1 : R.valid d1) (he1 : R.valid e1) :
    R.eq
      (R.mul (R.add (R.mul a e) (R.neg (R.mul b d))) (R.add (R.mul a1 e1) (R.neg (R.mul b1 d1))))
      (R.add (R.mul (R.add (R.mul a a1) (R.mul b d1)) (R.add (R.mul d b1) (R.mul e e1)))
        (R.neg (R.mul (R.add (R.mul a b1) (R.mul b e1)) (R.add (R.mul d a1) (R.mul e d1))))) := by
  have vaa1 := C.valid_mul ha ha1; have vbd1 := C.valid_mul hb hd1
  have vdb1 := C.valid_mul hd hb1; have vee1 := C.valid_mul he he1
  have vab1 := C.valid_mul ha hb1; have vbe1 := C.valid_mul hb he1
  have vda1 := C.valid_mul hd ha1; have ved1 := C.valid_mul he hd1
  have vae := C.valid_mul ha he; have vbd := C.valid_mul hb hd
  have va1e1 := C.valid_mul ha1 he1; have vb1d1 := C.valid_mul hb1 hd1
  have hr1 : R.eq (R.mul (R.add (R.mul a a1) (R.mul b d1)) (R.add (R.mul d b1) (R.mul e e1)))
      (R.add (R.add (R.mul (R.mul a a1) (R.mul d b1)) (R.mul (R.mul b d1) (R.mul e e1)))
        (R.add (R.mul (R.mul a e) (R.mul a1 e1)) (R.mul (R.mul b d) (R.mul b1 d1)))) := by
    have e1h := C.right_distrib (R.mul a a1) (R.mul b d1) (R.add (R.mul d b1) (R.mul e e1)) vaa1 vbd1 (C.valid_add vdb1 vee1)
    have e2h := C.left_distrib (R.mul a a1) (R.mul d b1) (R.mul e e1)
    have e3h := C.left_distrib (R.mul b d1) (R.mul d b1) (R.mul e e1)
    have e3h' := C.eq_trans (C.valid_add (C.valid_mul vbd1 vdb1) (C.valid_mul vbd1 vee1)) e3h
      (C.add_comm (R.mul (R.mul b d1) (R.mul d b1)) (R.mul (R.mul b d1) (R.mul e e1)))
    have e4h := cr_add4_swap C (C.valid_mul vaa1 vdb1) (C.valid_mul vaa1 vee1)
      (C.valid_mul vbd1 vee1) (C.valid_mul vbd1 vdb1)
    have hx1 : R.eq (R.mul (R.mul a a1) (R.mul e e1)) (R.mul (R.mul a e) (R.mul a1 e1)) :=
      cr_mul4_swap C ha ha1 he he1
    have hx2 : R.eq (R.mul (R.mul b d1) (R.mul d b1)) (R.mul (R.mul b d) (R.mul b1 d1)) :=
      C.eq_trans (C.valid_mul vbd (C.valid_mul hd1 hb1)) (cr_mul4_swap C hb hd1 hd hb1)
        (C.mul_congr (C.eq_refl (R.mul b d)) (C.mul_comm d1 b1))
    exact C.eq_trans (C.valid_add (C.valid_mul vaa1 (C.valid_add vdb1 vee1)) (C.valid_mul vbd1 (C.valid_add vdb1 vee1))) e1h
      (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul vaa1 vdb1) (C.valid_mul vaa1 vee1))
          (C.valid_add (C.valid_mul vbd1 vee1) (C.valid_mul vbd1 vdb1))) (C.add_congr e2h e3h')
        (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul vaa1 vdb1) (C.valid_mul vbd1 vee1))
            (C.valid_add (C.valid_mul vaa1 vee1) (C.valid_mul vbd1 vdb1))) e4h
          (C.add_congr (C.eq_refl _) (C.add_congr hx1 hx2))))
  have hr2 : R.eq (R.mul (R.add (R.mul a b1) (R.mul b e1)) (R.add (R.mul d a1) (R.mul e d1)))
      (R.add (R.add (R.mul (R.mul a a1) (R.mul d b1)) (R.mul (R.mul b d1) (R.mul e e1)))
        (R.add (R.mul (R.mul a e) (R.mul b1 d1)) (R.mul (R.mul b d) (R.mul a1 e1)))) := by
    have e1h := C.right_distrib (R.mul a b1) (R.mul b e1) (R.add (R.mul d a1) (R.mul e d1)) vab1 vbe1 (C.valid_add vda1 ved1)
    have e2h := C.left_distrib (R.mul a b1) (R.mul d a1) (R.mul e d1)
    have e3h := C.left_distrib (R.mul b e1) (R.mul d a1) (R.mul e d1)
    have e3h' := C.eq_trans (C.valid_add (C.valid_mul vbe1 vda1) (C.valid_mul vbe1 ved1)) e3h
      (C.add_comm (R.mul (R.mul b e1) (R.mul d a1)) (R.mul (R.mul b e1) (R.mul e d1)))
    have e4h := cr_add4_swap C (C.valid_mul vab1 vda1) (C.valid_mul vab1 ved1)
      (C.valid_mul vbe1 ved1) (C.valid_mul vbe1 vda1)
    have hc1 : R.eq (R.mul (R.mul a b1) (R.mul d a1)) (R.mul (R.mul a a1) (R.mul d b1)) :=
      C.eq_trans (C.valid_mul (C.valid_mul ha hd) (C.valid_mul hb1 ha1)) (cr_mul4_swap C ha hb1 hd ha1)
        (C.eq_trans (C.valid_mul (C.valid_mul ha hd) (C.valid_mul ha1 hb1))
          (C.mul_congr (C.eq_refl (R.mul a d)) (C.mul_comm b1 a1))
          (cr_mul4_swap C ha hd ha1 hb1))
    have hc2 : R.eq (R.mul (R.mul b e1) (R.mul e d1)) (R.mul (R.mul b d1) (R.mul e e1)) :=
      C.eq_trans (C.valid_mul (C.valid_mul hb he) (C.valid_mul he1 hd1)) (cr_mul4_swap C hb he1 he hd1)
        (C.eq_trans (C.valid_mul (C.valid_mul hb he) (C.valid_mul hd1 he1))
          (C.mul_congr (C.eq_refl (R.mul b e)) (C.mul_comm e1 d1))
          (cr_mul4_swap C hb he hd1 he1))
    have hy1 : R.eq (R.mul (R.mul a b1) (R.mul e d1)) (R.mul (R.mul a e) (R.mul b1 d1)) :=
      cr_mul4_swap C ha hb1 he hd1
    have hy2 : R.eq (R.mul (R.mul b e1) (R.mul d a1)) (R.mul (R.mul b d) (R.mul a1 e1)) :=
      C.eq_trans (C.valid_mul vbd (C.valid_mul he1 ha1)) (cr_mul4_swap C hb he1 hd ha1)
        (C.mul_congr (C.eq_refl (R.mul b d)) (C.mul_comm e1 a1))
    exact C.eq_trans (C.valid_add (C.valid_mul vab1 (C.valid_add vda1 ved1)) (C.valid_mul vbe1 (C.valid_add vda1 ved1))) e1h
      (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul vab1 vda1) (C.valid_mul vab1 ved1))
          (C.valid_add (C.valid_mul vbe1 ved1) (C.valid_mul vbe1 vda1))) (C.add_congr e2h e3h')
        (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul vab1 vda1) (C.valid_mul vbe1 ved1))
            (C.valid_add (C.valid_mul vab1 ved1) (C.valid_mul vbe1 vda1))) e4h
          (C.add_congr (C.add_congr hc1 hc2) (C.add_congr hy1 hy2))))
  have hR := C.eq_trans (C.valid_add (C.valid_add (C.valid_add (C.valid_mul vaa1 vdb1) (C.valid_mul vbd1 vee1))
      (C.valid_add (C.valid_mul vae va1e1) (C.valid_mul vbd vb1d1)))
      (C.valid_neg (C.valid_add (C.valid_add (C.valid_mul vaa1 vdb1) (C.valid_mul vbd1 vee1))
      (C.valid_add (C.valid_mul vae vb1d1) (C.valid_mul vbd va1e1)))))
    (C.add_congr hr1 (C.neg_congr hr2))
    (cr_sub_cancel_add C (C.valid_add (C.valid_mul vaa1 vdb1) (C.valid_mul vbd1 vee1))
      (C.valid_add (C.valid_mul vae va1e1) (C.valid_mul vbd vb1d1))
      (C.valid_add (C.valid_mul vae vb1d1) (C.valid_mul vbd va1e1)))
  exact C.eq_trans (C.valid_add (C.valid_add (C.valid_mul vae va1e1) (C.valid_mul vbd vb1d1))
      (C.valid_neg (C.valid_add (C.valid_mul vae vb1d1) (C.valid_mul vbd va1e1))))
    (cr_sub_mul_sub C vae vbd va1e1 vb1d1) (C.eq_symm hR)

private theorem p2_no_Z_mul {S : Type} {R : RingOps S} (C : CRing R) {P Q : Poly2 S}
    (hP : Poly2.Valid R P) (hQ : Poly2.Valid R Q)
    (hPZ : ∀ i j, 0 < j → R.eq (P.coeff R i j) R.zero)
    (hQZ : ∀ i j, 0 < j → R.eq (Q.coeff R i j) R.zero) :
    ∀ i j, 0 < j → R.eq ((Poly2.mul R P Q).coeff R i j) R.zero := by
  intro i j hj
  apply C.eq_trans (qO C _ (fun a _ => qO C _ (fun b _ =>
    C.valid_mul (hP a b) (hQ (i - a) (j - b)))))
    (qx C P Q i j)
  apply qw C
  intro a _
  apply qw C
  intro b _
  by_cases hbz : b = 0
  · subst hbz
    have hq0 := hQZ (i - a) j hj
    exact C.eq_trans (C.valid_mul (hP a 0) C.valid_zero)
      (C.mul_congr (C.eq_refl (P.coeff R a 0)) hq0) (C.mul_zero (P.coeff R a 0))
  · have hp0 := hPZ a b (by omega)
    exact C.eq_trans (C.valid_mul C.valid_zero (hQ (i - a) (j - b)))
      (C.mul_congr hp0 (C.eq_refl (Q.coeff R (i - a) (j - b))))
      (C.zero_mul (Q.coeff R (i - a) (j - b)))

private theorem p2_no_Z_pow {S : Type} {R : RingOps S} (C : CRing R) {F : Poly2 S}
    (hF : Poly2.Valid R F) (hFZ : ∀ i j, 0 < j → R.eq (F.coeff R i j) R.zero) :
    ∀ n i j, 0 < j → R.eq ((Poly2.pow R F n).coeff R i j) R.zero
  | 0, i, j, hj => by
      change R.eq ((Poly2.one R).coeff R i j) R.zero
      rw [p2_coeff_one, if_neg (by omega)]
      exact C.eq_refl R.zero
  | n + 1, i, j, hj =>
      p2_no_Z_mul C (qG C hF n) hF (p2_no_Z_pow C hF hFZ n) hFZ i j hj

private theorem p2_subst_no_Z {S : Type} {R : RingOps S} (C : CRing R) {F G P : Poly2 S}
    (hF : Poly2.Valid R F) (hG : Poly2.Valid R G) (hP : Poly2.Valid R P)
    (hFZ : ∀ i j, 0 < j → R.eq (F.coeff R i j) R.zero)
    (hPZ : ∀ i j, 0 < j → R.eq (P.coeff R i j) R.zero) :
    ∀ i j, 0 < j → R.eq ((Poly2.subst R F G P).coeff R i j) R.zero := by
  intro i j hj
  unfold Poly2.subst
  have h1 := p2_finSum_coeff C (f := fun d => Poly2.substLayer R F G P d) i j (P.bound + 1)
    (fun d _ => qS C hF hG hP d)
  apply C.eq_trans (qO C _ (fun d _ => qS C hF hG hP d i j)) h1
  apply qw C
  intro d _
  unfold Poly2.substLayer
  have h2 := p2_finSum_coeff C (f := fun a =>
    Poly2.mul R (Poly2.const R (P.coeff R a (d - a)))
      (Poly2.mul R (Poly2.pow R F a) (Poly2.pow R G (d - a)))) i j (d + 1)
    (fun a _ => qB C (qA C (hP a (d - a)))
      (qB C (qG C hF a) (qG C hG (d - a))))
  apply C.eq_trans (qO C _ (fun a _ =>
    qB C (qA C (hP a (d - a)))
      (qB C (qG C hF a) (qG C hG (d - a))) i j)) h2
  apply qw C
  intro a _
  have hcm := qW C (hP a (d - a)) (qB C (qG C hF a) (qG C hG (d - a))) i j
  apply C.eq_trans (C.valid_mul (hP a (d - a))
    (qB C (qG C hF a) (qG C hG (d - a)) i j)) hcm
  by_cases hbz : d - a = 0
  · rw [hbz]
    have hmul1 : Poly2.Eq R (Poly2.mul R (Poly2.pow R F a) (Poly2.pow R G 0)) (Poly2.pow R F a) :=
      p2_mul_one C (qG C hF a)
    have hfa0 : R.eq ((Poly2.mul R (Poly2.pow R F a) (Poly2.pow R G 0)).coeff R i j) R.zero :=
      C.eq_trans (qG C hF a i j) (hmul1 i j) (p2_no_Z_pow C hF hFZ a i j hj)
    exact C.eq_trans (C.valid_mul (hP a 0) C.valid_zero)
      (C.mul_congr (C.eq_refl (P.coeff R a 0)) hfa0) (C.mul_zero (P.coeff R a 0))
  · have hp0 := hPZ a (d - a) (by omega)
    exact C.eq_trans (C.valid_mul C.valid_zero
      (qB C (qG C hF a) (qG C hG (d - a)) i j))
      (C.mul_congr hp0 (C.eq_refl _)) (C.zero_mul _)

private theorem p2_coeff_lin {S : Type} {R : RingOps S} (C : CRing R) {a b c : S}
    (ha : R.valid a) (hb : R.valid b) (hc : R.valid c) (i j : Nat) :
    R.eq ((Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.Y R))
      (Poly2.mul R (Poly2.const R b) (Poly2.Z R))) (Poly2.const R c)).coeff R i j)
      (if i = 1 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else if i = 0 ∧ j = 0 then c else R.zero) := by
  have h1 := qZ C (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.Y R)) (Poly2.mul R (Poly2.const R b) (Poly2.Z R))) (Poly2.const R c) i j
  have h2 := qZ C (Poly2.mul R (Poly2.const R a) (Poly2.Y R)) (Poly2.mul R (Poly2.const R b) (Poly2.Z R)) i j
  have h3 := qW C ha (qM C) i j
  have h4 := qW C hb (qL C) i j
  rw [qo] at h3
  rw [zH] at h4
  have h5 : (Poly2.const R c).coeff R i j = if i = 0 ∧ j = 0 then c else R.zero := qY c i j
  rw [h5] at h1
  by_cases h10 : i = 1 ∧ j = 0
  · rw [if_pos h10] at h3 ⊢
    rw [if_neg (by omega)] at h4 h1
    have h3' := C.eq_trans (C.valid_mul ha C.valid_one) h3 (C.mul_one a)
    have h4' := C.eq_trans (C.valid_mul hb C.valid_zero) h4 (C.mul_zero b)
    have h2' := C.eq_trans (C.valid_add ha C.valid_zero)
      (C.eq_trans (C.valid_add (qB C (qA C ha) (qM C) i j)
        (qB C (qA C hb) (qL C) i j)) h2 (C.add_congr h3' h4'))
      (C.add_zero a)
    exact C.eq_trans (C.valid_add ha C.valid_zero)
      (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) (qM C))
        (qB C (qA C hb) (qL C)) i j) C.valid_zero) h1 (C.add_congr h2' (C.eq_refl R.zero)))
      (C.add_zero a)
  · rw [if_neg h10] at h3 ⊢
    have h3' := C.eq_trans (C.valid_mul ha C.valid_zero) h3 (C.mul_zero a)
    by_cases h01 : i = 0 ∧ j = 1
    · rw [if_pos h01] at h4 ⊢
      rw [if_neg (by omega)] at h1
      have h4' := C.eq_trans (C.valid_mul hb C.valid_one) h4 (C.mul_one b)
      have h2' := C.eq_trans (C.valid_add C.valid_zero hb)
        (C.eq_trans (C.valid_add (qB C (qA C ha) (qM C) i j)
          (qB C (qA C hb) (qL C) i j)) h2 (C.add_congr h3' h4'))
        (C.zero_add b)
      exact C.eq_trans (C.valid_add hb C.valid_zero)
        (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) (qM C))
          (qB C (qA C hb) (qL C)) i j) C.valid_zero) h1 (C.add_congr h2' (C.eq_refl R.zero)))
        (C.add_zero b)
    · rw [if_neg h01] at h4 ⊢
      have h4' := C.eq_trans (C.valid_mul hb C.valid_zero) h4 (C.mul_zero b)
      have h2' := C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
        (C.eq_trans (C.valid_add (qB C (qA C ha) (qM C) i j)
          (qB C (qA C hb) (qL C) i j)) h2 (C.add_congr h3' h4'))
        (C.add_zero R.zero)
      by_cases h00 : i = 0 ∧ j = 0
      · rw [if_pos h00] at h1 ⊢
        exact C.eq_trans (C.valid_add C.valid_zero hc)
          (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) (qM C))
            (qB C (qA C hb) (qL C)) i j) hc) h1 (C.add_congr h2' (C.eq_refl c)))
          (C.zero_add c)
      · rw [if_neg h00] at h1 ⊢
        exact C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) (qM C))
            (qB C (qA C hb) (qL C)) i j) C.valid_zero) h1 (C.add_congr h2' (C.eq_refl R.zero)))
          (C.add_zero R.zero)

private theorem p2_subst_lin_eval {S : Type} {R : RingOps S} (C : CRing R)
    {F G : Poly2 S} {a b c : S}
    (hF : Poly2.Valid R F) (hG : Poly2.Valid R G)
    (ha : R.valid a) (hb : R.valid b) (hc : R.valid c) :
    Poly2.Eq R (Poly2.subst R F G (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.Y R))
        (Poly2.mul R (Poly2.const R b) (Poly2.Z R))) (Poly2.const R c)))
      (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a) F)
        (Poly2.mul R (Poly2.const R b) G)) (Poly2.const R c)) := by
  have haY := qB C (qA C ha) (qM C)
  have hbZ := qB C (qA C hb) (qL C)
  have s1 := zC C hF hG (qE C haY hbZ) (qA C hc)
  have s2 := zC C hF hG haY hbZ
  have s3 := qD C (qB C (qA C ha) (qC C hF hG (qM C)))
    (qg C hF hG ha (qM C))
    (qN C (qA C ha) (qC C hF hG (qM C))
      (qA C ha) hF (qF C _) (qq C hF hG))
  have s4 := qD C (qB C (qA C hb) (qC C hF hG (qL C)))
    (qg C hF hG hb (qL C))
    (qN C (qA C hb) (qC C hF hG (qL C))
      (qA C hb) hG (qF C _) (qs C hF hG))
  exact qD C (qE C (qC C hF hG (qE C haY hbZ)) (qC C hF hG (qA C hc))) s1
    (qP C (qC C hF hG (qE C haY hbZ)) (qC C hF hG (qA C hc))
      (qE C (qB C (qA C ha) hF) (qB C (qA C hb) hG)) (qA C hc)
      (qD C (qE C (qC C hF hG haY) (qC C hF hG hbZ)) s2
        (qP C (qC C hF hG haY) (qC C hF hG hbZ)
          (qB C (qA C ha) hF) (qB C (qA C hb) hG) s3 s4))
      (zn C hF hG hc))

private theorem p2_lin_comb_lin {S : Type} {R : RingOps S} (C : CRing R)
    {a b c a1 b1 c1 d1 e1 u1 : S}
    (ha : R.valid a) (hb : R.valid b) (hc : R.valid c)
    (ha1 : R.valid a1) (hb1 : R.valid b1) (hc1 : R.valid c1)
    (hd1 : R.valid d1) (he1 : R.valid e1) (hu1 : R.valid u1) :
    Poly2.Eq R
      (Poly2.add R (Poly2.add R
        (Poly2.mul R (Poly2.const R a) (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a1) (Poly2.Y R))
          (Poly2.mul R (Poly2.const R b1) (Poly2.Z R))) (Poly2.const R c1)))
        (Poly2.mul R (Poly2.const R b) (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R d1) (Poly2.Y R))
          (Poly2.mul R (Poly2.const R e1) (Poly2.Z R))) (Poly2.const R u1))))
        (Poly2.const R c))
      (Poly2.add R (Poly2.add R
        (Poly2.mul R (Poly2.const R (R.add (R.mul a a1) (R.mul b d1))) (Poly2.Y R))
        (Poly2.mul R (Poly2.const R (R.add (R.mul a b1) (R.mul b e1))) (Poly2.Z R)))
        (Poly2.const R (R.add (R.add (R.mul a c1) (R.mul b u1)) c))) := by
  intro i j
  let F1 := Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a1) (Poly2.Y R))
    (Poly2.mul R (Poly2.const R b1) (Poly2.Z R))) (Poly2.const R c1)
  let G1 := Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R d1) (Poly2.Y R))
    (Poly2.mul R (Poly2.const R e1) (Poly2.Z R))) (Poly2.const R u1)
  have hF1 : Poly2.Valid R F1 := qE C (qE C (qB C (qA C ha1) (qM C))
    (qB C (qA C hb1) (qL C))) (qA C hc1)
  have hG1 : Poly2.Valid R G1 := qE C (qE C (qB C (qA C hd1) (qM C))
    (qB C (qA C he1) (qL C))) (qA C hu1)
  have hl1 := qZ C (Poly2.add R (Poly2.mul R (Poly2.const R a) F1) (Poly2.mul R (Poly2.const R b) G1)) (Poly2.const R c) i j
  have hl2 := qZ C (Poly2.mul R (Poly2.const R a) F1) (Poly2.mul R (Poly2.const R b) G1) i j
  have hma := qW C ha hF1 i j
  have hmb := qW C hb hG1 i j
  have hcf := p2_coeff_lin C ha1 hb1 hc1 i j
  have hcg := p2_coeff_lin C hd1 he1 hu1 i j
  have hcc : (Poly2.const R c).coeff R i j = if i = 0 ∧ j = 0 then c else R.zero := qY c i j
  rw [hcc] at hl1
  have hr := p2_coeff_lin C (C.valid_add (C.valid_mul ha ha1) (C.valid_mul hb hd1))
    (C.valid_add (C.valid_mul ha hb1) (C.valid_mul hb he1))
    (C.valid_add (C.valid_add (C.valid_mul ha hc1) (C.valid_mul hb hu1)) hc) i j
  by_cases h10 : i = 1 ∧ j = 0
  · rw [if_pos h10] at hcf hcg hr
    rw [if_neg (by omega)] at hl1
    have hma' := C.eq_trans (C.valid_mul ha (hF1 i j)) hma (C.mul_congr (C.eq_refl a) hcf)
    have hmb' := C.eq_trans (C.valid_mul hb (hG1 i j)) hmb (C.mul_congr (C.eq_refl b) hcg)
    have hl2' := C.eq_trans (C.valid_add (qB C (qA C ha) hF1 i j)
      (qB C (qA C hb) hG1 i j)) hl2 (C.add_congr hma' hmb')
    have hl1' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha ha1) (C.valid_mul hb hd1)) C.valid_zero)
      (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) hF1) (qB C (qA C hb) hG1) i j) C.valid_zero)
        hl1 (C.add_congr hl2' (C.eq_refl R.zero)))
      (C.add_zero _)
    exact C.eq_trans (C.valid_add (C.valid_mul ha ha1) (C.valid_mul hb hd1)) hl1' (C.eq_symm hr)
  · rw [if_neg h10] at hcf hcg hr
    by_cases h01 : i = 0 ∧ j = 1
    · rw [if_pos h01] at hcf hcg hr
      rw [if_neg (by omega)] at hl1
      have hma' := C.eq_trans (C.valid_mul ha (hF1 i j)) hma (C.mul_congr (C.eq_refl a) hcf)
      have hmb' := C.eq_trans (C.valid_mul hb (hG1 i j)) hmb (C.mul_congr (C.eq_refl b) hcg)
      have hl2' := C.eq_trans (C.valid_add (qB C (qA C ha) hF1 i j)
        (qB C (qA C hb) hG1 i j)) hl2 (C.add_congr hma' hmb')
      have hl1' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hb1) (C.valid_mul hb he1)) C.valid_zero)
        (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) hF1) (qB C (qA C hb) hG1) i j) C.valid_zero)
          hl1 (C.add_congr hl2' (C.eq_refl R.zero)))
        (C.add_zero _)
      exact C.eq_trans (C.valid_add (C.valid_mul ha hb1) (C.valid_mul hb he1)) hl1' (C.eq_symm hr)
    · rw [if_neg h01] at hcf hcg hr
      by_cases h00 : i = 0 ∧ j = 0
      · rw [if_pos h00] at hcf hcg hr hl1
        have hma' := C.eq_trans (C.valid_mul ha (hF1 i j)) hma (C.mul_congr (C.eq_refl a) hcf)
        have hmb' := C.eq_trans (C.valid_mul hb (hG1 i j)) hmb (C.mul_congr (C.eq_refl b) hcg)
        have hl2' := C.eq_trans (C.valid_add (qB C (qA C ha) hF1 i j)
          (qB C (qA C hb) hG1 i j)) hl2 (C.add_congr hma' hmb')
        have hl1' := C.eq_trans (C.valid_add (qE C (qB C (qA C ha) hF1) (qB C (qA C hb) hG1) i j) hc)
          hl1 (C.add_congr hl2' (C.eq_refl c))
        exact C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hc1) (C.valid_mul hb hu1)) hc) hl1' (C.eq_symm hr)
      · rw [if_neg h00] at hcf hcg hr hl1
        have hma' := C.eq_trans (C.valid_mul ha C.valid_zero)
          (C.eq_trans (C.valid_mul ha (hF1 i j)) hma (C.mul_congr (C.eq_refl a) hcf)) (C.mul_zero a)
        have hmb' := C.eq_trans (C.valid_mul hb C.valid_zero)
          (C.eq_trans (C.valid_mul hb (hG1 i j)) hmb (C.mul_congr (C.eq_refl b) hcg)) (C.mul_zero b)
        have hl2' := C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.eq_trans (C.valid_add (qB C (qA C ha) hF1 i j)
            (qB C (qA C hb) hG1 i j)) hl2 (C.add_congr hma' hmb'))
          (C.add_zero R.zero)
        have hl1' := C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.eq_trans (C.valid_add (qE C (qB C (qA C ha) hF1) (qB C (qA C hb) hG1) i j) C.valid_zero)
            hl1 (C.add_congr hl2' (C.eq_refl R.zero)))
          (C.add_zero R.zero)
        exact C.eq_trans C.valid_zero hl1' (C.eq_symm hr)

private theorem isAffine_comp {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ χ : Poly2Aut R} (hφ : φ.IsAffine) (hψ : ψ.IsAffine) (hc : Poly2Aut.IsComp φ ψ χ) :
    χ.IsAffine := by
  rcases hψ with ⟨a, b, c, d, e, u, ha, hb, hc0, hd, he, hu, hdet1, hf1, hg1⟩
  rcases hφ with ⟨a1, b1, c1, d1, e1, u1, ha1, hb1, hc1, hd1, he1, hu1, hdet2, hf2, hg2⟩
  have hF2 := qE C (qE C (qB C (qA C ha1) (qM C))
    (qB C (qA C hb1) (qL C))) (qA C hc1)
  have hG2 := qE C (qE C (qB C (qA C hd1) (qM C))
    (qB C (qA C he1) (qL C))) (qA C hu1)
  have hF1 := qE C (qE C (qB C (qA C ha) (qM C))
    (qB C (qA C hb) (qL C))) (qA C hc0)
  have hG1 := qE C (qE C (qB C (qA C hd) (qM C))
    (qB C (qA C he) (qL C))) (qA C hu)
  have hdet := isUnit_congr C (isUnit_mul C hdet1 hdet2)
    (C.valid_add (C.valid_mul (C.valid_add (C.valid_mul ha ha1) (C.valid_mul hb hd1))
      (C.valid_add (C.valid_mul hd hb1) (C.valid_mul he he1)))
      (C.valid_neg (C.valid_mul (C.valid_add (C.valid_mul ha hb1) (C.valid_mul hb he1))
        (C.valid_add (C.valid_mul hd ha1) (C.valid_mul he hd1)))))
    (cr_det_mul C ha hb hd he ha1 hb1 hd1 he1)
  refine ⟨R.add (R.mul a a1) (R.mul b d1), R.add (R.mul a b1) (R.mul b e1), R.add (R.add (R.mul a c1) (R.mul b u1)) c,
    R.add (R.mul d a1) (R.mul e d1), R.add (R.mul d b1) (R.mul e e1), R.add (R.add (R.mul d c1) (R.mul e u1)) u,
    C.valid_add (C.valid_mul ha ha1) (C.valid_mul hb hd1),
    C.valid_add (C.valid_mul ha hb1) (C.valid_mul hb he1),
    C.valid_add (C.valid_add (C.valid_mul ha hc1) (C.valid_mul hb hu1)) hc0,
    C.valid_add (C.valid_mul hd ha1) (C.valid_mul he hd1),
    C.valid_add (C.valid_mul hd hb1) (C.valid_mul he he1),
    C.valid_add (C.valid_add (C.valid_mul hd hc1) (C.valid_mul he hu1)) hu,
    hdet, ?_, ?_⟩
  · have s1 := qT C φ.valid_f φ.valid_g ψ.valid_f hF2 hG2 hF1 hf2 hg2 hf1
    have s2 := p2_subst_lin_eval C hF2 hG2 ha hb hc0
    have s3 := p2_lin_comb_lin C ha hb hc0 ha1 hb1 hc1 hd1 he1 hu1
    exact qD C (qC C φ.valid_f φ.valid_g ψ.valid_f) hc.1
      (qD C (qC C hF2 hG2 hF1) s1
        (qD C (qE C (qE C (qB C (qA C ha) hF2)
          (qB C (qA C hb) hG2)) (qA C hc0)) s2 s3))
  · have s1 := qT C φ.valid_f φ.valid_g ψ.valid_g hF2 hG2 hG1 hf2 hg2 hg1
    have s2 := p2_subst_lin_eval C hF2 hG2 hd he hu
    have s3 := p2_lin_comb_lin C hd he hu ha1 hb1 hc1 hd1 he1 hu1
    exact qD C (qC C φ.valid_f φ.valid_g ψ.valid_g) hc.2
      (qD C (qC C hF2 hG2 hG1) s1
        (qD C (qE C (qE C (qB C (qA C hd) hF2)
          (qB C (qA C he) hG2)) (qA C hu)) s2 s3))

private theorem isJonq_comp {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ χ : Poly2Aut R} (hφ : φ.IsJonq) (hψ : ψ.IsJonq) (hc : Poly2Aut.IsComp φ ψ χ) :
    χ.IsJonq := by
  rcases hψ with ⟨α, β, γ, P, hα, hβ, hγ, hP, hPZ, hf1, hg1⟩
  rcases hφ with ⟨α1, β1, γ1, Q, hα1, hβ1, hγ1, hQ, hQZ, hf2, hg2⟩
  have hαv := hα.1; have hγv := hγ.1; have hα1v := hα1.1; have hγ1v := hγ1.1
  have hF2 := qE C (qB C (qA C hα1v) (qM C)) (qA C hβ1)
  have hG2 := qE C (qB C (qA C hγ1v) (qL C)) hQ
  have hF1 := qE C (qB C (qA C hαv) (qM C)) (qA C hβ)
  have hG1 := qE C (qB C (qA C hγv) (qL C)) hP
  let Pnew := Poly2.add R (Poly2.mul R (Poly2.const R γ) Q) (Poly2.subst R φ.f φ.g P)
  have hPnew : Poly2.Valid R Pnew :=
    qE C (qB C (qA C hγv) hQ) (qC C φ.valid_f φ.valid_g hP)
  have hφfZ : ∀ i j, 0 < j → R.eq (φ.f.coeff R i j) R.zero := by
    intro i j hj
    have h1 := hf2 i j
    have h2 := qZ C (Poly2.mul R (Poly2.const R α1) (Poly2.Y R)) (Poly2.const R β1) i j
    have h3 := qW C hα1v (qM C) i j
    rw [qo, if_neg (by omega)] at h3
    have h4 : (Poly2.const R β1).coeff R i j = R.zero := by rw [qY, if_neg (by omega)]
    rw [h4] at h2
    exact C.eq_trans (hF2 i j) h1
      (C.eq_trans (C.valid_add (qB C (qA C hα1v) (qM C) i j) C.valid_zero) h2
        (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.add_congr (C.eq_trans (C.valid_mul hα1v C.valid_zero) h3 (C.mul_zero α1)) (C.eq_refl R.zero))
          (C.add_zero R.zero)))
  refine ⟨R.mul α α1, R.add (R.mul α β1) β, R.mul γ γ1, Pnew,
    isUnit_mul C hα hα1, C.valid_add (C.valid_mul hαv hβ1) hβ, isUnit_mul C hγ hγ1, hPnew, ?_, ?_, ?_⟩
  · intro i j hj
    have h1 := qZ C (Poly2.mul R (Poly2.const R γ) Q) (Poly2.subst R φ.f φ.g P) i j
    have h2 := qW C hγv hQ i j
    have h3 := p2_subst_no_Z C φ.valid_f φ.valid_g hP hφfZ hPZ i j hj
    exact C.eq_trans (C.valid_add (qB C (qA C hγv) hQ i j)
        (qC C φ.valid_f φ.valid_g hP i j)) h1
      (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
        (C.add_congr (C.eq_trans (C.valid_mul hγv (hQ i j)) h2
          (C.eq_trans (C.valid_mul hγv C.valid_zero) (C.mul_congr (C.eq_refl γ) (hQZ i j hj)) (C.mul_zero γ))) h3)
        (C.add_zero R.zero))
  · have hca := qA C hαv
    have hca1 := qA C hα1v
    have hcb1 := qA C hβ1
    have hcb := qA C hβ
    have hY := qM C
    have s1 := qT C φ.valid_f φ.valid_g ψ.valid_f hF2 φ.valid_g hF1 hf2 (qF C _) hf1
    have s2 := zC C hF2 φ.valid_g (qB C hca hY) hcb
    have s3 := qD C (qB C hca (qC C hF2 φ.valid_g hY))
      (qg C hF2 φ.valid_g hαv hY)
      (qN C hca (qC C hF2 φ.valid_g hY) hca hF2 (qF C _) (qq C hF2 φ.valid_g))
    have s4 := qD C (qE C (qB C hca (qB C hca1 hY)) (qB C hca hcb1))
      (zV C hca (qB C hca1 hY) hcb1)
      (qP C (qB C hca (qB C hca1 hY)) (qB C hca hcb1)
        (qB C (qA C (C.valid_mul hαv hα1v)) hY) (qA C (C.valid_mul hαv hβ1))
        (qD C (qB C (qB C hca hca1) hY)
          (qK C (qh C hca hca1 hY))
          (qN C (qB C hca hca1) hY (qA C (C.valid_mul hαv hα1v)) hY
            (qK C (zN C hαv hα1v)) (qF C _)))
        (qK C (zN C hαv hβ1)))
    have hprodY := qB C (qA C (C.valid_mul hαv hα1v)) hY
    have hcab1 := qA C (C.valid_mul hαv hβ1)
    have s5 := qD C (qE C (qE C hprodY hcab1) hcb)
      (qP C (qB C hca hF2) hcb (qE C hprodY hcab1) hcb s4 (qF C _))
      (qD C (qE C hprodY (qE C hcab1 hcb))
        (qz C hprodY hcab1 hcb)
        (qP C hprodY (qE C hcab1 hcb) hprodY (qA C (C.valid_add (C.valid_mul hαv hβ1) hβ))
          (qF C _) (qK C (zf C (C.valid_mul hαv hβ1) hβ))))
    exact qD C (qC C φ.valid_f φ.valid_g ψ.valid_f) hc.1
      (qD C (qC C hF2 φ.valid_g hF1) s1
        (qD C (qE C (qC C hF2 φ.valid_g (qB C hca hY))
            (qC C hF2 φ.valid_g hcb)) s2
          (qD C (qE C (qB C hca hF2) hcb)
            (qP C (qC C hF2 φ.valid_g (qB C hca hY))
              (qC C hF2 φ.valid_g hcb) (qB C hca hF2) hcb s3 (zn C hF2 φ.valid_g hβ)) s5)))
  · have hcg := qA C hγv
    have hcg1 := qA C hγ1v
    have hZ := qL C
    have hsubP := qC C φ.valid_f φ.valid_g hP
    have s1 := qT C φ.valid_f φ.valid_g ψ.valid_g φ.valid_f φ.valid_g hG1 (qF C _) (qF C _) hg1
    have s2 := zC C φ.valid_f φ.valid_g (qB C hcg hZ) hP
    have s3 := qD C (qB C hcg (qC C φ.valid_f φ.valid_g hZ))
      (qg C φ.valid_f φ.valid_g hγv hZ)
      (qD C (qB C hcg φ.valid_g)
        (qN C hcg (qC C φ.valid_f φ.valid_g hZ) hcg φ.valid_g (qF C _) (qs C φ.valid_f φ.valid_g))
        (qN C hcg φ.valid_g hcg hG2 (qF C _) hg2))
    have hprodZ := qB C (qA C (C.valid_mul hγv hγ1v)) hZ
    have s4 := qD C (qE C (qB C hcg (qB C hcg1 hZ)) (qB C hcg hQ))
      (zV C hcg (qB C hcg1 hZ) hQ)
      (qP C (qB C hcg (qB C hcg1 hZ)) (qB C hcg hQ)
        hprodZ (qB C hcg hQ)
        (qD C (qB C (qB C hcg hcg1) hZ)
          (qK C (qh C hcg hcg1 hZ))
          (qN C (qB C hcg hcg1) hZ (qA C (C.valid_mul hγv hγ1v)) hZ
            (qK C (zN C hγv hγ1v)) (qF C _)))
        (qF C _))
    exact qD C (qC C φ.valid_f φ.valid_g ψ.valid_g) hc.2
      (qD C (qC C φ.valid_f φ.valid_g hG1) s1
        (qD C (qE C (qC C φ.valid_f φ.valid_g (qB C hcg hZ)) hsubP) s2
          (qD C (qE C (qE C hprodZ (qB C hcg hQ)) hsubP)
            (qP C (qC C φ.valid_f φ.valid_g (qB C hcg hZ)) hsubP
              (qE C hprodZ (qB C hcg hQ)) hsubP
              (qD C (qB C hcg hG2) s3 s4) (qF C _))
            (qz C hprodZ (qB C hcg hQ) hsubP))))

private theorem isBorel_comp {S : Type} {R : RingOps S} (C : CRing R)
    {φ ψ χ : Poly2Aut R} (hφ : φ.IsBorel) (hψ : ψ.IsBorel) (hc : Poly2Aut.IsComp φ ψ χ) :
    χ.IsBorel :=
  ⟨isAffine_comp C hφ.1 hψ.1 hc, isJonq_comp C hφ.2 hψ.2 hc⟩

private theorem isAffine_symm {S : Type} {R : RingOps S} (C : CRing R)
    {φ : Poly2Aut R} (hφ : φ.IsAffine) : φ.symm.IsAffine := by
  rcases hφ with ⟨a, b, c, d, e, u, ha, hb, hc0, hd, he, hu, hdet, hf, hg⟩
  rcases hdet with ⟨hΔv, Δinv, hΔinv, hΔ1, hΔ2⟩
  have hF1 := qE C (qE C (qB C (qA C ha) (qM C))
    (qB C (qA C hb) (qL C))) (qA C hc0)
  have hG1 := qE C (qE C (qB C (qA C hd) (qM C))
    (qB C (qA C he) (qL C))) (qA C hu)
  have hLy : Poly2.Eq R (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R a) φ.invF)
      (Poly2.mul R (Poly2.const R b) φ.invG)) (Poly2.const R c)) (Poly2.Y R) :=
    qD C (qC C φ.valid_invF φ.valid_invG hF1)
      (qK C (p2_subst_lin_eval C φ.valid_invF φ.valid_invG ha hb hc0))
      (qD C (qC C φ.valid_invF φ.valid_invG φ.valid_f)
        (qT C φ.valid_invF φ.valid_invG hF1 φ.valid_invF φ.valid_invG φ.valid_f
          (qF C _) (qF C _) (qK C hf)) φ.left_y)
  have hLz : Poly2.Eq R (Poly2.add R (Poly2.add R (Poly2.mul R (Poly2.const R d) φ.invF)
      (Poly2.mul R (Poly2.const R e) φ.invG)) (Poly2.const R u)) (Poly2.Z R) :=
    qD C (qC C φ.valid_invF φ.valid_invG hG1)
      (qK C (p2_subst_lin_eval C φ.valid_invF φ.valid_invG hd he hu))
      (qD C (qC C φ.valid_invF φ.valid_invG φ.valid_g)
        (qT C φ.valid_invF φ.valid_invG hG1 φ.valid_invF φ.valid_invG φ.valid_g
          (qF C _) (qF C _) (qK C hg)) φ.left_z)
  let a' := R.mul Δinv e
  let b' := R.neg (R.mul Δinv b)
  let c' := R.mul Δinv (R.add (R.mul b u) (R.neg (R.mul e c)))
  let d' := R.neg (R.mul Δinv d)
  let e' := R.mul Δinv a
  let u' := R.mul Δinv (R.add (R.mul d c) (R.neg (R.mul a u)))
  have ha' : R.valid a' := C.valid_mul hΔinv he
  have hb' : R.valid b' := C.valid_neg (C.valid_mul hΔinv hb)
  have hc' : R.valid c' := C.valid_mul hΔinv (C.valid_add (C.valid_mul hb hu) (C.valid_neg (C.valid_mul he hc0)))
  have hd' : R.valid d' := C.valid_neg (C.valid_mul hΔinv hd)
  have he' : R.valid e' := C.valid_mul hΔinv ha
  have hu' : R.valid u' := C.valid_mul hΔinv (C.valid_add (C.valid_mul hd hc0) (C.valid_neg (C.valid_mul ha hu)))
  have hdet' : Poly2Aut.IsUnit R (R.add (R.mul a' e') (R.neg (R.mul b' d'))) := by
    have h1 : R.eq (R.mul a' e') (R.mul (R.mul Δinv Δinv) (R.mul a e)) :=
      C.eq_trans (C.valid_mul (C.valid_mul hΔinv hΔinv) (C.valid_mul he ha))
        (cr_mul4_swap C hΔinv he hΔinv ha) (C.mul_congr (C.eq_refl _) (C.mul_comm e a))
    have h2 : R.eq (R.mul b' d') (R.mul (R.mul Δinv Δinv) (R.mul b d)) :=
      C.eq_trans (C.valid_mul (C.valid_mul hΔinv hb) (C.valid_mul hΔinv hd))
        (cr_mul_neg_neg C (C.valid_mul hΔinv hb) (C.valid_mul hΔinv hd))
        (cr_mul4_swap C hΔinv hb hΔinv hd)
    have h3 : R.eq (R.add (R.mul a' e') (R.neg (R.mul b' d')))
        (R.mul (R.mul Δinv Δinv) (R.add (R.mul a e) (R.neg (R.mul b d)))) :=
      C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul hΔinv hΔinv) (C.valid_mul ha he))
          (C.valid_neg (C.valid_mul (C.valid_mul hΔinv hΔinv) (C.valid_mul hb hd))))
        (C.add_congr h1 (C.neg_congr h2))
        (C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul hΔinv hΔinv) (C.valid_mul ha he))
            (C.valid_mul (C.valid_mul hΔinv hΔinv) (C.valid_neg (C.valid_mul hb hd))))
          (C.add_congr (C.eq_refl _) (C.eq_symm (cr_mul_neg C (C.valid_mul hΔinv hΔinv) (C.valid_mul hb hd))))
          (C.eq_symm (C.left_distrib (R.mul Δinv Δinv) (R.mul a e) (R.neg (R.mul b d)))))
    have h4 : R.eq (R.mul (R.mul Δinv Δinv) (R.add (R.mul a e) (R.neg (R.mul b d)))) Δinv :=
      C.eq_trans (C.valid_mul hΔinv (C.valid_mul hΔinv hΔv)) (C.mul_assoc Δinv Δinv _)
        (C.eq_trans (C.valid_mul hΔinv C.valid_one) (C.mul_congr (C.eq_refl Δinv) hΔ2) (C.mul_one Δinv))
    exact isUnit_congr C ⟨hΔinv, R.add (R.mul a e) (R.neg (R.mul b d)), hΔv, hΔ2, hΔ1⟩
      (C.valid_add (C.valid_mul ha' he') (C.valid_neg (C.valid_mul hb' hd')))
      (C.eq_symm (C.eq_trans (C.valid_mul (C.valid_mul hΔinv hΔinv) hΔv) h3 h4))
  have hinv : ∀ i j,
      R.eq (φ.invF.coeff R i j) (if i = 1 ∧ j = 0 then a' else if i = 0 ∧ j = 1 then b' else if i = 0 ∧ j = 0 then c' else R.zero) ∧
      R.eq (φ.invG.coeff R i j) (if i = 1 ∧ j = 0 then d' else if i = 0 ∧ j = 1 then e' else if i = 0 ∧ j = 0 then u' else R.zero) := by
    intro i j
    let x := φ.invF.coeff R i j
    let y := φ.invG.coeff R i j
    have hx : R.valid x := φ.valid_invF i j
    have hy : R.valid y := φ.valid_invG i j
    have hLyij := hLy i j
    have hLzij := hLz i j
    have hYij : (Poly2.Y R).coeff R i j = if i = 1 ∧ j = 0 then R.one else R.zero := qo i j
    have hZij : (Poly2.Z R).coeff R i j = if i = 0 ∧ j = 1 then R.one else R.zero := zH i j
    have hcij : (Poly2.const R c).coeff R i j = if i = 0 ∧ j = 0 then c else R.zero := qY c i j
    have huij : (Poly2.const R u).coeff R i j = if i = 0 ∧ j = 0 then u else R.zero := qY u i j
    have h1 : R.eq (R.add (R.add (R.mul a x) (R.mul b y)) ((Poly2.const R c).coeff R i j)) ((Poly2.Y R).coeff R i j) := by
      have ha1 := qZ C (Poly2.add R (Poly2.mul R (Poly2.const R a) φ.invF) (Poly2.mul R (Poly2.const R b) φ.invG)) (Poly2.const R c) i j
      have ha2 := qZ C (Poly2.mul R (Poly2.const R a) φ.invF) (Poly2.mul R (Poly2.const R b) φ.invG) i j
      have hma := qW C ha φ.valid_invF i j
      have hmb := qW C hb φ.valid_invG i j
      have hma_v := qB C (qA C ha) φ.valid_invF
      have hmb_v := qB C (qA C hb) φ.valid_invG
      exact C.eq_trans (qE C (qE C hma_v hmb_v) (qA C hc0) i j)
        (C.eq_symm (C.eq_trans (C.valid_add (qE C hma_v hmb_v i j) (qA C hc0 i j)) ha1
          (C.add_congr (C.eq_trans (C.valid_add (hma_v i j) (hmb_v i j)) ha2 (C.add_congr hma hmb)) (C.eq_refl _)))) hLyij
    have h2 : R.eq (R.add (R.add (R.mul d x) (R.mul e y)) ((Poly2.const R u).coeff R i j)) ((Poly2.Z R).coeff R i j) := by
      have ha1 := qZ C (Poly2.add R (Poly2.mul R (Poly2.const R d) φ.invF) (Poly2.mul R (Poly2.const R e) φ.invG)) (Poly2.const R u) i j
      have ha2 := qZ C (Poly2.mul R (Poly2.const R d) φ.invF) (Poly2.mul R (Poly2.const R e) φ.invG) i j
      have hmd := qW C hd φ.valid_invF i j
      have hme := qW C he φ.valid_invG i j
      have hmd_v := qB C (qA C hd) φ.valid_invF
      have hme_v := qB C (qA C he) φ.valid_invG
      exact C.eq_trans (qE C (qE C hmd_v hme_v) (qA C hu) i j)
        (C.eq_symm (C.eq_trans (C.valid_add (qE C hmd_v hme_v i j) (qA C hu i j)) ha1
          (C.add_congr (C.eq_trans (C.valid_add (hmd_v i j) (hme_v i j)) ha2 (C.add_congr hmd hme)) (C.eq_refl _)))) hLzij
    have cramer : ∀ {r1 r2 : S} (_hr1 : R.valid r1) (_hr2 : R.valid r2),
        R.eq (R.add (R.mul a x) (R.mul b y)) r1 →
        R.eq (R.add (R.mul d x) (R.mul e y)) r2 →
        R.eq x (R.mul Δinv (R.add (R.mul e r1) (R.neg (R.mul b r2)))) ∧
        R.eq y (R.mul Δinv (R.add (R.mul a r2) (R.neg (R.mul d r1)))) := by
      intro r1 r2 _hr1 _hr2 heq1 heq2
      constructor
      · have hL : R.eq (R.mul (R.add (R.mul a e) (R.neg (R.mul b d))) x)
            (R.add (R.mul e r1) (R.neg (R.mul b r2))) := by
          have s1 := C.mul_congr (C.eq_refl e) heq1
          have s2 := C.mul_congr (C.eq_refl b) heq2
          have s1' := C.eq_trans (C.valid_mul he (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)))
            (C.eq_symm (C.left_distrib e (R.mul a x) (R.mul b y))) s1
          have s2' := C.eq_trans (C.valid_mul hb (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)))
            (C.eq_symm (C.left_distrib b (R.mul d x) (R.mul e y))) s2
          have hbe : R.eq (R.mul e (R.mul b y)) (R.mul b (R.mul e y)) :=
            C.eq_trans (C.valid_mul (C.valid_mul he hb) hy) (C.eq_symm (C.mul_assoc e b y))
              (C.eq_trans (C.valid_mul (C.valid_mul hb he) hy) (C.mul_congr (C.mul_comm e b) (C.eq_refl y))
                (C.mul_assoc b e y))
          have hax : R.eq (R.mul e (R.mul a x)) (R.mul (R.mul a e) x) :=
            C.eq_trans (C.valid_mul (C.valid_mul he ha) hx) (C.eq_symm (C.mul_assoc e a x))
              (C.mul_congr (C.mul_comm e a) (C.eq_refl x))
          have hdx : R.eq (R.mul b (R.mul d x)) (R.mul (R.mul b d) x) := C.eq_symm (C.mul_assoc b d x)
          have sc1 := C.eq_trans (C.valid_add (C.valid_mul he (C.valid_mul hb hy)) (C.valid_mul he (C.valid_mul ha hx)))
            (C.add_comm _ _) (C.add_congr hbe hax)
          have sc2 := C.eq_trans (C.valid_add (C.valid_mul hb (C.valid_mul he hy)) (C.valid_mul hb (C.valid_mul hd hx)))
            (C.add_comm _ _) (C.add_congr (C.eq_refl _) hdx)
          have sub := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hb (C.valid_mul he hy)) (C.valid_mul (C.valid_mul ha he) hx))
              (C.valid_neg (C.valid_add (C.valid_mul hb (C.valid_mul he hy)) (C.valid_mul (C.valid_mul hb hd) hx))))
            (C.eq_symm (cr_sub_cancel_add C (C.valid_mul hb (C.valid_mul he hy))
              (C.valid_mul (C.valid_mul ha he) hx) (C.valid_mul (C.valid_mul hb hd) hx)))
            (C.add_congr (C.eq_trans (C.valid_add (C.valid_mul he (C.valid_mul ha hx)) (C.valid_mul he (C.valid_mul hb hy)))
              (C.eq_symm sc1) s1')
              (C.neg_congr (C.eq_trans (C.valid_add (C.valid_mul hb (C.valid_mul hd hx)) (C.valid_mul hb (C.valid_mul he hy)))
                (C.eq_symm sc2) s2')))
          exact C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul ha he) hx) (C.valid_neg (C.valid_mul (C.valid_mul hb hd) hx)))
            (C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul ha he) hx) (C.valid_mul (C.valid_neg (C.valid_mul hb hd)) hx))
              (C.right_distrib (R.mul a e) (R.neg (R.mul b d)) x (C.valid_mul ha he) (C.valid_neg (C.valid_mul hb hd)) hx)
              (C.add_congr (C.eq_refl _) (cr_neg_mul C (C.valid_mul hb hd) hx))) sub
        exact C.eq_trans (C.valid_mul C.valid_one hx) (C.eq_symm (C.one_mul x))
          (C.eq_trans (C.valid_mul (C.valid_mul hΔinv hΔv) hx) (C.mul_congr (C.eq_symm hΔ2) (C.eq_refl x))
            (C.eq_trans (C.valid_mul hΔinv (C.valid_mul hΔv hx)) (C.mul_assoc Δinv _ x)
              (C.mul_congr (C.eq_refl Δinv) hL)))
      · have hL : R.eq (R.mul (R.add (R.mul a e) (R.neg (R.mul b d))) y)
            (R.add (R.mul a r2) (R.neg (R.mul d r1))) := by
          have s1 := C.mul_congr (C.eq_refl a) heq2
          have s2 := C.mul_congr (C.eq_refl d) heq1
          have s1' := C.eq_trans (C.valid_mul ha (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)))
            (C.eq_symm (C.left_distrib a (R.mul d x) (R.mul e y))) s1
          have s2' := C.eq_trans (C.valid_mul hd (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)))
            (C.eq_symm (C.left_distrib d (R.mul a x) (R.mul b y))) s2
          have had : R.eq (R.mul a (R.mul d x)) (R.mul d (R.mul a x)) :=
            C.eq_trans (C.valid_mul (C.valid_mul ha hd) hx) (C.eq_symm (C.mul_assoc a d x))
              (C.eq_trans (C.valid_mul (C.valid_mul hd ha) hx) (C.mul_congr (C.mul_comm a d) (C.eq_refl x))
                (C.mul_assoc d a x))
          have hay : R.eq (R.mul a (R.mul e y)) (R.mul (R.mul a e) y) := C.eq_symm (C.mul_assoc a e y)
          have hdy : R.eq (R.mul d (R.mul b y)) (R.mul (R.mul b d) y) :=
            C.eq_trans (C.valid_mul (C.valid_mul hd hb) hy) (C.eq_symm (C.mul_assoc d b y))
              (C.mul_congr (C.mul_comm d b) (C.eq_refl y))
          have sc1 := C.add_congr had hay
          have sc2 := C.add_congr (C.eq_refl (R.mul d (R.mul a x))) hdy
          have sub := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd (C.valid_mul ha hx)) (C.valid_mul (C.valid_mul ha he) hy))
              (C.valid_neg (C.valid_add (C.valid_mul hd (C.valid_mul ha hx)) (C.valid_mul (C.valid_mul hb hd) hy))))
            (C.eq_symm (cr_sub_cancel_add C (C.valid_mul hd (C.valid_mul ha hx))
              (C.valid_mul (C.valid_mul ha he) hy) (C.valid_mul (C.valid_mul hb hd) hy)))
            (C.add_congr (C.eq_trans (C.valid_add (C.valid_mul ha (C.valid_mul hd hx)) (C.valid_mul ha (C.valid_mul he hy)))
              (C.eq_symm sc1) s1')
              (C.neg_congr (C.eq_trans (C.valid_add (C.valid_mul hd (C.valid_mul ha hx)) (C.valid_mul hd (C.valid_mul hb hy)))
                (C.eq_symm sc2) s2')))
          exact C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul ha he) hy) (C.valid_neg (C.valid_mul (C.valid_mul hb hd) hy)))
            (C.eq_trans (C.valid_add (C.valid_mul (C.valid_mul ha he) hy) (C.valid_mul (C.valid_neg (C.valid_mul hb hd)) hy))
              (C.right_distrib (R.mul a e) (R.neg (R.mul b d)) y (C.valid_mul ha he) (C.valid_neg (C.valid_mul hb hd)) hy)
              (C.add_congr (C.eq_refl _) (cr_neg_mul C (C.valid_mul hb hd) hy))) sub
        exact C.eq_trans (C.valid_mul C.valid_one hy) (C.eq_symm (C.one_mul y))
          (C.eq_trans (C.valid_mul (C.valid_mul hΔinv hΔv) hy) (C.mul_congr (C.eq_symm hΔ2) (C.eq_refl y))
            (C.eq_trans (C.valid_mul hΔinv (C.valid_mul hΔv hy)) (C.mul_assoc Δinv _ y)
              (C.mul_congr (C.eq_refl Δinv) hL)))
    rw [hYij, hcij] at h1
    rw [hZij, huij] at h2
    by_cases h10 : i = 1 ∧ j = 0
    · have hn01 : ¬(i = 0 ∧ j = 1) := by omega
      have hn00 : ¬(i = 0 ∧ j = 0) := by omega
      simp only [if_pos h10, if_neg hn01, if_neg hn00] at h1 h2 ⊢
      have h1' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) C.valid_zero)
        (C.eq_symm (C.add_zero _)) h1
      have h2' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) C.valid_zero)
        (C.eq_symm (C.add_zero _)) h2
      rcases cramer C.valid_one C.valid_zero h1' h2' with ⟨hx1, hy1⟩
      refine ⟨C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul he C.valid_one) (C.valid_neg (C.valid_mul hb C.valid_zero)))) hx1
        (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add he C.valid_zero)
          (C.add_congr (C.mul_one e) (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.mul_zero b)) (zm C)))
          (C.add_zero e))),
        C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul ha C.valid_zero) (C.valid_neg (C.valid_mul hd C.valid_one)))) hy1
          (C.eq_trans (C.valid_mul hΔinv (C.valid_neg hd))
            (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add C.valid_zero (C.valid_neg hd))
              (C.add_congr (C.mul_zero a) (C.neg_congr (C.mul_one d))) (C.zero_add (R.neg d))))
            (cr_mul_neg C hΔinv hd))⟩
    · by_cases h01 : i = 0 ∧ j = 1
      · have hn00 : ¬(i = 0 ∧ j = 0) := by omega
        simp only [if_neg h10, if_pos h01, if_neg hn00] at h1 h2 ⊢
        have h1' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) C.valid_zero)
          (C.eq_symm (C.add_zero _)) h1
        have h2' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) C.valid_zero)
          (C.eq_symm (C.add_zero _)) h2
        rcases cramer C.valid_zero C.valid_one h1' h2' with ⟨hx1, hy1⟩
        refine ⟨C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul he C.valid_zero) (C.valid_neg (C.valid_mul hb C.valid_one)))) hx1
          (C.eq_trans (C.valid_mul hΔinv (C.valid_neg hb))
            (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add C.valid_zero (C.valid_neg hb))
              (C.add_congr (C.mul_zero e) (C.neg_congr (C.mul_one b))) (C.zero_add (R.neg b))))
            (cr_mul_neg C hΔinv hb)),
          C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul ha C.valid_one) (C.valid_neg (C.valid_mul hd C.valid_zero)))) hy1
            (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add ha C.valid_zero)
              (C.add_congr (C.mul_one a) (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.mul_zero d)) (zm C)))
              (C.add_zero a)))⟩
      · by_cases h00 : i = 0 ∧ j = 0
        · simp only [if_neg h10, if_neg h01, if_pos h00] at h1 h2 ⊢
          have h1' : R.eq (R.add (R.mul a x) (R.mul b y)) (R.neg c) :=
            C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) C.valid_zero)
              (C.eq_symm (C.add_zero _))
              (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) (C.valid_add hc0 (C.valid_neg hc0)))
                (C.add_congr (C.eq_refl _) (C.eq_symm (C.add_neg c)))
                (C.eq_trans (C.valid_add (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) hc0) (C.valid_neg hc0))
                  (C.eq_symm (C.add_assoc _ c (R.neg c)))
                  (C.eq_trans (C.valid_add C.valid_zero (C.valid_neg hc0)) (C.add_congr h1 (C.eq_refl _)) (C.zero_add _))))
          have h2' : R.eq (R.add (R.mul d x) (R.mul e y)) (R.neg u) :=
            C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) C.valid_zero)
              (C.eq_symm (C.add_zero _))
              (C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) (C.valid_add hu (C.valid_neg hu)))
                (C.add_congr (C.eq_refl _) (C.eq_symm (C.add_neg u)))
                (C.eq_trans (C.valid_add (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) hu) (C.valid_neg hu))
                  (C.eq_symm (C.add_assoc _ u (R.neg u)))
                  (C.eq_trans (C.valid_add C.valid_zero (C.valid_neg hu)) (C.add_congr h2 (C.eq_refl _)) (C.zero_add _))))
          rcases cramer (C.valid_neg hc0) (C.valid_neg hu) h1' h2' with ⟨hx1, hy1⟩
          refine ⟨C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul he (C.valid_neg hc0)) (C.valid_neg (C.valid_mul hb (C.valid_neg hu))))) hx1
            (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add (C.valid_neg (C.valid_mul he hc0)) (C.valid_mul hb hu))
              (C.add_congr (cr_mul_neg C he hc0)
                (C.eq_trans (C.valid_neg (C.valid_neg (C.valid_mul hb hu))) (C.neg_congr (cr_mul_neg C hb hu)) (cr_neg_neg C (C.valid_mul hb hu))))
              (C.add_comm _ _))),
            C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul ha (C.valid_neg hu)) (C.valid_neg (C.valid_mul hd (C.valid_neg hc0))))) hy1
              (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add (C.valid_neg (C.valid_mul ha hu)) (C.valid_mul hd hc0))
                (C.add_congr (cr_mul_neg C ha hu)
                  (C.eq_trans (C.valid_neg (C.valid_neg (C.valid_mul hd hc0))) (C.neg_congr (cr_mul_neg C hd hc0)) (cr_neg_neg C (C.valid_mul hd hc0))))
                (C.add_comm _ _)))⟩
        · simp only [if_neg h10, if_neg h01, if_neg h00] at h1 h2 ⊢
          have h1' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul ha hx) (C.valid_mul hb hy)) C.valid_zero)
            (C.eq_symm (C.add_zero _)) h1
          have h2' := C.eq_trans (C.valid_add (C.valid_add (C.valid_mul hd hx) (C.valid_mul he hy)) C.valid_zero)
            (C.eq_symm (C.add_zero _)) h2
          rcases cramer C.valid_zero C.valid_zero h1' h2' with ⟨hx1, hy1⟩
          refine ⟨C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul he C.valid_zero) (C.valid_neg (C.valid_mul hb C.valid_zero)))) hx1
            (C.eq_trans (C.valid_mul hΔinv C.valid_zero)
              (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
                (C.add_congr (C.mul_zero e) (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.mul_zero b)) (zm C)))
                (C.add_zero R.zero))) (C.mul_zero Δinv)),
            C.eq_trans (C.valid_mul hΔinv (C.valid_add (C.valid_mul ha C.valid_zero) (C.valid_neg (C.valid_mul hd C.valid_zero)))) hy1
              (C.eq_trans (C.valid_mul hΔinv C.valid_zero)
                (C.mul_congr (C.eq_refl Δinv) (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
                  (C.add_congr (C.mul_zero a) (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.mul_zero d)) (zm C)))
                  (C.add_zero R.zero))) (C.mul_zero Δinv))⟩
  refine ⟨a', b', c', d', e', u', ha', hb', hc', hd', he', hu', hdet', ?_, ?_⟩
  · intro i j
    exact C.eq_trans (by split <;> [exact ha'; split <;> [exact hb'; split <;> [exact hc'; exact C.valid_zero]]])
      (hinv i j).1 (C.eq_symm (p2_coeff_lin C ha' hb' hc' i j))
  · intro i j
    exact C.eq_trans (by split <;> [exact hd'; split <;> [exact he'; split <;> [exact hu'; exact C.valid_zero]]])
      (hinv i j).2 (C.eq_symm (p2_coeff_lin C hd' he' hu' i j))

private theorem isJonq_symm {S : Type} {R : RingOps S} (C : CRing R)
    {φ : Poly2Aut R} (hφ : φ.IsJonq) : φ.symm.IsJonq := by
  rcases hφ with ⟨α, β, γ, P, hα, hβ, hγ, hP, hPZ, hf, hg⟩
  rcases hα with ⟨hαv, αinv, hαinv, hα1, hα2⟩
  rcases hγ with ⟨hγv, γinv, hγinv, hγ1, hγ2⟩
  have hca := qA C hαv
  have hcai := qA C hαinv
  have hcb := qA C hβ
  have hcg := qA C hγv
  have hcgi := qA C hγinv
  have hY := qM C
  have hZ := qL C
  have hF1 := qE C (qB C hca hY) hcb
  have hG1 := qE C (qB C hcg hZ) hP
  have hLy : Poly2.Eq R (Poly2.add R (Poly2.mul R (Poly2.const R α) φ.invF) (Poly2.const R β)) (Poly2.Y R) := by
    have s1 := qT C φ.valid_invF φ.valid_invG φ.valid_f φ.valid_invF φ.valid_invG hF1 (qF C _) (qF C _) hf
    have s2 := zC C φ.valid_invF φ.valid_invG (qB C hca hY) hcb
    have s3 := qD C (qB C hca (qC C φ.valid_invF φ.valid_invG hY))
      (qg C φ.valid_invF φ.valid_invG hαv hY)
      (qN C hca (qC C φ.valid_invF φ.valid_invG hY) hca φ.valid_invF (qF C _) (qq C φ.valid_invF φ.valid_invG))
    have s4 := qD C (qC C φ.valid_invF φ.valid_invG hF1) s1
      (qD C (qE C (qC C φ.valid_invF φ.valid_invG (qB C hca hY))
          (qC C φ.valid_invF φ.valid_invG hcb)) s2
        (qP C (qC C φ.valid_invF φ.valid_invG (qB C hca hY))
          (qC C φ.valid_invF φ.valid_invG hcb)
          (qB C hca φ.valid_invF) hcb s3 (zn C φ.valid_invF φ.valid_invG hβ)))
    exact qD C (qC C φ.valid_invF φ.valid_invG φ.valid_f) (qK C s4) φ.left_y
  have hconst_one : Poly2.Eq R (Poly2.const R R.one) (Poly2.one R) := fun i j => by
    rw [qY, p2_coeff_one]; exact C.eq_refl _
  have hinvF : Poly2.Eq R φ.invF
      (Poly2.add R (Poly2.mul R (Poly2.const R αinv) (Poly2.Y R)) (Poly2.const R (R.neg (R.mul αinv β)))) := by
    have hmul := qN C hcai (qE C (qB C hca φ.valid_invF) hcb)
      hcai hY (qF C _) hLy
    have hcaib := qA C (C.valid_mul hαinv hβ)
    have hncaib := qA C (C.valid_neg (C.valid_mul hαinv hβ))
    have hL : Poly2.Eq R (Poly2.mul R (Poly2.const R αinv) (Poly2.add R (Poly2.mul R (Poly2.const R α) φ.invF) (Poly2.const R β)))
        (Poly2.add R φ.invF (Poly2.const R (R.mul αinv β))) :=
      qD C (qE C (qB C hcai (qB C hca φ.valid_invF)) (qB C hcai hcb))
        (zV C hcai (qB C hca φ.valid_invF) hcb)
        (qP C (qB C hcai (qB C hca φ.valid_invF)) (qB C hcai hcb)
          φ.valid_invF hcaib
          (qD C (qB C (qB C hcai hca) φ.valid_invF)
            (qK C (qh C hcai hca φ.valid_invF))
            (qD C (qB C (qA C C.valid_one) φ.valid_invF)
              (qN C (qB C hcai hca) φ.valid_invF (qA C C.valid_one) φ.valid_invF
                (qD C (qA C (C.valid_mul hαinv hαv)) (qK C (zN C hαinv hαv))
                  (qf C hα2)) (qF C _))
              (qD C (qB C (qU C) φ.valid_invF)
                (qN C (qA C C.valid_one) φ.valid_invF (qU C) φ.valid_invF hconst_one (qF C _))
                (zK C φ.valid_invF))))
          (qK C (zN C hαinv hβ)))
    have hsum := qD C (qB C hcai (qE C (qB C hca φ.valid_invF) hcb))
      (qK C hL) hmul
    have hnegc : Poly2.Eq R (Poly2.add R (Poly2.const R (R.mul αinv β)) (Poly2.const R (R.neg (R.mul αinv β)))) (Poly2.zero R) :=
      qD C (qA C (C.valid_add (C.valid_mul hαinv hβ) (C.valid_neg (C.valid_mul hαinv hβ))))
        (qK C (zf C (C.valid_mul hαinv hβ) (C.valid_neg (C.valid_mul hαinv hβ))))
        (qD C (qA C C.valid_zero) (qf C (C.add_neg (R.mul αinv β))) (qp C))
    exact qD C (qE C φ.valid_invF (qI C)) (qK C (qr C φ.valid_invF))
      (qD C (qE C φ.valid_invF (qE C hcaib hncaib))
        (qP C φ.valid_invF (qI C) φ.valid_invF (qE C hcaib hncaib) (qF C _) (qK C hnegc))
        (qD C (qE C (qE C φ.valid_invF hcaib) hncaib)
          (qK C (qz C φ.valid_invF hcaib hncaib))
          (qP C (qE C φ.valid_invF hcaib) hncaib (qB C hcai hY) hncaib hsum (qF C _))))
  have hsubP := qC C φ.valid_invF φ.valid_invG hP
  have hLz : Poly2.Eq R (Poly2.add R (Poly2.mul R (Poly2.const R γ) φ.invG) (Poly2.subst R φ.invF φ.invG P)) (Poly2.Z R) := by
    have s1 := qT C φ.valid_invF φ.valid_invG φ.valid_g φ.valid_invF φ.valid_invG hG1 (qF C _) (qF C _) hg
    have s2 := zC C φ.valid_invF φ.valid_invG (qB C hcg hZ) hP
    have s3 := qD C (qB C hcg (qC C φ.valid_invF φ.valid_invG hZ))
      (qg C φ.valid_invF φ.valid_invG hγv hZ)
      (qN C hcg (qC C φ.valid_invF φ.valid_invG hZ) hcg φ.valid_invG (qF C _) (qs C φ.valid_invF φ.valid_invG))
    have s4 := qD C (qC C φ.valid_invF φ.valid_invG hG1) s1
      (qD C (qE C (qC C φ.valid_invF φ.valid_invG (qB C hcg hZ)) hsubP) s2
        (qP C (qC C φ.valid_invF φ.valid_invG (qB C hcg hZ)) hsubP
          (qB C hcg φ.valid_invG) hsubP s3 (qF C _)))
    exact qD C (qC C φ.valid_invF φ.valid_invG φ.valid_g) (qK C s4) φ.left_z
  let Q0 := Poly2.mul R (Poly2.const R γinv) (Poly2.subst R φ.invF φ.invG P)
  let Q := Poly2.neg R Q0
  have hQ0 : Poly2.Valid R Q0 := qB C hcgi hsubP
  have hQ : Poly2.Valid R Q := qn C hQ0
  have hinvFZ : ∀ i j, 0 < j → R.eq (φ.invF.coeff R i j) R.zero := by
    intro i j hj
    have h1 := hinvF i j
    have h2 := qZ C (Poly2.mul R (Poly2.const R αinv) (Poly2.Y R)) (Poly2.const R (R.neg (R.mul αinv β))) i j
    have h3 := qW C hαinv hY i j
    rw [qo, if_neg (by omega)] at h3
    have h4 : (Poly2.const R (R.neg (R.mul αinv β))).coeff R i j = R.zero := by rw [qY, if_neg (by omega)]
    rw [h4] at h2
    exact C.eq_trans (qE C (qB C hcai hY) (qA C (C.valid_neg (C.valid_mul hαinv hβ))) i j) h1
      (C.eq_trans (C.valid_add (qB C hcai hY i j) C.valid_zero) h2
        (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.add_congr (C.eq_trans (C.valid_mul hαinv C.valid_zero) h3 (C.mul_zero αinv)) (C.eq_refl R.zero))
          (C.add_zero R.zero)))
  refine ⟨αinv, R.neg (R.mul αinv β), γinv, Q,
    ⟨hαinv, α, hαv, hα2, hα1⟩, C.valid_neg (C.valid_mul hαinv hβ), ⟨hγinv, γ, hγv, hγ2, hγ1⟩, hQ, ?_, hinvF, ?_⟩
  · intro i j hj
    have h1 := p2_coeff_neg C Q0 i j
    have h2 := qW C hγinv hsubP i j
    have h3 := p2_subst_no_Z C φ.valid_invF φ.valid_invG hP hinvFZ hPZ i j hj
    exact C.eq_trans (C.valid_neg (hQ0 i j)) h1
      (C.eq_trans (C.valid_neg C.valid_zero)
        (C.neg_congr (C.eq_trans (C.valid_mul hγinv (hsubP i j)) h2
          (C.eq_trans (C.valid_mul hγinv C.valid_zero) (C.mul_congr (C.eq_refl γinv) h3) (C.mul_zero γinv))))
        (zm C))
  · have hmul := qN C hcgi (qE C (qB C hcg φ.valid_invG) hsubP)
      hcgi hZ (qF C _) hLz
    have hL : Poly2.Eq R (Poly2.mul R (Poly2.const R γinv) (Poly2.add R (Poly2.mul R (Poly2.const R γ) φ.invG)
        (Poly2.subst R φ.invF φ.invG P))) (Poly2.add R φ.invG Q0) :=
      qD C (qE C (qB C hcgi (qB C hcg φ.valid_invG)) hQ0)
        (zV C hcgi (qB C hcg φ.valid_invG) hsubP)
        (qP C (qB C hcgi (qB C hcg φ.valid_invG)) hQ0 φ.valid_invG hQ0
          (qD C (qB C (qB C hcgi hcg) φ.valid_invG)
            (qK C (qh C hcgi hcg φ.valid_invG))
            (qD C (qB C (qA C C.valid_one) φ.valid_invG)
              (qN C (qB C hcgi hcg) φ.valid_invG (qA C C.valid_one) φ.valid_invG
                (qD C (qA C (C.valid_mul hγinv hγv)) (qK C (zN C hγinv hγv))
                  (qf C hγ2)) (qF C _))
              (qD C (qB C (qU C) φ.valid_invG)
                (qN C (qA C C.valid_one) φ.valid_invG (qU C) φ.valid_invG hconst_one (qF C _))
                (zK C φ.valid_invG))))
          (qF C _))
    have hsum := qD C (qB C hcgi (qE C (qB C hcg φ.valid_invG) hsubP))
      (qK C hL) hmul
    exact qD C (qE C φ.valid_invG (qI C)) (qK C (qr C φ.valid_invG))
      (qD C (qE C φ.valid_invG (qE C hQ0 hQ))
        (qP C φ.valid_invG (qI C) φ.valid_invG (qE C hQ0 hQ) (qF C _) (qK C (p2_add_neg C hQ0)))
        (qD C (qE C (qE C φ.valid_invG hQ0) hQ)
          (qK C (qz C φ.valid_invG hQ0 hQ))
          (qP C (qE C φ.valid_invG hQ0) hQ (qB C hcgi hZ) hQ hsum (qF C _))))

private theorem zq {S : Type} {R : RingOps S} (C : CRing R)
    {φ : Poly2Aut R} (hφ : φ.IsBorel) : φ.symm.IsBorel :=
  ⟨isAffine_symm C hφ.1, isJonq_symm C hφ.2⟩

/-! ### Section 6B: Constructive Borel Decidability, Tame Reduction over `k[x]`, and Rightmost-Jonq Uniqueness over `k(x)` -/

private theorem isBorel_dec_of_affine_gen {S : Type} {R : RingOps S} (C : CRing R)
    (isZero : S → Bool) (hisZero : ∀ x, R.valid x → (isZero x = true ↔ R.eq x R.zero))
    {φ : Poly2Aut R} (haff : φ.IsAffine) : φ.IsBorel ∨ ¬ φ.IsBorel := by
  rcases haff with ⟨a, b, c, d, e, u, ha, hb, hc0, hd, he, hu, hdet, hf, hg⟩
  cases hbz : isZero b
  · right
    intro hB
    rcases hB.2 with ⟨α, β, γ, P, hα, hβ, _, _, _, hfJ, _⟩
    have h01A := C.eq_trans (qE C (qE C (qB C (qA C ha) (qM C))
        (qB C (qA C hb) (qL C))) (qA C hc0) 0 1)
      (hf 0 1) (p2_coeff_lin C ha hb hc0 0 1)
    rw [if_neg (by omega), if_pos (by omega)] at h01A
    have h01J : R.eq (φ.f.coeff R 0 1) R.zero := by
      have h1 := hfJ 0 1
      have h2 := qZ C (Poly2.mul R (Poly2.const R α) (Poly2.Y R)) (Poly2.const R β) 0 1
      have h3 := qW C hα.1 (qM C) 0 1
      rw [qo, if_neg (by omega)] at h3
      have h4 : (Poly2.const R β).coeff R 0 1 = R.zero := by rw [qY, if_neg (by omega)]
      rw [h4] at h2
      exact C.eq_trans (qE C (qB C (qA C hα.1) (qM C)) (qA C hβ) 0 1) h1
        (C.eq_trans (C.valid_add (qB C (qA C hα.1) (qM C) 0 1) C.valid_zero) h2
          (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
            (C.add_congr (C.eq_trans (C.valid_mul hα.1 C.valid_zero) h3 (C.mul_zero α)) (C.eq_refl R.zero))
            (C.add_zero R.zero)))
    have hb0 : R.eq b R.zero := C.eq_trans (φ.valid_f 0 1) (C.eq_symm h01A) h01J
    have htrue := (hisZero b hb).2 hb0
    rw [hbz] at htrue
    exact Bool.false_ne_true htrue
  · left
    have hb0 : R.eq b R.zero := (hisZero b hb).1 hbz
    have hdet_ae : R.eq (R.add (R.mul a e) (R.neg (R.mul b d))) (R.mul a e) :=
      C.eq_trans (C.valid_add (C.valid_mul ha he) C.valid_zero)
        (C.add_congr (C.eq_refl (R.mul a e))
          (C.eq_trans (C.valid_neg C.valid_zero)
            (C.neg_congr (C.eq_trans (C.valid_mul C.valid_zero hd) (C.mul_congr hb0 (C.eq_refl d)) (C.zero_mul d)))
            (zm C)))
        (C.add_zero (R.mul a e))
    have hae_unit : Poly2Aut.IsUnit R (R.mul a e) := isUnit_congr C hdet (C.valid_mul ha he) hdet_ae
    rcases hae_unit with ⟨_, w, hw, hw1, _⟩
    have ha_unit : Poly2Aut.IsUnit R a := by
      have h1 : R.eq (R.mul a (R.mul e w)) R.one :=
        C.eq_trans (C.valid_mul (C.valid_mul ha he) hw) (C.eq_symm (C.mul_assoc a e w)) hw1
      exact ⟨ha, R.mul e w, C.valid_mul he hw, h1, C.eq_trans (C.valid_mul ha (C.valid_mul he hw)) (C.mul_comm _ a) h1⟩
    have he_unit : Poly2Aut.IsUnit R e := by
      have h1 : R.eq (R.mul e (R.mul a w)) R.one :=
        C.eq_trans (C.valid_mul (C.valid_mul he ha) hw) (C.eq_symm (C.mul_assoc e a w))
          (C.eq_trans (C.valid_mul (C.valid_mul ha he) hw) (C.mul_congr (C.mul_comm e a) (C.eq_refl w)) hw1)
      exact ⟨he, R.mul a w, C.valid_mul ha hw, h1, C.eq_trans (C.valid_mul he (C.valid_mul ha hw)) (C.mul_comm _ e) h1⟩
    refine ⟨⟨a, b, c, d, e, u, ha, hb, hc0, hd, he, hu, hdet, hf, hg⟩, ?_⟩
    let P := Poly2.add R (Poly2.mul R (Poly2.const R d) (Poly2.Y R)) (Poly2.const R u)
    have hP : Poly2.Valid R P := qE C (qB C (qA C hd) (qM C)) (qA C hu)
    refine ⟨a, c, e, P, ha_unit, hc0, he_unit, hP, ?_, ?_, ?_⟩
    · intro i j hj
      have h1 := qZ C (Poly2.mul R (Poly2.const R d) (Poly2.Y R)) (Poly2.const R u) i j
      have h2 := qW C hd (qM C) i j
      rw [qo, if_neg (by omega)] at h2
      have h3 : (Poly2.const R u).coeff R i j = R.zero := by rw [qY, if_neg (by omega)]
      rw [h3] at h1
      exact C.eq_trans (C.valid_add (qB C (qA C hd) (qM C) i j) C.valid_zero) h1
        (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.add_congr (C.eq_trans (C.valid_mul hd C.valid_zero) h2 (C.mul_zero d)) (C.eq_refl R.zero))
          (C.add_zero R.zero))
    · have haY := qB C (qA C ha) (qM C)
      have hbZ := qB C (qA C hb) (qL C)
      have hbZ0 : Poly2.Eq R (Poly2.mul R (Poly2.const R b) (Poly2.Z R)) (Poly2.zero R) :=
        qD C (qB C (qI C) (qL C))
          (qN C (qA C hb) (qL C) (qI C) (qL C)
            (qD C (qA C C.valid_zero) (qf C hb0) (qp C)) (qF C _))
          (zI C (qL C))
      exact qD C (qE C (qE C haY hbZ) (qA C hc0)) hf
        (qP C (qE C haY hbZ) (qA C hc0) haY (qA C hc0)
          (qD C (qE C haY (qI C))
            (qP C haY hbZ haY (qI C) (qF C _) hbZ0)
            (qr C haY)) (qF C _))
    · have hdY := qB C (qA C hd) (qM C)
      have heZ := qB C (qA C he) (qL C)
      have hcu := qA C hu
      exact qD C (qE C (qE C hdY heZ) hcu) hg
        (qD C (qE C (qE C heZ hdY) hcu)
          (qP C (qE C hdY heZ) hcu (qE C heZ hdY) hcu (p2_add_comm C hdY heZ) (qF C _))
          (qz C heZ hdY hcu))

private def hasHighDegY {S : Type} (R : RingOps S) (isZero : S → Bool) (P : Poly2 S) : Nat → Bool
  | 0 => false
  | n + 1 => if 2 ≤ n + 1 ∧ isZero (P.coeff R (n + 1) 0) = false then true else hasHighDegY R isZero P n

private theorem hasHighDegY_true {S : Type} (R : RingOps S) (isZero : S → Bool) (P : Poly2 S) :
    ∀ n, hasHighDegY R isZero P n = true → ∃ i, 2 ≤ i ∧ isZero (P.coeff R i 0) = false
  | 0, h => absurd h Bool.false_ne_true
  | n + 1, h => by
      unfold hasHighDegY at h
      split at h
      · next hc => exact ⟨n + 1, hc.1, hc.2⟩
      · exact hasHighDegY_true R isZero P n h

private theorem hasHighDegY_false {S : Type} (R : RingOps S) (isZero : S → Bool) (P : Poly2 S) :
    ∀ n, hasHighDegY R isZero P n = false → ∀ i, 2 ≤ i → i ≤ n → isZero (P.coeff R i 0) = true
  | 0, _, i, hi2, hi0 => by omega
  | n + 1, h, i, hi2, hin => by
      unfold hasHighDegY at h
      split at h
      · exact absurd h.symm Bool.false_ne_true
      · next hnc =>
        by_cases heq : i = n + 1
        · subst heq
          cases hz : isZero (P.coeff R (n + 1) 0)
          · exact absurd ⟨hi2, hz⟩ hnc
          · rfl
        · exact hasHighDegY_false R isZero P n h i hi2 (by omega)

private theorem isBorel_dec_of_jonq_gen {S : Type} {R : RingOps S} (C : CRing R)
    (isZero : S → Bool) (hisZero : ∀ x, R.valid x → (isZero x = true ↔ R.eq x R.zero))
    {φ : Poly2Aut R} (hjonq : φ.IsJonq) : φ.IsBorel ∨ ¬ φ.IsBorel := by
  rcases hjonq with ⟨α, β, γ, P, hα, hβ, hγ, hP, hPZ, hf, hg⟩
  cases hhd : hasHighDegY R isZero P P.bound
  · left
    have hP0 : ∀ i, 2 ≤ i → R.eq (P.coeff R i 0) R.zero := by
      intro i hi2
      by_cases hib : i ≤ P.bound
      · exact (hisZero (P.coeff R i 0) (hP i 0)).1 (hasHighDegY_false R isZero P P.bound hhd i hi2 hib)
      · rw [zp P (by omega)]; exact C.eq_refl R.zero
    refine ⟨?_, ⟨α, β, γ, P, hα, hβ, hγ, hP, hPZ, hf, hg⟩⟩
    let d := P.coeff R 1 0
    let u := P.coeff R 0 0
    have hd : R.valid d := hP 1 0
    have hu : R.valid u := hP 0 0
    have hdet : Poly2Aut.IsUnit R (R.add (R.mul α γ) (R.neg (R.mul R.zero d))) := by
      have h1 : R.eq (R.mul α γ) (R.add (R.mul α γ) (R.neg (R.mul R.zero d))) :=
        C.eq_symm (C.eq_trans (C.valid_add (C.valid_mul hα.1 hγ.1) C.valid_zero)
          (C.add_congr (C.eq_refl (R.mul α γ))
            (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.zero_mul d)) (zm C)))
          (C.add_zero (R.mul α γ)))
      exact isUnit_congr C (isUnit_mul C hα hγ)
        (C.valid_add (C.valid_mul hα.1 hγ.1) (C.valid_neg (C.valid_mul C.valid_zero hd))) h1
    refine ⟨α, R.zero, β, d, γ, u, hα.1, C.valid_zero, hβ, hd, hγ.1, hu, hdet, ?_, ?_⟩
    · have haY := qB C (qA C hα.1) (qM C)
      have h0Z := qB C (qA C C.valid_zero) (qL C)
      have h0Z0 : Poly2.Eq R (Poly2.mul R (Poly2.const R R.zero) (Poly2.Z R)) (Poly2.zero R) :=
        qD C (qB C (qI C) (qL C))
          (qN C (qA C C.valid_zero) (qL C) (qI C) (qL C)
            (qp C) (qF C _)) (zI C (qL C))
      exact qD C (qE C haY (qA C hβ)) hf
        (qP C haY (qA C hβ) (qE C haY h0Z) (qA C hβ)
          (qK C (qD C (qE C haY (qI C))
            (qP C haY h0Z haY (qI C) (qF C _) h0Z0) (qr C haY)))
          (qF C _))
    · intro i j
      have hgij := hg i j
      have hadd := qZ C (Poly2.mul R (Poly2.const R γ) (Poly2.Z R)) P i j
      have hmZ := qW C hγ.1 (qL C) i j
      rw [zH] at hmZ
      have hr := p2_coeff_lin C hd hγ.1 hu i j
      apply C.eq_trans (qE C (qB C (qA C hγ.1) (qL C)) hP i j) hgij
      apply C.eq_trans (C.valid_add (qB C (qA C hγ.1) (qL C) i j) (hP i j)) hadd
      by_cases h10 : i = 1 ∧ j = 0
      · rcases h10 with ⟨rfl, rfl⟩
        rw [if_neg (by omega)] at hmZ; rw [if_pos (by omega)] at hr
        have hL := C.eq_trans (C.valid_add C.valid_zero hd)
          (C.add_congr (C.eq_trans (C.valid_mul hγ.1 C.valid_zero) hmZ (C.mul_zero γ)) (C.eq_refl d)) (C.zero_add d)
        exact C.eq_trans hd hL (C.eq_symm hr)
      · by_cases h01 : i = 0 ∧ j = 1
        · rcases h01 with ⟨rfl, rfl⟩
          rw [if_pos (by omega)] at hmZ; rw [if_neg (by omega), if_pos (by omega)] at hr
          have hL := C.eq_trans (C.valid_add hγ.1 C.valid_zero)
            (C.add_congr (C.eq_trans (C.valid_mul hγ.1 C.valid_one) hmZ (C.mul_one γ)) (hPZ 0 1 (by omega))) (C.add_zero γ)
          exact C.eq_trans hγ.1 hL (C.eq_symm hr)
        · by_cases h00 : i = 0 ∧ j = 0
          · rcases h00 with ⟨rfl, rfl⟩
            rw [if_neg (by omega)] at hmZ; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hr
            have hL := C.eq_trans (C.valid_add C.valid_zero hu)
              (C.add_congr (C.eq_trans (C.valid_mul hγ.1 C.valid_zero) hmZ (C.mul_zero γ)) (C.eq_refl u)) (C.zero_add u)
            exact C.eq_trans hu hL (C.eq_symm hr)
          · simp only [if_neg h10, if_neg h01, if_neg h00] at hmZ hr
            have hp0 : R.eq (P.coeff R i j) R.zero := by
              by_cases hj0 : j = 0
              · subst hj0; exact hP0 i (by omega)
              · exact hPZ i j (by omega)
            have hL := C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
              (C.add_congr (C.eq_trans (C.valid_mul hγ.1 C.valid_zero) hmZ (C.mul_zero γ)) hp0) (C.add_zero R.zero)
            exact C.eq_trans C.valid_zero hL (C.eq_symm hr)
  · right
    rcases hasHighDegY_true R isZero P P.bound hhd with ⟨i, hi2, hnz⟩
    intro hB
    rcases hB.1 with ⟨a, b, c, d, e, u, ha, hb, hc0, hd, he, hu, _, _, hgA⟩
    have hgi0A : R.eq (φ.g.coeff R i 0) R.zero := by
      have h1 := C.eq_trans (qE C (qE C (qB C (qA C hd) (qM C))
          (qB C (qA C he) (qL C))) (qA C hu) i 0)
        (hgA i 0) (p2_coeff_lin C hd he hu i 0)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
      exact h1
    have hgi0J : R.eq (φ.g.coeff R i 0) (P.coeff R i 0) := by
      have h1 := hg i 0
      have h2 := qZ C (Poly2.mul R (Poly2.const R γ) (Poly2.Z R)) P i 0
      have h3 := qW C hγ.1 (qL C) i 0
      rw [zH, if_neg (by omega)] at h3
      exact C.eq_trans (qE C (qB C (qA C hγ.1) (qL C)) hP i 0) h1
        (C.eq_trans (C.valid_add (qB C (qA C hγ.1) (qL C) i 0) (hP i 0)) h2
          (C.eq_trans (C.valid_add C.valid_zero (hP i 0))
            (C.add_congr (C.eq_trans (C.valid_mul hγ.1 C.valid_zero) h3 (C.mul_zero γ)) (C.eq_refl _))
            (C.zero_add _)))
    have hp0 : R.eq (P.coeff R i 0) R.zero := C.eq_trans (φ.valid_g i 0) (C.eq_symm hgi0J) hgi0A
    have htrue := (hisZero (P.coeff R i 0) (hP i 0)).2 hp0
    rw [hnz] at htrue
    exact Bool.false_ne_true htrue

private def p1IsZero {k : Type} [Field k] [DecidableEq k] (p : Poly1 k) : Bool :=
  match decPoly1Eq p Poly1.zero with | isTrue _ => true | isFalse _ => false

private theorem p1IsZero_iff {k : Type} [Field k] [DecidableEq k] (p : Poly1 k) :
    p1IsZero p = true ↔ (P1O k).eq p (P1O k).zero := by
  unfold p1IsZero
  cases h : decPoly1Eq p Poly1.zero with
  | isTrue heq => simp; exact heq
  | isFalse hne => simp; exact hne

private theorem isBorel_dec_of_affine_p1 {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} (h : φ.IsAffine) : φ.IsBorel ∨ ¬ φ.IsBorel :=
  isBorel_dec_of_affine_gen (zs k) p1IsZero (fun p _ => p1IsZero_iff p) h

private theorem isBorel_dec_of_jonq_p1 {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} (h : φ.IsJonq) : φ.IsBorel ∨ ¬ φ.IsBorel :=
  isBorel_dec_of_jonq_gen (zs k) p1IsZero (fun p _ => p1IsZero_iff p) h

private theorem isBorel_dec_of_jonq_rf {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (RFO k)} (h : φ.IsJonq) : φ.IsBorel ∨ ¬ φ.IsBorel :=
  isBorel_dec_of_jonq_gen (qH k) rfIsZero
    (fun a _ => ⟨fun ht => rfIsZero_eq_true.1 ht, fun heq => by
      cases hz : rfIsZero a
      · exact absurd heq (rfIsZero_eq_false.1 hz)
      · rfl⟩) h

private theorem zi {S : Type} {R : RingOps S} :
    ∀ {x : Poly2Aut R} {rest : List (Poly2Aut R)},
      Poly2Aut.IsReducedWord (x :: rest) →
      ((x.IsAffine ∧ ¬ x.IsBorel) ∨ (x.IsJonq ∧ ¬ x.IsBorel)) ∧ Poly2Aut.IsReducedWord rest
  | _, _, .single_aff ha hnb => ⟨Or.inl ⟨ha, hnb⟩, .nil⟩
  | _, _, .single_jonq hj hnb => ⟨Or.inr ⟨hj, hnb⟩, .nil⟩
  | _, _, .cons_aff ha hnb _ _ hr => ⟨Or.inl ⟨ha, hnb⟩, hr⟩
  | _, _, .cons_jonq hj hnb _ _ hr => ⟨Or.inr ⟨hj, hnb⟩, hr⟩

private theorem isReducedWord_replace_head_aff {S : Type} {R : RingOps S}
    {x x' : Poly2Aut R} {rest : List (Poly2Aut R)}
    (hr : Poly2Aut.IsReducedWord (x :: rest)) (hx : x.IsAffine)
    (hx' : x'.IsAffine) (hnb' : ¬ x'.IsBorel) :
    Poly2Aut.IsReducedWord (x' :: rest) := by
  cases hr with
  | single_aff => exact .single_aff hx' hnb'
  | single_jonq hj hnb => exact absurd ⟨hx, hj⟩ hnb
  | cons_aff _ _ hj2 hnb2 hrest => exact .cons_aff hx' hnb' hj2 hnb2 hrest
  | cons_jonq hj hnb _ _ _ => exact absurd ⟨hx, hj⟩ hnb

private theorem zc {S : Type} {R : RingOps S}
    {x x' : Poly2Aut R} {rest : List (Poly2Aut R)}
    (hr : Poly2Aut.IsReducedWord (x :: rest)) (hx : x.IsJonq)
    (hx' : x'.IsJonq) (hnb' : ¬ x'.IsBorel) :
    Poly2Aut.IsReducedWord (x' :: rest) := by
  cases hr with
  | single_aff ha hnb => exact absurd ⟨ha, hx⟩ hnb
  | single_jonq => exact .single_jonq hx' hnb'
  | cons_aff ha hnb _ _ _ => exact absurd ⟨ha, hx⟩ hnb
  | cons_jonq _ _ ha2 hnb2 hrest => exact .cons_jonq hx' hnb' ha2 hnb2 hrest

private theorem isReducedWord_replace_last_aff {S : Type} {R : RingOps S} :
    ∀ (l : List (Poly2Aut R)) {x x' : Poly2Aut R},
      Poly2Aut.IsReducedWord (l ++ [x]) → x.IsAffine → x'.IsAffine → ¬ x'.IsBorel →
      Poly2Aut.IsReducedWord (l ++ [x'])
  | [], _, _, hr, hx, hx', hnb' => isReducedWord_replace_head_aff hr hx hx' hnb'
  | [a], x, x', hr, hx, hx', hnb' => by
      cases hr with
      | cons_aff _ _ hj2 hnb2 _ => exact absurd ⟨hx, hj2⟩ hnb2
      | cons_jonq hj hnb _ _ _ => exact .cons_jonq hj hnb hx' hnb' (.single_aff hx' hnb')
  | a :: b :: rest, x, x', hr, hx, hx', hnb' => by
      cases hr with
      | cons_aff ha hnb hj2 hnb2 hrest =>
          exact .cons_aff ha hnb hj2 hnb2 (isReducedWord_replace_last_aff (b :: rest) hrest hx hx' hnb')
      | cons_jonq hj hnb ha2 hnb2 hrest =>
          exact .cons_jonq hj hnb ha2 hnb2 (isReducedWord_replace_last_aff (b :: rest) hrest hx hx' hnb')

private theorem isReducedWord_replace_last_jonq {S : Type} {R : RingOps S} :
    ∀ (l : List (Poly2Aut R)) {x x' : Poly2Aut R},
      Poly2Aut.IsReducedWord (l ++ [x]) → x.IsJonq → x'.IsJonq → ¬ x'.IsBorel →
      Poly2Aut.IsReducedWord (l ++ [x'])
  | [], _, _, hr, hx, hx', hnb' => zc hr hx hx' hnb'
  | [a], x, x', hr, hx, hx', hnb' => by
      cases hr with
      | cons_aff ha hnb _ _ _ => exact .cons_aff ha hnb hx' hnb' (.single_jonq hx' hnb')
      | cons_jonq _ _ ha2 hnb2 _ => exact absurd ⟨ha2, hx⟩ hnb2
  | a :: b :: rest, x, x', hr, hx, hx', hnb' => by
      cases hr with
      | cons_aff ha hnb hj2 hnb2 hrest =>
          exact .cons_aff ha hnb hj2 hnb2 (isReducedWord_replace_last_jonq (b :: rest) hrest hx hx' hnb')
      | cons_jonq hj hnb ha2 hnb2 hrest =>
          exact .cons_jonq hj hnb ha2 hnb2 (isReducedWord_replace_last_jonq (b :: rest) hrest hx hx' hnb')

private theorem zF {S : Type} {R : RingOps S} :
    ∀ (l : List (Poly2Aut R)) {x y : Poly2Aut R} {r : List (Poly2Aut R)},
      Poly2Aut.IsReducedWord (l ++ [x]) → Poly2Aut.IsReducedWord (y :: r) →
      x.IsAffine → ¬ x.IsBorel → y.IsJonq → ¬ y.IsBorel →
      Poly2Aut.IsReducedWord (l ++ x :: y :: r)
  | [], _, _, _, _, hr2, hx, hnbx, hy, hnby => .cons_aff hx hnbx hy hnby hr2
  | [a], x, y, r, hr1, hr2, hx, hnbx, hy, hnby => by
      cases hr1 with
      | cons_aff _ _ hj2 hnb2 _ => exact absurd ⟨hx, hj2⟩ hnb2
      | cons_jonq hj hnb _ _ _ => exact .cons_jonq hj hnb hx hnbx (.cons_aff hx hnbx hy hnby hr2)
  | a :: b :: rest, x, y, r, hr1, hr2, hx, hnbx, hy, hnby => by
      cases hr1 with
      | cons_aff ha hnb hj2 hnb2 hrest =>
          exact .cons_aff ha hnb hj2 hnb2 (zF (b :: rest) hrest hr2 hx hnbx hy hnby)
      | cons_jonq hj hnb ha2 hnb2 hrest =>
          exact .cons_jonq hj hnb ha2 hnb2 (zF (b :: rest) hrest hr2 hx hnbx hy hnby)

private theorem zR {S : Type} {R : RingOps S} :
    ∀ (l : List (Poly2Aut R)) {x y : Poly2Aut R} {r : List (Poly2Aut R)},
      Poly2Aut.IsReducedWord (l ++ [x]) → Poly2Aut.IsReducedWord (y :: r) →
      x.IsJonq → ¬ x.IsBorel → y.IsAffine → ¬ y.IsBorel →
      Poly2Aut.IsReducedWord (l ++ x :: y :: r)
  | [], _, _, _, _, hr2, hx, hnbx, hy, hnby => .cons_jonq hx hnbx hy hnby hr2
  | [a], x, y, r, hr1, hr2, hx, hnbx, hy, hnby => by
      cases hr1 with
      | cons_aff ha hnb _ _ _ => exact .cons_aff ha hnb hx hnbx (.cons_jonq hx hnbx hy hnby hr2)
      | cons_jonq _ _ ha2 hnb2 _ => exact absurd ⟨ha2, hx⟩ hnb2
  | a :: b :: rest, x, y, r, hr1, hr2, hx, hnbx, hy, hnby => by
      cases hr1 with
      | cons_aff ha hnb hj2 hnb2 hrest =>
          exact .cons_aff ha hnb hj2 hnb2 (zR (b :: rest) hrest hr2 hx hnbx hy hnby)
      | cons_jonq hj hnb ha2 hnb2 hrest =>
          exact .cons_jonq hj hnb ha2 hnb2 (zR (b :: rest) hrest hr2 hx hnbx hy hnby)

private theorem autComp_symm_left {S : Type} {R : RingOps S} (C : CRing R) (φ ψ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C φ.symm (autComp C φ ψ)) ψ := by
  constructor
  · exact qD C (qC C φ.valid_invF φ.valid_invG (qC C φ.valid_f φ.valid_g ψ.valid_f))
      (qF C _)
      (qD C (qC C (qC C φ.valid_invF φ.valid_invG φ.valid_f)
          (qC C φ.valid_invF φ.valid_invG φ.valid_g) ψ.valid_f)
        (qy C φ.valid_invF φ.valid_invG φ.valid_f φ.valid_g ψ.valid_f)
        (qD C (qC C (qM C) (qL C) ψ.valid_f)
          (qT C (qC C φ.valid_invF φ.valid_invG φ.valid_f)
            (qC C φ.valid_invF φ.valid_invG φ.valid_g) ψ.valid_f
            (qM C) (qL C) ψ.valid_f φ.left_y φ.left_z (qF C _))
          (p2_subst_id C ψ.valid_f)))
  · exact qD C (qC C φ.valid_invF φ.valid_invG (qC C φ.valid_f φ.valid_g ψ.valid_g))
      (qF C _)
      (qD C (qC C (qC C φ.valid_invF φ.valid_invG φ.valid_f)
          (qC C φ.valid_invF φ.valid_invG φ.valid_g) ψ.valid_g)
        (qy C φ.valid_invF φ.valid_invG φ.valid_f φ.valid_g ψ.valid_g)
        (qD C (qC C (qM C) (qL C) ψ.valid_g)
          (qT C (qC C φ.valid_invF φ.valid_invG φ.valid_f)
            (qC C φ.valid_invF φ.valid_invG φ.valid_g) ψ.valid_g
            (qM C) (qL C) ψ.valid_g φ.left_y φ.left_z (qF C _))
          (p2_subst_id C ψ.valid_g)))

private theorem autComp_symm_right {S : Type} {R : RingOps S} (C : CRing R) (φ ψ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C (autComp C φ ψ) ψ.symm) φ := by
  constructor
  · exact qD C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f)
        (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invF)
      (qF C _)
      (qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF))
        (qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invF))
        (qD C (qC C φ.valid_f φ.valid_g (qM C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invF)
            φ.valid_f φ.valid_g (qM C) (qF C _) (qF C _) ψ.right_y)
          (qq C φ.valid_f φ.valid_g)))
  · exact qD C (qC C (qC C φ.valid_f φ.valid_g ψ.valid_f)
        (qC C φ.valid_f φ.valid_g ψ.valid_g) ψ.valid_invG)
      (qF C _)
      (qD C (qC C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG))
        (qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g ψ.valid_invG))
        (qD C (qC C φ.valid_f φ.valid_g (qL C))
          (qT C φ.valid_f φ.valid_g (qC C ψ.valid_f ψ.valid_g ψ.valid_invG)
            φ.valid_f φ.valid_g (qL C) (qF C _) (qF C _) ψ.right_z)
          (qs C φ.valid_f φ.valid_g)))

private theorem qm {S : Type} {R : RingOps S} (C : CRing R) (φ ψ χ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C (autComp C φ ψ) χ) (autComp C φ (autComp C ψ χ)) := by
  constructor
  · exact qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g χ.valid_f)
  · exact qK C (qy C φ.valid_f φ.valid_g ψ.valid_f ψ.valid_g χ.valid_g)

private theorem qu {S : Type} {R : RingOps S} (C : CRing R)
    {φ₁ φ₂ ψ₁ ψ₂ : Poly2Aut R}
    (hφ : Poly2Aut.sameMap φ₁ φ₂) (hψ : Poly2Aut.sameMap ψ₁ ψ₂) :
    Poly2Aut.sameMap (autComp C φ₁ ψ₁) (autComp C φ₂ ψ₂) :=
  ⟨qT C φ₁.valid_f φ₁.valid_g ψ₁.valid_f φ₂.valid_f φ₂.valid_g ψ₂.valid_f hφ.1 hφ.2 hψ.1,
   qT C φ₁.valid_f φ₁.valid_g ψ₁.valid_g φ₂.valid_f φ₂.valid_g ψ₂.valid_g hφ.1 hφ.2 hψ.2⟩

private theorem borel_comp_not_borel_left {S : Type} {R : RingOps S} (C : CRing R)
    {b x : Poly2Aut R} (hb : b.IsBorel) (hnb : ¬ x.IsBorel) :
    ¬ (autComp C b x).IsBorel := by
  intro hbx
  have h1 := isBorel_comp C (zq C hb) hbx (qe C b.symm (autComp C b x))
  exact hnb (isBorel_sameMap C (autComp_symm_left C b x) h1)

private theorem borel_comp_not_borel_right {S : Type} {R : RingOps S} (C : CRing R)
    {x b : Poly2Aut R} (hnb : ¬ x.IsBorel) (hb : b.IsBorel) :
    ¬ (autComp C x b).IsBorel := by
  intro hxb
  have h1 := isBorel_comp C hxb (zq C hb) (qe C (autComp C x b) b.symm)
  exact hnb (isBorel_sameMap C (autComp_symm_right C x b) h1)

private theorem absorb_borel_left {S : Type} {R : RingOps S} (C : CRing R)
    {b φ : Poly2Aut R} {w : List (Poly2Aut R)}
    (hb : b.IsBorel) (hw : w ≠ []) (hr : Poly2Aut.IsReducedWord w) (he : Poly2Aut.EvalWord w φ) :
    ∃ w', w'.length = w.length ∧ Poly2Aut.IsReducedWord w' ∧ Poly2Aut.EvalWord w' (autComp C b φ) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x rest =>
    rcases zi hr with ⟨hx, _⟩
    let x' := autComp C b x
    have hrx' : Poly2Aut.IsReducedWord (x' :: rest) := by
      rcases hx with ⟨ha, hnb⟩ | ⟨hj, hnb⟩
      · exact isReducedWord_replace_head_aff hr ha (isAffine_comp C hb.1 ha (qe C b x))
          (borel_comp_not_borel_left C hb hnb)
      · exact zc hr hj (isJonq_comp C hb.2 hj (qe C b x))
          (borel_comp_not_borel_left C hb hnb)
    refine ⟨x' :: rest, rfl, hrx', ?_⟩
    cases rest with
    | nil =>
      exact isComp_congr C (qc C b) he (qc C _) (qe C b x)
    | cons y rest2 =>
      rcases he with ⟨ψ, heψ, hc⟩
      refine ⟨ψ, heψ, ?_⟩
      have h1 : Poly2Aut.sameMap (autComp C x ψ) φ :=
        ⟨qK C hc.1, qK C hc.2⟩
      have h2 : Poly2Aut.sameMap (autComp C (autComp C b x) ψ) (autComp C b φ) :=
        qj C (qm C b x ψ)
          (qu C (qc C b) h1)
      exact isComp_congr C (qc C x') (qc C ψ) h2 (qe C x' ψ)

private theorem absorb_borel_right {S : Type} {R : RingOps S} (C : CRing R)
    {φ b : Poly2Aut R} {w : List (Poly2Aut R)}
    (hb : b.IsBorel) (hw : w ≠ []) (hr : Poly2Aut.IsReducedWord w) (he : Poly2Aut.EvalWord w φ) :
    ∃ w', w'.length = w.length ∧ Poly2Aut.IsReducedWord w' ∧ Poly2Aut.EvalWord w' (autComp C φ b) := by
  rcases zg w with rfl | ⟨l, x, rfl⟩
  · exact absurd rfl hw
  · rcases zE l x hr with ⟨_, hx, _⟩
    let x' := autComp C x b
    have hrx' : Poly2Aut.IsReducedWord (l ++ [x']) := by
      rcases hx with ⟨ha, hnb⟩ | ⟨hj, hnb⟩
      · exact isReducedWord_replace_last_aff l hr ha (isAffine_comp C ha hb.1 (qe C x b))
          (borel_comp_not_borel_right C hnb hb)
      · exact isReducedWord_replace_last_jonq l hr hj (isJonq_comp C hj hb.2 (qe C x b))
          (borel_comp_not_borel_right C hnb hb)
    refine ⟨l ++ [x'], by simp, hrx', ?_⟩
    rcases evalWord_snoc_inv C l x φ he with ⟨ψ, heψ, hc⟩
    have h1 : Poly2Aut.sameMap (autComp C ψ x) φ :=
      ⟨qK C hc.1, qK C hc.2⟩
    have h2 : Poly2Aut.sameMap (autComp C ψ x') (autComp C φ b) :=
      qj C (zM C (qm C ψ x b))
        (qu C h1 (qc C b))
    exact zr C l [x'] heψ (qc C x')
      (isComp_congr C (qc C ψ) (qc C x') h2 (qe C ψ x'))

private def HasTameRep {k : Type} [Field k] (φ : Poly2Aut (P1O k)) : Prop :=
  φ.IsBorel ∨ ∃ w : List (Poly2Aut (P1O k)), w ≠ [] ∧ Poly2Aut.IsReducedWord w ∧ Poly2Aut.EvalWord w φ

private theorem hasTameRep_sameMap {k : Type} [Field k] {φ ψ : Poly2Aut (P1O k)}
    (hs : Poly2Aut.sameMap φ ψ) (h : HasTameRep φ) : HasTameRep ψ := by
  rcases h with hb | ⟨w, hne, hr, he⟩
  · exact Or.inl (isBorel_sameMap (zs k) hs hb)
  · exact Or.inr ⟨w, hne, hr, evalWord_sameMap (zs k) w he hs⟩

private theorem reducedWord_merge_aux {k : Type} [Field k] [DecidableEq k] :
    ∀ (N : Nat) (w₁ w₂ : List (Poly2Aut (P1O k))) (φ ψ : Poly2Aut (P1O k)),
      w₁.length + w₂.length ≤ N →
      w₁ ≠ [] → w₂ ≠ [] →
      Poly2Aut.IsReducedWord w₁ → Poly2Aut.IsReducedWord w₂ →
      Poly2Aut.EvalWord w₁ φ → Poly2Aut.EvalWord w₂ ψ →
      HasTameRep (autComp (zs k) φ ψ)
  | 0, w₁, _, _, _, hlen, hw1, _, _, _, _, _ => by
      cases w₁ with
      | nil => exact absurd rfl hw1
      | cons _ _ => simp at hlen
  | N + 1, w₁, w₂, φ, ψ, hlen, hw1, hw2, hr1, hr2, he1, he2 => by
      let CR := zs k
      rcases zg w₁ with rfl | ⟨l₁, x, rfl⟩
      · exact absurd rfl hw1
      cases w₂ with
      | nil => exact absurd rfl hw2
      | cons y r₂ =>
        rcases zE l₁ x hr1 with ⟨hrl1, hx, _⟩
        rcases zi hr2 with ⟨hy, hrr2⟩
        rcases evalWord_snoc_inv CR l₁ x φ he1 with ⟨φ₀, heφ0, hcφ⟩
        have he_merge_same : ∀ (ψ₀ : Poly2Aut (P1O k)), Poly2Aut.EvalWord r₂ ψ₀ → Poly2Aut.IsComp y ψ₀ ψ →
            Poly2Aut.EvalWord (l₁ ++ autComp CR x y :: r₂) (autComp CR φ ψ) := by
          intro ψ₀ her2 hcy
          let z := autComp CR x y
          have hφ_eq : Poly2Aut.sameMap (autComp CR φ₀ x) φ := ⟨qK CR hcφ.1, qK CR hcφ.2⟩
          have hψ_eq : Poly2Aut.sameMap (autComp CR y ψ₀) ψ := ⟨qK CR hcy.1, qK CR hcy.2⟩
          have hzψ : Poly2Aut.EvalWord (z :: r₂) (autComp CR z ψ₀) := by
            cases r₂ with
            | nil =>
              have hz1 : Poly2Aut.sameMap (autComp CR z ψ₀) z :=
                ⟨qD CR (qC CR z.valid_f z.valid_g (qM CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_f z.valid_f z.valid_g (qM CR)
                    (qF CR _) (qF CR _) her2.1) (qq CR z.valid_f z.valid_g),
                 qD CR (qC CR z.valid_f z.valid_g (qL CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_g z.valid_f z.valid_g (qL CR)
                    (qF CR _) (qF CR _) her2.2) (qs CR z.valid_f z.valid_g)⟩
              exact zM CR hz1
            | cons _ _ => exact ⟨ψ₀, her2, qe CR z ψ₀⟩
          have htotal : Poly2Aut.sameMap (autComp CR φ₀ (autComp CR z ψ₀)) (autComp CR φ ψ) :=
            qj CR
              (qu CR (qc CR φ₀) (qm CR x y ψ₀))
              (qj CR (zM CR (qm CR φ₀ x (autComp CR y ψ₀)))
                (qu CR hφ_eq hψ_eq))
          exact zr CR l₁ (z :: r₂) heφ0 hzψ
            (isComp_congr CR (qc CR φ₀) (qc CR (autComp CR z ψ₀)) htotal
              (qe CR φ₀ (autComp CR z ψ₀)))
        have hψ0_ex : ∃ ψ₀, Poly2Aut.EvalWord r₂ ψ₀ ∧ Poly2Aut.IsComp y ψ₀ ψ := by
          cases r₂ with
          | nil =>
            refine ⟨autId CR, ⟨qF CR _, qF CR _⟩, ?_⟩
            exact ⟨qD CR y.valid_f (qK CR he2.1) (qK CR (qq CR y.valid_f y.valid_g)),
                   qD CR y.valid_g (qK CR he2.2) (qK CR (qs CR y.valid_f y.valid_g))⟩
          | cons _ _ => exact he2
        rcases hψ0_ex with ⟨ψ₀, her2, hcy⟩
        have h_borel_case : (autComp CR x y).IsBorel → HasTameRep (autComp CR φ ψ) := by
          intro hzb
          let z := autComp CR x y
          have hφ_eq : Poly2Aut.sameMap (autComp CR φ₀ x) φ := ⟨qK CR hcφ.1, qK CR hcφ.2⟩
          have hψ_eq : Poly2Aut.sameMap (autComp CR y ψ₀) ψ := ⟨qK CR hcy.1, qK CR hcy.2⟩
          have htotal : Poly2Aut.sameMap (autComp CR φ₀ (autComp CR z ψ₀)) (autComp CR φ ψ) :=
            qj CR
              (qu CR (qc CR φ₀) (qm CR x y ψ₀))
              (qj CR (zM CR (qm CR φ₀ x (autComp CR y ψ₀)))
                (qu CR hφ_eq hψ_eq))
          cases hl1 : l₁ with
          | nil =>
            have hφ0z : Poly2Aut.sameMap (autComp CR z ψ₀) (autComp CR φ ψ) := by
              have h1 : Poly2Aut.sameMap (autComp CR φ₀ (autComp CR z ψ₀)) (autComp CR z ψ₀) := by
                rw [hl1] at heφ0
                exact ⟨qD CR (qC CR (qM CR) (qL CR) (autComp CR z ψ₀).valid_f)
                    (qT CR φ₀.valid_f φ₀.valid_g (autComp CR z ψ₀).valid_f (qM CR) (qL CR) (autComp CR z ψ₀).valid_f
                      heφ0.1 heφ0.2 (qF CR _)) (p2_subst_id CR (autComp CR z ψ₀).valid_f),
                  qD CR (qC CR (qM CR) (qL CR) (autComp CR z ψ₀).valid_g)
                    (qT CR φ₀.valid_f φ₀.valid_g (autComp CR z ψ₀).valid_g (qM CR) (qL CR) (autComp CR z ψ₀).valid_g
                      heφ0.1 heφ0.2 (qF CR _)) (p2_subst_id CR (autComp CR z ψ₀).valid_g)⟩
              exact qj CR (zM CR h1) htotal
            cases hr2e : r₂ with
            | nil =>
              rw [hr2e] at her2
              have hzψ0 : Poly2Aut.sameMap z (autComp CR z ψ₀) :=
                ⟨qK CR (qD CR (qC CR z.valid_f z.valid_g (qM CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_f z.valid_f z.valid_g (qM CR)
                    (qF CR _) (qF CR _) her2.1) (qq CR z.valid_f z.valid_g)),
                 qK CR (qD CR (qC CR z.valid_f z.valid_g (qL CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_g z.valid_f z.valid_g (qL CR)
                    (qF CR _) (qF CR _) her2.2) (qs CR z.valid_f z.valid_g))⟩
              exact Or.inl (isBorel_sameMap CR (qj CR hzψ0 hφ0z) hzb)
            | cons _ _ =>
              rw [hr2e] at hrr2 her2
              rcases absorb_borel_left CR hzb (List.cons_ne_nil _ _) hrr2 her2 with ⟨w', hw'len, hrw', hew'⟩
              have hw'ne : w' ≠ [] := by intro h; rw [h] at hw'len; simp at hw'len
              exact Or.inr ⟨w', hw'ne, hrw', evalWord_sameMap CR w' hew' hφ0z⟩
          | cons _ _ =>
            cases hr2e : r₂ with
            | nil =>
              rw [hr2e] at her2
              have hzψ0 : Poly2Aut.sameMap (autComp CR z ψ₀) z :=
                ⟨qD CR (qC CR z.valid_f z.valid_g (qM CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_f z.valid_f z.valid_g (qM CR)
                    (qF CR _) (qF CR _) her2.1) (qq CR z.valid_f z.valid_g),
                 qD CR (qC CR z.valid_f z.valid_g (qL CR))
                  (qT CR z.valid_f z.valid_g ψ₀.valid_g z.valid_f z.valid_g (qL CR)
                    (qF CR _) (qF CR _) her2.2) (qs CR z.valid_f z.valid_g)⟩
              have hφ0z : Poly2Aut.sameMap (autComp CR φ₀ z) (autComp CR φ ψ) :=
                qj CR (qu CR (qc CR φ₀) (zM CR hzψ0)) htotal
              rw [hl1] at hrl1 heφ0
              rcases absorb_borel_right CR hzb (List.cons_ne_nil _ _) hrl1 heφ0 with ⟨w', hw'len, hrw', hew'⟩
              have hw'ne : w' ≠ [] := by intro h; rw [h] at hw'len; simp at hw'len
              exact Or.inr ⟨w', hw'ne, hrw', evalWord_sameMap CR w' hew' hφ0z⟩
            | cons _ _ =>
              rw [hr2e] at hrr2 her2
              rcases absorb_borel_left CR hzb (List.cons_ne_nil _ _) hrr2 her2 with ⟨w₂', hw2'len, hrw2', hew2'⟩
              have hw2'ne : w₂' ≠ [] := by intro h; rw [h] at hw2'len; simp at hw2'len
              rw [hl1] at hrl1 heφ0
              have hlen' : (l₁.length + w₂'.length) ≤ N := by
                rw [hw2'len, ← hr2e]; simp only [List.length_append, List.length_cons] at hlen; omega
              rw [hl1] at hlen'
              exact hasTameRep_sameMap htotal
                (reducedWord_merge_aux N _ w₂' φ₀ (autComp CR z ψ₀) hlen' (List.cons_ne_nil _ _) hw2'ne hrl1 hrw2' heφ0 hew2')
        rcases hx with ⟨hxa, hnbx⟩ | ⟨hxj, hnbx⟩
        · rcases hy with ⟨hya, hnby⟩ | ⟨hyj, hnby⟩
          · let z := autComp CR x y
            have hza : z.IsAffine := isAffine_comp CR hxa hya (qe CR x y)
            rcases isBorel_dec_of_affine_p1 hza with hzb | hnbz
            · exact h_borel_case hzb
            · refine Or.inr ⟨l₁ ++ z :: r₂, by simp, ?_, he_merge_same ψ₀ her2 hcy⟩
              have hrz : Poly2Aut.IsReducedWord (z :: r₂) := isReducedWord_replace_head_aff hr2 hya hza hnbz
              rcases zg l₁ with rfl | ⟨l₁', u, rfl⟩
              · exact hrz
              · rw [List.append_assoc] at hr1 ⊢
                have hux : u.IsJonq ∧ ¬ u.IsBorel := by
                  have h2 : ∀ (m : List (Poly2Aut (P1O k))),
                      Poly2Aut.IsReducedWord (m ++ [u, x]) → u.IsJonq ∧ ¬ u.IsBorel := by
                    intro m hm
                    induction m with
                    | nil =>
                      cases hm with
                      | cons_aff _ _ hj2 hnb2 _ => exact absurd ⟨hxa, hj2⟩ hnb2
                      | cons_jonq hj hnb _ _ _ => exact ⟨hj, hnb⟩
                    | cons _ _ ih => exact ih (zi hm).2
                  exact h2 l₁' hr1
                exact zR l₁' (zE (l₁' ++ [u]) x (by simpa [List.append_assoc] using hr1)).1 hrz hux.1 hux.2 hza hnbz
          · exact Or.inr ⟨l₁ ++ x :: y :: r₂, by simp,
              zF l₁ hr1 hr2 hxa hnbx hyj hnby,
              by
                have h1 := zr CR (l₁ ++ [x]) (y :: r₂) he1 he2 (qe CR φ ψ)
                simpa [List.append_assoc] using h1⟩
        · rcases hy with ⟨hya, hnby⟩ | ⟨hyj, hnby⟩
          · exact Or.inr ⟨l₁ ++ x :: y :: r₂, by simp,
              zR l₁ hr1 hr2 hxj hnbx hya hnby,
              by
                have h1 := zr CR (l₁ ++ [x]) (y :: r₂) he1 he2 (qe CR φ ψ)
                simpa [List.append_assoc] using h1⟩
          · let z := autComp CR x y
            have hzj : z.IsJonq := isJonq_comp CR hxj hyj (qe CR x y)
            rcases isBorel_dec_of_jonq_p1 hzj with hzb | hnbz
            · exact h_borel_case hzb
            · refine Or.inr ⟨l₁ ++ z :: r₂, by simp, ?_, he_merge_same ψ₀ her2 hcy⟩
              have hrz : Poly2Aut.IsReducedWord (z :: r₂) := zc hr2 hyj hzj hnbz
              rcases zg l₁ with rfl | ⟨l₁', u, rfl⟩
              · exact hrz
              · rw [List.append_assoc] at hr1 ⊢
                have hux : u.IsAffine ∧ ¬ u.IsBorel := by
                  have h2 : ∀ (m : List (Poly2Aut (P1O k))),
                      Poly2Aut.IsReducedWord (m ++ [u, x]) → u.IsAffine ∧ ¬ u.IsBorel := by
                    intro m hm
                    induction m with
                    | nil =>
                      cases hm with
                      | cons_aff ha hnb _ _ _ => exact ⟨ha, hnb⟩
                      | cons_jonq _ _ ha2 hnb2 _ => exact absurd ⟨ha2, hxj⟩ hnb2
                    | cons _ _ ih => exact ih (zi hm).2
                  exact h2 l₁' hr1
                exact zF l₁' (zE (l₁' ++ [u]) x (by simpa [List.append_assoc] using hr1)).1 hrz hux.1 hux.2 hzj hnbz

private theorem isTame_to_reducedWord {k : Type} [Field k] [DecidableEq k]
    {φ : Poly2Aut (P1O k)} (ht : φ.IsTame) : HasTameRep φ := by
  let CR := zs k
  induction ht with
  | of_affine ha =>
    rcases isBorel_dec_of_affine_p1 ha with hb | hnb
    · exact Or.inl hb
    · exact Or.inr ⟨[_], List.cons_ne_nil _ _, .single_aff ha hnb, qc CR _⟩
  | of_jonq hj =>
    rcases isBorel_dec_of_jonq_p1 hj with hb | hnb
    · exact Or.inl hb
    · exact Or.inr ⟨[_], List.cons_ne_nil _ _, .single_jonq hj hnb, qc CR _⟩
  | @comp φ ψ χ _ _ hc ihφ ihψ =>
    have hχ : Poly2Aut.sameMap (autComp CR φ ψ) χ := ⟨qK CR hc.1, qK CR hc.2⟩
    apply hasTameRep_sameMap hχ
    rcases ihφ with hbφ | ⟨w₁, hw1, hr1, he1⟩
    · rcases ihψ with hbψ | ⟨w₂, hw2, hr2, he2⟩
      · exact Or.inl (isBorel_comp CR hbφ hbψ (qe CR φ ψ))
      · rcases absorb_borel_left CR hbφ hw2 hr2 he2 with ⟨w', hw'len, hrw', hew'⟩
        have hw'ne : w' ≠ [] := by intro h; rw [h] at hw'len; exact hw2 (List.eq_nil_of_length_eq_zero hw'len.symm)
        exact Or.inr ⟨w', hw'ne, hrw', hew'⟩
    · rcases ihψ with hbψ | ⟨w₂, hw2, hr2, he2⟩
      · rcases absorb_borel_right CR hbψ hw1 hr1 he1 with ⟨w', hw'len, hrw', hew'⟩
        have hw'ne : w' ≠ [] := by intro h; rw [h] at hw'len; exact hw1 (List.eq_nil_of_length_eq_zero hw'len.symm)
        exact Or.inr ⟨w', hw'ne, hrw', hew'⟩
      · exact reducedWord_merge_aux (w₁.length + w₂.length) w₁ w₂ φ ψ (Nat.le_refl _) hw1 hw2 hr1 hr2 he1 he2

private theorem baseChange_reducedWord {k : Type} [Field k] [DecidableEq k] :
    ∀ {w : List (Poly2Aut (P1O k))},
      Poly2Aut.IsReducedWord w → Poly2Aut.IsReducedWord (w.map qd)
  | [], .nil => .nil
  | [φ], .single_aff ha hnb =>
      .single_aff (zY (qX φ) ha)
        (fun h => hnb (zU (qX φ) h))
  | [φ], .single_jonq hj hnb =>
      .single_jonq (isBaseChange_jonq (qX φ) hj)
        (fun h => hnb (zU (qX φ) h))
  | φ :: ψ :: _rest, .cons_aff ha hnb hj2 hnb2 hrest =>
      .cons_aff (zY (qX φ) ha)
        (fun h => hnb (zU (qX φ) h))
        (isBaseChange_jonq (qX ψ) hj2)
        (fun h => hnb2 (zU (qX ψ) h))
        (baseChange_reducedWord hrest)
  | φ :: ψ :: _rest, .cons_jonq hj hnb ha2 hnb2 hrest =>
      .cons_jonq (isBaseChange_jonq (qX φ) hj)
        (fun h => hnb (zU (qX φ) h))
        (zY (qX ψ) ha2)
        (fun h => hnb2 (zU (qX ψ) h))
        (baseChange_reducedWord hrest)

private theorem baseChange_evalWord {k : Type} [Field k] [DecidableEq k] :
    ∀ {w : List (Poly2Aut (P1O k))} {φ : Poly2Aut (P1O k)},
      Poly2Aut.EvalWord w φ → Poly2Aut.EvalWord (w.map qd) (qd φ)
  | [], _φ, hid =>
      ⟨qD (qH k) (qQ (Poly2.Y (P1O k)))
          (zS.2 hid.1) (bc_Y),
       qD (qH k) (qQ (Poly2.Z (P1O k)))
          (zS.2 hid.2) (bc_Z)⟩
  | [_ψ], _φ, hsm =>
      ⟨zS.2 hsm.1, zS.2 hsm.2⟩
  | ψ :: _a :: _rest, φ, ⟨χ, heχ, hc⟩ =>
      ⟨qd χ, baseChange_evalWord heχ,
       isBaseChange_comp (qX ψ) (qX χ) (qX φ) hc⟩

private def wordInv {S : Type} {R : RingOps S} (w : List (Poly2Aut R)) : List (Poly2Aut R) :=
  (w.reverse).map Poly2Aut.symm

private theorem isReducedWord_wordInv {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ (w : List (Poly2Aut R)), Poly2Aut.IsReducedWord w → Poly2Aut.IsReducedWord (wordInv w) := by
  intro w hr
  induction w with
  | nil => exact .nil
  | cons x rest ih =>
    unfold wordInv
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    cases rest with
    | nil =>
      cases hr with
      | single_aff ha hnb => exact .single_aff (isAffine_symm C ha) (fun h => hnb (zq C h))
      | single_jonq hj hnb => exact .single_jonq (isJonq_symm C hj) (fun h => hnb (zq C h))
    | cons y rest2 =>
      have hr_rest := (zi hr).2
      have ih_rest := ih hr_rest
      have hy_last : wordInv (y :: rest2) = wordInv rest2 ++ [y.symm] := by
        unfold wordInv; rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      change Poly2Aut.IsReducedWord (wordInv (y :: rest2) ++ [x.symm])
      rw [hy_last] at ih_rest ⊢
      rw [List.append_assoc]
      cases hr with
      | cons_aff ha hnb hj2 hnb2 _ =>
        exact zR (wordInv rest2) ih_rest
          (.single_aff (isAffine_symm C ha) (fun h => hnb (zq C h)))
          (isJonq_symm C hj2) (fun h => hnb2 (zq C h))
          (isAffine_symm C ha) (fun h => hnb (zq C h))
      | cons_jonq hj hnb ha2 hnb2 _ =>
        exact zF (wordInv rest2) ih_rest
          (.single_jonq (isJonq_symm C hj) (fun h => hnb (zq C h)))
          (isAffine_symm C ha2) (fun h => hnb2 (zq C h))
          (isJonq_symm C hj) (fun h => hnb (zq C h))

private theorem evalWord_wordInv {S : Type} {R : RingOps S} (C : CRing R) :
    ∀ {w : List (Poly2Aut R)} {χ : Poly2Aut R},
      Poly2Aut.EvalWord w χ → Poly2Aut.EvalWord (wordInv w) χ.symm
  | [], χ, hid =>
      ⟨qD C (qC C χ.valid_invF χ.valid_invG (qM C))
          (qK C (qq C χ.valid_invF χ.valid_invG))
          (qD C (qC C χ.valid_invF χ.valid_invG χ.valid_f)
            (qT C χ.valid_invF χ.valid_invG (qM C) χ.valid_invF χ.valid_invG χ.valid_f
              (qF C _) (qF C _) (qK C hid.1)) χ.left_y),
       qD C (qC C χ.valid_invF χ.valid_invG (qL C))
          (qK C (qs C χ.valid_invF χ.valid_invG))
          (qD C (qC C χ.valid_invF χ.valid_invG χ.valid_g)
            (qT C χ.valid_invF χ.valid_invG (qL C) χ.valid_invF χ.valid_invG χ.valid_g
              (qF C _) (qF C _) (qK C hid.2)) χ.left_z)⟩
  | [φ], χ, hsm =>
      sameMap_symm_inv C hsm
  | φ :: y :: rest, χ, ⟨ψ, heψ, hc⟩ => by
      have ih := evalWord_wordInv C heψ
      have hinv_comp : Poly2Aut.IsComp ψ.symm φ.symm χ.symm := by
        have hsm : Poly2Aut.sameMap (autComp C φ ψ) χ := ⟨qK C hc.1, qK C hc.2⟩
        have hsm_inv := sameMap_symm_inv C hsm
        exact ⟨qK C hsm_inv.1, qK C hsm_inv.2⟩
      have hwi : wordInv (φ :: y :: rest) = wordInv (y :: rest) ++ [φ.symm] := by
        unfold wordInv; rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [hwi]
      exact zr C (wordInv (y :: rest)) [φ.symm] ih (qc C φ.symm) hinv_comp

private theorem rightmost_jonq_unique {k : Type} [Field k] [DecidableEq k]
    {w₁ l₂ : List (Poly2Aut (RFO k))} {j₂ χ : Poly2Aut (RFO k)}
    (hr1 : Poly2Aut.IsReducedWord w₁)
    (hr2 : Poly2Aut.IsReducedWord (l₂ ++ [j₂]))
    (hj2 : j₂.IsJonq) (hnb2 : ¬ j₂.IsBorel)
    (he1 : Poly2Aut.EvalWord w₁ χ)
    (he2 : Poly2Aut.EvalWord (l₂ ++ [j₂]) χ) :
    ∃ l₁ j₁, w₁ = l₁ ++ [j₁] ∧ j₁.IsJonq ∧ ¬ j₁.IsBorel ∧ (autComp (qH k) j₁ j₂.symm).IsBorel := by
  let CK := qH k
  rcases zg w₁ with rfl | ⟨l₁, x, rfl⟩
  · exact absurd he1 (part1_amalgamated_injectivity (l₂ ++ [j₂]) χ (by simp) hr2 he2)
  · rcases zE l₁ x hr1 with ⟨_hrl1, hx, _⟩
    have hcomp_id : Poly2Aut.IsId (autComp CK χ χ.symm) := ⟨χ.right_y, χ.right_z⟩
    have hwi2 : wordInv (l₂ ++ [j₂]) = j₂.symm :: wordInv l₂ := by
      unfold wordInv; rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    have hr_wi2 : Poly2Aut.IsReducedWord (j₂.symm :: wordInv l₂) := by
      rw [← hwi2]; exact isReducedWord_wordInv CK (l₂ ++ [j₂]) hr2
    have he_wi2 : Poly2Aut.EvalWord (j₂.symm :: wordInv l₂) χ.symm := by
      rw [← hwi2]; exact evalWord_wordInv CK he2
    rcases hx with ⟨hxa, hnbx⟩ | ⟨hxj, hnbx⟩
    · have hr_full : Poly2Aut.IsReducedWord (l₁ ++ x :: j₂.symm :: wordInv l₂) :=
        zF l₁ hr1 hr_wi2 hxa hnbx (isJonq_symm CK hj2) (fun h => hnb2 (zq CK h))
      have he_full : Poly2Aut.EvalWord (l₁ ++ x :: j₂.symm :: wordInv l₂) (autComp CK χ χ.symm) := by
        have h1 := zr CK (l₁ ++ [x]) (j₂.symm :: wordInv l₂) he1 he_wi2 (qe CK χ χ.symm)
        simpa [List.append_assoc] using h1
      exact absurd hcomp_id (part1_amalgamated_injectivity _ _ (by simp) hr_full he_full)
    · let j := autComp CK x j₂.symm
      have hjj : j.IsJonq := isJonq_comp CK hxj (isJonq_symm CK hj2) (qe CK x j₂.symm)
      rcases isBorel_dec_of_jonq_rf hjj with hjb | hnbj
      · exact ⟨l₁, x, rfl, hxj, hnbx, hjb⟩
      · have hrj : Poly2Aut.IsReducedWord (j :: wordInv l₂) :=
          zc hr_wi2 (isJonq_symm CK hj2) hjj hnbj
        have hr_full : Poly2Aut.IsReducedWord (l₁ ++ j :: wordInv l₂) := by
          rcases zg l₁ with rfl | ⟨l₁', u, rfl⟩
          · exact hrj
          · rw [List.append_assoc] at hr1 ⊢
            have hux : u.IsAffine ∧ ¬ u.IsBorel := by
              have h2 : ∀ (m : List (Poly2Aut (RFO k))),
                  Poly2Aut.IsReducedWord (m ++ [u, x]) → u.IsAffine ∧ ¬ u.IsBorel := by
                intro m hm
                induction m with
                | nil =>
                  cases hm with
                  | cons_aff ha hnb _ _ _ => exact ⟨ha, hnb⟩
                  | cons_jonq _ _ ha2 hnb2 _ => exact absurd ⟨ha2, hxj⟩ hnb2
                | cons _ _ ih => exact ih (zi hm).2
              exact h2 l₁' hr1
            exact zF l₁' (zE (l₁' ++ [u]) x (by simpa [List.append_assoc] using hr1)).1 hrj hux.1 hux.2 hjj hnbj
        have he_full : Poly2Aut.EvalWord (l₁ ++ j :: wordInv l₂) (autComp CK χ χ.symm) := by
          rcases evalWord_snoc_inv CK l₁ x χ he1 with ⟨φ₀, heφ0, hcφ⟩
          have hψ0_ex : ∃ ψ₀, Poly2Aut.EvalWord (wordInv l₂) ψ₀ ∧ Poly2Aut.IsComp j₂.symm ψ₀ χ.symm := by
            cases hwi : wordInv l₂ with
            | nil =>
              rw [hwi] at he_wi2
              refine ⟨autId CK, ⟨qF CK _, qF CK _⟩, ?_⟩
              exact ⟨qD CK j₂.valid_invF (qK CK he_wi2.1) (qK CK (qq CK j₂.valid_invF j₂.valid_invG)),
                     qD CK j₂.valid_invG (qK CK he_wi2.2) (qK CK (qs CK j₂.valid_invF j₂.valid_invG))⟩
            | cons _ _ => rw [hwi] at he_wi2; exact he_wi2
          rcases hψ0_ex with ⟨ψ₀, heψ0, hcj2⟩
          have hjψ0 : Poly2Aut.EvalWord (j :: wordInv l₂) (autComp CK j ψ₀) := by
            cases hwi : wordInv l₂ with
            | nil =>
              rw [hwi] at heψ0
              have hj1 : Poly2Aut.sameMap (autComp CK j ψ₀) j :=
                ⟨qD CK (qC CK j.valid_f j.valid_g (qM CK))
                  (qT CK j.valid_f j.valid_g ψ₀.valid_f j.valid_f j.valid_g (qM CK)
                    (qF CK _) (qF CK _) heψ0.1) (qq CK j.valid_f j.valid_g),
                 qD CK (qC CK j.valid_f j.valid_g (qL CK))
                  (qT CK j.valid_f j.valid_g ψ₀.valid_g j.valid_f j.valid_g (qL CK)
                    (qF CK _) (qF CK _) heψ0.2) (qs CK j.valid_f j.valid_g)⟩
              exact zM CK hj1
            | cons _ _ => rw [hwi] at heψ0; exact ⟨ψ₀, heψ0, qe CK j ψ₀⟩
          have hφ_eq : Poly2Aut.sameMap (autComp CK φ₀ x) χ := ⟨qK CK hcφ.1, qK CK hcφ.2⟩
          have hψ_eq : Poly2Aut.sameMap (autComp CK j₂.symm ψ₀) χ.symm := ⟨qK CK hcj2.1, qK CK hcj2.2⟩
          have htotal : Poly2Aut.sameMap (autComp CK φ₀ (autComp CK j ψ₀)) (autComp CK χ χ.symm) :=
            qj CK
              (qu CK (qc CK φ₀) (qm CK x j₂.symm ψ₀))
              (qj CK (zM CK (qm CK φ₀ x (autComp CK j₂.symm ψ₀)))
                (qu CK hφ_eq hψ_eq))
          exact zr CK l₁ (j :: wordInv l₂) heφ0 hjψ0
            (isComp_congr CK (qc CK φ₀) (qc CK (autComp CK j ψ₀)) htotal
              (qe CK φ₀ (autComp CK j ψ₀)))
        exact absurd hcomp_id (part1_amalgamated_injectivity _ _ (by simp) hr_full he_full)

/-! ## 7. Generalized Nagata Automorphisms, Wildness & Infinite Index -/

private theorem poly2Aut_symm_symm {S : Type} {R : RingOps S} (φ : Poly2Aut R) :
    φ.symm.symm = φ := by cases φ; rfl

private theorem isBorel_of_symm {S : Type} {R : RingOps S} (C : CRing R) {φ : Poly2Aut R}
    (h : φ.symm.IsBorel) : φ.IsBorel := by
  have h1 := zq C h
  rwa [poly2Aut_symm_symm] at h1

private theorem autComp_symm_self {S : Type} {R : RingOps S} (C : CRing R) (φ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C φ.symm φ) (autId C) := ⟨φ.left_y, φ.left_z⟩

private theorem autComp_self_symm {S : Type} {R : RingOps S} (C : CRing R) (φ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C φ φ.symm) (autId C) := ⟨φ.right_y, φ.right_z⟩

private theorem autComp_id_left {S : Type} {R : RingOps S} (C : CRing R) (φ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C (autId C) φ) φ := ⟨p2_subst_id C φ.valid_f, p2_subst_id C φ.valid_g⟩

private theorem autComp_id_right {S : Type} {R : RingOps S} (C : CRing R) (φ : Poly2Aut R) :
    Poly2Aut.sameMap (autComp C φ (autId C)) φ := ⟨qq C φ.valid_f φ.valid_g, qs C φ.valid_f φ.valid_g⟩

private theorem wordInv_three {S : Type} {R : RingOps S} (a b c : Poly2Aut R) :
    wordInv [a, b, c] = [c.symm, b.symm, a.symm] := rfl

private theorem conj_symm_eq {S : Type} {R : RingOps S} (C : CRing R)
    (T E E' : Poly2Aut R) (hsmE : Poly2Aut.sameMap E' E.symm) :
    Poly2Aut.sameMap (autComp C T (autComp C E T.symm)).symm
                     (autComp C T (autComp C E' T.symm)) := by
  let A := autComp C T (autComp C E T.symm)
  let B2 := autComp C E' T.symm
  let B := autComp C T B2
  have heps_inv : Poly2Aut.sameMap (autComp C E E') (autId C) :=
    qj C (qu C (qc C E) hsmE) (autComp_self_symm C E)
  have htau_B : Poly2Aut.sameMap (autComp C T.symm B) B2 :=
    qj C (zM C (qm C T.symm T B2))
      (qj C (qu C (autComp_symm_self C T) (qc C B2)) (autComp_id_left C B2))
  have hmid_cancel : Poly2Aut.sameMap (autComp C (autComp C E T.symm) B) T.symm :=
    qj C (qm C E T.symm B)
      (qj C (qu C (qc C E) htau_B)
        (qj C (zM C (qm C E E' T.symm))
          (qj C (qu C heps_inv (qc C T.symm)) (autComp_id_left C T.symm))))
  have hAB : Poly2Aut.sameMap (autComp C A B) (autId C) :=
    qj C (qm C T (autComp C E T.symm) B)
      (qj C (qu C (qc C T) hmid_cancel) (autComp_self_symm C T))
  exact qj C (zM C (autComp_id_right C A.symm))
    (qj C (qu C (qc C A.symm) (zM C hAB))
      (qj C (zM C (qm C A.symm A B))
        (qj C (qu C (autComp_symm_self C A) (qc C B)) (autComp_id_left C B))))

private theorem evalWord_merge_3_3 {S : Type} {R : RingOps S} (C : CRing R)
    (t1 e1 t1i t2 e2i t2i mid χ1 χ2 χ : Poly2Aut R)
    (h1 : Poly2Aut.EvalWord [t1, e1, t1i] χ1)
    (h2 : Poly2Aut.EvalWord [t2, e2i, t2i] χ2)
    (hc : Poly2Aut.IsComp χ1 χ2 χ)
    (hmid : Poly2Aut.sameMap (autComp C t1i t2) mid) :
    Poly2Aut.EvalWord [t1, e1, mid, e2i, t2i] χ := by
  let tail2 := autComp C e2i t2i
  let tail3 := autComp C mid tail2
  let tail4 := autComp C e1 tail3
  let full5 := autComp C t1 tail4
  have he_full5 : Poly2Aut.EvalWord [t1, e1, mid, e2i, t2i] full5 :=
    ⟨tail4, ⟨tail3, ⟨tail2, ⟨t2i, qc C _, qe C _ _⟩,
      qe C _ _⟩, qe C _ _⟩, qe C _ _⟩
  have hsm_A : Poly2Aut.sameMap (autComp C t1 (autComp C e1 t1i)) χ1 :=
    evalWord_unique C [t1, e1, t1i]
      ⟨autComp C e1 t1i, ⟨t1i, qc C _, qe C _ _⟩, qe C _ _⟩ h1
  have hsm_B : Poly2Aut.sameMap (autComp C t2 tail2) χ2 :=
    evalWord_unique C [t2, e2i, t2i]
      ⟨tail2, ⟨t2i, qc C _, qe C _ _⟩, qe C _ _⟩ h2
  have hsm_mid : Poly2Aut.sameMap (autComp C t1i (autComp C t2 tail2)) tail3 :=
    qj C (zM C (qm C t1i t2 tail2))
      (qu C hmid (qc C tail2))
  have hsm_t4 : Poly2Aut.sameMap (autComp C (autComp C e1 t1i) (autComp C t2 tail2)) tail4 :=
    qj C (qm C e1 t1i (autComp C t2 tail2))
      (qu C (qc C _) hsm_mid)
  have hsm_all : Poly2Aut.sameMap full5 χ :=
    qj C (zM C (qj C
      (qm C t1 (autComp C e1 t1i) (autComp C t2 tail2))
      (qu C (qc C _) hsm_t4)))
      (qj C (qu C hsm_A hsm_B) ⟨qK C hc.1, qK C hc.2⟩)
  exact evalWord_sameMap C [t1, e1, mid, e2i, t2i] he_full5 hsm_all

private theorem p1_pow_add {k : Type} [Field k] (p : Poly1 k) (a : Nat) :
    ∀ b : Nat, Poly1.Eq (Poly1.mul (Poly1.pow p a) (Poly1.pow p b)) (Poly1.pow p (a + b))
  | 0 => zA _
  | b + 1 =>
      qR (qb (qk (Poly1.pow p a) (Poly1.pow p b) p))
        (qa (p1_pow_add p a b) (ql p))

private def zL (k : Type) [Field k] (m : Nat) : RatFunc k :=
  ⟨Poly1.one, Poly1.pow Poly1.X m⟩

private theorem qv {k : Type} [Field k] (m : Nat) :
    (RFO k).valid (zL k m) :=
  p1_X_pow_ne_zero m

private theorem rfInvXPow_ne_zero {k : Type} [Field k] (m : Nat) :
    ¬ RatFunc.Eq (zL k m) RatFunc.zero := by
  intro h
  have h1 : Poly1.Eq Poly1.one Poly1.zero :=
    qR (qb (zA Poly1.one))
      (qR h (zX (Poly1.pow Poly1.X m)))
  exact p1_one_ne_zero h1

private theorem rfInvXPow_mul_X_pow {k : Type} [Field k] (m : Nat) :
    RatFunc.Eq (RatFunc.mul (zL k m) (RatFunc.ofPoly (Poly1.pow Poly1.X m))) RatFunc.one := by
  change Poly1.Eq (Poly1.mul (Poly1.mul Poly1.one (Poly1.pow Poly1.X m)) Poly1.one)
                  (Poly1.mul Poly1.one (Poly1.mul (Poly1.pow Poly1.X m) Poly1.one))
  exact qR (zA _)
    (qR (p1_one_mul _)
      (qb (qR (p1_one_mul _) (zA _))))

private theorem rfInvXPow_mul_X_2m {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    RatFunc.Eq (RatFunc.mul (zL k m) (RatFunc.ofPoly (Poly1.pow Poly1.X (m + m))))
               (RatFunc.ofPoly (Poly1.pow Poly1.X m)) := by
  have h1 : RatFunc.Eq (RatFunc.ofPoly (Poly1.pow Poly1.X (m + m)))
      (RatFunc.mul (RatFunc.ofPoly (Poly1.pow Poly1.X m)) (RatFunc.ofPoly (Poly1.pow Poly1.X m))) :=
    rf_eq_symm (zQ (qJ _) (rf_eq_symm (rf_ofPoly_mul _ _))
      (zO.2 (p1_pow_add (Poly1.X : Poly1 k) m m)))
  exact zQ (zh (qv m) (zh (qJ _) (qJ _)))
    (rf_mul_congr (zZ _) h1)
    (zQ (zh (zh (qv m) (qJ _)) (qJ _))
      (rf_eq_symm (rf_mul_assoc _ _ _))
      (zQ (zh rf_valid_one (qJ _))
        (rf_mul_congr (rfInvXPow_mul_X_pow m) (zZ _))
        (zQ (zh (qJ _) rf_valid_one) (rf_mul_comm _ _) (rf_mul_one _))))

private theorem rfInvXPow_sub_ne_zero {k : Type} [Field k] {m₁ m₂ : Nat} (hne : m₁ ≠ m₂) :
    ¬ RatFunc.Eq (RatFunc.add (zL k m₂) (RatFunc.neg (zL k m₁))) RatFunc.zero := by
  intro h
  have hnum : Poly1.Eq (Poly1.add (Poly1.mul Poly1.one (Poly1.pow Poly1.X m₁))
      (Poly1.mul (Poly1.neg Poly1.one) (Poly1.pow Poly1.X m₂))) Poly1.zero :=
    qR (qb (zA _))
      (qR h (zX _))
  have hc := hnum m₁
  have h1 : (Poly1.mul Poly1.one (Poly1.pow Poly1.X m₁)).coeff m₁ = (1 : k) := by
    rw [p1_one_mul (Poly1.pow Poly1.X m₁) m₁, p1_X_pow_coeff m₁ m₁, if_pos rfl]
  have h2 : (Poly1.mul (Poly1.neg Poly1.one) (Poly1.pow Poly1.X m₂)).coeff m₁ = (0 : k) := by
    have hmul := qR (p1_neg_mul (Poly1.one : Poly1 k) (Poly1.pow Poly1.X m₂))
      (p1_neg_congr (p1_one_mul (Poly1.pow (Poly1.X : Poly1 k) m₂))) m₁
    rw [hmul]
    rw [p1_coeff_neg, p1_X_pow_coeff m₂ m₁, if_neg hne, neg_zero]
  rw [zT, zo, h1, h2, add_zero] at hc
  exact field_one_ne_zero hc

private theorem p2_const_one {S : Type} {R : RingOps S} (C : CRing R) :
    Poly2.Eq R (Poly2.const R R.one) (Poly2.one R) := qF C (Poly2.one R)

private theorem p2_const_neg {S : Type} {R : RingOps S} (C : CRing R) {a : S} (ha : R.valid a) :
    Poly2.Eq R (Poly2.neg R (Poly2.const R a)) (Poly2.const R (R.neg a)) := fun i j => by
  apply C.eq_trans (C.valid_neg (qA C ha i j)) (p2_coeff_neg C (Poly2.const R a) i j)
  rw [qY, qY]
  split
  · exact C.eq_refl (R.neg a)
  · exact zm C

private theorem p2_neg_neg {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S} (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.neg R (Poly2.neg R P)) P := fun i j =>
  C.eq_trans (C.valid_neg (qn C hP i j)) (p2_coeff_neg C (Poly2.neg R P) i j)
    (C.eq_trans (C.valid_neg (C.valid_neg (hP i j))) (C.neg_congr (p2_coeff_neg C P i j)) (cr_neg_neg C (hP i j)))

private theorem p2_pow_two_eq {S : Type} {R : RingOps S} (C : CRing R) {P : Poly2 S} (hP : Poly2.Valid R P) :
    Poly2.Eq R (Poly2.pow R P 2) (Poly2.mul R P P) :=
  qN C (qB C (qU C) hP) hP hP hP (zK C hP) (qF C P)

private theorem p2_Y_sq_coeff {S : Type} {R : RingOps S} (C : CRing R) (i j : Nat) :
    R.eq ((Poly2.pow R (Poly2.Y R) 2).coeff R i j) (if i = 2 ∧ j = 0 then R.one else R.zero) := by
  have hsq := p2_pow_two_eq C (qM C) i j
  have hm := p2_Y_mul_coeff C (qM C) i j
  apply C.eq_trans (qB C (qM C) (qM C) i j) hsq
  by_cases hi : i = 0
  · subst hi; rw [if_neg (by omega)] at hm ⊢; exact hm
  · rw [if_pos (by omega)] at hm
    rw [qo] at hm
    by_cases h20 : i = 2 ∧ j = 0
    · rcases h20 with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩] at hm ⊢; exact hm
    · rw [if_neg (by omega)] at hm; rw [if_neg h20]; exact hm

private theorem tauGen_cancel {k : Type} [Field k] [DecidableEq k]
    (a b : RatFunc k) (ha : (RFO k).valid a) (hb : (RFO k).valid b)
    (hab : (RFO k).eq ((RFO k).add a b) (RFO k).zero) :
    Poly2.Eq (RFO k)
      (Poly2.subst (RFO k) (Poly2.Y (RFO k))
        (Poly2.add (RFO k) (Poly2.Z (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2)))
        (Poly2.add (RFO k) (Poly2.Z (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2))))
      (Poly2.Z (RFO k)) := by
  let R := ratFuncRingOps k; let C := qH k
  have hY := qM C; have hZ := qL C; have hY2 := qG C hY 2
  have haY2 := qB C (qA C ha) hY2
  have hbY2 := qB C (qA C hb) hY2
  have hga := qE C hZ haY2
  have hsub_bY2 : Poly2.Eq R (Poly2.subst R (Poly2.Y R) (Poly2.add R (Poly2.Z R) (Poly2.mul R (Poly2.const R a) (Poly2.pow R (Poly2.Y R) 2)))
      (Poly2.mul R (Poly2.const R b) (Poly2.pow R (Poly2.Y R) 2)))
      (Poly2.mul R (Poly2.const R b) (Poly2.pow R (Poly2.Y R) 2)) :=
    qD C (qB C (qA C hb) (qC C hY hga hY2))
      (qg C hY hga hb hY2)
      (qN C (qA C hb) (qC C hY hga hY2) (qA C hb) hY2 (qF C _)
        (qD C (qG C (qC C hY hga hY) 2) (p2_subst_pow C hY hga hY 2)
          (p2_pow_congr C (qC C hY hga hY) hY (qq C hY hga) 2)))
  have hsum_zero : Poly2.Eq R (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.pow R (Poly2.Y R) 2))
      (Poly2.mul R (Poly2.const R b) (Poly2.pow R (Poly2.Y R) 2))) (Poly2.zero R) :=
    qD C (qB C (qE C (qA C ha) (qA C hb)) hY2)
      (qK C (zu C (qA C ha) (qA C hb) hY2))
      (qD C (qB C (qI C) hY2)
        (qN C (qE C (qA C ha) (qA C hb)) hY2 (qI C) hY2
          (qD C (qA C (C.valid_add ha hb)) (qK C (zf C ha hb))
            (qD C (qA C C.valid_zero) (qf C hab) (qp C)))
          (qF C _))
        (zI C hY2))
  exact qD C (qE C (qC C hY hga hZ) (qC C hY hga hbY2)) (zC C hY hga hZ hbY2)
    (qD C (qE C hga hbY2)
      (qP C (qC C hY hga hZ) (qC C hY hga hbY2) hga hbY2 (qs C hY hga) hsub_bY2)
      (qD C (qE C hZ (qE C haY2 hbY2)) (qz C hZ haY2 hbY2)
        (qD C (qE C hZ (qI C))
          (qP C hZ (qE C haY2 hbY2) hZ (qI C) (qF C _) hsum_zero)
          (qr C hZ))))

private def tauGen {k : Type} [Field k] [DecidableEq k]
    (c : RatFunc k) (hc : (RFO k).valid c) : Poly2Aut (RFO k) where
  f := Poly2.Y (RFO k)
  g := Poly2.add (RFO k) (Poly2.Z (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) c) (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2))
  invF := Poly2.Y (RFO k)
  invG := Poly2.add (RFO k) (Poly2.Z (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) ((RFO k).neg c)) (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2))
  valid_f := qM (qH k)
  valid_g := qE (qH k) (qL (qH k)) (qB (qH k) (qA (qH k) hc) (qG (qH k) (qM (qH k)) 2))
  valid_invF := qM (qH k)
  valid_invG := qE (qH k) (qL (qH k)) (qB (qH k) (qA (qH k) ((qH k).valid_neg hc)) (qG (qH k) (qM (qH k)) 2))
  left_y := qq (qH k) (qM (qH k)) (qE (qH k) (qL (qH k)) (qB (qH k) (qA (qH k) ((qH k).valid_neg hc)) (qG (qH k) (qM (qH k)) 2)))
  left_z := tauGen_cancel ((RFO k).neg c) c ((qH k).valid_neg hc) hc ((qH k).eq_trans ((qH k).valid_add hc ((qH k).valid_neg hc)) ((qH k).add_comm _ _) ((qH k).add_neg c))
  right_y := qq (qH k) (qM (qH k)) (qE (qH k) (qL (qH k)) (qB (qH k) (qA (qH k) hc) (qG (qH k) (qM (qH k)) 2)))
  right_z := tauGen_cancel c ((RFO k).neg c) hc ((qH k).valid_neg hc) ((qH k).add_neg c)

private theorem tauGen_isJonq {k : Type} [Field k] [DecidableEq k]
    (c : RatFunc k) (hc : (RFO k).valid c) :
    (tauGen c hc).IsJonq := by
  let R := ratFuncRingOps k
  let C := qH k
  let P := Poly2.mul R (Poly2.const R c) (Poly2.pow R (Poly2.Y R) 2)
  have hY := qM C
  have hZ := qL C
  have hP := qB C (qA C hc) (qG C hY 2)
  have h1u : Poly2Aut.IsUnit R R.one := ⟨C.valid_one, R.one, C.valid_one, C.mul_one R.one, C.mul_one R.one⟩
  refine ⟨R.one, R.zero, R.one, P, h1u, C.valid_zero, h1u, hP, ?_, ?_, ?_⟩
  · intro i j hj
    have hm := qW C hc (qG C hY 2) i j
    have hy := p2_Y_sq_coeff C i j
    rw [if_neg (by omega)] at hy
    exact C.eq_trans (C.valid_mul hc (qG C hY 2 i j)) hm
      (C.eq_trans (C.valid_mul hc C.valid_zero) (C.mul_congr (C.eq_refl c) hy) (C.mul_zero c))
  · exact qK C (qD C (qE C hY (qI C))
      (qP C (qB C (qA C C.valid_one) hY) (qA C C.valid_zero) hY (qI C)
        (qD C (qB C (qU C) hY)
          (qN C (qA C C.valid_one) hY (qU C) hY (p2_const_one C) (qF C _))
          (zK C hY))
        (qp C))
      (qr C hY))
  · exact qP C hZ hP (qB C (qA C C.valid_one) hZ) hP
      (qK C (qD C (qB C (qU C) hZ)
        (qN C (qA C C.valid_one) hZ (qU C) hZ (p2_const_one C) (qF C _))
        (zK C hZ)))
      (qF C P)

private theorem tauGen_not_borel {k : Type} [Field k] [DecidableEq k]
    (c : RatFunc k) (hc : (RFO k).valid c) (hnz : ¬ RatFunc.Eq c RatFunc.zero) :
    ¬ (tauGen c hc).IsBorel := by
  let R := ratFuncRingOps k
  let C := qH k
  intro hB
  rcases hB.1 with ⟨a, b, c0, d, e, u, _, _, _, hd, he, hu, _, _, hgA⟩
  have hA20 : R.eq ((tauGen c hc).g.coeff R 2 0) R.zero := by
    have h1 := C.eq_trans (qE C (qE C (qB C (qA C hd) (qM C))
        (qB C (qA C he) (qL C))) (qA C hu) 2 0)
      (hgA 2 0) (p2_coeff_lin C hd he hu 2 0)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
    exact h1
  have hG20 : R.eq ((tauGen c hc).g.coeff R 2 0) c := by
    have hadd := qZ C (Poly2.Z R) (Poly2.mul R (Poly2.const R c) (Poly2.pow R (Poly2.Y R) 2)) 2 0
    rw [zH, if_neg (by omega)] at hadd
    have hm := qW C hc (qG C (qM C) 2) 2 0
    have hy := p2_Y_sq_coeff C 2 0
    rw [if_pos ⟨rfl, rfl⟩] at hy
    exact C.eq_trans (C.valid_add C.valid_zero (qB C (qA C hc) (qG C (qM C) 2) 2 0)) hadd
      (C.eq_trans (C.valid_add C.valid_zero hc)
        (C.add_congr (C.eq_refl R.zero)
          (C.eq_trans (C.valid_mul hc (qG C (qM C) 2 2 0)) hm
            (C.eq_trans (C.valid_mul hc C.valid_one) (C.mul_congr (C.eq_refl c) hy) (C.mul_one c))))
        (C.zero_add c))
  exact hnz (C.eq_trans ((tauGen c hc).valid_g 2 0) (C.eq_symm hG20) hA20)

private theorem tauGen_comp {k : Type} [Field k] [DecidableEq k]
    (c₁ c₂ : RatFunc k) (hc₁ : (RFO k).valid c₁) (hc₂ : (RFO k).valid c₂) :
    Poly2Aut.sameMap (autComp (qH k) (tauGen c₁ hc₁) (tauGen c₂ hc₂))
                     (tauGen (RatFunc.add c₁ c₂) ((qH k).valid_add hc₁ hc₂)) := by
  let R := ratFuncRingOps k
  let C := qH k
  have hY := qM C
  have hZ := qL C
  have hY2 := qG C hY 2
  have hc1Y2 := qB C (qA C hc₁) hY2
  have hc2Y2 := qB C (qA C hc₂) hY2
  have hg1 := qE C hZ hc1Y2
  constructor
  · exact qq C hY hg1
  · have hsub_add := zC C hY hg1 hZ hc2Y2
    have hsub_Z := qs C hY hg1
    have hsub_c2 : Poly2.Eq R (Poly2.subst R (Poly2.Y R) (tauGen c₁ hc₁).g
        (Poly2.mul R (Poly2.const R c₂) (Poly2.pow R (Poly2.Y R) 2)))
        (Poly2.mul R (Poly2.const R c₂) (Poly2.pow R (Poly2.Y R) 2)) :=
      qD C (qB C (qA C hc₂) (qC C hY hg1 hY2))
        (qg C hY hg1 hc₂ hY2)
        (qN C (qA C hc₂) (qC C hY hg1 hY2) (qA C hc₂) hY2
          (qF C _)
          (qD C (qG C (qC C hY hg1 hY) 2)
            (p2_subst_pow C hY hg1 hY 2) (p2_pow_congr C (qC C hY hg1 hY) hY (qq C hY hg1) 2)))
    exact qD C (qE C (qC C hY hg1 hZ) (qC C hY hg1 hc2Y2)) hsub_add
      (qD C (qE C hg1 hc2Y2)
        (qP C (qC C hY hg1 hZ) (qC C hY hg1 hc2Y2) hg1 hc2Y2 hsub_Z hsub_c2)
        (qD C (qE C hZ (qE C hc1Y2 hc2Y2)) (qz C hZ hc1Y2 hc2Y2)
          (qP C hZ (qE C hc1Y2 hc2Y2) hZ (qB C (qA C (C.valid_add hc₁ hc₂)) hY2)
            (qF C _)
            (qD C (qB C (qE C (qA C hc₁) (qA C hc₂)) hY2)
              (qK C (zu C (qA C hc₁) (qA C hc₂) hY2))
              (qN C (qE C (qA C hc₁) (qA C hc₂)) hY2
                (qA C (C.valid_add hc₁ hc₂)) hY2 (qK C (zf C hc₁ hc₂)) (qF C _))))))

private theorem tauGen_symm_sameMap {k : Type} [Field k] [DecidableEq k]
    (c : RatFunc k) (hc : (RFO k).valid c) :
    Poly2Aut.sameMap (tauGen c hc).symm (tauGen ((RFO k).neg c) ((qH k).valid_neg hc)) :=
  ⟨qF (qH k) _, qF (qH k) _⟩

private theorem epsGen_cancel {k : Type} [Field k] [DecidableEq k]
    (a b : RatFunc k) (ha : (RFO k).valid a) (hb : (RFO k).valid b)
    (hab : (RFO k).eq ((RFO k).add a b) (RFO k).zero) :
    Poly2.Eq (RFO k)
      (Poly2.subst (RFO k)
        (Poly2.add (RFO k) (Poly2.Y (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) a) (Poly2.Z (RFO k))))
        (Poly2.Z (RFO k))
        (Poly2.add (RFO k) (Poly2.Y (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) b) (Poly2.Z (RFO k)))))
      (Poly2.Y (RFO k)) := by
  let R := ratFuncRingOps k; let C := qH k
  have hY := qM C; have hZ := qL C
  have haZ := qB C (qA C ha) hZ
  have hbZ := qB C (qA C hb) hZ
  have hfa := qE C hY haZ
  have hsub_bZ : Poly2.Eq R (Poly2.subst R (Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R a) (Poly2.Z R))) (Poly2.Z R)
      (Poly2.mul R (Poly2.const R b) (Poly2.Z R))) (Poly2.mul R (Poly2.const R b) (Poly2.Z R)) :=
    qD C (qB C (qA C hb) (qC C hfa hZ hZ))
      (qg C hfa hZ hb hZ)
      (qN C (qA C hb) (qC C hfa hZ hZ) (qA C hb) hZ (qF C _) (qs C hfa hZ))
  have hsum_zero : Poly2.Eq R (Poly2.add R (Poly2.mul R (Poly2.const R a) (Poly2.Z R))
      (Poly2.mul R (Poly2.const R b) (Poly2.Z R))) (Poly2.zero R) :=
    qD C (qB C (qE C (qA C ha) (qA C hb)) hZ)
      (qK C (zu C (qA C ha) (qA C hb) hZ))
      (qD C (qB C (qI C) hZ)
        (qN C (qE C (qA C ha) (qA C hb)) hZ (qI C) hZ
          (qD C (qA C (C.valid_add ha hb)) (qK C (zf C ha hb))
            (qD C (qA C C.valid_zero) (qf C hab) (qp C)))
          (qF C _))
        (zI C hZ))
  exact qD C (qE C (qC C hfa hZ hY) (qC C hfa hZ hbZ)) (zC C hfa hZ hY hbZ)
    (qD C (qE C hfa hbZ)
      (qP C (qC C hfa hZ hY) (qC C hfa hZ hbZ) hfa hbZ (qq C hfa hZ) hsub_bZ)
      (qD C (qE C hY (qE C haZ hbZ)) (qz C hY haZ hbZ)
        (qD C (qE C hY (qI C))
          (qP C hY (qE C haZ hbZ) hY (qI C) (qF C _) hsum_zero)
          (qr C hY))))

private def epsGen {k : Type} [Field k] [DecidableEq k]
    (d : RatFunc k) (hd : (RFO k).valid d) : Poly2Aut (RFO k) where
  f := Poly2.add (RFO k) (Poly2.Y (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) d) (Poly2.Z (RFO k)))
  g := Poly2.Z (RFO k)
  invF := Poly2.add (RFO k) (Poly2.Y (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) ((RFO k).neg d)) (Poly2.Z (RFO k)))
  invG := Poly2.Z (RFO k)
  valid_f := qE (qH k) (qM (qH k)) (qB (qH k) (qA (qH k) hd) (qL (qH k)))
  valid_g := qL (qH k)
  valid_invF := qE (qH k) (qM (qH k)) (qB (qH k) (qA (qH k) ((qH k).valid_neg hd)) (qL (qH k)))
  valid_invG := qL (qH k)
  left_y := epsGen_cancel ((RFO k).neg d) d ((qH k).valid_neg hd) hd ((qH k).eq_trans ((qH k).valid_add hd ((qH k).valid_neg hd)) ((qH k).add_comm _ _) ((qH k).add_neg d))
  left_z := qs (qH k) (qE (qH k) (qM (qH k)) (qB (qH k) (qA (qH k) ((qH k).valid_neg hd)) (qL (qH k)))) (qL (qH k))
  right_y := epsGen_cancel d ((RFO k).neg d) hd ((qH k).valid_neg hd) ((qH k).add_neg d)
  right_z := qs (qH k) (qE (qH k) (qM (qH k)) (qB (qH k) (qA (qH k) hd) (qL (qH k)))) (qL (qH k))

private theorem epsGen_isAffine {k : Type} [Field k] [DecidableEq k]
    (d : RatFunc k) (hd : (RFO k).valid d) :
    (epsGen d hd).IsAffine := by
  let R := ratFuncRingOps k
  let C := qH k
  have hY := qM C
  have hZ := qL C
  have hdet : Poly2Aut.IsUnit R (R.add (R.mul R.one R.one) (R.neg (R.mul d R.zero))) := by
    have h1 : R.eq R.one (R.add (R.mul R.one R.one) (R.neg (R.mul d R.zero))) :=
      C.eq_symm (C.eq_trans (C.valid_add C.valid_one C.valid_zero)
        (C.add_congr (C.mul_one R.one) (C.eq_trans (C.valid_neg C.valid_zero) (C.neg_congr (C.mul_zero d)) (zm C)))
        (C.add_zero R.one))
    exact isUnit_congr C ⟨C.valid_one, R.one, C.valid_one, C.mul_one R.one, C.mul_one R.one⟩
      (C.valid_add (C.valid_mul C.valid_one C.valid_one) (C.valid_neg (C.valid_mul hd C.valid_zero))) h1
  refine ⟨R.one, d, R.zero, R.zero, R.one, R.zero, C.valid_one, hd, C.valid_zero, C.valid_zero, C.valid_one, C.valid_zero, hdet, ?_, ?_⟩
  · have h1Y : Poly2.Eq R (Poly2.mul R (Poly2.const R R.one) (Poly2.Y R)) (Poly2.Y R) :=
      qD C (qB C (qU C) hY)
        (qN C (qA C C.valid_one) hY (qU C) hY (p2_const_one C) (qF C _))
        (zK C hY)
    have hdZ := qB C (qA C hd) hZ
    exact qK C (qD C (qE C (qE C hY hdZ) (qI C))
      (qP C (qE C (qB C (qA C C.valid_one) hY) hdZ) (qA C C.valid_zero)
        (qE C hY hdZ) (qI C)
        (qP C (qB C (qA C C.valid_one) hY) hdZ hY hdZ h1Y (qF C _))
        (qp C))
      (qr C (qE C hY hdZ)))
  · have h0Y : Poly2.Eq R (Poly2.mul R (Poly2.const R R.zero) (Poly2.Y R)) (Poly2.zero R) :=
      qD C (qB C (qI C) hY)
        (qN C (qA C C.valid_zero) hY (qI C) hY (qp C) (qF C _))
        (zI C hY)
    have h1Z : Poly2.Eq R (Poly2.mul R (Poly2.const R R.one) (Poly2.Z R)) (Poly2.Z R) :=
      qD C (qB C (qU C) hZ)
        (qN C (qA C C.valid_one) hZ (qU C) hZ (p2_const_one C) (qF C _))
        (zK C hZ)
    exact qK C (qD C (qE C hZ (qI C))
      (qP C (qE C (qB C (qA C C.valid_zero) hY) (qB C (qA C C.valid_one) hZ))
        (qA C C.valid_zero) hZ (qI C)
        (qD C (qE C (qI C) hZ)
          (qP C (qB C (qA C C.valid_zero) hY) (qB C (qA C C.valid_one) hZ)
            (qI C) hZ h0Y h1Z)
          (zl C hZ))
        (qp C))
      (qr C hZ))

private theorem epsGen_not_borel {k : Type} [Field k] [DecidableEq k]
    (d : RatFunc k) (hd : (RFO k).valid d) (hnz : ¬ RatFunc.Eq d RatFunc.zero) :
    ¬ (epsGen d hd).IsBorel := by
  let R := ratFuncRingOps k
  let C := qH k
  intro hB
  rcases hB.2 with ⟨α, β, _, _, hα, hβ, _, _, _, hfJ, _⟩
  have hJ01 : R.eq ((epsGen d hd).f.coeff R 0 1) R.zero := by
    have h1 := hfJ 0 1
    have h2 := qZ C (Poly2.mul R (Poly2.const R α) (Poly2.Y R)) (Poly2.const R β) 0 1
    have h3 := qW C hα.1 (qM C) 0 1
    rw [qo, if_neg (by omega)] at h3
    have h4 : (Poly2.const R β).coeff R 0 1 = R.zero := by rw [qY, if_neg (by omega)]
    rw [h4] at h2
    exact C.eq_trans (qE C (qB C (qA C hα.1) (qM C)) (qA C hβ) 0 1) h1
      (C.eq_trans (C.valid_add (qB C (qA C hα.1) (qM C) 0 1) C.valid_zero) h2
        (C.eq_trans (C.valid_add C.valid_zero C.valid_zero)
          (C.add_congr (C.eq_trans (C.valid_mul hα.1 C.valid_zero) h3 (C.mul_zero α)) (C.eq_refl R.zero))
          (C.add_zero R.zero)))
  have hF01 : R.eq ((epsGen d hd).f.coeff R 0 1) d := by
    have hadd := qZ C (Poly2.Y R) (Poly2.mul R (Poly2.const R d) (Poly2.Z R)) 0 1
    rw [qo, if_neg (by omega)] at hadd
    have hm := qW C hd (qL C) 0 1
    rw [zH, if_pos ⟨rfl, rfl⟩] at hm
    exact C.eq_trans (C.valid_add C.valid_zero (qB C (qA C hd) (qL C) 0 1)) hadd
      (C.eq_trans (C.valid_add C.valid_zero hd)
        (C.add_congr (C.eq_refl R.zero) (C.eq_trans (C.valid_mul hd C.valid_one) hm (C.mul_one d)))
        (C.zero_add d))
  exact hnz (C.eq_trans ((epsGen d hd).valid_f 0 1) (C.eq_symm hF01) hJ01)

private def tauAut {k : Type} [Field k] [DecidableEq k] (m : Nat) : Poly2Aut (RFO k) :=
  tauGen (zL k m) (qv m)

private def epsAut {k : Type} [Field k] [DecidableEq k] (m : Nat) : Poly2Aut (RFO k) :=
  epsGen (RatFunc.ofPoly (Poly1.pow Poly1.X (m + m))) (qJ _)

private theorem epsAut_not_borel {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    ¬ (epsAut (k := k) m).IsBorel :=
  epsGen_not_borel _ _ (fun h => p1_X_pow_ne_zero (m + m) (zO.1 h))

private def nagataInvY {k : Type} [Field k] (m : Nat) : Poly2 (Poly1 k) :=
  let R := poly1RingOps k
  Poly2.sub R (Poly2.Y R) (Poly2.mul R (Poly2.const R (Poly1.pow Poly1.X m)) (nagataW m))

private def nagataInvZ {k : Type} [Field k] (m : Nat) : Poly2 (Poly1 k) :=
  let R := poly1RingOps k
  let two : Poly1 k := Poly1.add Poly1.one Poly1.one
  let w := nagataW (k := k) m
  Poly2.sub R
    (Poly2.add R (Poly2.Z R) (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) w)))
    (Poly2.mul R (Poly2.const R (Poly1.pow Poly1.X m)) (Poly2.pow R w 2))

private theorem p2_sq_add {S : Type} {R : RingOps S} (C : CRing R)
    {A B : Poly2 S} (hA : Poly2.Valid R A) (hB : Poly2.Valid R B) :
    Poly2.Eq R (Poly2.pow R (Poly2.add R A B) 2)
      (Poly2.add R (Poly2.add R (Poly2.pow R A 2)
        (Poly2.mul R (Poly2.const R (R.add R.one R.one)) (Poly2.mul R A B)))
        (Poly2.pow R B 2)) := by
  have hAB := qE C hA hB
  have hAA := qB C hA hA
  have hABm := qB C hA hB
  have hBAm := qB C hB hA
  have hBB := qB C hB hB
  have h1 : Poly2.Eq R (Poly2.mul R (Poly2.add R A B) (Poly2.add R A B))
      (Poly2.add R (Poly2.add R (Poly2.mul R A A) (Poly2.mul R A B))
        (Poly2.add R (Poly2.mul R B A) (Poly2.mul R B B))) :=
    qD C (qE C (qB C hA hAB) (qB C hB hAB))
      (zu C hA hB hAB)
      (qP C (qB C hA hAB) (qB C hB hAB)
        (qE C hAA hABm) (qE C hBAm hBB)
        (zV C hA hA hB) (zV C hB hA hB))
  have h2AB : Poly2.Eq R (Poly2.add R (Poly2.mul R A B) (Poly2.mul R B A))
      (Poly2.mul R (Poly2.const R (R.add R.one R.one)) (Poly2.mul R A B)) :=
    qD C (qE C hABm hABm)
      (qP C hABm hBAm hABm hABm (qF C _) (ze C hB hA))
      (qD C (qE C (qB C (qA C C.valid_one) hABm)
          (qB C (qA C C.valid_one) hABm))
        (qP C hABm hABm (qB C (qA C C.valid_one) hABm)
          (qB C (qA C C.valid_one) hABm)
          (qK C (qD C (qB C (qU C) hABm)
            (qN C (qA C C.valid_one) hABm (qU C) hABm (p2_const_one C) (qF C _))
            (zK C hABm)))
          (qK C (qD C (qB C (qU C) hABm)
            (qN C (qA C C.valid_one) hABm (qU C) hABm (p2_const_one C) (qF C _))
            (zK C hABm))))
        (qD C (qB C (qE C (qA C C.valid_one) (qA C C.valid_one)) hABm)
          (qK C (zu C (qA C C.valid_one) (qA C C.valid_one) hABm))
          (qN C (qE C (qA C C.valid_one) (qA C C.valid_one)) hABm
            (qA C (C.valid_add C.valid_one C.valid_one)) hABm
            (qK C (zf C C.valid_one C.valid_one)) (qF C _))))
  have hreassoc : Poly2.Eq R (Poly2.add R (Poly2.add R (Poly2.mul R A A) (Poly2.mul R A B))
        (Poly2.add R (Poly2.mul R B A) (Poly2.mul R B B)))
      (Poly2.add R (Poly2.add R (Poly2.mul R A A) (Poly2.add R (Poly2.mul R A B) (Poly2.mul R B A))) (Poly2.mul R B B)) :=
    qD C (qE C (qE C (qE C hAA hABm) hBAm) hBB)
      (qK C (qz C (qE C hAA hABm) hBAm hBB))
      (qP C (qE C (qE C hAA hABm) hBAm) hBB
        (qE C hAA (qE C hABm hBAm)) hBB (qz C hAA hABm hBAm) (qF C _))
  exact qD C (qB C hAB hAB) (p2_pow_two_eq C hAB)
    (qD C (qE C (qE C hAA hABm) (qE C hBAm hBB)) h1
      (qD C (qE C (qE C hAA (qE C hABm hBAm)) hBB) hreassoc
        (qP C (qE C hAA (qE C hABm hBAm)) hBB
          (qE C (qG C hA 2) (qB C (qA C (C.valid_add C.valid_one C.valid_one)) hABm))
          (qG C hB 2)
          (qP C hAA (qE C hABm hBAm)
            (qG C hA 2) (qB C (qA C (C.valid_add C.valid_one C.valid_one)) hABm)
            (qK C (p2_pow_two_eq C hA)) h2AB)
          (qK C (p2_pow_two_eq C hB)))))

private def nagataWK (k : Type) [Field k] (m : Nat) : Poly2 (RatFunc k) :=
  Poly2.add (RFO k) (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) m))) (Poly2.Z (RFO k)))
    (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2)

private def nagataConj {k : Type} [Field k] [DecidableEq k] (m : Nat)
    (s : RatFunc k) (hs : (RFO k).valid s) : Poly2Aut (RFO k) :=
  autComp (qH k) (tauAut (k := k) m)
    (autComp (qH k) (epsGen (RatFunc.mul s (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m + m))))
      ((qH k).valid_mul hs (qJ _))) (tauAut (k := k) m).symm)

private def nagataCompK {k : Type} [Field k] [DecidableEq k] (m : Nat) : Poly2Aut (RFO k) :=
  autComp (qH k) (tauAut (k := k) m) (autComp (qH k) (epsAut (k := k) m) (tauAut (k := k) m).symm)

private theorem nagata_conj_formula {k : Type} [Field k] [DecidableEq k] (m : Nat)
    (s : RatFunc k) (hs : (RFO k).valid s) (hs2 : RatFunc.Eq (RatFunc.mul s s) RatFunc.one) :
    Poly2.Eq (RFO k) (nagataConj m s hs).f
      (Poly2.add (RFO k) (Poly2.Y (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.mul s (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) m)))) (nagataWK k m))) ∧
    Poly2.Eq (RFO k) (nagataConj m s hs).g (Poly2.sub (RFO k)
      (Poly2.sub (RFO k) (Poly2.Z (RFO k)) (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.mul ((RFO k).add (RFO k).one (RFO k).one) s)) (Poly2.mul (RFO k) (Poly2.Y (RFO k)) (nagataWK k m))))
      (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) m))) (Poly2.pow (RFO k) (nagataWK k m) 2))) := by
  let R := ratFuncRingOps k
  let C := qH k
  let c := zL k m
  have hc : R.valid c := qv m
  have hnc : R.valid (R.neg c) := C.valid_neg hc
  let xm := RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) m)
  have hxm : R.valid xm := qJ _
  let x2m := RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m + m))
  have hx2m : R.valid x2m := qJ _
  let d := RatFunc.mul s x2m
  have hd : R.valid d := C.valid_mul hs hx2m
  let sxm := RatFunc.mul s xm
  have hsxm : R.valid sxm := C.valid_mul hs hxm
  have hY := qM C
  have hZ := qL C
  have hY2 := qG C hY 2
  let W := Poly2.add R (Poly2.mul R (Poly2.const R xm) (Poly2.Z R)) (Poly2.pow R (Poly2.Y R) 2)
  have hW : Poly2.Valid R W := qE C (qB C (qA C hxm) hZ) hY2
  have hc_xm : R.eq (R.mul c xm) R.one := rfInvXPow_mul_X_pow m
  have hc_x2m : R.eq (R.mul c x2m) xm := rfInvXPow_mul_X_2m m
  have hd_c : R.eq (R.mul d c) sxm :=
    C.eq_trans (C.valid_mul hs (C.valid_mul hx2m hc)) (C.mul_assoc s x2m c)
      (C.mul_congr (C.eq_refl s) (C.eq_trans (C.valid_mul hc hx2m) (C.mul_comm x2m c) hc_x2m))
  have htau_g_eq : Poly2.Eq R (tauAut m).g (Poly2.mul R (Poly2.const R c) W) := by
    have h1 := zV C (qA C hc) (qB C (qA C hxm) hZ) hY2
    have hc_xmZ : Poly2.Eq R (Poly2.mul R (Poly2.const R c) (Poly2.mul R (Poly2.const R xm) (Poly2.Z R))) (Poly2.Z R) :=
      qD C (qB C (qB C (qA C hc) (qA C hxm)) hZ)
        (qK C (qh C (qA C hc) (qA C hxm) hZ))
        (qD C (qB C (qU C) hZ)
          (qN C (qB C (qA C hc) (qA C hxm)) hZ (qU C) hZ
            (qD C (qA C (C.valid_mul hc hxm)) (qK C (zN C hc hxm))
              (qD C (qA C C.valid_one) (qf C hc_xm) (p2_const_one C)))
            (qF C _))
          (zK C hZ))
    exact qK C (qD C (qE C (qB C (qA C hc) (qB C (qA C hxm) hZ))
        (qB C (qA C hc) hY2)) h1
      (qP C (qB C (qA C hc) (qB C (qA C hxm) hZ))
        (qB C (qA C hc) hY2) hZ (qB C (qA C hc) hY2) hc_xmZ (qF C _)))
  let mid := autComp C (epsGen d hd) (tauAut m).symm
  have hmid_f : Poly2.Eq R mid.f (epsGen d hd).f := qq C (epsGen d hd).valid_f (epsGen d hd).valid_g
  have hψf_step : Poly2.Eq R (Poly2.subst R (tauAut m).f (tauAut m).g mid.f)
      (Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W)) := by
    have h1 := qT C (tauAut m).valid_f (tauAut m).valid_g mid.valid_f
      (tauAut m).valid_f (tauAut m).valid_g (epsGen d hd).valid_f (qF C _) (qF C _) hmid_f
    have h2 := zC C (tauAut m).valid_f (tauAut m).valid_g hY (qB C (qA C hd) hZ)
    have h3 : Poly2.Eq R (Poly2.subst R (tauAut m).f (tauAut m).g (Poly2.mul R (Poly2.const R d) (Poly2.Z R)))
        (Poly2.mul R (Poly2.const R sxm) W) :=
      qD C (qB C (qA C hd) (qC C (tauAut m).valid_f (tauAut m).valid_g hZ))
        (qg C (tauAut m).valid_f (tauAut m).valid_g hd hZ)
        (qD C (qB C (qA C hd) (qB C (qA C hc) hW))
          (qN C (qA C hd) (qC C (tauAut m).valid_f (tauAut m).valid_g hZ)
            (qA C hd) (qB C (qA C hc) hW) (qF C _)
            (qD C (tauAut m).valid_g (qs C (tauAut m).valid_f (tauAut m).valid_g) htau_g_eq))
          (qD C (qB C (qB C (qA C hd) (qA C hc)) hW)
            (qK C (qh C (qA C hd) (qA C hc) hW))
            (qN C (qB C (qA C hd) (qA C hc)) hW (qA C hsxm) hW
              (qD C (qA C (C.valid_mul hd hc)) (qK C (zN C hd hc))
                (qf C hd_c))
              (qF C W))))
    exact qD C (qC C (tauAut m).valid_f (tauAut m).valid_g (epsGen d hd).valid_f) h1
      (qD C (qE C (qC C (tauAut m).valid_f (tauAut m).valid_g hY)
          (qC C (tauAut m).valid_f (tauAut m).valid_g (qB C (qA C hd) hZ))) h2
        (qP C (qC C (tauAut m).valid_f (tauAut m).valid_g hY)
          (qC C (tauAut m).valid_f (tauAut m).valid_g (qB C (qA C hd) hZ))
          hY (qB C (qA C hsxm) hW) (qq C (tauAut m).valid_f (tauAut m).valid_g) h3))
  refine ⟨hψf_step, ?_⟩
  let ψ1 := autComp C (tauAut m) (epsGen d hd)
  have hψ_assoc := qm C (tauAut m) (epsGen d hd) (tauAut m).symm
  have hψ1_f : Poly2.Eq R ψ1.f (Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W)) := by
    have h1 := qT C (tauAut m).valid_f (tauAut m).valid_g (epsGen d hd).valid_f
      (tauAut m).valid_f (tauAut m).valid_g mid.valid_f (qF C _) (qF C _) (qK C hmid_f)
    exact qD C (qC C (tauAut m).valid_f (tauAut m).valid_g mid.valid_f) h1 hψf_step
  have hψ1_g : Poly2.Eq R ψ1.g (tauAut m).g := qs C (tauAut m).valid_f (tauAut m).valid_g
  let F := Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W)
  have hF : Poly2.Valid R F := qE C hY (qB C (qA C hsxm) hW)
  have hψg_1 : Poly2.Eq R (Poly2.subst R (tauAut m).f (tauAut m).g mid.g)
      (Poly2.add R (tauAut m).g (Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R F 2))) := by
    have hsub_add := zC C ψ1.valid_f ψ1.valid_g hZ (qB C (qA C hnc) hY2)
    have hsub_Z := qs C ψ1.valid_f ψ1.valid_g
    have hsub_ncY2 : Poly2.Eq R (Poly2.subst R ψ1.f ψ1.g (Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R (Poly2.Y R) 2)))
        (Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R F 2)) :=
      qD C (qB C (qA C hnc) (qC C ψ1.valid_f ψ1.valid_g hY2))
        (qg C ψ1.valid_f ψ1.valid_g hnc hY2)
        (qN C (qA C hnc) (qC C ψ1.valid_f ψ1.valid_g hY2)
          (qA C hnc) (qG C hF 2) (qF C _)
          (qD C (qG C (qC C ψ1.valid_f ψ1.valid_g hY) 2)
            (p2_subst_pow C ψ1.valid_f ψ1.valid_g hY 2)
            (p2_pow_congr C (qC C ψ1.valid_f ψ1.valid_g hY) hF
              (qD C ψ1.valid_f (qq C ψ1.valid_f ψ1.valid_g) hψ1_f) 2)))
    exact qD C (qC C ψ1.valid_f ψ1.valid_g (tauAut m).valid_invG)
      (qK C hψ_assoc.2)
      (qD C (qE C (qC C ψ1.valid_f ψ1.valid_g hZ)
          (qC C ψ1.valid_f ψ1.valid_g (qB C (qA C hnc) hY2))) hsub_add
        (qP C (qC C ψ1.valid_f ψ1.valid_g hZ)
          (qC C ψ1.valid_f ψ1.valid_g (qB C (qA C hnc) hY2))
          (tauAut m).valid_g (qB C (qA C hnc) (qG C hF 2))
          (qD C ψ1.valid_g hsub_Z hψ1_g) hsub_ncY2))
  let two := R.add R.one R.one
  have htwo : R.valid two := C.valid_add C.valid_one C.valid_one
  have hYW := qB C hY hW
  have hW2 := qG C hW 2
  have hsxmW := qB C (qA C hsxm) hW
  have hT2_eq : Poly2.Eq R (Poly2.mul R (Poly2.const R (R.neg c))
      (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W))))
      (Poly2.neg R (Poly2.mul R (Poly2.const R (R.mul two s)) (Poly2.mul R (Poly2.Y R) W))) := by
    have hcoeff : R.eq (R.mul (R.neg c) (R.mul two sxm)) (R.neg (R.mul two s)) := by
      have h1 : R.eq (R.mul c (R.mul two sxm)) (R.mul two s) :=
        C.eq_trans (C.valid_mul (C.valid_mul hc htwo) hsxm) (C.eq_symm (C.mul_assoc c two sxm))
          (C.eq_trans (C.valid_mul (C.valid_mul htwo hc) hsxm) (C.mul_congr (C.mul_comm c two) (C.eq_refl sxm))
            (C.eq_trans (C.valid_mul htwo (C.valid_mul hc hsxm)) (C.mul_assoc two c sxm)
              (C.mul_congr (C.eq_refl two)
                (C.eq_trans (C.valid_mul (C.valid_mul hc hs) hxm) (C.eq_symm (C.mul_assoc c s xm))
                  (C.eq_trans (C.valid_mul (C.valid_mul hs hc) hxm) (C.mul_congr (C.mul_comm c s) (C.eq_refl xm))
                    (C.eq_trans (C.valid_mul hs (C.valid_mul hc hxm)) (C.mul_assoc s c xm)
                      (C.eq_trans (C.valid_mul hs C.valid_one) (C.mul_congr (C.eq_refl s) hc_xm) (C.mul_one s))))))))
      exact C.eq_trans (C.valid_neg (C.valid_mul hc (C.valid_mul htwo hsxm))) (cr_neg_mul C hc (C.valid_mul htwo hsxm)) (C.neg_congr h1)
    have hpull : Poly2.Eq R (Poly2.mul R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W))
        (Poly2.mul R (Poly2.const R sxm) (Poly2.mul R (Poly2.Y R) W)) :=
      qD C (qB C (qB C hY (qA C hsxm)) hW)
        (qK C (qh C hY (qA C hsxm) hW))
        (qD C (qB C (qB C (qA C hsxm) hY) hW)
          (qN C (qB C hY (qA C hsxm)) hW (qB C (qA C hsxm) hY) hW
            (ze C hY (qA C hsxm)) (qF C _))
          (qh C (qA C hsxm) hY hW))
    have hinner : Poly2.Eq R (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) (Poly2.mul R (Poly2.const R sxm) W)))
        (Poly2.mul R (Poly2.const R (R.mul two sxm)) (Poly2.mul R (Poly2.Y R) W)) :=
      qD C (qB C (qA C htwo) (qB C (qA C hsxm) hYW))
        (qN C (qA C htwo) (qB C hY hsxmW) (qA C htwo)
          (qB C (qA C hsxm) hYW) (qF C _) hpull)
        (qD C (qB C (qB C (qA C htwo) (qA C hsxm)) hYW)
          (qK C (qh C (qA C htwo) (qA C hsxm) hYW))
          (qN C (qB C (qA C htwo) (qA C hsxm)) hYW
            (qA C (C.valid_mul htwo hsxm)) hYW (qK C (zN C htwo hsxm)) (qF C _)))
    exact qD C (qB C (qA C hnc) (qB C (qA C (C.valid_mul htwo hsxm)) hYW))
      (qN C (qA C hnc) (qB C (qA C htwo) (qB C hY hsxmW))
        (qA C hnc) (qB C (qA C (C.valid_mul htwo hsxm)) hYW) (qF C _) hinner)
      (qD C (qB C (qB C (qA C hnc) (qA C (C.valid_mul htwo hsxm))) hYW)
        (qK C (qh C (qA C hnc) (qA C (C.valid_mul htwo hsxm)) hYW))
        (qD C (qB C (qA C (C.valid_neg (C.valid_mul htwo hs))) hYW)
          (qN C (qB C (qA C hnc) (qA C (C.valid_mul htwo hsxm))) hYW
            (qA C (C.valid_neg (C.valid_mul htwo hs))) hYW
            (qD C (qA C (C.valid_mul hnc (C.valid_mul htwo hsxm)))
              (qK C (zN C hnc (C.valid_mul htwo hsxm))) (qf C hcoeff))
            (qF C _))
          (qD C (qB C (qn C (qA C (C.valid_mul htwo hs))) hYW)
            (qN C (qA C (C.valid_neg (C.valid_mul htwo hs))) hYW
              (qn C (qA C (C.valid_mul htwo hs))) hYW
              (qK C (p2_const_neg C (C.valid_mul htwo hs))) (qF C _))
            (p2_neg_mul C (qA C (C.valid_mul htwo hs)) hYW))))
  have hT3_eq : Poly2.Eq R (Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R (Poly2.mul R (Poly2.const R sxm) W) 2))
      (Poly2.neg R (Poly2.mul R (Poly2.const R xm) (Poly2.pow R W 2))) := by
    have hcoeff : R.eq (R.mul (R.neg c) (R.mul sxm sxm)) (R.neg xm) := by
      have hsxm2 : R.eq (R.mul sxm sxm) x2m :=
        C.eq_trans (C.valid_mul (C.valid_mul hs hxm) (C.valid_mul hs hxm)) (C.eq_refl _)
          (C.eq_trans (C.valid_mul hs (C.valid_mul hxm (C.valid_mul hs hxm))) (C.mul_assoc s xm (R.mul s xm))
            (C.eq_trans (C.valid_mul hs (C.valid_mul hs (C.valid_mul hxm hxm)))
              (C.mul_congr (C.eq_refl s)
                (C.eq_trans (C.valid_mul (C.valid_mul hxm hs) hxm) (C.eq_symm (C.mul_assoc xm s xm))
                  (C.eq_trans (C.valid_mul (C.valid_mul hs hxm) hxm) (C.mul_congr (C.mul_comm xm s) (C.eq_refl xm))
                    (C.mul_assoc s xm xm))))
              (C.eq_trans (C.valid_mul (C.valid_mul hs hs) (C.valid_mul hxm hxm)) (C.eq_symm (C.mul_assoc s s (R.mul xm xm)))
                (C.eq_trans (C.valid_mul C.valid_one hx2m)
                  (C.mul_congr hs2 (zQ (qJ _) (rf_eq_symm (rf_ofPoly_mul _ _))
                    (zO.2 (p1_pow_add (Poly1.X : Poly1 k) m m))))
                  (C.eq_trans (C.valid_mul hx2m C.valid_one) (C.mul_comm R.one x2m) (C.mul_one x2m))))))
      exact C.eq_trans (C.valid_neg (C.valid_mul hc (C.valid_mul hsxm hsxm))) (cr_neg_mul C hc (C.valid_mul hsxm hsxm))
        (C.neg_congr (C.eq_trans (C.valid_mul hc hx2m) (C.mul_congr (C.eq_refl c) hsxm2) hc_x2m))
    have hsq : Poly2.Eq R (Poly2.pow R (Poly2.mul R (Poly2.const R sxm) W) 2)
        (Poly2.mul R (Poly2.const R (R.mul sxm sxm)) (Poly2.pow R W 2)) :=
      qD C (qB C hsxmW hsxmW) (p2_pow_two_eq C hsxmW)
        (qD C (qB C (qA C hsxm) (qB C hW hsxmW))
          (qh C (qA C hsxm) hW hsxmW)
          (qD C (qB C (qA C hsxm) (qB C (qA C hsxm) (qB C hW hW)))
            (qN C (qA C hsxm) (qB C hW hsxmW) (qA C hsxm)
              (qB C (qA C hsxm) (qB C hW hW)) (qF C _)
              (qD C (qB C (qB C hW (qA C hsxm)) hW)
                (qK C (qh C hW (qA C hsxm) hW))
                (qD C (qB C (qB C (qA C hsxm) hW) hW)
                  (qN C (qB C hW (qA C hsxm)) hW (qB C (qA C hsxm) hW) hW
                    (ze C hW (qA C hsxm)) (qF C _))
                  (qh C (qA C hsxm) hW hW))))
            (qD C (qB C (qB C (qA C hsxm) (qA C hsxm)) (qB C hW hW))
              (qK C (qh C (qA C hsxm) (qA C hsxm) (qB C hW hW)))
              (qN C (qB C (qA C hsxm) (qA C hsxm)) (qB C hW hW)
                (qA C (C.valid_mul hsxm hsxm)) hW2
                (qK C (zN C hsxm hsxm)) (qK C (p2_pow_two_eq C hW))))))
    exact qD C (qB C (qA C hnc) (qB C (qA C (C.valid_mul hsxm hsxm)) hW2))
      (qN C (qA C hnc) (qG C hsxmW 2)
        (qA C hnc) (qB C (qA C (C.valid_mul hsxm hsxm)) hW2) (qF C _) hsq)
      (qD C (qB C (qB C (qA C hnc) (qA C (C.valid_mul hsxm hsxm))) hW2)
        (qK C (qh C (qA C hnc) (qA C (C.valid_mul hsxm hsxm)) hW2))
        (qD C (qB C (qA C (C.valid_neg hxm)) hW2)
          (qN C (qB C (qA C hnc) (qA C (C.valid_mul hsxm hsxm))) hW2
            (qA C (C.valid_neg hxm)) hW2
            (qD C (qA C (C.valid_mul hnc (C.valid_mul hsxm hsxm)))
              (qK C (zN C hnc (C.valid_mul hsxm hsxm))) (qf C hcoeff))
            (qF C _))
          (qD C (qB C (qn C (qA C hxm)) hW2)
            (qN C (qA C (C.valid_neg hxm)) hW2 (qn C (qA C hxm)) hW2
              (qK C (p2_const_neg C hxm)) (qF C _))
            (p2_neg_mul C (qA C hxm) hW2))))
  let ncY2 := Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R (Poly2.Y R) 2)
  let T2 := Poly2.neg R (Poly2.mul R (Poly2.const R (R.mul two s)) (Poly2.mul R (Poly2.Y R) W))
  let T3 := Poly2.neg R (Poly2.mul R (Poly2.const R xm) (Poly2.pow R W 2))
  have hncY2 := qB C (qA C hnc) hY2
  have hcY2 := qB C (qA C hc) hY2
  have hT2 : Poly2.Valid R T2 := qn C (qB C (qA C (C.valid_mul htwo hs)) hYW)
  have hT3 : Poly2.Valid R T3 := qn C (qB C (qA C hxm) hW2)
  have hdist : Poly2.Eq R (Poly2.mul R (Poly2.const R (R.neg c)) (Poly2.pow R F 2))
      (Poly2.add R (Poly2.add R ncY2 T2) T3) := by
    have hsqF := p2_sq_add C hY hsxmW
    have hA := qE C hY2 (qB C (qA C htwo) (qB C hY hsxmW))
    have hB := qG C hsxmW 2
    exact qD C (qB C (qA C hnc) (qE C hA hB))
      (qN C (qA C hnc) (qG C hF 2) (qA C hnc) (qE C hA hB)
        (qF C _) hsqF)
      (qD C (qE C (qB C (qA C hnc) hA) (qB C (qA C hnc) hB))
        (zV C (qA C hnc) hA hB)
        (qP C (qB C (qA C hnc) hA) (qB C (qA C hnc) hB)
          (qE C hncY2 hT2) hT3
          (qD C (qE C hncY2 (qB C (qA C hnc)
              (qB C (qA C htwo) (qB C hY hsxmW))))
            (zV C (qA C hnc) hY2 (qB C (qA C htwo) (qB C hY hsxmW)))
            (qP C hncY2 (qB C (qA C hnc)
              (qB C (qA C htwo) (qB C hY hsxmW))) hncY2 hT2 (qF C _) hT2_eq))
          hT3_eq))
  have hc_cancel : Poly2.Eq R (Poly2.add R (Poly2.mul R (Poly2.const R c) (Poly2.pow R (Poly2.Y R) 2)) ncY2) (Poly2.zero R) :=
    qD C (qB C (qE C (qA C hc) (qA C hnc)) hY2)
      (qK C (zu C (qA C hc) (qA C hnc) hY2))
      (qD C (qB C (qI C) hY2)
        (qN C (qE C (qA C hc) (qA C hnc)) hY2 (qI C) hY2
          (qD C (qA C (C.valid_add hc hnc)) (qK C (zf C hc hnc))
            (qD C (qA C C.valid_zero) (qf C (C.add_neg c)) (qp C)))
          (qF C _))
        (zI C hY2))
  have hfin : Poly2.Eq R (Poly2.add R (tauAut m).g (Poly2.add R (Poly2.add R ncY2 T2) T3))
      (Poly2.add R (Poly2.add R (Poly2.Z R) T2) T3) :=
    qD C (qE C (qE C (tauAut m).valid_g (qE C hncY2 hT2)) hT3)
      (qK C (qz C (tauAut m).valid_g (qE C hncY2 hT2) hT3))
      (qP C (qE C (tauAut m).valid_g (qE C hncY2 hT2)) hT3 (qE C hZ hT2) hT3
        (qD C (qE C (qE C (tauAut m).valid_g hncY2) hT2)
          (qK C (qz C (tauAut m).valid_g hncY2 hT2))
          (qP C (qE C (tauAut m).valid_g hncY2) hT2 hZ hT2
            (qD C (qE C hZ (qE C hcY2 hncY2)) (qz C hZ hcY2 hncY2)
              (qD C (qE C hZ (qI C))
                (qP C hZ (qE C hcY2 hncY2) hZ (qI C) (qF C _) hc_cancel)
                (qr C hZ)))
            (qF C _)))
        (qF C _))
  exact qD C (qE C (tauAut m).valid_g (qB C (qA C hnc) (qG C hF 2))) hψg_1
    (qD C (qE C (tauAut m).valid_g (qE C (qE C hncY2 hT2) hT3))
      (qP C (tauAut m).valid_g (qB C (qA C hnc) (qG C hF 2))
        (tauAut m).valid_g (qE C (qE C hncY2 hT2) hT3) (qF C _) hdist)
      hfin)

private theorem bc_sub {k : Type} [Field k] [DecidableEq k] (P Q : Poly2 (Poly1 k)) :
    Poly2.Eq (RFO k) (bcPoly (Poly2.sub (P1O k) P Q))
      (Poly2.sub (RFO k) (bcPoly P) (bcPoly Q)) :=
  qD (qH k) (qE (qH k) (qQ P) (qQ (Poly2.neg (P1O k) Q)))
    (bc_add P (Poly2.neg (P1O k) Q))
    (qP (qH k) (qQ P) (qQ (Poly2.neg (P1O k) Q))
      (qQ P) (qn (qH k) (qQ Q))
      (qF (qH k) _) (bc_neg Q))

private theorem bc_nagataW {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    Poly2.Eq (RFO k) (bcPoly (nagataW (k := k) m))
      (Poly2.add (RFO k)
        (Poly2.mul (RFO k) (Poly2.const (RFO k) (RatFunc.ofPoly (Poly1.pow Poly1.X m))) (Poly2.Z (RFO k)))
        (Poly2.pow (RFO k) (Poly2.Y (RFO k)) 2)) := by
  let C := qH k
  exact qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
    (qP C (qQ _) (qQ _)
      (qB C (qA C (qJ _)) (qL C)) (qG C (qM C) 2)
      (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
        (qN C (qQ _) (qQ _) (qA C (qJ _)) (qL C)
          (bc_const _) bc_Z))
      (qD C (qG C (qQ _) 2) (bc_pow _ 2) (p2_pow_congr C (qQ _) (qM C) bc_Y 2)))

private theorem nagataCompK_eq {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    Poly2.Eq (RFO k) (nagataCompK (k := k) m).f (bcPoly (nagataY m)) ∧
    Poly2.Eq (RFO k) (nagataCompK (k := k) m).g (bcPoly (nagataZ m)) ∧
    Poly2.Eq (RFO k) (nagataCompK (k := k) m).invF (bcPoly (nagataInvY m)) ∧
    Poly2.Eq (RFO k) (nagataCompK (k := k) m).invG (bcPoly (nagataInvZ m)) := by
  let R := ratFuncRingOps k
  let C := qH k
  let xm := RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) m)
  let x2m := RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m + m))
  let two := R.add R.one R.one
  have hxm : R.valid xm := qJ _
  have hx2m : R.valid x2m := qJ _
  have htwo : R.valid two := C.valid_add C.valid_one C.valid_one
  have hY := qM C
  have hZ := qL C
  let WK := Poly2.add R (Poly2.mul R (Poly2.const R xm) (Poly2.Z R)) (Poly2.pow R (Poly2.Y R) 2)
  have hWK : Poly2.Valid R WK := qE C (qB C (qA C hxm) hZ) (qG C hY 2)
  have hbcW : Poly2.Eq R (bcPoly (nagataW (k := k) m)) WK := bc_nagataW m
  have h2_ofPoly : R.eq (RatFunc.ofPoly (Poly1.add Poly1.one Poly1.one)) two :=
    zQ htwo (rf_ofPoly_add Poly1.one Poly1.one) (rf_add_congr (zZ _) (zZ _))
  have hfwd := nagata_conj_formula (k := k) m R.one C.valid_one (C.mul_one R.one)
  have h1x2m : R.eq (R.mul R.one x2m) x2m := C.eq_trans (C.valid_mul hx2m C.valid_one) (C.mul_comm R.one x2m) (C.mul_one x2m)
  have h1xm : R.eq (R.mul R.one xm) xm := C.eq_trans (C.valid_mul hxm C.valid_one) (C.mul_comm R.one xm) (C.mul_one xm)
  have heps1 : Poly2Aut.sameMap (epsAut m) (epsGen (R.mul R.one x2m) (C.valid_mul C.valid_one hx2m)) :=
    ⟨qP C hY (qB C (qA C hx2m) hZ) hY (qB C (qA C (C.valid_mul C.valid_one hx2m)) hZ)
      (qF C _) (qN C (qA C hx2m) hZ (qA C (C.valid_mul C.valid_one hx2m)) hZ
        (qf C (C.eq_symm h1x2m)) (qF C _)), qF C _⟩
  have hψ1_sm : Poly2Aut.sameMap (nagataCompK (k := k) m) (nagataConj m R.one C.valid_one) :=
    qu C (qc C _) (qu C heps1 (qc C _))
  have hbc_nY : Poly2.Eq R (bcPoly (nagataY m)) (Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R xm) WK)) :=
    qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
      (qP C (qQ _) (qQ _) hY (qB C (qA C hxm) hWK) bc_Y
        (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
          (qN C (qQ _) (qQ _) (qA C hxm) hWK (bc_const _) hbcW)))
  have hbc_nZ : Poly2.Eq R (bcPoly (nagataZ m))
      (Poly2.sub R (Poly2.sub R (Poly2.Z R) (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) WK)))
        (Poly2.mul R (Poly2.const R xm) (Poly2.pow R WK 2))) :=
    qD C (zb C (qQ _) (qQ _)) (bc_sub _ _)
      (qP C (qQ _) (qn C (qQ _))
        (zb C hZ (qB C (qA C htwo) (qB C hY hWK)))
        (qn C (qB C (qA C hxm) (qG C hWK 2)))
        (qD C (zb C (qQ _) (qQ _)) (bc_sub _ _)
          (qP C (qQ _) (qn C (qQ _)) hZ
            (qn C (qB C (qA C htwo) (qB C hY hWK))) bc_Z
            (p2_neg_congr C (qQ _) (qB C (qA C htwo) (qB C hY hWK)) (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
              (qN C (qQ _) (qQ _) (qA C htwo) (qB C hY hWK)
                (qD C (qA C (qJ _)) (bc_const _) (qf C h2_ofPoly))
                (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
                  (qN C (qQ _) (qQ _) hY hWK bc_Y hbcW)))))))
        (p2_neg_congr C (qQ _) (qB C (qA C hxm) (qG C hWK 2)) (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
          (qN C (qQ _) (qQ _) (qA C hxm) (qG C hWK 2) (bc_const _)
            (qD C (qG C (qQ _) 2) (bc_pow _ 2) (p2_pow_congr C (qQ _) hWK hbcW 2))))))
  have hF_eq : Poly2.Eq R (nagataCompK (k := k) m).f (bcPoly (nagataY m)) :=
    qD C (nagataConj m R.one C.valid_one).valid_f
      hψ1_sm.1
      (qD C (qE C hY (qB C (qA C (C.valid_mul C.valid_one hxm)) hWK)) hfwd.1
        (qD C (qE C hY (qB C (qA C hxm) hWK))
          (qP C hY (qB C (qA C (C.valid_mul C.valid_one hxm)) hWK)
            hY (qB C (qA C hxm) hWK) (qF C _)
            (qN C (qA C (C.valid_mul C.valid_one hxm)) hWK (qA C hxm) hWK
              (qf C h1xm) (qF C _)))
          (qK C hbc_nY)))
  have hG_eq : Poly2.Eq R (nagataCompK (k := k) m).g (bcPoly (nagataZ m)) :=
    qD C (nagataConj m R.one C.valid_one).valid_g
      hψ1_sm.2
      (qD C (zb C (zb C hZ (qB C (qA C (C.valid_mul htwo C.valid_one)) (qB C hY hWK)))
          (qB C (qA C hxm) (qG C hWK 2))) hfwd.2
        (qD C (zb C (zb C hZ (qB C (qA C htwo) (qB C hY hWK)))
            (qB C (qA C hxm) (qG C hWK 2)))
          (qP C (zb C hZ (qB C (qA C (C.valid_mul htwo C.valid_one)) (qB C hY hWK)))
            (qn C (qB C (qA C hxm) (qG C hWK 2)))
            (zb C hZ (qB C (qA C htwo) (qB C hY hWK)))
            (qn C (qB C (qA C hxm) (qG C hWK 2)))
            (qP C hZ (qn C (qB C (qA C (C.valid_mul htwo C.valid_one)) (qB C hY hWK)))
              hZ (qn C (qB C (qA C htwo) (qB C hY hWK))) (qF C _)
              (p2_neg_congr C (qB C (qA C (C.valid_mul htwo C.valid_one)) (qB C hY hWK)) (qB C (qA C htwo) (qB C hY hWK)) (qN C (qA C (C.valid_mul htwo C.valid_one)) (qB C hY hWK)
                (qA C htwo) (qB C hY hWK) (qf C (C.mul_one two)) (qF C _))))
            (qF C _))
          (qK C hbc_nZ)))
  let n1 := R.neg R.one
  have hn1 : R.valid n1 := C.valid_neg C.valid_one
  have hn1_sq : R.eq (R.mul n1 n1) R.one :=
    C.eq_trans (C.valid_neg (C.valid_mul C.valid_one hn1)) (cr_neg_mul C C.valid_one hn1)
      (C.eq_trans (C.valid_neg (C.valid_neg (C.valid_mul C.valid_one C.valid_one)))
        (C.neg_congr (cr_mul_neg C C.valid_one C.valid_one))
        (C.eq_trans (C.valid_mul C.valid_one C.valid_one) (cr_neg_neg C (C.valid_mul C.valid_one C.valid_one)) (C.mul_one R.one)))
  have hinv := nagata_conj_formula (k := k) m n1 hn1 hn1_sq
  have hn1_mul : ∀ (a : RatFunc k) (ha : R.valid a), R.eq (R.mul n1 a) (R.neg a) := fun a ha =>
    C.eq_trans (C.valid_neg (C.valid_mul C.valid_one ha)) (cr_neg_mul C C.valid_one ha)
      (C.neg_congr (C.eq_trans (C.valid_mul ha C.valid_one) (C.mul_comm R.one a) (C.mul_one a)))
  have hψ_symm_sm : Poly2Aut.sameMap (nagataCompK (k := k) m).symm (nagataConj m n1 hn1) :=
    conj_symm_eq C (tauAut (k := k) m) (epsAut (k := k) m) (epsGen (R.mul n1 x2m) (C.valid_mul hn1 hx2m))
      ⟨qP C hY (qB C (qA C (C.valid_mul hn1 hx2m)) hZ)
        hY (qB C (qA C (C.valid_neg hx2m)) hZ) (qF C _)
        (qN C (qA C (C.valid_mul hn1 hx2m)) hZ (qA C (C.valid_neg hx2m)) hZ
          (qf C (hn1_mul x2m hx2m)) (qF C _)), qF C _⟩
  have hbc_iY : Poly2.Eq R (bcPoly (nagataInvY m))
      (Poly2.add R (Poly2.Y R) (Poly2.mul R (Poly2.const R (R.mul n1 xm)) WK)) :=
    qD C (zb C (qQ _) (qQ _)) (bc_sub _ _)
      (qP C (qQ _) (qn C (qQ _))
        hY (qB C (qA C (C.valid_mul hn1 hxm)) hWK) bc_Y
        (qD C (qn C (qB C (qA C hxm) hWK))
          (p2_neg_congr C (qQ _) (qB C (qA C hxm) hWK) (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
            (qN C (qQ _) (qQ _) (qA C hxm) hWK (bc_const _) hbcW)))
          (qD C (qB C (qn C (qA C hxm)) hWK)
            (qK C (p2_neg_mul C (qA C hxm) hWK))
            (qN C (qn C (qA C hxm)) hWK (qA C (C.valid_mul hn1 hxm)) hWK
              (qD C (qA C (C.valid_neg hxm)) (p2_const_neg C hxm)
                (qf C (C.eq_symm (hn1_mul xm hxm))))
              (qF C _)))))
  have hbc_iZ : Poly2.Eq R (bcPoly (nagataInvZ m))
      (Poly2.sub R (Poly2.sub R (Poly2.Z R) (Poly2.mul R (Poly2.const R (R.mul two n1)) (Poly2.mul R (Poly2.Y R) WK)))
        (Poly2.mul R (Poly2.const R xm) (Poly2.pow R WK 2))) := by
    have h2n1 : R.eq (R.mul two n1) (R.neg two) :=
      C.eq_trans (C.valid_mul hn1 htwo) (C.mul_comm two n1) (hn1_mul two htwo)
    have hneg_2n1 : Poly2.Eq R (Poly2.neg R (Poly2.mul R (Poly2.const R (R.mul two n1)) (Poly2.mul R (Poly2.Y R) WK)))
        (Poly2.mul R (Poly2.const R two) (Poly2.mul R (Poly2.Y R) WK)) :=
      qD C (qn C (qn C (qB C (qA C htwo) (qB C hY hWK))))
        (p2_neg_congr C (qB C (qA C (C.valid_mul htwo hn1)) (qB C hY hWK)) (qn C (qB C (qA C htwo) (qB C hY hWK))) (qD C (qB C (qn C (qA C htwo)) (qB C hY hWK))
          (qN C (qA C (C.valid_mul htwo hn1)) (qB C hY hWK)
            (qn C (qA C htwo)) (qB C hY hWK)
            (qD C (qA C (C.valid_neg htwo)) (qf C h2n1) (qK C (p2_const_neg C htwo)))
            (qF C _))
          (p2_neg_mul C (qA C htwo) (qB C hY hWK))))
        (p2_neg_neg C (qB C (qA C htwo) (qB C hY hWK)))
    exact qD C (zb C (qQ _) (qQ _)) (bc_sub _ _)
      (qP C (qQ _) (qn C (qQ _))
        (zb C hZ (qB C (qA C (C.valid_mul htwo hn1)) (qB C hY hWK)))
        (qn C (qB C (qA C hxm) (qG C hWK 2)))
        (qD C (qE C (qQ _) (qQ _)) (bc_add _ _)
          (qP C (qQ _) (qQ _) hZ
            (qn C (qB C (qA C (C.valid_mul htwo hn1)) (qB C hY hWK))) bc_Z
            (qD C (qB C (qA C htwo) (qB C hY hWK))
              (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
                (qN C (qQ _) (qQ _) (qA C htwo) (qB C hY hWK)
                  (qD C (qA C (qJ _)) (bc_const _) (qf C h2_ofPoly))
                  (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
                    (qN C (qQ _) (qQ _) hY hWK bc_Y hbcW))))
              (qK C hneg_2n1))))
        (p2_neg_congr C (qQ _) (qB C (qA C hxm) (qG C hWK 2)) (qD C (qB C (qQ _) (qQ _)) (bc_mul _ _)
          (qN C (qQ _) (qQ _) (qA C hxm) (qG C hWK 2) (bc_const _)
            (qD C (qG C (qQ _) 2) (bc_pow _ 2) (p2_pow_congr C (qQ _) hWK hbcW 2))))))
  have hIF_eq : Poly2.Eq R (nagataCompK (k := k) m).invF (bcPoly (nagataInvY m)) :=
    qD C (nagataConj m n1 hn1).valid_f
      hψ_symm_sm.1
      (qD C (qE C hY (qB C (qA C (C.valid_mul hn1 hxm)) hWK)) hinv.1 (qK C hbc_iY))
  have hIG_eq : Poly2.Eq R (nagataCompK (k := k) m).invG (bcPoly (nagataInvZ m)) :=
    qD C (nagataConj m n1 hn1).valid_g
      hψ_symm_sm.2
      (qD C (zb C (zb C hZ (qB C (qA C (C.valid_mul htwo hn1)) (qB C hY hWK)))
          (qB C (qA C hxm) (qG C hWK 2))) hinv.2 (qK C hbc_iZ))
  exact ⟨hF_eq, hG_eq, hIF_eq, hIG_eq⟩

private theorem nagata_lift {k : Type} [Field k] [DecidableEq k]
    (f g P Q : Poly2 (Poly1 k)) (fK gK PK QK : Poly2 (RatFunc k))
    (hfK : Poly2.Valid (RFO k) fK) (hgK : Poly2.Valid (RFO k) gK)
    (hPK : Poly2.Valid (RFO k) PK) (hQK : Poly2.Valid (RFO k) QK)
    (ef : Poly2.Eq (RFO k) fK (bcPoly f))
    (eg : Poly2.Eq (RFO k) gK (bcPoly g))
    (eP : Poly2.Eq (RFO k) PK (bcPoly P))
    (eQ : Poly2.Eq (RFO k) QK (bcPoly Q))
    (hsub : Poly2.Eq (RFO k) (Poly2.subst (RFO k) fK gK PK) QK) :
    Poly2.Eq (P1O k) (Poly2.subst (P1O k) f g P) Q :=
  zS.1 (qD (qH k) (qC (qH k) (qQ f) (qQ g) (qQ P)) (bc_subst f g P)
    (qD (qH k) (qC (qH k) hfK hgK hPK)
      (qT (qH k) (qQ f) (qQ g) (qQ P) hfK hgK hPK
        (qK (qH k) ef) (qK (qH k) eg) (qK (qH k) eP))
      (qD (qH k) hQK hsub eQ)))

private theorem nagataAut_inv_laws {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    Poly2.Eq (P1O k) (Poly2.subst (P1O k) (nagataInvY m) (nagataInvZ m) (nagataY m)) (Poly2.Y (P1O k)) ∧
    Poly2.Eq (P1O k) (Poly2.subst (P1O k) (nagataInvY m) (nagataInvZ m) (nagataZ m)) (Poly2.Z (P1O k)) ∧
    Poly2.Eq (P1O k) (Poly2.subst (P1O k) (nagataY m) (nagataZ m) (nagataInvY m)) (Poly2.Y (P1O k)) ∧
    Poly2.Eq (P1O k) (Poly2.subst (P1O k) (nagataY m) (nagataZ m) (nagataInvZ m)) (Poly2.Z (P1O k)) := by
  let CK := qH k
  let ψ := nagataCompK (k := k) m
  rcases nagataCompK_eq (k := k) m with ⟨hF, hG, hIF, hIG⟩
  exact ⟨nagata_lift _ _ _ _ ψ.invF ψ.invG ψ.f (Poly2.Y _) ψ.valid_invF ψ.valid_invG ψ.valid_f (qM CK) hIF hIG hF (qK CK bc_Y) ψ.left_y,
         nagata_lift _ _ _ _ ψ.invF ψ.invG ψ.g (Poly2.Z _) ψ.valid_invF ψ.valid_invG ψ.valid_g (qL CK) hIF hIG hG (qK CK bc_Z) ψ.left_z,
         nagata_lift _ _ _ _ ψ.f ψ.g ψ.invF (Poly2.Y _) ψ.valid_f ψ.valid_g ψ.valid_invF (qM CK) hF hG hIF (qK CK bc_Y) ψ.right_y,
         nagata_lift _ _ _ _ ψ.f ψ.g ψ.invG (Poly2.Z _) ψ.valid_f ψ.valid_g ψ.valid_invG (qL CK) hF hG hIG (qK CK bc_Z) ψ.right_z⟩

private def nagataAut {k : Type} [Field k] [DecidableEq k] (m : Nat) : Poly2Aut (P1O k) where
  f := nagataY m
  g := nagataZ m
  invF := nagataInvY m
  invG := nagataInvZ m
  valid_f := fun _ _ => trivial
  valid_g := fun _ _ => trivial
  valid_invF := fun _ _ => trivial
  valid_invG := fun _ _ => trivial
  left_y := (nagataAut_inv_laws m).1
  left_z := (nagataAut_inv_laws m).2.1
  right_y := (nagataAut_inv_laws m).2.2.1
  right_z := (nagataAut_inv_laws m).2.2.2

private theorem nagataAut_baseChange_evalWord {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    Poly2Aut.EvalWord [tauAut (k := k) m, epsAut (k := k) m, (tauAut (k := k) m).symm] (qd (nagataAut m)) := by
  let CK := qH k
  let ψ := nagataCompK (k := k) m
  have hEq := nagataCompK_eq (k := k) m
  have hsm : Poly2Aut.sameMap ψ (qd (nagataAut (k := k) m)) := ⟨hEq.1, hEq.2.1⟩
  have hwe : Poly2Aut.EvalWord [tauAut (k := k) m, epsAut (k := k) m, (tauAut (k := k) m).symm] ψ :=
    ⟨autComp CK (epsAut m) (tauAut m).symm,
     ⟨(tauAut m).symm, qc CK _, qe CK _ _⟩,
     qe CK _ _⟩
  exact evalWord_sameMap CK [tauAut (k := k) m, epsAut (k := k) m, (tauAut (k := k) m).symm] hwe hsm

private theorem nagataAut_word_reduced {k : Type} [Field k] [DecidableEq k] (m : Nat) :
    Poly2Aut.IsReducedWord [tauAut (k := k) m, epsAut m, (tauAut m).symm] := by
  have hτj := tauGen_isJonq (zL k m) (qv m)
  have hτnb := tauGen_not_borel (zL k m) (qv m) (rfInvXPow_ne_zero m)
  have hεa := epsGen_isAffine (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m + m))) (qJ _)
  have hεnb := epsAut_not_borel (k := k) m
  have hτij := isJonq_symm (qH k) hτj
  have hτinb : ¬ (tauAut (k := k) m).symm.IsBorel := fun h => hτnb (isBorel_of_symm (qH k) h)
  exact .cons_jonq hτj hτnb hεa hεnb (.cons_aff hεa hεnb hτij hτinb (.single_jonq hτij hτinb))

private theorem borel_tdeg_g_le_one {k : Type} [Field k] [DecidableEq k]
    {ψ : Poly2Aut (RFO k)} (hB : ψ.IsBorel) : tdeg ψ.g ≤ 1 := by
  rcases hB.1 with ⟨_, _, _, d, e, u, _, _, _, hd, he, hu, _, _, hg⟩
  rw [zD ψ.valid_g (qE (qH k) (qE (qH k) (qB (qH k) (qA (qH k) hd) (qM (qH k))) (qB (qH k) (qA (qH k) he) (qL (qH k)))) (qA (qH k) hu)) hg]
  have hdY : tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) d) (Poly2.Y (RFO k))) ≤ 1 := by
    have h1 := tdeg_mul_le (qA (qH k) hd) (qM (qH k))
    rw [zd d, tdeg_Y] at h1; omega
  have heZ : tdeg (Poly2.mul (RFO k) (Poly2.const (RFO k) e) (Poly2.Z (RFO k))) ≤ 1 := by
    have h1 := tdeg_mul_le (qA (qH k) he) (qL (qH k))
    rw [zd e, tdeg_Z] at h1; omega
  have h1 := tdeg_add_le
      (qE (qH k) (qB (qH k) (qA (qH k) hd) (qM (qH k)))
        (qB (qH k) (qA (qH k) he) (qL (qH k))))
      (qA (qH k) hu)
  have h2 := tdeg_add_le
      (qB (qH k) (qA (qH k) hd) (qM (qH k)))
      (qB (qH k) (qA (qH k) he) (qL (qH k)))
  rw [zd u] at h1
  omega

private theorem wild_of_rightmost_tauInv {k : Type} [Field k] [DecidableEq k]
    {m : Nat} (hm : 1 ≤ m)
    {l : List (Poly2Aut (RFO k))}
    {χ : Poly2Aut (P1O k)}
    (hr : Poly2Aut.IsReducedWord (l ++ [(tauAut m).symm]))
    (he : Poly2Aut.EvalWord (l ++ [(tauAut m).symm]) (qd χ)) :
    ¬ χ.IsTame := by
  let CK := qH k
  let RK := ratFuncRingOps k
  let CR := zs k
  let RR := poly1RingOps k
  have hτj := tauGen_isJonq (zL k m) (qv m)
  have hτnb := tauGen_not_borel (zL k m) (qv m) (rfInvXPow_ne_zero m)
  have hτij := isJonq_symm CK hτj
  have hτinb : ¬ (tauAut (k := k) m).symm.IsBorel := fun h => hτnb (isBorel_of_symm CK h)
  intro htame
  rcases isTame_to_reducedWord htame with hB | ⟨w, hwne, hrw, hew⟩
  · have hBK : (qd χ).IsBorel := ⟨zY (qX χ) hB.1, isBaseChange_jonq (qX χ) hB.2⟩
    have hdeg1 := borel_tdeg_g_le_one hBK
    have hdeg2 := (reducedWord_deg_and_nonId (l ++ [(tauAut m).symm]) (qd χ) (by simp) hr he).2.1 l _ rfl hτij
    omega
  · rcases zg w with rfl | ⟨w₀, j₁, rfl⟩
    · exact absurd rfl hwne
    have hrwK := baseChange_reducedWord hrw
    have hewK := baseChange_evalWord hew
    rcases rightmost_jonq_unique hrwK hr hτij hτinb hewK he with ⟨l₁, j₁K, hmap_eq, hj1Kj, hnbj1K, hcompB⟩
    have hj1K_eq : j₁K = qd j₁ := by
      have h1 : (w₀ ++ [j₁]).map qd = w₀.map qd ++ [qd j₁] := by simp
      rw [h1] at hmap_eq
      have h2 := congrArg List.getLast? hmap_eq
      simp at h2
      exact h2.symm
    rw [hj1K_eq] at hj1Kj hnbj1K hcompB; rw [poly2Aut_symm_symm] at hcompB
    have hj1_jonq : j₁.IsJonq := by
      rcases (zE w₀ j₁ hrw).2.1 with ⟨ha, _⟩ | ⟨hj, _⟩
      · exact absurd ⟨zY (qX j₁) ha, hj1Kj⟩ hnbj1K
      · exact hj
    rcases hj1_jonq with ⟨α, β, γ, P, hα, _, hγ, _, hPZ, hf1, hg1⟩
    rcases hcompB.1 with ⟨_, _, _, d, e, u, _, _, _, hd, he0, hu, _, _, hgA⟩
    have hA20 : RK.eq ((autComp CK (qd j₁) (tauAut m)).g.coeff RK 2 0) RK.zero := by
      have h1 := CK.eq_trans (qE CK (qE CK (qB CK (qA CK hd) (qM CK))
          (qB CK (qA CK he0) (qL CK))) (qA CK hu) 2 0)
        (hgA 2 0) (p2_coeff_lin CK hd he0 hu 2 0)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
      exact h1
    let c := zL k m
    have hc : RK.valid c := qv m
    have hY := qM CK
    have hZ := qL CK
    have hY2 := qG CK hY 2
    have hbj1f := (qd j₁).valid_f
    have hbj1g := (qd j₁).valid_g
    have hcomp_g : Poly2.Eq RK (autComp CK (qd j₁) (tauAut m)).g
        (Poly2.add RK (qd j₁).g (Poly2.mul RK (Poly2.const RK c) (Poly2.pow RK (qd j₁).f 2))) := by
      have h1 := zC CK hbj1f hbj1g hZ (qB CK (qA CK hc) hY2)
      have h2 := qs CK hbj1f hbj1g
      exact qD CK (qE CK (qC CK hbj1f hbj1g hZ)
          (qC CK hbj1f hbj1g (qB CK (qA CK hc) hY2))) h1
        (qP CK (qC CK hbj1f hbj1g hZ)
          (qC CK hbj1f hbj1g (qB CK (qA CK hc) hY2))
          hbj1g (qB CK (qA CK hc) (qG CK hbj1f 2)) h2
          (qD CK (qB CK (qA CK hc) (qC CK hbj1f hbj1g hY2))
            (qg CK hbj1f hbj1g hc hY2)
            (qN CK (qA CK hc) (qC CK hbj1f hbj1g hY2)
              (qA CK hc) (qG CK hbj1f 2) (qF CK _)
              (qD CK (qG CK (qC CK hbj1f hbj1g hY) 2)
                (p2_subst_pow CK hbj1f hbj1g hY 2)
                (p2_pow_congr CK (qC CK hbj1f hbj1g hY) hbj1f (qq CK hbj1f hbj1g) 2)))))
    have hgj1_20 : RK.eq ((qd j₁).g.coeff RK 2 0) (RatFunc.ofPoly (P.coeff RR 2 0)) := by
      have hgR : Poly1.Eq (j₁.g.coeff RR 2 0) (P.coeff RR 2 0) := by
        have h1 := hg1 2 0
        have h2 := qZ CR (Poly2.mul RR (Poly2.const RR γ) (Poly2.Z RR)) P 2 0
        have h3 := qW CR hγ.1 (qL CR) 2 0
        rw [zH, if_neg (by omega)] at h3
        exact CR.eq_trans (qE CR (qB CR (qA CR hγ.1) (qL CR)) (fun _ _ => trivial) 2 0) h1
          (CR.eq_trans trivial h2 (CR.eq_trans trivial (CR.add_congr (CR.eq_trans trivial h3 (CR.mul_zero γ)) (CR.eq_refl _)) (CR.zero_add _)))
      rw [show (qd j₁).g = bcPoly j₁.g from rfl, zj]
      exact zO.2 hgR
    have hfj1_sq_20 : RK.eq ((Poly2.pow RK (qd j₁).f 2).coeff RK 2 0) (RatFunc.ofPoly (Poly1.mul α α)) := by
      have hfK : Poly2.Eq RK (qd j₁).f (Poly2.add RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β))) :=
        qD CK (qQ _) (zS.2 hf1)
          (qD CK (qE CK (qQ _) (qQ _)) (bc_add _ _)
            (qP CK (qQ _) (qQ _)
              (qB CK (qA CK (qJ α)) hY) (qA CK (qJ β))
              (qD CK (qB CK (qQ _) (qQ _)) (bc_mul _ _)
                (qN CK (qQ _) (qQ _) (qA CK (qJ α)) hY (bc_const α) bc_Y))
              (bc_const β)))
      have haY := qB CK (qA CK (qJ α)) hY
      have hβc := qA CK (qJ β)
      have hsq := qD CK (qG CK (qE CK haY hβc) 2)
        (p2_pow_congr CK hbj1f (qE CK haY hβc) hfK 2) (p2_sq_add CK haY hβc)
      have hsq20 := hsq 2 0
      have hT1 : RK.eq ((Poly2.pow RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) 2).coeff RK 2 0)
          (RatFunc.ofPoly (Poly1.mul α α)) := by
        have h1 : Poly2.Eq RK (Poly2.pow RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) 2)
            (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly (Poly1.mul α α))) (Poly2.pow RK (Poly2.Y RK) 2)) :=
          qD CK (qB CK haY haY) (p2_pow_two_eq CK haY)
            (qD CK (qB CK (qA CK (qJ α)) (qB CK hY haY))
              (qh CK (qA CK (qJ α)) hY haY)
              (qD CK (qB CK (qA CK (qJ α)) (qB CK (qA CK (qJ α)) (qB CK hY hY)))
                (qN CK (qA CK (qJ α)) (qB CK hY haY)
                  (qA CK (qJ α)) (qB CK (qA CK (qJ α)) (qB CK hY hY))
                  (qF CK _)
                  (qD CK (qB CK (qB CK hY (qA CK (qJ α))) hY)
                    (qK CK (qh CK hY (qA CK (qJ α)) hY))
                    (qD CK (qB CK (qB CK (qA CK (qJ α)) hY) hY)
                      (qN CK (qB CK hY (qA CK (qJ α))) hY
                        (qB CK (qA CK (qJ α)) hY) hY
                        (ze CK hY (qA CK (qJ α))) (qF CK _))
                      (qh CK (qA CK (qJ α)) hY hY))))
                (qD CK (qB CK (qB CK (qA CK (qJ α)) (qA CK (qJ α))) (qB CK hY hY))
                  (qK CK (qh CK (qA CK (qJ α)) (qA CK (qJ α)) (qB CK hY hY)))
                  (qN CK (qB CK (qA CK (qJ α)) (qA CK (qJ α))) (qB CK hY hY)
                    (qA CK (qJ (Poly1.mul α α))) hY2
                    (qD CK (qA CK (CK.valid_mul (qJ α) (qJ α)))
                      (qK CK (zN CK (qJ α) (qJ α)))
                      (qf CK (rf_eq_symm (rf_ofPoly_mul α α))))
                    (qK CK (p2_pow_two_eq CK hY))))))
        have h2 := qW CK (qJ (Poly1.mul α α)) hY2 2 0
        have h3 := p2_Y_sq_coeff CK 2 0
        rw [if_pos ⟨rfl, rfl⟩] at h3
        exact CK.eq_trans (qB CK (qA CK (qJ (Poly1.mul α α))) hY2 2 0) (h1 2 0)
          (CK.eq_trans (CK.valid_mul (qJ _) (hY2 2 0)) h2
            (CK.eq_trans (CK.valid_mul (qJ _) CK.valid_one) (CK.mul_congr (CK.eq_refl _) h3) (CK.mul_one _)))
      have hT2 : RK.eq ((Poly2.mul RK (Poly2.const RK (RK.add RK.one RK.one)) (Poly2.mul RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β)))).coeff RK 2 0) RK.zero := by
        have hlin : Poly2.Eq RK (Poly2.mul RK (Poly2.const RK (RK.add RK.one RK.one)) (Poly2.mul RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β))))
            (Poly2.mul RK (Poly2.const RK (RK.mul (RK.add RK.one RK.one) (RK.mul (RatFunc.ofPoly α) (RatFunc.ofPoly β)))) (Poly2.Y RK)) := by
          have h1 : Poly2.Eq RK (Poly2.mul RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β)))
              (Poly2.mul RK (Poly2.const RK (RK.mul (RatFunc.ofPoly α) (RatFunc.ofPoly β))) (Poly2.Y RK)) :=
            qD CK (qB CK (qA CK (qJ α)) (qB CK hY hβc))
              (qh CK (qA CK (qJ α)) hY hβc)
              (qD CK (qB CK (qA CK (qJ α)) (qB CK hβc hY))
                (qN CK (qA CK (qJ α)) (qB CK hY hβc)
                  (qA CK (qJ α)) (qB CK hβc hY) (qF CK _) (ze CK hY hβc))
                (qD CK (qB CK (qB CK (qA CK (qJ α)) hβc) hY)
                  (qK CK (qh CK (qA CK (qJ α)) hβc hY))
                  (qN CK (qB CK (qA CK (qJ α)) hβc) hY
                    (qA CK (CK.valid_mul (qJ α) (qJ β))) hY
                    (qK CK (zN CK (qJ α) (qJ β))) (qF CK _))))
          exact qD CK (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one))
              (qB CK (qA CK (CK.valid_mul (qJ α) (qJ β))) hY))
            (qN CK (qA CK (CK.valid_add CK.valid_one CK.valid_one)) (qB CK haY hβc)
              (qA CK (CK.valid_add CK.valid_one CK.valid_one))
              (qB CK (qA CK (CK.valid_mul (qJ α) (qJ β))) hY)
              (qF CK _) h1)
            (qD CK (qB CK (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one))
                (qA CK (CK.valid_mul (qJ α) (qJ β)))) hY)
              (qK CK (qh CK (qA CK (CK.valid_add CK.valid_one CK.valid_one))
                (qA CK (CK.valid_mul (qJ α) (qJ β))) hY))
              (qN CK (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one))
                  (qA CK (CK.valid_mul (qJ α) (qJ β)))) hY
                (qA CK (CK.valid_mul (CK.valid_add CK.valid_one CK.valid_one) (CK.valid_mul (qJ α) (qJ β)))) hY
                (qK CK (zN CK (CK.valid_add CK.valid_one CK.valid_one) (CK.valid_mul (qJ α) (qJ β))))
                (qF CK _)))
        have h2 := qW CK (CK.valid_mul (CK.valid_add CK.valid_one CK.valid_one) (CK.valid_mul (qJ α) (qJ β))) hY 2 0
        rw [qo, if_neg (by omega)] at h2
        exact CK.eq_trans (qB CK (qA CK (CK.valid_mul (CK.valid_add CK.valid_one CK.valid_one) (CK.valid_mul (qJ α) (qJ β)))) hY 2 0)
          (hlin 2 0) (CK.eq_trans (CK.valid_mul (CK.valid_mul (CK.valid_add CK.valid_one CK.valid_one) (CK.valid_mul (qJ α) (qJ β))) CK.valid_zero) h2 (CK.mul_zero _))
      have hT3 : RK.eq ((Poly2.pow RK (Poly2.const RK (RatFunc.ofPoly β)) 2).coeff RK 2 0) RK.zero := by
        have h1 := qD CK (qB CK hβc hβc) (p2_pow_two_eq CK hβc) (qK CK (zN CK (qJ β) (qJ β))) 2 0
        rw [qY, if_neg (by omega)] at h1
        exact h1
      have hadd1 := qZ CK (Poly2.add RK (Poly2.pow RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) 2)
          (Poly2.mul RK (Poly2.const RK (RK.add RK.one RK.one)) (Poly2.mul RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β)))))
          (Poly2.pow RK (Poly2.const RK (RatFunc.ofPoly β)) 2) 2 0
      have hadd2 := qZ CK (Poly2.pow RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) 2)
          (Poly2.mul RK (Poly2.const RK (RK.add RK.one RK.one)) (Poly2.mul RK (Poly2.mul RK (Poly2.const RK (RatFunc.ofPoly α)) (Poly2.Y RK)) (Poly2.const RK (RatFunc.ofPoly β)))) 2 0
      exact CK.eq_trans (qE CK (qE CK (qG CK haY 2)
          (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one)) (qB CK haY hβc))) (qG CK hβc 2) 2 0) hsq20
        (CK.eq_trans (CK.valid_add (qE CK (qG CK haY 2)
            (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one)) (qB CK haY hβc)) 2 0) (qG CK hβc 2 2 0)) hadd1
          (CK.eq_trans (CK.valid_add (qJ (Poly1.mul α α)) CK.valid_zero)
            (CK.add_congr
              (CK.eq_trans (CK.valid_add (qG CK haY 2 2 0)
                  (qB CK (qA CK (CK.valid_add CK.valid_one CK.valid_one)) (qB CK haY hβc) 2 0)) hadd2
                (CK.eq_trans (CK.valid_add (qJ (Poly1.mul α α)) CK.valid_zero) (CK.add_congr hT1 hT2) (CK.add_zero _)))
              hT3)
            (CK.add_zero _)))
    have hsum0 : RK.eq (RK.add (RatFunc.ofPoly (P.coeff RR 2 0)) (RK.mul c (RatFunc.ofPoly (Poly1.mul α α)))) RK.zero := by
      have h1 := hcomp_g 2 0
      have h2 := qZ CK (qd j₁).g (Poly2.mul RK (Poly2.const RK c) (Poly2.pow RK (qd j₁).f 2)) 2 0
      have h3 := qW CK hc (qG CK hbj1f 2) 2 0
      have hL : RK.eq ((autComp CK (qd j₁) (tauAut m)).g.coeff RK 2 0)
          (RK.add (RatFunc.ofPoly (P.coeff RR 2 0)) (RK.mul c (RatFunc.ofPoly (Poly1.mul α α)))) :=
        CK.eq_trans (qE CK hbj1g (qB CK (qA CK hc) (qG CK hbj1f 2)) 2 0) h1
          (CK.eq_trans (CK.valid_add (hbj1g 2 0) (qB CK (qA CK hc) (qG CK hbj1f 2) 2 0)) h2
            (CK.add_congr hgj1_20 (CK.eq_trans (CK.valid_mul hc (qG CK hbj1f 2 2 0)) h3
              (CK.mul_congr (CK.eq_refl c) hfj1_sq_20))))
      exact CK.eq_trans ((autComp CK (qd j₁) (tauAut m)).valid_g 2 0) (CK.eq_symm hL) hA20
    have hc_eq_poly : RK.eq (RK.mul c (RatFunc.ofPoly (Poly1.mul α α))) (RatFunc.ofPoly (Poly1.neg (P.coeff RR 2 0))) := by
      let a := RatFunc.ofPoly (P.coeff RR 2 0)
      let b := RK.mul c (RatFunc.ofPoly (Poly1.mul α α))
      have ha : RK.valid a := qJ _
      have hb : RK.valid b := CK.valid_mul hc (qJ _)
      have h1 : RK.eq (RK.neg a) b :=
        CK.eq_trans (CK.valid_add (CK.valid_neg ha) CK.valid_zero) (CK.eq_symm (CK.add_zero (RK.neg a)))
          (CK.eq_trans (CK.valid_add (CK.valid_neg ha) (CK.valid_add ha hb))
            (CK.add_congr (CK.eq_refl (RK.neg a)) (CK.eq_symm hsum0))
            (CK.eq_trans (CK.valid_add (CK.valid_add (CK.valid_neg ha) ha) hb) (CK.eq_symm (CK.add_assoc (RK.neg a) a b))
              (CK.eq_trans (CK.valid_add CK.valid_zero hb)
                (CK.add_congr (CK.eq_trans (CK.valid_add ha (CK.valid_neg ha)) (CK.add_comm (RK.neg a) a) (CK.add_neg a)) (CK.eq_refl b))
                (CK.zero_add b))))
      exact CK.eq_trans (CK.valid_neg ha) (CK.eq_symm h1) (rf_eq_symm (rf_ofPoly_neg (P.coeff RR 2 0)))
    rcases p1_unit_is_const hα with ⟨c0, hc0, hαc⟩
    have hα2 : Poly1.Eq (Poly1.mul α α) (Poly1.const (c0 * c0)) :=
      qR (qa hαc hαc) (p1_const_mul c0 c0)
    have hfrac : RatFunc.Eq ⟨Poly1.const (c0 * c0), Poly1.pow Poly1.X m⟩ (RK.mul c (RatFunc.ofPoly (Poly1.mul α α))) := by
      have h1 : RatFunc.Eq ⟨Poly1.const (c0 * c0), Poly1.pow Poly1.X m⟩
          (RK.mul c (RatFunc.ofPoly (Poly1.const (c0 * c0)))) := by
        change Poly1.Eq (Poly1.mul (Poly1.const (c0 * c0)) (Poly1.mul (Poly1.pow Poly1.X m) Poly1.one))
                        (Poly1.mul (Poly1.mul Poly1.one (Poly1.const (c0 * c0))) (Poly1.pow Poly1.X m))
        exact qR (qa (ql _) (zA _))
          (qa (qb (p1_one_mul _)) (ql _))
      exact zQ (CK.valid_mul hc (qJ _)) h1
        (CK.mul_congr (CK.eq_refl c) (zO.2 (qb hα2)))
    exact rf_inv_X_pow_not_poly (field_mul_ne_zero hc0 hc0) hm (Poly1.neg (P.coeff RR 2 0))
      (zQ (CK.valid_mul hc (qJ (Poly1.mul α α))) hfrac hc_eq_poly)

private theorem part3_nagata_wild_generically_tame {k : Type} [Field k] [DecidableEq k] :
    ∀ m : Nat, 1 ≤ m →
      ∃ σ : Poly2Aut (P1O k),
        Poly2.Eq (P1O k) σ.f (nagataY m) ∧
        Poly2.Eq (P1O k) σ.g (nagataZ m) ∧
        ¬ Poly2Aut.IsTame σ ∧
        ∃ ψ : Poly2Aut (RFO k),
          Poly2Aut.IsBaseChange σ ψ ∧
          Poly2Aut.IsTame ψ ∧
          ∃ (τ ε τinv : Poly2Aut (RFO k)),
            Poly2Aut.IsReducedWord [τ, ε, τinv] ∧
            Poly2Aut.IsJonq τ ∧ Poly2Aut.IsAffine ε ∧ Poly2Aut.IsJonq τinv ∧
            Poly2Aut.EvalWord [τ, ε, τinv] ψ := by
  intro m hm
  let CK := qH k
  let σ := nagataAut (k := k) m
  let ψ := qd σ
  have hred := nagataAut_word_reduced (k := k) m
  have hew := nagataAut_baseChange_evalWord (k := k) m
  have hwild : ¬ σ.IsTame :=
    wild_of_rightmost_tauInv hm (l := [tauAut m, epsAut m]) hred hew
  have hτj := tauGen_isJonq (zL k m) (qv m)
  have hεa := epsGen_isAffine (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m + m))) (qJ _)
  have hτij := isJonq_symm CK hτj
  have htameψ : ψ.IsTame := by
    rcases hew with ⟨χ₁, ⟨χ₂, hsm2, hc1⟩, hc2⟩
    have hχ2 : χ₂.IsTame := .of_jonq (isJonq_sameMap CK hsm2 hτij)
    have hχ1 : χ₁.IsTame := .comp (.of_affine hεa) hχ2 hc1
    exact .comp (.of_jonq hτj) hχ1 hc2
  exact ⟨σ, qF (zs k) _, qF (zs k) _, hwild,
    ψ, qX σ, htameψ,
    tauAut m, epsAut m, (tauAut m).symm, hred, hτj, hεa, hτij, hew⟩

private theorem part4_infinite_index {k : Type} [Field k] [DecidableEq k] :
    ∀ (m₁ m₂ : Nat), 1 ≤ m₂ → m₁ ≠ m₂ →
      ∀ (σ₁ σ₂ χ : Poly2Aut (P1O k)),
        Poly2.Eq (P1O k) σ₁.f (nagataY m₁) →
        Poly2.Eq (P1O k) σ₁.g (nagataZ m₁) →
        Poly2.Eq (P1O k) σ₂.f (nagataY m₂) →
        Poly2.Eq (P1O k) σ₂.g (nagataZ m₂) →
        Poly2Aut.IsComp σ₁ σ₂.symm χ →
        ¬ Poly2Aut.IsTame χ := by
  intro m₁ m₂ hm₂ hne σ₁ σ₂ χ hf1 hg1 hf2 hg2 hcomp
  let CK := qH k
  let CR := zs k
  have hsm1 : Poly2Aut.sameMap (nagataAut m₁) σ₁ := ⟨qK CR hf1, qK CR hg1⟩
  have hsm2 : Poly2Aut.sameMap (nagataAut m₂) σ₂ := ⟨qK CR hf2, qK CR hg2⟩
  have hbc1 : Poly2Aut.EvalWord [tauAut m₁, epsAut m₁, (tauAut m₁).symm] (qd σ₁) :=
    evalWord_sameMap CK [tauAut m₁, epsAut m₁, (tauAut m₁).symm] (nagataAut_baseChange_evalWord m₁)
      ⟨zS.2 hsm1.1, zS.2 hsm1.2⟩
  have hbc2 : Poly2Aut.EvalWord [tauAut m₂, epsAut m₂, (tauAut m₂).symm] (qd σ₂) :=
    evalWord_sameMap CK [tauAut m₂, epsAut m₂, (tauAut m₂).symm] (nagataAut_baseChange_evalWord m₂)
      ⟨zS.2 hsm2.1, zS.2 hsm2.2⟩
  have hbc2_inv : Poly2Aut.EvalWord [tauAut m₂, (epsAut m₂).symm, (tauAut m₂).symm] (qd σ₂).symm := by
    have hwi := evalWord_wordInv CK hbc2
    rw [wordInv_three, poly2Aut_symm_symm] at hwi
    exact hwi
  have hbc_comp : Poly2Aut.IsComp (qd σ₁) (qd σ₂).symm (qd χ) := by
    have h1 := isBaseChange_comp (qX σ₁) (qX σ₂.symm)
      (qX χ) hcomp
    have hinv_sm : Poly2Aut.sameMap (qd σ₂.symm) (qd σ₂).symm :=
      qc CK _
    exact isComp_congr CK (qc CK _) hinv_sm (qc CK _) h1
  let cdiff := RatFunc.add (RatFunc.neg (zL k m₁)) (zL k m₂)
  have hcdiff_v : (RFO k).valid cdiff := CK.valid_add (CK.valid_neg (qv m₁)) (qv m₂)
  have hcdiff_nz : ¬ RatFunc.Eq cdiff RatFunc.zero := fun h =>
    rfInvXPow_sub_ne_zero hne (CK.eq_trans hcdiff_v (CK.add_comm (zL k m₂) (RatFunc.neg (zL k m₁))) h)
  let mid := tauGen cdiff hcdiff_v
  have hmid_sm : Poly2Aut.sameMap (autComp CK (tauAut m₁).symm (tauAut m₂)) mid :=
    qj CK
      (qu CK (tauGen_symm_sameMap (zL k m₁) (qv m₁)) (qc CK _))
      (tauGen_comp (RatFunc.neg (zL k m₁)) (zL k m₂) (CK.valid_neg (qv m₁)) (qv m₂))
  have hmid_j := tauGen_isJonq cdiff hcdiff_v
  have hmid_nb := tauGen_not_borel cdiff hcdiff_v hcdiff_nz
  have hτ1j := tauGen_isJonq (zL k m₁) (qv m₁)
  have hτ1nb := tauGen_not_borel (zL k m₁) (qv m₁) (rfInvXPow_ne_zero m₁)
  have hε1a := epsGen_isAffine (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m₁ + m₁))) (qJ _)
  have hε1nb := epsAut_not_borel (k := k) m₁
  have hε2ia := isAffine_symm CK (epsGen_isAffine (RatFunc.ofPoly (Poly1.pow (Poly1.X : Poly1 k) (m₂ + m₂))) (qJ _))
  have hε2inb : ¬ (epsAut (k := k) m₂).symm.IsBorel := fun h => epsAut_not_borel m₂ (isBorel_of_symm CK h)
  have hτ2j := tauGen_isJonq (zL k m₂) (qv m₂)
  have hτ2nb := tauGen_not_borel (zL k m₂) (qv m₂) (rfInvXPow_ne_zero m₂)
  have hτ2ij := isJonq_symm CK hτ2j
  have hτ2inb : ¬ (tauAut (k := k) m₂).symm.IsBorel := fun h => hτ2nb (isBorel_of_symm CK h)
  have hred5 : Poly2Aut.IsReducedWord [tauAut m₁, epsAut m₁, mid, (epsAut m₂).symm, (tauAut m₂).symm] :=
    .cons_jonq hτ1j hτ1nb hε1a hε1nb
      (.cons_aff hε1a hε1nb hmid_j hmid_nb
        (.cons_jonq hmid_j hmid_nb hε2ia hε2inb
          (.cons_aff hε2ia hε2inb hτ2ij hτ2inb (.single_jonq hτ2ij hτ2inb))))
  have he5 : Poly2Aut.EvalWord [tauAut m₁, epsAut m₁, mid, (epsAut m₂).symm, (tauAut m₂).symm] (qd χ) :=
    evalWord_merge_3_3 CK (tauAut m₁) (epsAut m₁) (tauAut m₁).symm (tauAut m₂) (epsAut m₂).symm (tauAut m₂).symm mid
      (qd σ₁) (qd σ₂).symm (qd χ) hbc1 hbc2_inv hbc_comp hmid_sm
  exact wild_of_rightmost_tauInv hm₂ (l := [tauAut m₁, epsAut m₁, mid, (epsAut m₂).symm]) hred5 he5

end OMA.P_mo_361410

theorem OMA.solution : type_of% @OMA.S_mo_361410.main := fun _ _ _ =>
  ⟨OMA.P_mo_361410.part1_amalgamated_injectivity,
   OMA.P_mo_361410.part2_faithful_base_change,
   OMA.P_mo_361410.part3_nagata_wild_generically_tame,
   OMA.P_mo_361410.part4_infinite_index⟩
