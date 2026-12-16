import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- GaussianFixedBall -/
section


namespace A263979Fixed

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def center (a : Ball) : ℂ := ⟨(a.x:ℝ),(a.y:ℝ)⟩

def L1 (z : ℂ) : ℝ := |z.re|+|z.im|

def Valid (a : Ball) (z : ℂ) : Prop := L1 ((S:ℂ)*z-center a) ≤ (a.r:ℝ)

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩
def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩
def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

theorem S_pos : 0<S := by decide
theorem L1_nonneg (z : ℂ) : 0≤L1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem L1_add (z w : ℂ) : L1 (z+w) ≤ L1 z + L1 w := by
  simp only [L1,Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]
@[simp] theorem L1_neg (z : ℂ) : L1 (-z)=L1 z := by simp [L1]
@[simp] theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_real_mul (t : ℝ) (z : ℂ) : L1 ((t:ℂ)*z) = |t| * L1 z := by
  simp [L1,Complex.mul_re,Complex.mul_im,abs_mul,mul_add]
theorem L1_mul (z w : ℂ) : L1 (z*w) ≤ L1 z*L1 w := by
  simp only [L1,Complex.mul_re,Complex.mul_im]
  have h₀ : |z.re*w.re-z.im*w.im| ≤ |z.re*w.re|+|z.im*w.im| := by
    simpa [sub_eq_add_neg] using abs_add_le (z.re*w.re) (-(z.im*w.im))
  have h := add_le_add h₀
    (abs_add_le (z.re*w.im) (z.im*w.re))
  simp only [abs_mul] at h
  nlinarith only [h]
theorem L1_center (a : Ball) : L1 (center a) = ((|a.x|+|a.y|:ℤ):ℝ) := by
  simp [L1,center]

theorem add_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (add a b) (z+w) := by
  have he : center (add a b) = center a + center b := by apply Complex.ext <;> simp [add,center]
  unfold Valid
  rw [he,show (S:ℂ)*(z+w)-(center a+center b) =
    ((S:ℂ)*z-center a)+((S:ℂ)*w-center b) by ring]
  simpa [add] using (L1_add _ _).trans (add_le_add ha hb)

theorem neg_valid {a : Ball} {z : ℂ} (ha : Valid a z) : Valid (neg a) (-z) := by
  have he : center (neg a) = -center a := by apply Complex.ext <;> simp [neg,center]
  unfold Valid
  rw [he,show (S:ℂ)*(-z)-(-center a) = -((S:ℂ)*z-center a) by ring,L1_neg]
  exact ha

theorem scale_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℤ) :
    Valid (scale a n) ((n:ℂ)*z) := by
  have he : center (scale a n) = ((n:ℝ):ℂ)*center a := by
    apply Complex.ext <;> simp [scale,center,Complex.mul_re,Complex.mul_im,mul_comm]
  unfold Valid
  rw [he,show (S:ℂ)*((n:ℂ)*z)-((n:ℝ):ℂ)*center a =
      ((n:ℝ):ℂ)*((S:ℂ)*z-center a) by push_cast; ring,L1_real_mul]
  simpa [scale,mul_comm] using mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))

private theorem floor_bounds (a d : ℤ) (hd : 0<d) :
    0 ≤ (a:ℝ)/d-((a/d:ℤ):ℝ) ∧ (a:ℝ)/d-((a/d:ℤ):ℝ) ≤ 1 := by
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (a%d:ℤ) + (d:ℝ)*(a/d:ℤ) = (a:ℝ) := by exact_mod_cast he
  have h0' : (0:ℝ) ≤ (a%d:ℤ) := by exact_mod_cast h0
  have h1' : ((a%d:ℤ):ℝ) < d := by exact_mod_cast h1
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').mpr
    linarith only [he',h0']
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd').mpr
    linarith only [he',h1']

theorem ceilDiv_ge (a d : ℤ) (hd : 0<d) : (a:ℝ)/d ≤ (ceilDiv a d:ℝ) := by
  have h := (floor_bounds (-a) d hd).1
  simp only [Int.cast_neg,neg_div,ceilDiv] at h ⊢
  linarith

private theorem rounded_center (a b d : ℤ) (hd : 0<d) :
    L1 ((⟨(a:ℝ),(b:ℝ)⟩:ℂ)/(d:ℂ) - (⟨((a/d:ℤ):ℝ),((b/d:ℤ):ℝ)⟩:ℂ)) ≤ 2 := by
  have ha := floor_bounds a d hd
  have hb := floor_bounds b d hd
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  rw [he]
  simp only [L1,Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  linarith only [ha.2,hb.2]

theorem L1_int_div (z : ℂ) (d : ℤ) (hd : 0<d) : L1 (z/(d:ℂ)) = L1 z / (d:ℝ) := by
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [he]
  simp [L1,abs_div,abs_of_pos hd',add_div]

theorem divide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (d : ℤ) (hd : 0<d) :
    Valid (divide a d) (z/(d:ℂ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have herr := (div_le_div_iff_of_pos_right hd').2 ha
  have hrnd := rounded_center a.x a.y d hd
  change L1 (center a/(d:ℂ)-center (divide a d)) ≤ 2 at hrnd
  unfold Valid
  rw [show (S:ℂ)*(z/(d:ℂ))-center (divide a d) =
    ((S:ℂ)*z-center a)/(d:ℂ) + (center a/(d:ℂ)-center (divide a d)) by ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ d hd]
  simpa [divide] using add_le_add (herr.trans (ceilDiv_ge a.r d hd)) hrnd

theorem mul_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (mul a b) (z*w) := by
  let u : ℂ := (S:ℂ)*z-center a
  let v : ℂ := (S:ℂ)*w-center b
  let e : ℤ := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  have hrnd := rounded_center (a.x*b.x-a.y*b.y) (a.x*b.y+a.y*b.x) S S_pos
  have he : center a * center b = (⟨(a.x*b.x-a.y*b.y:ℤ),(a.x*b.y+a.y*b.x:ℤ)⟩:ℂ) := by
    apply Complex.ext <;> simp [center,Complex.mul_re,Complex.mul_im]
  rw [←he] at hrnd
  change L1 (center a*center b/(S:ℂ)-center (mul a b)) ≤ 2 at hrnd
  have hub : L1 (center a*v+center b*u+u*v) ≤ (e:ℝ) := by
    have h1 := (L1_mul (center a) v).trans (mul_le_mul_of_nonneg_left hb (L1_nonneg _))
    have h2 := (L1_mul (center b) u).trans (mul_le_mul_of_nonneg_left ha (L1_nonneg _))
    have h3 := (L1_mul u v).trans (mul_le_mul ha hb (L1_nonneg v) ((L1_nonneg _).trans ha))
    have h4 := (L1_add _ _).trans (add_le_add ((L1_add _ _).trans (add_le_add h1 h2)) h3)
    simpa [e,L1_center] using h4
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hS' : (S:ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  unfold Valid
  rw [show (S:ℂ)*(z*w)-center (mul a b) = (center a*v+center b*u+u*v)/(S:ℂ)
      +(center a*center b/(S:ℂ)-center (mul a b)) by dsimp [u,v]; field_simp; ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ S S_pos]
  have h := (div_le_div_iff_of_pos_right hS).2 hub
  simpa [mul,e] using add_le_add (h.trans (ceilDiv_ge e S S_pos)) hrnd

def one : Ball := ⟨S,0,0⟩

theorem one_valid : Valid one 1 := by
  have he : center one = (S:ℂ) := by apply Complex.ext <;> simp [center,one]
  unfold Valid
  rw [he,mul_one,sub_self,L1_zero]
  simp [one]

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

theorem rat_valid (q : ℚ) : Valid (rat q) (q:ℂ) := by
  let w : ℚ := (S:ℚ)*q
  have hlo := Int.floor_le w
  have hhi := Int.lt_floor_add_one w
  have hl : (⌊w⌋:ℝ) ≤ (S:ℝ)*(q:ℝ) := by exact_mod_cast hlo
  have hu : (S:ℝ)*(q:ℝ) < (⌊w⌋:ℝ)+1 := by exact_mod_cast hhi
  simp only [Valid,L1,rat,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ratCast_re,Complex.ratCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,Int.cast_zero,abs_zero]
  change |(S:ℝ)*q - (⌊w⌋:ℝ)| ≤ ((if w=(⌊w⌋:ℚ) then 0 else 1 : ℤ):ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  split_ifs with he
  · have hr : (S:ℝ)*(q:ℝ) = (⌊w⌋:ℝ) := by exact_mod_cast he
    simp [hr]
  · simp only [Int.cast_one]
    linarith

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

theorem inflate_valid {a : Ball} {z w : ℂ} (ha : Valid a z) (r : ℤ)
    (h : (S:ℝ)*L1 (w-z) ≤ (r:ℝ)) : Valid (inflate a r) w := by
  change L1 ((S:ℂ)*w-center a) ≤ ((a.r+r:ℤ):ℝ)
  have he : (S:ℂ)*w-center a = ((S:ℂ)*z-center a)+((S:ℝ):ℂ)*(w-z) := by push_cast; ring
  rw [he,Int.cast_add]
  refine (L1_add _ _).trans (add_le_add ha ?_)
  rw [L1_real_mul,abs_of_nonneg (by exact_mod_cast S_pos.le)]
  exact h

def withError (q e : ℚ) : Ball := inflate (rat q) ⌈(S:ℚ)*e⌉

theorem withError_valid (q e : ℚ) (z : ℂ) (hz : L1 (z-(q:ℂ)) ≤ (e:ℝ)) :
    Valid (withError q e) z := by
  apply inflate_valid (rat_valid q)
  refine (mul_le_mul_of_nonneg_left hz (by exact_mod_cast S_pos.le)).trans ?_
  exact_mod_cast Int.le_ceil ((S:ℚ)*e)

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powLoop_valid (n : ℕ) {acc a : Ball} {u z : ℂ} (hu : Valid acc u) (ha : Valid a z) :
    Valid (powLoop acc a n) (u * z^n) := by
  induction n using Nat.strong_induction_on generalizing acc a u z with
  | h n ih =>
    rw [powLoop]
    split_ifs with hn hp
    · subst n
      simpa using hu
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
        (mul_valid hu ha) (mul_valid ha ha)
      have he : u*z^n = (u*z)*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul]
        calc u*z^n = u*z^(2*(n/2)+1) := by congr 2; omega
             _ = _ := by rw [pow_succ]; ring
      rw [he]
      exact h
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) hu (mul_valid ha ha)
      have he : u*z^n = u*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul,show 2*(n/2)=n by omega]
      rw [he]
      exact h

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

theorem powNat_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (powNat a n) (z^n) := by simpa [powNat] using powLoop_valid n one_valid ha
end A263979Fixed
end

/- GaussianIntervalArithmetic -/
section


namespace A263979IntervalArithmetic

open Finset

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]
end A263979IntervalArithmetic
end

/- GaussianQuadratureConstants -/
section


namespace A263979Quadrature

open Finset A263979Fixed A263979IntervalArithmetic

def atanSum (N : ℕ) (q : ℚ) : ℚ :=
  ∑ k ∈ range N, (-1)^k*q^(2*k+1)/(2*k+1)

def atanError (N : ℕ) (q : ℚ) : ℚ := q^(2*N+1)/(2*N+1)

/-- The next term bounds the absolute error for any truncation of arctan. -/
theorem atan_enclosure (N : ℕ) (q : ℚ) (h₀ : 0≤q) (h₁ : q<1) :
    |Real.arctan (q:ℝ) - (atanSum N q:ℝ)| ≤ (atanError N q:ℝ) := by
  have hx : 0≤(q:ℝ) := by exact_mod_cast h₀
  have hx' : (q:ℝ)<1 := by exact_mod_cast h₁
  let F (k : ℕ) : ℝ := (q:ℝ)^(2*k+1)/(2*(k:ℝ)+1)
  have anti : Antitone F := antitone_nat_of_succ_le (fun k => by
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx'.le (by omega))
      (by positivity)
    push_cast
    linarith)
  have hg := summable_geometric_of_lt_one hx hx'
  have hs : Summable F := Summable.of_nonneg_of_le (fun _ => by dsimp [F]; positivity)
    (fun k => (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) k] : 1 ≤ 2*(k:ℝ)+1)).trans
      (pow_le_pow_of_le_one hx hx'.le (by omega))) hg
  have hsum : HasSum (fun k : ℕ => (-1:ℝ)^k*F k) (Real.arctan (q:ℝ)) := by
    simpa [F,mul_div_assoc] using Real.hasSum_arctan
      (x:=(q:ℝ)) (by rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hx')
  have H := alternating_series_error_bound F anti hs N
  rw [hsum.tsum_eq] at H
  simpa [atanSum,atanError,F,mul_div_assoc] using H

def atanBall (n : ℕ) : Ball := withError (atanSum 90 (n:ℚ)⁻¹) (atanError 90 (n:ℚ)⁻¹)

private theorem l1_real_sub (x : ℝ) (q : ℚ) : L1 ((x:ℂ)-(q:ℂ)) = |x-(q:ℝ)| := by
  simp [L1,Complex.sub_re,Complex.sub_im]

theorem atanBall_valid (n : ℕ) (hn : 1<n) : Valid (atanBall n) (Real.arctan (n:ℝ)⁻¹ : ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := atan_enclosure 90 (n:ℚ)⁻¹ (by positivity)
    (by apply (inv_lt_one₀ (by positivity)).2; exact_mod_cast hn)
  simpa only [Rat.cast_inv,Rat.cast_natCast] using H

def piBall : Ball := add (scale (atanBall 5) 16) (scale (atanBall 239) (-4))

theorem piBall_valid : Valid piBall (Real.pi:ℂ) := by
  have H := add_valid (scale_valid (atanBall_valid 5 (by decide)) 16)
    (scale_valid (atanBall_valid 239 (by decide)) (-4))
  have hπ : 16*Real.arctan (5:ℝ)⁻¹ - 4*Real.arctan (239:ℝ)⁻¹ = Real.pi := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  have he : Real.pi = 16*Real.arctan (5:ℝ)⁻¹ + -4*Real.arctan (239:ℝ)⁻¹ := by
    linarith only [hπ]
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat] at hc
  rw [hc]
  simpa only [piBall,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_neg] using H

def logBall (q : ℚ) : Ball := withError (logSeries 90 q) (logError 90)

theorem logBall_valid (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) : Valid (logBall q) (Real.log (q:ℝ):ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := logSeries_enclosure 90 q h₀ h₁
  rw [abs_of_nonneg H.1]
  exact H.2

/-- Form the logarithm of an entire dyadic panel midpoint from its mantissa. -/
def logMidBall (b : ℕ) (q : ℚ) : Ball := add (scale (logBall 2) b) (logBall q)

theorem logMidBall_valid (b : ℕ) (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) :
    Valid (logMidBall b q) (Real.log ((2:ℝ)^b * (q:ℝ)):ℂ) := by
  have h := add_valid (scale_valid (logBall_valid 2 (by norm_num) (by norm_num)) b)
    (logBall_valid q h₀ h₁)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) h₀)
  rw [Real.log_mul (by positivity) hq.ne',Real.log_pow]
  simpa [logMidBall] using h
end A263979Quadrature
end

/- GaussianQuadratureConstantTable -/
section


namespace A263979Quadrature

open A263979Fixed

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem piLiteral_eq : piLiteral = piBall := by decide +kernel

theorem piLiteral_valid : Valid piLiteral (Real.pi:ℂ) := piLiteral_eq ▸ piBall_valid

def mantissa : Fin 9 → ℚ := ![2,17/16,19/16,21/16,23/16,25/16,27/16,29/16,31/16]

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem logLiteral_eq : ∀ i : Fin 9, logLiteral i = logBall (mantissa i) := by decide +kernel
end A263979Quadrature
end

/- GaussianElementaryBalls -/
section


namespace A263979Fixed

open Complex Finset

def oneBall : Ball := ⟨S,0,0⟩

theorem oneBall_valid : Valid oneBall 1 := by
  simp [Valid, L1, oneBall, center,Complex.sub_re,Complex.sub_im]

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

private theorem expPartial_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (expPartial a n).1 (z^n/n.factorial) ∧
    Valid (expPartial a n).2 (∑ k ∈ range (n+1), z^k/k.factorial) := by
  induction n with
  | zero => simpa [expPartial] using And.intro oneBall_valid oneBall_valid
  | succ n ih =>
    dsimp only [expPartial]
    have ht := divide_valid (mul_valid ih.1 ha) ((n:ℤ)+1) (by positivity)
    have he : (z^n/n.factorial)*z/((n:ℂ)+1) = z^(n+1)/(n+1).factorial := by
      push_cast
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp
    push_cast at ht
    rw [he] at ht
    exact ⟨ht, by rw [sum_range_succ]; exact add_valid ih.2 ht⟩

/-- The checked remainder fits in one final radius unit at precision 2^-220. -/
theorem exp_tail_unit {z : ℂ} (hz : L1 z ≤ 1) :
    L1 (Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial) ≤ (S:ℝ)⁻¹ := by
  have hzn : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
  have he := Complex.exp_bound hzn (n:=66) (by decide)
  let w := Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial
  have hw : L1 w ≤ 2*‖w‖ := by
    have hr := Complex.abs_re_le_norm w
    have hi := Complex.abs_im_le_norm w
    unfold L1
    linarith only [hr,hi]
  have hp : ‖z‖^(66:ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hzn
  refine hw.trans ?_
  change ‖w‖ ≤ _ at he
  let K : ℝ := 67*((Nat.factorial 66:ℝ)*66)⁻¹
  change ‖w‖ ≤ ‖z‖^(66:ℕ)*K at he
  have hK : 0≤K := by dsimp [K]; positivity
  calc
    _ ≤ 2*(‖z‖^(66:ℕ)*K) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 2*K := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hK) (by norm_num)
    _ ≤ _ := by norm_num [K, S, Nat.factorial]

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

private theorem L1_le_one_of_test {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : L1 z≤1 := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (L1_add ((S:ℂ)*z-center a) (center a)).trans (add_le_add ha le_rfl)
  rw [sub_add_cancel,L1_center] at hh
  have hc : L1 ((S:ℂ)*z) = (S:ℝ)*L1 z := by
    rw [show (S:ℂ) = ((S:ℝ):ℂ) by simp,L1_real_mul,abs_of_pos hS]
  rw [hc] at hh
  have ht' : (((|a.x|+|a.y|+a.r:ℤ):ℝ)) ≤ (S:ℝ) := by exact_mod_cast ht
  push_cast at ht' hh
  exact (le_of_mul_le_mul_left (show (S:ℝ)*L1 z ≤ (S:ℝ)*1 by linarith only [hh,ht']) hS)

theorem expSmallBall_valid {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : Valid (expSmallBall a) (Complex.exp z) := by
  have hp := (expPartial_valid ha 65).2
  have htail := exp_tail_unit (L1_le_one_of_test ha ht)
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (mul_le_mul_of_nonneg_left htail hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  exact inflate_valid hp 1 (by rw [Int.cast_one]; exact hh)

/-- The integer square root of the scaled downward rational quotient. -/
def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

theorem invSqrtBall_valid (q : ℚ) (hq : 0<q) :
    Valid (invSqrtBall q) ((Real.sqrt (q:ℝ))⁻¹:ℝ) := by
  let v : ℚ := (S:ℚ)^2/q
  let k := (⌊v⌋:ℤ).toNat
  let m := k.sqrt
  let x : ℝ := (S:ℝ)/(Real.sqrt (q:ℝ))
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hv : 0≤v := by dsimp [v]; positivity
  have hk : (k:ℤ)=⌊v⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hv)
  have hl : (k:ℝ) ≤ (S:ℝ)^2/(q:ℝ) := by
    have hh : (k:ℚ)≤v := by rw [←Int.cast_natCast,hk]; exact Int.floor_le _
    exact_mod_cast hh
  have hu : (S:ℝ)^2/(q:ℝ) < (k:ℝ)+1 := by
    have hh : v<(k:ℚ)+1 := by rw [←Int.cast_natCast,hk]; exact Int.lt_floor_add_one _
    exact_mod_cast hh
  have hm : (m:ℝ)^2≤k := by exact_mod_cast Nat.sqrt_le' k
  have hm' : (k:ℝ)+1≤((m:ℝ)+1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k))
  have hx : 0≤x := by dsimp [x]; positivity
  have he : x^2=(S:ℝ)^2/q := by dsimp [x]; rw [div_pow,Real.sq_sqrt hqR.le]
  have h₁ : (m:ℝ)≤x := (sq_le_sq₀ (by positivity) hx).mp (he ▸ hm.trans hl)
  have h₂ : x≤(m:ℝ)+1 := (sq_le_sq₀ hx (by positivity)).mp (he ▸ hu.le.trans hm')
  change Valid ⟨(m:ℤ),0,1⟩ ((Real.sqrt (q:ℝ))⁻¹:ℝ)
  simp only [Valid,L1,center,Complex.mul_re,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
    add_zero,Complex.sub_re,Complex.sub_im,Int.cast_natCast,Int.cast_zero,Int.cast_one,abs_zero]
  change |x-(m:ℝ)| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]
end A263979Fixed
end

/- GaussianQuadratureCenter -/
section


namespace A263979Fixed

open A263979Quadrature Complex

/-- Rotate a real ball by i; projecting away its imaginary center preserves validity. -/
def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

theorem imaginaryAxis_valid {a : Ball} {x : ℝ} (ha : Valid a (x:ℂ)) :
    Valid (imaginaryAxis a) (I*x) := by
  unfold Valid L1 at *
  simp only [imaginaryAxis,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Int.cast_zero,abs_zero,abs_neg] at *
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ha

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

theorem squareLoop_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) :
    Valid (squareLoop a k) (z^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [squareLoop] using ha
  | succ k ih =>
    simpa only [squareLoop,pow_succ 2 k,pow_mul,pow_two] using mul_valid ih ih

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def phaseTest (t : ℚ) (logC : Ball) : Prop :=
  let a := phaseArgument t logC
  |a.x|+|a.y|+a.r≤S

instance (t : ℚ) (logC : Ball) : Decidable (phaseTest t logC) := by
  unfold phaseTest
  infer_instance

theorem phaseBall_valid (t : ℚ) (logC : Ball) (x : ℝ) (hlog : Valid logC (x:ℂ))
    (ht : phaseTest t logC) : Valid (phaseBall t logC) (exp (I*(t:ℂ)*x)) := by
  have H := divide_valid (mul_valid (rat_valid t) hlog) 128 (by decide)
  have H' : Valid (divide (mul (rat t) logC) 128) ((((t:ℝ)*x/128:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_ratCast,
      Int.cast_ofNat] using H
  have hh := squareLoop_valid (expSmallBall_valid (imaginaryAxis_valid H') ht) 7
  change Valid (phaseBall t logC) ((exp _)^128) at hh
  rw [← Complex.exp_nat_mul] at hh
  convert! hh using 1
  push_cast
  congr 1
  ring

def decayUnit : Ball := expSmallBall (divide (neg piLiteral) 16)

theorem decayUnit_valid : Valid decayUnit (exp (-(Real.pi:ℂ)/16)) := by
  apply expSmallBall_valid
  · simpa only [Int.cast_ofNat] using divide_valid (neg_valid piLiteral_valid) 16 (by decide)
  · decide +kernel

/-- Cached decay base obtained by 65 exponential Taylor terms. -/
def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

set_option maxRecDepth 6000 in
theorem decayUnitLiteral_eq : decayUnitLiteral = decayUnit := by decide +kernel

theorem decayUnitLiteral_valid : Valid decayUnitLiteral (exp (-(Real.pi:ℂ)/16)) :=
  decayUnitLiteral_eq ▸ decayUnit_valid

private theorem positive_cpow (c t : ℝ) (hc : 0<c) (j : ℕ) :
    (c:ℂ)^(⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      exp (I*(t:ℂ)*Real.log c) * ((c:ℂ)^(2*j) * ((Real.sqrt c:ℂ)⁻¹)) := by
  have hn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have he : (⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      ((((2*j:ℕ):ℝ)-1/2:ℝ):ℂ)+(t:ℂ)*I := by apply Complex.ext <;> simp
  rw [he,Complex.cpow_add _ _ hn,←Complex.ofReal_cpow hc.le,Real.rpow_sub hc,
    Real.rpow_natCast,←Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.cpow_def_of_ne_zero hn,←Complex.ofReal_log hc.le]
  have H : (Real.log c:ℂ)*((t:ℂ)*I) = I*t*Real.log c := by ring
  rw [H]
  ring

/-- m is the integer 16 times the panel midpoint, so m*n is the exponent used for decay. -/
def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

theorem v0Ball_valid (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) (hc : 0<c)
    (hm : (m:ℚ) = 16*c) (hlog : Valid logC (Real.log (c:ℝ):ℂ))
    (ht : phaseTest t logC) :
    Valid (v0Ball j n c t m logC)
      ((c:ℂ)^(⟨(2*j:ℕ)-1/2,(t:ℝ)⟩:ℂ) * exp (-(Real.pi:ℂ)*n*c)) := by
  have phase := phaseBall_valid t logC _ hlog ht
  have size := mul_valid (rat_valid (c^(2*j))) (invSqrtBall_valid c hc)
  have full := mul_valid (mul_valid phase size) (powNat_valid decayUnitLiteral_valid (m*n))
  have hm' : (m:ℂ)=16*(c:ℂ) := by exact_mod_cast hm
  have he : (exp (-(Real.pi:ℂ)/16))^(m*n) = exp (-(Real.pi:ℂ)*n*c) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [hm']
    congr 1
    ring
  rw [he] at full
  have hcp := positive_cpow (c:ℝ) (t:ℝ) (by exact_mod_cast hc) j
  simp only [Complex.ofReal_ratCast] at hcp
  rw [hcp]
  simpa only [v0Ball,Rat.cast_pow,Complex.ofReal_inv] using full
end A263979Fixed
end

/- GaussianQuadraturePanels -/
section


namespace A263979Quadrature

open Finset MeasureTheory
open scoped Interval

/-- Eight equal panels on each octave [2^b, 2^(b+1)]. -/
def qH (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def qM (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def qJ (k : ℕ) : ℚ := qH k + qM k

@[simp] theorem panelLower_zero : qH 0 = 1 := by norm_num [qH]
@[simp] theorem panelLower_48 : qH 48 = 64 := by norm_num [qH]

theorem panelHalf_pos (k : ℕ) : 0 < qM k := by
  unfold qM; positivity

theorem panelLower_succ (k : ℕ) :
    qH (k+1) = qH k + 2*qM k := by
  unfold qH qM
  by_cases h : k%8=7
  · rw [show (k+1)/8=k/8+1 by omega,show (k+1)%8=0 by omega,h,pow_succ]
    push_cast
    ring
  · rw [show (k+1)/8=k/8 by omega,show (k+1)%8=k%8+1 by omega]
    push_cast
    ring

theorem qO : StrictMono qH := strictMono_nat_of_lt_succ fun k => by
  rw [panelLower_succ]; linarith [panelHalf_pos k]

theorem panel_edges (k : ℕ) :
    qJ k - qM k = qH k ∧
      qJ k + qM k = qH (k+1) := by
  rw [qJ,panelLower_succ]
  constructor <;> ring

theorem panel_bounds (k : ℕ) (hk : k<48) :
    1 ≤ qJ k ∧ qJ k ≤ 64 ∧ 0 < qM k ∧
      17*qM k ≤ qJ k := by
  have hlo : 1 ≤ qH k := panelLower_zero ▸ qO.monotone k.zero_le
  have hhi : qH (k+1) ≤ 64 := panelLower_48 ▸ qO.monotone (by omega)
  have hh := panelHalf_pos k
  refine ⟨by dsimp [qJ]; linarith, by linarith [(panel_edges k).2], hh, ?_⟩
  unfold qJ qH qM
  have hpow : (0:ℚ) ≤ 2^(k/8) := by positivity
  nlinarith only [mul_nonneg hpow (Nat.cast_nonneg (α:=ℚ) (k%8))]

theorem panelCenter_dyadic (k : ℕ) :
    qJ k = (2:ℚ)^(k/8)*(17+2*(k%8:ℕ))/16 := by
  unfold qJ qH qM
  ring

/-- Exact natural argument of the exponential table in the numerical quadrature. -/
def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

theorem panelPowerIndex_cast (n k : ℕ) :
    (panelPowerIndex n k : ℚ) = 16*(n:ℚ)*qJ k := by
  rw [panelCenter_dyadic]
  unfold panelPowerIndex
  push_cast; ring

/-- The script retains a panel precisely when its lower endpoint is below 64/n. -/
def qK (n : ℕ) : Finset ℕ := (range 48).filter (fun k => (n:ℚ)*qH k < 64)

def panelStop (n : ℕ) : ℕ := (qK n).card

theorem panelStop_le (n : ℕ) : panelStop n ≤ 48 := by
  simpa [panelStop,qK] using (Finset.card_filter_le (s := range 48)
    (p := fun k => (n:ℚ)*qH k<64))

theorem activePanels_eq_range (n : ℕ) : qK n = range (panelStop n) := by
  have down {k i : ℕ} (hk : k ∈ qK n) (hi : i ≤ k) : i ∈ qK n := by
    rcases mem_filter.mp hk with ⟨hk₁,hk₂⟩
    exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt (mem_range.mp hk₁)),
      (mul_le_mul_of_nonneg_left (qO.monotone hi) (Nat.cast_nonneg n)).trans_lt hk₂⟩
  ext k
  rw [mem_range]
  constructor
  · intro hk
    have hsub : range (k+1) ⊆ qK n := fun i hi =>
      down hk (by simpa only [mem_range,Nat.lt_succ_iff] using hi)
    simpa [panelStop] using (Finset.card_le_card hsub)
  · intro hk
    by_contra hn
    have hsub : qK n ⊆ range k := fun i hi =>
      mem_range.mpr (lt_of_not_ge fun hki => hn (down hi hki))
    have hcard := Finset.card_le_card hsub
    simp only [card_range] at hcard
    exact hk.not_ge hcard

theorem panelStop_threshold (n : ℕ) (hn : 1≤n) :
    64 ≤ (n:ℚ)*qH (panelStop n) := by
  have hs := panelStop_le n
  rcases lt_or_eq_of_le hs with h | h
  · by_contra! hf
    have hm : panelStop n ∈ qK n := mem_filter.mpr ⟨mem_range.mpr h,hf⟩
    simp [activePanels_eq_range] at hm
  · rw [h,panelLower_48]
    have hn' : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
    linarith only [hn']

theorem sum_active_widths (n : ℕ) :
    ∑ k ∈ qK n, 2*qM k = qH (panelStop n)-1 := by
  have h (i : ℕ) : ∑ k ∈ range i, 2*qM k = qH i-1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih,panelLower_succ]; ring
  rw [activePanels_eq_range]
  exact h _

theorem sum_active_widths_le (n : ℕ) : ∑ k ∈ qK n, 2*qM k ≤ 63 := by
  have h := qO.monotone (panelStop_le n)
  rw [panelLower_48] at h
  rw [sum_active_widths]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_activePanels (n : ℕ) (f : ℝ → E)
    (hf : ∀ k < 48, IntervalIntegrable f volume (qH k:ℝ) (qH (k+1):ℝ)) :
    ∑ k ∈ qK n, (∫ x in (qH k:ℝ)..(qH (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(qH (panelStop n):ℝ), f x := by
  rw [activePanels_eq_range]
  simpa only [panelLower_zero,Rat.cast_one] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (qH k:ℝ))
      (fun k hk => hf k (hk.trans_le (panelStop_le n))))

theorem integral_activePanels_of_continuousOn (n : ℕ) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 1 64)) :
    ∑ k ∈ qK n, (∫ x in (qH k:ℝ)..(qH (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(qH (panelStop n):ℝ), f x := by
  apply integral_activePanels
  intro k hk
  have hlo : (1:ℚ) ≤ qH k := panelLower_zero ▸ qO.monotone k.zero_le
  have hhi : qH (k+1) ≤ (64:ℚ) := panelLower_48 ▸ qO.monotone (by omega)
  have hab : qH k ≤ qH (k+1) := qO.monotone k.le_succ
  apply ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hab)
  exact hf.mono (Set.Icc_subset_Icc (by exact_mod_cast hlo) (by exact_mod_cast hhi))
end A263979Quadrature
end

/- GaussianQuadratureBound -/
section


namespace A263979Quadrature

open Complex Metric Set MeasureTheory Finset
open scoped Interval

noncomputable def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial:ℂ)

noncomputable def poly (f : ℂ → ℂ) (d : ℕ) (v : ℂ) : ℂ :=
  ∑ k ∈ range (d+1), coeff f k * v^k

theorem error_point (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖f v - poly f d v‖ ≤ M/(7*8^d) := by
  let a (k : ℕ) := coeff f k * v^k
  have hsum : HasSum a (f v) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
      (show v ∈ ball (0:ℂ) 8 by simpa using (by linarith : ‖v‖ < 8))
    simpa [a,coeff,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs
  have hcoef (k : ℕ) : ‖coeff f k‖ ≤ M/8^k := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : 0<(8:ℝ)) hf hb
    rw [coeff,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mpr
    calc _ ≤ _ := h
         _ = _ := by ring
  have hbound (k : ℕ) : ‖a k‖ ≤ M*(1/8:ℝ)^k := by
    dsimp only [a]
    rw [norm_mul,norm_pow,one_div,inv_pow,← div_eq_mul_inv]
    simpa using mul_le_mul (hcoef k) (pow_le_pow_left₀ (norm_nonneg _) hv k)
      (by positivity) (by positivity : 0 ≤ M/8^k)
  let C := M * (1/8:ℝ)^(d+1)
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/8)
    (by norm_num : (1/8:ℝ)<1)).mul_left C
  have hdom (k : ℕ) : ‖a (k+(d+1))‖ ≤ C*(1/8:ℝ)^k := by
    simpa [C,pow_add,mul_comm,mul_left_comm,mul_assoc] using hbound (k+(d+1))
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdom hg
  have hsplit := hsum.summable.sum_add_tsum_nat_add (d+1)
  rw [hsum.tsum_eq] at hsplit
  have he : f v - poly f d v = ∑' k : ℕ, a (k+(d+1)) := by
    change f v - ∑ k ∈ range (d+1), a k = _
    rw [← hsplit]
    abel
  rw [he]
  calc
    _ ≤ ∑' k : ℕ, ‖a (k+(d+1))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, C*(1/8:ℝ)^k := hs.tsum_le_tsum hdom hg
    _ = M/(7*8^d) := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp [C]
      rw [pow_succ,one_div,inv_pow]
      ring

noncomputable def panel (a : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ range (d+1), if Even k then 2 * a k / (k+1:ℕ) else 0

private theorem integral_power (k : ℕ) :
    (∫ x in (-1:ℝ)..1, (x:ℂ)^k) = if Even k then (2:ℂ)/(k+1:ℕ) else 0 := by
  simp_rw [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal,integral_pow]
  by_cases he : Even k
  · simp [he,pow_succ,he.neg_one_pow]; ring
  · have ho := Nat.not_even_iff_odd.mp he
    simp [he,pow_succ,ho.neg_one_pow]

theorem integral_poly (f : ℂ → ℂ) (d : ℕ) :
    (∫ x in (-1:ℝ)..1, poly f d x) = panel (coeff f) d := by
  unfold poly panel
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,integral_power]
    split_ifs <;> ring
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem error_panel (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, f x) - (h:ℂ)*panel (coeff f) d‖ ≤
      2*h*M/(7*8^d) := by
  have hfi : IntervalIntegrable (fun x : ℝ => f x) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply hf.continuousOn_ball.comp continuous_ofReal.continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    simpa [abs_le] using (show |x| ≤ 8 from
      abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hpi : IntervalIntegrable (fun x : ℝ => poly f d x) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold poly
    fun_prop
  rw [← mul_sub, ← integral_poly, ← intervalIntegral.integral_sub hfi hpi,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x:ℝ => f x - poly f d x) (a:= -1) (b:=1)
    (C:=M/(7*8^d)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
      apply error_point f hf M hM hb d
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact ⟨hx.1.le,hx.2⟩)
  calc _ ≤ h*(M/(7*8^d)*|1-(-1)|) := mul_le_mul_of_nonneg_left hb' hh
       _ = _ := by norm_num; ring

noncomputable def row (c h : ℝ) (s : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ((c:ℂ)+(h:ℂ)*v)^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*((c:ℂ)+(h:ℂ)*v))

private theorem rectangle (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (z : ℂ) (hz : ‖z‖ ≤ 8) :
    let w := (c:ℂ)+(h:ℂ)*z
    0 < w.re ∧ |w.im| ≤ w.re := by
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,zero_add]
  have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  have him := (Complex.abs_im_le_norm z).trans hz
  rw [abs_mul,abs_of_nonneg hh]
  have x := mul_le_mul_of_nonneg_left hre hh
  have y := mul_le_mul_of_nonneg_left him hh
  constructor <;> linarith

private theorem arg_quarter (w : ℂ) (hw : 0 < w.re) (hi : |w.im| ≤ w.re) :
    |w.arg| ≤ Real.pi/4 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have he := Real.arctan_tan ha.1 ha.2
  rw [Complex.tan_arg] at he
  rw [← he, abs_le, ← Real.arctan_one, ← Real.arctan_neg]
  exact ⟨Real.arctan_le_arctan_iff.mpr ((le_div_iff₀ hw).mpr (by linarith [(abs_le.mp hi).1])),
    Real.arctan_le_arctan_iff.mpr ((div_le_iff₀ hw).mpr (by linarith [(abs_le.mp hi).2]))⟩

theorem row_holomorphic (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (n : ℕ) : DiffContOnCl ℂ (row c h s n) (ball 0 8) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hc' : z ∈ closedBall (0:ℂ) 8 := closure_ball_subset_closedBall hz
  have hp := (rectangle c h hc hh hr z (by simpa using hc')).1
  apply DifferentiableAt.differentiableWithinAt
  unfold row
  apply DifferentiableAt.mul
  · exact DifferentiableAt.cpow_const (by fun_prop) (Complex.mem_slitPlane_iff.mpr (Or.inl hp))
  · fun_prop

theorem row_bound (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 8) : ‖row c h s n z‖ ≤ 96^6 * 3^21 := by
  let w : ℂ := (c:ℂ)+(h:ℂ)*z
  obtain ⟨hwr,hwi⟩ := rectangle c h hc hh hr z hz
  change 0 < w.re at hwr
  change |w.im| ≤ w.re at hwi
  have harg := arg_quarter w hwr hwi
  have hnorm : ‖w‖ ≤ 96 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ c),abs_of_nonneg hh]
    linarith [mul_le_mul_of_nonneg_left hz hh]
  have hpow : ‖w‖^s.re ≤ (96:ℝ)^6 := by
    calc _ ≤ (96:ℝ)^s.re := Real.rpow_le_rpow (norm_nonneg _) hnorm hs₀
         _ ≤ (96:ℝ)^(6:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₆
         _ = _ := by norm_num
  have hphase : Real.exp (-(w.arg*s.im)) ≤ (3:ℝ)^21 := by
    have h := mul_le_mul harg hs₂₆ (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    calc
      _ ≤ Real.exp (21:ℝ) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2,(abs_le.mp h).1])
      _ = (Real.exp 1)^21 := by rw [Real.exp_one_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hcp : ‖w^s‖ ≤ (96:ℝ)^6*3^21 := by
    refine (Complex.norm_cpow_le w s).trans ?_
    rw [div_eq_mul_inv,← Real.exp_neg]
    exact mul_le_mul hpow hphase (Real.exp_pos _).le (by positivity)
  have hexp : ‖Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,mul_zero,neg_zero,sub_zero,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (Nat.cast_nonneg n)) hwr.le
  change ‖w^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ _
  rw [norm_mul]
  simpa using mul_le_mul hcp hexp (norm_nonneg _) (by positivity : (0:ℝ) ≤ 96^6*3^21)

theorem row_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, row c h s n x) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  apply error_panel _ (row_holomorphic c h hc hh hr s n) _ (by positivity) _ d h hh
  intro z hz
  apply row_bound c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n
  simpa using (mem_sphere_iff_norm.mp hz).le

/-- The same error on the original integration interval in the radial variable. -/
theorem physical_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h)
    (hr : 17*h ≤ c) (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(∫ x in c-h..c+h, (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (fun x : ℝ => (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) (a:= -1) (b:= 1) h c
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,mul_one,mul_neg_one,
    ← sub_eq_add_neg] at he
  rw [← he]
  exact row_panel c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n d
end A263979Quadrature
end

/- GaussianQuadratureODE -/
section


namespace A263979Quadrature

open Complex Set Filter
open scoped Topology
noncomputable section

private theorem analytic_deriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f z) z := by
  rw [iteratedDeriv_succ,iteratedDeriv_eq_iterate]
  exact ((hf.iterated_deriv k).differentiableAt).hasDerivAt

private theorem deriv_recurrence {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    ∀ (k : ℕ) (z : ℂ), z ∈ U →
      (1+δ*z)*iteratedDeriv (k+2) f z =
        (a-b*z-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f z -
          (k+1:ℕ)*b*iteratedDeriv k f z := by
  have dA (z : ℂ) : HasDerivAt (fun z : ℂ => 1+δ*z) δ z := by
    simpa using ((hasDerivAt_id z).const_mul δ).const_add 1
  have dB (z : ℂ) : HasDerivAt (fun z : ℂ => a-b*z) (-b) z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_sub a
  intro k
  induction k with
  | zero =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv 1 f w) =ᶠ[𝓝 z] (fun w => (a-b*w)*iteratedDeriv 0 f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      simpa only [iteratedDeriv_one,iteratedDeriv_zero] using he w hw
    have dd := ((dA z).mul (analytic_deriv (hf z hz) 1)).unique
      (((dB z).mul (analytic_deriv (hf z hz) 0)).congr_of_eventuallyEq eqn)
    norm_num only [Nat.cast_one,Nat.reduceAdd] at dd ⊢
    linear_combination dd
  | succ k ih =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv (k+2) f w) =ᶠ[𝓝 z]
        (fun w => (a-b*w-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f w -
          (k+1:ℕ)*b*iteratedDeriv k f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    have dC := (dB z).sub_const ((k+1:ℕ)*δ)
    have dd := ((dA z).mul (analytic_deriv (hf z hz) (k+2))).unique
      (((dC.mul (analytic_deriv (hf z hz) (k+1))).sub
        ((analytic_deriv (hf z hz) k).const_mul ((k+1:ℕ)*b))).congr_of_eventuallyEq eqn)
    push_cast at dd ⊢
    linear_combination dd

/-- For a linear differential equation with affine coefficients, the second and later
Taylor coefficients have a two-term recursion. -/
theorem coeff_ode {U : Set ℂ} (hU : IsOpen U) (h₀ : (0:ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    coeff f 1 = a * coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (a-(k+1:ℕ)*δ)*coeff f (k+1) - b*coeff f k := by
  constructor
  · simpa [coeff] using he 0 h₀
  · intro k
    have hh := deriv_recurrence hU hf δ a b he k 0 h₀
    simp only [mul_zero,add_zero,sub_zero,one_mul] at hh
    simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
    have hfac : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hs : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have ht : (k:ℂ)+2 ≠ 0 := by exact_mod_cast k.succ.succ_ne_zero
    rw [hh]
    field_simp [show (k:ℂ)+1+1=(k:ℂ)+2 by ring,hfac,hs,ht]
    ring

/-- The actual midpoint panel for a Mellin atom satisfies the recurrence used
in integer quadrature. The variable is scaled to the interval [-1,1]. -/
theorem mellin_row_coeff (c h : ℝ) (hc : 0<c) (s lam : ℂ) :
    let f := fun z : ℂ => ((c:ℂ)+(h:ℂ)*z)^s * exp (-lam*((c:ℂ)+(h:ℂ)*z))
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := lam*(h:ℂ)
    coeff f 0 = (c:ℂ)^s * exp (-lam*c) ∧
    coeff f 1 = (s*δ-ξ)*coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff f (k+1) - (ξ*δ)*coeff f k := by
  dsimp only
  let g := fun z : ℂ => (c:ℂ)+(h:ℂ)*z
  let U := g ⁻¹' Complex.slitPlane
  have hg (z : ℂ) : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have gd (z : ℂ) : HasDerivAt g (h:ℂ) z := by
    simpa [g] using ((hasDerivAt_id z).const_mul (h:ℂ)).const_add (c:ℂ)
  have Uopen : IsOpen U := Complex.isOpen_slitPlane.preimage (by dsimp [g]; fun_prop)
  have Uzero : (0:ℂ) ∈ U := by simpa [U,g] using hc
  let f := fun z : ℂ => (g z)^s * exp (-lam*g z)
  have hf : AnalyticOnNhd ℂ f U := by
    intro z hz
    exact ((hg z).cpow analyticAt_const hz).mul ((analyticAt_const.mul (hg z)).cexp)
  have ode (z : ℂ) (hz : z ∈ U) :
      (1+(h:ℂ)/(c:ℂ)*z)*deriv f z =
      (s*((h:ℂ)/(c:ℂ))-lam*h - lam*h*((h:ℂ)/(c:ℂ))*z)*f z := by
    have H := ((gd z).cpow_const (c:=s) hz).mul (((gd z).const_mul (-lam)).cexp)
    have H' := H.deriv
    change deriv f z = _ at H'
    rw [H',Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz),Complex.cpow_one]
    have G : g z ≠ 0 := Complex.slitPlane_ne_zero hz
    have C : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    change _ = _ * ((g z)^s * exp (-lam*g z))
    field_simp [G,C]
    dsimp only [g]
    ring
  exact ⟨by simp [coeff], coeff_ode Uopen Uzero hf _ _ _ ode⟩

theorem row_coeff (c h : ℝ) (hc : 0<c) (s : ℂ) (n : ℕ) :
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := (Real.pi:ℂ)*n*h
    coeff (row c h s n) 0 = (c:ℂ)^s * exp (-(Real.pi:ℂ)*n*c) ∧
    coeff (row c h s n) 1 = (s*δ-ξ)*coeff (row c h s n) 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff (row c h s n) (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff (row c h s n) (k+1) - (ξ*δ)*coeff (row c h s n) k := by
  unfold row
  simpa only [neg_mul] using mellin_row_coeff c h hc s ((Real.pi:ℂ)*n)
end
end A263979Quadrature
end

/- GaussianFixedRow -/
section


namespace A263979Fixed

open Finset A263979Quadrature

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def previous (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => A k

noncomputable def evenSum (A : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), if Even i then A i/(i+1:ℕ) else 0

theorem evenSum_succ (A : ℕ → ℂ) (k : ℕ) :
    evenSum A (k+1) = evenSum A k +
      if (k+1)%2=0 then A (k+1)/(k+2:ℕ) else 0 := by
  simp only [evenSum,sum_range_succ (n:=k+1),Nat.even_iff]

theorem panel_eq (A : ℕ → ℂ) (k : ℕ) : panel A k = 2*evenSum A k := by
  unfold panel evenSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

structure RowValid (A : ℕ → ℂ) (l δ : ℂ) (st : RowState) (k : ℕ) : Prop where
  prev : Valid st.prev (previous A k)
  cur : Valid st.cur (A k)
  total : Valid st.total (evenSum A k)
  linear : Valid st.linear (l-(k:ℂ)*δ)

theorem rowRun_valid (A : ℕ → ℂ) (l δ b : ℂ) (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 (A 0)) (hl : Valid linear l) (hδ : Valid delta δ) (hb : Valid prevmul b)
    (hrec : ∀ k : ℕ, (k+1:ℕ)*A (k+1) = (l-(k:ℂ)*δ)*A k + b*previous A k)
    (k : ℕ) : RowValid A l δ (rowRun v0 linear delta prevmul k) k := by
  induction k with
  | zero =>
    refine ⟨?_,hv0,?_,?_⟩
    · simpa [rowRun,previous] using rat_valid 0
    · simpa [rowRun,evenSum] using hv0
    · simpa [rowRun] using hl
  | succ k ih =>
    let st := rowRun v0 linear delta prevmul k
    let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
    have hn : Valid nxt (A (k+1)) := by
      have h := divide_valid (add_valid (mul_valid ih.linear ih.cur) (mul_valid hb ih.prev))
        (k+1) (by positivity)
      rw [← hrec k] at h
      simpa [nxt,st,Nat.cast_succ,show (k:ℂ)+1 ≠ 0 by exact_mod_cast k.succ_ne_zero] using h
    refine ⟨ih.cur,hn,?_,?_⟩
    · change Valid (if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total) _
      rw [evenSum_succ]
      by_cases hk : (k+1)%2=0
      · simp only [if_pos hk]
        have h := add_valid ih.total (divide_valid hn (k+2) (by positivity))
        simpa only [Nat.cast_add,Nat.cast_ofNat,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
          using h
      · simpa [hk] using ih.total
    · have h := add_valid ih.linear (neg_valid hδ)
      change Valid (add st.linear (neg delta)) (l - ((k+1:ℕ):ℂ)*δ)
      rw [Nat.cast_add_one,show l-((k:ℂ)+1)*δ = (l-(k:ℂ)*δ) + -δ by ring]
      exact h

/-- The exact fixed-point loop for one Taylor panel, with its midpoint, two ODE
coefficients and panel-width ratio as input balls. -/
theorem rowSum_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ))))) :
    Valid (rowRun v0 linear delta prevmul d).total
      (evenSum (coeff (row c h s n)) d) := by
  let A := coeff (row c h s n)
  let δ := (h:ℂ)/(c:ℂ)
  let ξ := (Real.pi:ℂ)*n*h
  obtain ⟨hzero,hone,hrec⟩ := row_coeff c h hc s n
  have hv : Valid v0 (A 0) := by simpa [A,hzero] using hv0
  have hr (k : ℕ) : (k+1:ℕ)*A (k+1) = (s*δ-ξ-(k:ℂ)*δ)*A k + (-(ξ*δ))*previous A k := by
    cases k with
    | zero => simpa [A,δ,ξ,previous] using hone
    | succ k =>
      simpa only [A,δ,ξ,previous,Nat.succ_eq_add_one,neg_mul,sub_eq_add_neg] using hrec k
  exact (rowRun_valid A (s*δ-ξ) δ (-(ξ*δ)) v0 linear delta prevmul hv hl hδ hb hr d).total

/-- Multiplying the computed even sum by the physical panel width encloses
the actual integrated Taylor polynomial in the source normalization. -/
theorem physicalRow_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul width : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ)))))
    (hw : Valid width (2*(h:ℂ))) :
    Valid (mul width (rowRun v0 linear delta prevmul d).total)
      ((h:ℂ)*panel (coeff (row c h s n)) d) := by
  rw [panel_eq]
  simpa only [mul_assoc,mul_left_comm] using
    mul_valid hw (rowSum_valid c h hc s n d v0 linear delta prevmul hv0 hδ hl hb)
end A263979Fixed
end

/- GaussianPanelParameters -/
section


namespace A263979Quadrature

open A263979Fixed

def iBall : Ball := ⟨0,S,0⟩

theorem iBall_valid : Valid iBall Complex.I := by
  have he : (S:ℂ)*Complex.I = center iBall := by
    apply Complex.ext <;> simp [center,iBall,Complex.mul_re,Complex.mul_im]
  unfold Valid
  rw [he,sub_self,L1_zero]
  simp [iBall]

def ratioBall (c h : ℚ) : Ball := rat (h/c)
def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))
def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def exponent (α t : ℚ) : ℂ := (α:ℂ)+Complex.I*(t:ℂ)

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

theorem panelBall_valid (v0 : Ball) (c h α t : ℚ) (hc : 0<c) (n d : ℕ)
    (hv : Valid v0 ((c:ℂ)^(exponent α t) * Complex.exp (-(Real.pi:ℂ)*n*c))) :
    Valid (panelBall v0 c h α t n d)
      ((h:ℂ)*panel (coeff (row (c:ℝ) (h:ℝ) (exponent α t) n)) d) := by
  have hd : Valid (ratioBall c h) ((h:ℂ)/(c:ℂ)) := by
    simpa [ratioBall] using rat_valid (h/c)
  have hx : Valid (mul piLiteral (rat (n*h))) ((Real.pi:ℂ)*n*(h:ℂ)) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc] using
      mul_valid piLiteral_valid (rat_valid ((n:ℚ)*h))
  have hl : Valid (linearBall c h α t n)
      (exponent α t*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h) := by
    have hy := add_valid (add_valid (rat_valid (α*h/c)) (mul_valid iBall_valid (rat_valid (t*h/c))))
      (neg_valid hx)
    change Valid (linearBall c h α t n) _ at hy
    rw [show exponent α t * ((h:ℂ)/c)-(Real.pi:ℂ)*n*h =
      ((α*h/c:ℚ):ℂ)+Complex.I*((t*h/c:ℚ):ℂ) + -((Real.pi:ℂ)*n*h) by
        simp only [exponent,Rat.cast_div,Rat.cast_mul]; ring]
    exact hy
  have hb := neg_valid (mul_valid hx hd)
  have hw := rat_valid (2*h)
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  unfold panelBall
  simpa only [Complex.ofReal_ratCast] using
    (physicalRow_valid (c:ℝ) (h:ℝ) hc' (exponent α t) n d v0 (linearBall c h α t n)
      (ratioBall c h) (previousBall c h n) (rat (2*h))
      (by simpa using hv) (by simpa using hd) (by simpa using hl)
      (by simpa [previousBall] using hb) (by simpa using hw))
end A263979Quadrature
end

/- GaussianThetaGenerator -/
section


namespace A263979Hecke

open Complex
open scoped Real
noncomputable section

/-- The one-coordinate Gaussian generating function with linear parameter b. -/
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)

/-- Coupling the two coordinates through b and ib generates harmonic powers of x+iy. -/
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)

def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))

private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)

private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]

private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm

theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)

private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm

/-- Locally uniform convergence of holomorphic sums can be differentiated any
finite number of times. This needs only a bound on the original summands. -/
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm

private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))

private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]

/-- The harmonic polynomial of degree k in the Gaussian theta series. -/
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v

theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]

theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h

theorem harmonicTheta_abs (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    Summable fun v : ℤ×ℤ => ‖((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v‖ :=
  (harmonicTheta_hasSum t ht k).summable.norm
end
end A263979Hecke
end

/- GaussianThetaDecay -/
section


namespace A263979Hecke

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

noncomputable section

private def weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) : ℂ :=
  ((v.1:ℂ) + I*(v.2:ℂ))^k * thetaGeneratorTerm (t:ℂ) 0 v

private def radiusSq (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

private theorem norm_weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) :
    ‖weightedTerm k v t‖ = ‖((v.1:ℂ)+I*(v.2:ℂ))^k‖*Real.exp (-Real.pi*t*radiusSq v) := by
  have e : thetaGeneratorTerm (t:ℂ) 0 v = (Real.exp (-Real.pi*t*radiusSq v):ℂ) := by
    simp [thetaGeneratorTerm, radiusSq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [weightedTerm, norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem sum_weighted (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable fun v => ‖weightedTerm k v t‖ := harmonicTheta_abs (t:ℂ) ht k

/-- The sum of the absolute values of the degree-k harmonic Gaussian at time one. -/
def harmonicThetaMass (k : ℕ) : ℝ := ∑' v : ℤ×ℤ, ‖weightedTerm k v 1‖

/-- Absolute exponential decay for every positive harmonic degree. The origin term
vanishes, and every remaining Gaussian lattice vector has squared norm at least one. -/
theorem harmonicTheta_decay (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    ‖harmonicTheta k (t:ℂ)‖ ≤ harmonicThetaMass k*Real.exp (-Real.pi*(t-1)) := by
  have hsum := sum_weighted k t (by linarith)
  have hbase := sum_weighted k 1 (by norm_num)
  have hmajor (v : ℤ×ℤ) :
      ‖weightedTerm k v t‖ ≤ ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) := by
    by_cases hv : v.1 = 0 ∧ v.2 = 0
    · simp [weightedTerm,hv.1,hv.2,zero_pow hk.ne']
    have hp : (0:ℤ) < v.1^2+v.2^2 := by
      by_contra! H
      have h1 := sq_nonneg v.1
      have h2 := sq_nonneg v.2
      exact hv ⟨by nlinarith,by nlinarith⟩
    have hr : 1 ≤ radiusSq v := by
      dsimp [radiusSq]
      exact_mod_cast (show (1:ℤ)≤v.1^2+v.2^2 by omega)
    rw [norm_weightedTerm,norm_weightedTerm,mul_one,mul_assoc (‖_‖:ℝ) (Real.exp _) (Real.exp _),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hr)]
  calc
    ‖harmonicTheta k (t:ℂ)‖ ≤ ∑' v, ‖weightedTerm k v t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' v, ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) :=
      hsum.tsum_le_tsum hmajor (hbase.mul_right _)
    _ = _ := tsum_mul_right

private theorem harmonicTheta_continuousOn_Ici (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ici a) := by
  change ContinuousOn (fun t : ℝ => ∑' v, weightedTerm k v t) _
  apply continuousOn_tsum (u := fun v => ‖weightedTerm k v a‖)
  · intro v
    unfold weightedTerm thetaGeneratorTerm
    fun_prop
  · exact sum_weighted k a ha
  · intro v t ht
    rw [norm_weightedTerm,norm_weightedTerm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ radiusSq v := by unfold radiusSq; positivity
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hta) hR]

theorem harmonicTheta_continuousOn (k : ℕ) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  have hnear : t/2 < t := by linarith
  exact (((harmonicTheta_continuousOn_Ici k (t/2) (by linarith)) t hnear.le).continuousAt
    (Ici_mem_nhds hnear)).continuousWithinAt
end
end A263979Hecke
end

/- GaussianCompletedGrowth -/
section


namespace A263979Hecke

open Complex MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

/-- The theta series on the upper half of the Mellin integral. -/
def thetaUpper (j : ℕ) : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => harmonicTheta (4*j) (t:ℂ))

/-- One gamma majorant gives both convergence and a uniform bound in Im w. -/
theorem mellin_thetaUpper_bound (j : ℕ) (hj : 0<j) (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hw : w.re ≤ B) : MellinConvergent (thetaUpper j) w ∧
    ‖mellin (thetaUpper j) w‖ ≤ (harmonicThetaMass (4*j)*Real.exp 1)*Real.Gamma B := by
  let C := harmonicThetaMass (4*j)*Real.exp 1
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • thetaUpper j t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • thetaUpper j) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := harmonicTheta_decay (4*j) (by omega) t h1.le
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,thetaUpper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  constructor
  · exact hg.mono' hm hb
  · calc ‖mellin (thetaUpper j) w‖ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hg hb
         _ = _ := by rw [Real.Gamma_eq_integral hB,←integral_const_mul]
end
end A263979Hecke
end

/- GaussianKnownBrackets -/
section


namespace A263979Known

open Complex Set A263979Hecke
open scoped ComplexConjugate
noncomputable section

/-- Right endpoints in thousandths, one row for each of the three angular modes. -/
def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def left (m : Fin 3) (i : Fin 10) : ℝ := ((upperMillis m i:ℝ)-1)/1000
def right (m : Fin 3) (i : Fin 10) : ℝ := (upperMillis m i:ℝ)/1000

/-- These are the thirty endpoint sign tests needed from a numerical certificate. -/
def SignChecks (m : Fin 3) : Prop :=
  ∀ i : Fin 10,
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(left m i:ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(right m i:ℂ)*I+(2*(m.val+1):ℕ))).re < 0
end
end A263979Known
end

/- GaussianEndpointCenter -/
section


namespace A263979Quadrature

open A263979Fixed

def heightQ (m : Fin 3) (i : Fin 10) (upper : Bool) : ℚ :=
  ((A263979Known.upperMillis m i:ℚ) - (if upper then 0 else 1))/1000

theorem heightQ_left (m : Fin 3) (i : Fin 10) :
    (heightQ m i false:ℝ) = A263979Known.left m i := by simp [heightQ,A263979Known.left]

theorem heightQ_right (m : Fin 3) (i : Fin 10) :
    (heightQ m i true:ℝ) = A263979Known.right m i := by simp [heightQ,A263979Known.right]

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

theorem panelLogBall_valid (k : ℕ) :
    Valid (panelLogBall k) (Real.log (qJ k:ℝ):ℂ) := by
  have tab : ∀ i : Fin 8, mantissa i.succ = (17+2*(i.val:ℚ))/16 := by decide +kernel
  have hr : ∀ i : Fin 9, 1 ≤ mantissa i ∧ mantissa i ≤ 2 := by decide +kernel
  have hindex : mantissa (logIndex k) = (17+2*((k%8:ℕ):ℚ))/16 := tab ⟨k%8,by omega⟩
  have hcenter : qJ k = (2:ℚ)^(k/8)*mantissa (logIndex k) := by
    rw [panelCenter_dyadic,hindex]
    ring
  have hb : panelLogBall k = logMidBall (k/8) (mantissa (logIndex k)) := by
    unfold panelLogBall logMidBall
    rw [logLiteral_eq,logLiteral_eq,show mantissa 0=2 by decide]
  rw [hb,hcenter,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact logMidBall_valid _ _ (hr _).1 (hr _).2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem endpoint_phaseTests : ∀ (m : Fin 3) (i : Fin 10) (upper : Bool) (k : Fin 48),
    phaseTest (heightQ m i upper) (panelLogBall k) := by decide +kernel

def endpointV0 (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) : Ball :=
  v0Ball (m.val+1) n (qJ k) (heightQ m i upper) (panelPowerIndex 1 k) (panelLogBall k)

theorem endpointV0_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) (hk : k<48) :
    Valid (endpointV0 m i upper n k)
      ((qJ k:ℂ)^(exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper)) *
        Complex.exp (-(Real.pi:ℂ)*n*(qJ k:ℂ))) := by
  have hc : 0<qJ k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  have hm : (panelPowerIndex 1 k:ℚ) = 16*qJ k := by simpa using panelPowerIndex_cast 1 k
  have h := v0Ball_valid (m.val+1) n (qJ k) (heightQ m i upper) (panelPowerIndex 1 k)
    (panelLogBall k) hc hm (panelLogBall_valid k) (endpoint_phaseTests m i upper ⟨k,hk⟩)
  have hs : exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper) =
      (⟨((2*(m.val+1):ℕ):ℝ)-1/2,(heightQ m i upper:ℝ)⟩:ℂ) := by
    apply Complex.ext <;> simp [exponent,Complex.mul_re,Complex.mul_im]
  rw [hs]
  exact h
end A263979Quadrature
end

/- GaussianEndpointArithmetic -/
section


namespace A263979Quadrature

open A263979Fixed Finset

def zeroBall : Ball := ⟨0,0,0⟩

theorem zeroBall_valid : Valid zeroBall 0 := by simp [Valid,zeroBall,L1,center]

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

theorem sumBallRange_valid (f : ℕ → Ball) (g : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k<N, Valid (f k) (g k)) :
    Valid (sumBallRange f N) (∑ k ∈ range N, g k) := by
  induction N with
  | zero => simpa [sumBallRange] using zeroBall_valid
  | succ k ih =>
    rw [sum_range_succ]
    exact add_valid (ih (fun i hi => hv i (by omega))) (hv k (by omega))

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (qJ k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (qJ k) (qM k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*qH k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  A263979Known.upperMillis m i - (if upper then 0 else 1)

theorem endpointMilli_cast (m : Fin 3) (i : Fin 10) (upper : Bool) :
    ((endpointMilli m i upper:ℕ):ℚ)/1000 = heightQ m i upper := by
  have h : ∀ m : Fin 3, ∀ i : Fin 10, 1 ≤ A263979Known.upperMillis m i := by decide +kernel
  cases upper <;> simp [endpointMilli,heightQ,Nat.cast_sub (h m i)]

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x
end A263979Quadrature
end

/- GaussianThetaTail -/
section


namespace A263979Hecke

open Complex Finset MeasureTheory Set
open scoped Real

def qL (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

noncomputable def finiteTheta (j : ℕ) (cells : Finset (ℤ×ℤ)) (x : ℝ) : ℂ :=
  ∑ v ∈ cells, ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) *
    (Real.exp (-Real.pi*x*qL v):ℂ)

private theorem series_term_eq (x : ℝ) (v : ℤ×ℤ) :
    thetaGeneratorTerm (x:ℂ) 0 v = (Real.exp (-Real.pi*x*qL v):ℂ) := by
  simp [thetaGeneratorTerm,qL,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_neg,Complex.ofReal_pow]

private theorem norm_lattice_power (j : ℕ) (v : ℤ×ℤ) :
    ‖((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j)‖ = qL v ^ (2*j) := by
  rw [norm_pow,show 4*j=2*(2*j) by ring,pow_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [qL,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]

private noncomputable def geomOnInt (z : ℤ) : ℝ := (1/2)^z.natAbs

private theorem geomOnInt_summable : Summable geomOnInt := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [geomOnInt] using
    (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))

private theorem geomOnInt_sum : (∑' z : ℤ, geomOnInt z) = 3 := by
  have he : Function.Even geomOnInt := by intro z; simp [geomOnInt]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he geomOnInt_summable]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, geomOnInt, Int.natAbs_natCast]
  rw [tsum_pnat_eq_tsum_succ]
  simp_rw [pow_succ,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)]
  norm_num [geomOnInt]

private theorem geom_dom (z : ℤ) : Real.exp (-(z:ℝ)^2) ≤ geomOnInt z := by
  have hz : (z.natAbs:ℝ) ≤ (z:ℝ)^2 := by
    have hz' : z.natAbs ≤ z.natAbs^2 := by
      cases Nat.eq_zero_or_pos z.natAbs with
      | inl hz => simp [hz]
      | inr hz =>
        simpa [pow_two] using Nat.mul_le_mul_right z.natAbs (show 1≤z.natAbs by omega)
    have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    exact (show (z.natAbs:ℝ) ≤ (z.natAbs:ℝ)^2 by exact_mod_cast hz').trans_eq he
  calc
    _ ≤ Real.exp (-(z.natAbs:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1))^z.natAbs := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_le_iff_one_le_mul₀ (Real.exp_pos _) |>.mpr (by nlinarith [Real.exp_one_gt_d9])

private theorem exp_square_sum : Summable (fun v : ℤ×ℤ => Real.exp (-qL v)) ∧
    (∑' v : ℤ×ℤ, Real.exp (-qL v)) ≤ 9 := by
  have hg := geomOnInt_summable
  have hp : Summable (fun v : ℤ×ℤ => geomOnInt v.1 * geomOnInt v.2) :=
    hg.mul_of_nonneg hg (fun z => by unfold geomOnInt; positivity)
      (fun z => by unfold geomOnInt; positivity)
  have hb (v : ℤ×ℤ) : Real.exp (-qL v) ≤ geomOnInt v.1 * geomOnInt v.2 := by
    rw [qL,neg_add,Real.exp_add]
    exact mul_le_mul (geom_dom _) (geom_dom _) (Real.exp_pos _).le
      (by unfold geomOnInt; positivity)
  have he := Summable.of_nonneg_of_le (fun v : ℤ×ℤ => (Real.exp_pos _).le) hb hp
  refine ⟨he,(he.tsum_le_tsum hb hp).trans_eq ?_⟩
  rw [hp.tsum_prod' (fun z => hg.mul_left (geomOnInt z))]
  simp_rw [tsum_mul_left,geomOnInt_sum,tsum_mul_right,geomOnInt_sum]
  norm_num

private theorem polynomial_majorant (j : ℕ) (hj : j≤3)
    {q : ℝ} (hq : 1≤q) : q^(2*j) * Real.exp (-Real.pi*q/2) ≤
      46080*Real.exp (-q) := by
  have hq0 : 0≤q := by linarith
  have hc : q^(2*j) ≤ q^6 := pow_le_pow_right₀ hq (by omega)
  have hpow := Real.pow_div_factorial_le_exp (q/2) (by positivity) 6
  have hpow' : q^6 ≤ (46080:ℝ)*Real.exp (q/2) := by
    norm_num [div_pow] at hpow ⊢
    nlinarith only [hpow]
  calc
    _ ≤ q^6 * Real.exp (-Real.pi*q/2) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ ≤ (46080*Real.exp (q/2))*Real.exp (-Real.pi*q/2) :=
      mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three]) hq0]

/-- All omitted cells can be bounded uniformly in the upper Mellin ray.
The bound is independent of the imaginary part of the evaluation point. -/
theorem theta_finite_tail (j : ℕ) (hj : j≤3) (cells : Finset (ℤ×ℤ))
    (B : ℝ) (hB : 3≤B) (hcover : ∀ v, qL v≤B → v∈cells)
    (x : ℝ) (hx : 1≤x) :
    ‖harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x‖ ≤
      414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) := by
  let F (v : ℤ×ℤ) := ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * thetaGeneratorTerm (x:ℂ) 0 v
  let C : ℝ := 46080*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))
  have hs := harmonicTheta_hasSum (x:ℂ) (by simp; linarith) (4*j)
  change HasSum F (harmonicTheta (4*j) (x:ℂ)) at hs
  have hf : (∑ v ∈ cells, F v) = finiteTheta j cells x := by
    unfold finiteTheta
    apply sum_congr rfl
    intro v _
    dsimp only [F]
    rw [series_term_eq]
  have ht := hs.summable.sum_add_tsum_subtype_compl cells
  rw [hs.tsum_eq,hf] at ht
  have hsplit : harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x =
      ∑' v : {v // v∉cells}, F v.1 := by rw [←ht,add_sub_cancel_left]
  have hb (v : {v // v∉cells}) : ‖F v.1‖ ≤ C*Real.exp (-qL v.1) := by
    let q := qL v.1
    have hq : B < q := lt_of_not_ge (fun h => v.2 (hcover v.1 h))
    have hq3 : 3 ≤ q := hB.trans hq.le
    have hq1 : 1 ≤ q := by linarith
    have hpartition : -Real.pi*x*q ≤ -Real.pi*q/2 + (-Real.pi*B/2) + -9*(x-1) := by
      have h₁ : 0 ≤ Real.pi*(q-B) := mul_nonneg Real.pi_pos.le (by linarith)
      have h₂ : 0 ≤ Real.pi*q-9 := by
        nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three])
          (show 0≤q-3 by linarith),Real.pi_gt_three,hq3]
      nlinarith only [h₁,mul_nonneg h₂ (show 0≤x-1 by linarith)]
    have hnorm : ‖F v.1‖ = q^(2*j)*Real.exp (-Real.pi*x*q) := by
      dsimp only [F]
      rw [series_term_eq,norm_mul,norm_lattice_power,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    calc
      _ ≤ q^(2*j)*Real.exp (-Real.pi*q/2+(-Real.pi*B/2)+ -9*(x-1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpartition) (by positivity)
      _ = (q^(2*j)*Real.exp (-Real.pi*q/2)) *
          (Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))) := by
        rw [Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (polynomial_majorant j hj hq1)
          (show 0≤Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) by positivity)
        apply hh.trans_eq
        dsimp only [C]
        ring
  have hst : Summable fun v : {v // v∉cells} => ‖F v.1‖ := hs.summable.norm.subtype _
  have hexp : Summable fun v : {v // v∉cells} => Real.exp (-qL v.1) :=
    exp_square_sum.1.subtype _
  rw [hsplit]
  calc
    _ ≤ ∑' v : {v // v∉cells}, ‖F v.1‖ := norm_tsum_le_tsum_norm hst
    _ ≤ ∑' v : {v // v∉cells}, C*Real.exp (-qL v.1) :=
      hst.tsum_le_tsum hb (hexp.mul_left C)
    _ = C * (∑' v : {v // v∉cells}, Real.exp (-qL v.1)) := tsum_mul_left
    _ ≤ C*9 := mul_le_mul_of_nonneg_left
      ((exp_square_sum.1.tsum_subtype_le (fun v : ℤ×ℤ => Real.exp (-qL v))
        {v | v∉cells} (fun v => (Real.exp_pos _).le)).trans exp_square_sum.2)
      (by dsimp [C]; positivity)
    _ = _ := by dsimp [C]; ring

/-- Explicit error from discarding the indicated lattice cells in the upper
Mellin integral. It applies simultaneously to all three modes and ordinates. -/
theorem upper_mellin_finite_error (j : ℕ) (hj : 0<j) (hj' : j≤3)
    (cells : Finset (ℤ×ℤ)) (B : ℝ) (hB : 3≤B)
    (hcover : ∀ v, qL v≤B → v∈cells) (w : ℂ) (hw : w.re≤7) :
    let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
    ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
  let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
  let E (t : ℝ) := thetaUpper j t - finite t
  let F (t : ℝ) := (t:ℂ)^(w-1) • E t
  let D : ℝ := 414720*Real.exp (3-Real.pi*B/2)
  let G (t : ℝ) := D*Real.exp (-3*t)
  have hh : IntegrableOn G (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ)<0) 0).const_mul D
  have hfinite : Continuous (finiteTheta j cells) := by
    unfold finiteTheta
    unfold qL
    fun_prop
  have hE : AEStronglyMeasurable E (volume.restrict (Ioi (0:ℝ))) := by
    apply AEStronglyMeasurable.sub
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable
        measurableSet_Ioi).indicator measurableSet_Ioi
    · exact hfinite.aestronglyMeasurable.indicator measurableSet_Ioi
  have hF : AEStronglyMeasurable F (volume.restrict (Ioi (0:ℝ))) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • E) _
    apply AEStronglyMeasurable.smul _ hE
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases ht' : 1<t
    · have htail := theta_finite_tail j hj' cells B hB hcover t ht'.le
      have hweight : t^(w.re-1) ≤ Real.exp (6*(t-1)) := by
        refine (Real.rpow_le_rpow_of_exponent_le ht'.le (show w.re-1 ≤ 6 by linarith)).trans ?_
        rw [Real.rpow_def_of_pos ht]
        exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_sub_one_of_pos ht])
      simp only [F,E,finite,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr ht'),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]
      calc
        _ ≤ Real.exp (6*(t-1))*(414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(t-1))) :=
          mul_le_mul hweight htail (norm_nonneg _) (Real.exp_pos _).le
        _ = G t := by
          dsimp only [G,D]
          calc
            _ = 414720*Real.exp (6*(t-1)+(-Real.pi*B/2 + -9*(t-1))) := by
              rw [Real.exp_add,Real.exp_add]
              ring
            _ = _ := by
              rw [mul_assoc,←Real.exp_add]
              congr 2
              ring
    · simp only [F,E,finite,thetaUpper,Set.indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt ht')),
        sub_self,smul_zero,norm_zero]
      dsimp [G,D]
      positivity
  have hEc : MellinConvergent E w := hh.mono' hF hb
  have hend : ‖mellin E w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hh hb
      _ = _ := by
        simp only [G,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-3:ℝ)<0),
          mul_zero,Real.exp_zero]
        dsimp [D]
        ring
  have full := (mellin_thetaUpper_bound j hj w 7 (by norm_num) hw).1
  have hsub := hasMellin_sub full hEc
  have heq : (fun x => thetaUpper j x - E x) = finite := by funext x; simp [E]
  rw [heq] at hsub
  change ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ _
  rwa [hsub.2,sub_sub_cancel]

/-- Exactly the lattice points of squared norm at most B. The bounding
rectangle is only a finite enumeration device. -/
noncomputable def thetaCells (B : ℕ) : Finset (ℤ×ℤ) :=
  let side := Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ)
  (side.product side).filter fun v => v.1^2+v.2^2 ≤ (B:ℤ)

theorem thetaCells_mem (B : ℕ) (v : ℤ×ℤ) :
    v∈thetaCells B ↔ qL v≤B := by
  have hc : (v.1^2+v.2^2 ≤ (B:ℤ)) ↔ qL v≤B := by
    dsimp [qL]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    exact hc.mp (Finset.mem_filter.mp h).2
  · intro h
    have main : v.1^2+v.2^2 ≤ (B:ℤ) := hc.mpr h
    have coord (z : ℤ) (hz : z^2 ≤ (B:ℤ)) :
        z ∈ Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ) := by
      apply Finset.mem_Icc.mpr
      have hpow : (z.natAbs:ℤ)^2=z^2 := by rw [Int.natCast_natAbs,sq_abs]
      have hs : z.natAbs≤B.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (hpow.symm ▸ hz))
      apply abs_le.mp
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨coord v.1 (by nlinarith only [main,sq_nonneg v.2]),
       coord v.2 (by nlinarith only [main,sq_nonneg v.1])⟩,main⟩

private theorem exp_neg_one_bound : Real.exp (-1) ≤ 10/27 := by
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  nlinarith only [Real.exp_one_gt_d9]

private theorem exp_neg_nat_bound (n : ℕ) : Real.exp (-(n:ℝ)) ≤ (10/27:ℝ)^n := by
  rw [show -(n:ℝ) = (n:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_bound _

theorem upper_mellin_error_60 (j : ℕ) (hj : 0<j) (hj' : j≤3) (w : ℂ) (hw : w.re≤7) :
    ‖mellin (thetaUpper j) w -
      mellin ((Ioi (1:ℝ)).indicator (finiteTheta j (thetaCells 60))) w‖ ≤ 1/10^31 := by
  have h := upper_mellin_finite_error j hj hj' (thetaCells 60) 60 (by norm_num)
    (fun v hv => (thetaCells_mem 60 v).mpr hv) w hw
  refine h.trans ?_
  have hex : 3-Real.pi*60/2 ≤ -(87:ℝ) := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ 138240*Real.exp (-(87:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
    _ ≤ 138240*(10/27:ℝ)^(87:ℕ) :=
      mul_le_mul_of_nonneg_left (exp_neg_nat_bound 87) (by norm_num)
    _ ≤ _ := by norm_num

/-- A single Gaussian Mellin integrand has a uniformly negligible radial tail
once the product of its lattice norm and the lower radial endpoint reaches 64. -/
theorem atom_mellin_radial_tail (n : ℕ) (hn : 0<n) (L : ℝ) (hL : 1≤L)
    (hcut : 64≤(n:ℝ)*L) (w : ℂ) (hw : w.re≤7) :
    let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
    IntegrableOn atom (Ioi L) ∧ ‖∫ x in Ioi L, atom x‖ ≤ (64:ℝ)^6*Real.exp (-192)/2 := by
  let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
  let C : ℝ := 64^6*Real.exp (-192)
  let major := fun x : ℝ => C*Real.exp (2*L)*Real.exp (-2*x)
  have hm : IntegrableOn major (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) L).const_mul _
  have hmeas : AEStronglyMeasurable atom (volume.restrict (Ioi L)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hx0 : 0<x := by linarith only [show L<x from hx,hL]
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).mul (by fun_prop)
  have hnon : (1:ℝ)≤n := by exact_mod_cast hn
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi L), ‖atom x‖ ≤ major x := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x (hx : L<x)
    let y : ℝ := (n:ℝ)*x
    have hx1 : 1≤x := hL.trans hx.le
    have hx0 : 0<x := zero_lt_one.trans_le hx1
    have hyx : x≤y := le_mul_of_one_le_left hx0.le hnon
    have hy64 : 64≤y := by
      exact hcut.trans (mul_le_mul_of_nonneg_left hx.le (by positivity))
    have hy0 : 0<y := by linarith
    have hxexp : x^(w.re-1)≤(y/64)^((6:ℕ):ℝ)*64^6 := by
      refine (Real.rpow_le_rpow_of_exponent_le hx1 (show w.re-1≤6 by linarith)).trans ?_
      rw [Real.rpow_natCast]
      have he : x ^ (6:ℝ) = x^(6:ℕ) := Real.rpow_natCast x 6
      rw [he]
      exact (pow_le_pow_left₀ hx0.le hyx 6).trans_eq (by ring)
    have hyexp : (y/64)^((6:ℕ):ℝ) ≤ Real.exp (6*(y/64-1)) := by
      have hp : 0<y/64 := by positivity
      have hlog := Real.log_le_sub_one_of_pos hp
      rw [Real.rpow_def_of_pos hp]
      apply Real.exp_le_exp.mpr
      norm_num only [Nat.cast_ofNat]
      linarith only [hlog]
    have hdec : 6*(y/64-1)-Real.pi*y ≤ -192 + 2*L + -2*x := by
      have hπ : 0≤(Real.pi-3)*y := mul_nonneg (by linarith [Real.pi_gt_three]) hy0.le
      have hdist : x-L≤y-64 := by
        have hd := mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (sub_nonneg.mpr hx.le)
        dsimp [y]
        nlinarith only [hd,hcut]
      linarith only [hπ,hdist,hy64]
    dsimp [atom,major,C]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [show -Real.pi*(n:ℝ)*x = -Real.pi*y by dsimp [y]; ring]
    calc
      _ ≤ ((y/64)^((6:ℕ):ℝ)*64^6)*Real.exp (-Real.pi*y) :=
        mul_le_mul_of_nonneg_right hxexp (Real.exp_pos _).le
      _ ≤ (Real.exp (6*(y/64-1))*64^6)*Real.exp (-Real.pi*y) := by
        gcongr
      _ = 64^6*Real.exp (6*(y/64-1)-Real.pi*y) := by
        rw [show 6*(y/64-1)-Real.pi*y = 6*(y/64-1)+(-Real.pi*y) by ring,Real.exp_add]
        ring
      _ ≤ 64^6*Real.exp (-192 + 2*L + -2*x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec) (by norm_num)
      _ = _ := by simp_rw [Real.exp_add]; ring
  refine ⟨hm.mono' hmeas hbound, (norm_integral_le_of_norm_le hm hbound).trans_eq ?_⟩
  change (∫ x in Ioi L, (C*Real.exp (2*L))*Real.exp (-2*x)) = _
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  have he : Real.exp (2*L)*Real.exp (-2*L)=1 := by rw [←Real.exp_add,show 2*L + -2*L=0 by ring,Real.exp_zero]
  dsimp [C] at *
  rw [show -Real.exp (-2*L)/(-2) = Real.exp (-2*L)/2 by ring]
  calc
    _ = (64:ℝ)^6*Real.exp (-192)*(Real.exp (2*L)*Real.exp (-2*L))/2 := by ring
    _ = _ := by rw [he,mul_one]
end A263979Hecke
end

/- GaussianQuadratureShells -/
section


namespace A263979Quadrature

open A263979Hecke A263979Known Finset MeasureTheory Complex Set

private def ordinateWindow : Finset ℤ :=
  (Finset.range 15).image fun i : ℕ => (i:ℤ)-7

def shellIndex (v : ℤ×ℤ) : ℕ := v.1.natAbs^2+v.2.natAbs^2

def certificateCells : Finset (ℤ×ℤ) :=
  (ordinateWindow.product ordinateWindow).filter fun v => shellIndex v ≤ 60

private theorem shellIndex_real (v : ℤ×ℤ) : (shellIndex v:ℝ) = qL v := by
  unfold shellIndex qL
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]

private theorem ordinateWindow_eq : ordinateWindow = Finset.Icc (-7:ℤ) 7 := by
  ext z
  simp only [ordinateWindow,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(z+7).toNat,by omega,by omega⟩

theorem certificateCells_eq : certificateCells = thetaCells 60 := by
  have h₁ : 7≤Nat.sqrt 60 := Nat.le_sqrt'.2 (by decide)
  have h₂ : Nat.sqrt 60<8 := Nat.sqrt_lt'.2 (by decide)
  have hs : Nat.sqrt 60=7 := by omega
  rw [certificateCells,ordinateWindow_eq,thetaCells,hs]
  congr 1
  funext v
  apply propext
  have ht : (shellIndex v:ℤ)=v.1^2+v.2^2 := by
    unfold shellIndex
    push_cast
    simp only [sq_abs]
  rw [←ht]
  exact_mod_cast Iff.rfl

private def gaussianPoint (v : ℤ×ℤ) : GaussianInt := ⟨v.1,v.2⟩

def shell (j n : ℕ) : GaussianInt :=
  ∑ v ∈ certificateCells.filter (fun v => shellIndex v = n), (gaussianPoint v)^(4*j)

def qN (j n : ℕ) : ℤ := (shell j n).re

private theorem certificateIndex_mem (v : ℤ×ℤ) (h : v∈certificateCells) :
    shellIndex v∈Finset.range 61 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp h).2)

private theorem shellIndex_z (v : ℤ×ℤ) :
    ((shellIndex v:ℕ):ℂ) = ((qL v:ℝ):ℂ) := by
  rw [← shellIndex_real]; simp

theorem finiteTheta_shells (j : ℕ) (x : ℝ) :
    finiteTheta j (thetaCells 60) x =
      ∑ n ∈ Finset.range 61, ((shell j n : GaussianInt):ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [←certificateCells_eq]
  let F (v : ℤ×ℤ) : ℂ :=
    ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * (Real.exp (-Real.pi*x*qL v):ℂ)
  change ∑ v ∈ certificateCells, F v = _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=shellIndex) certificateIndex_mem F]
  apply Finset.sum_congr rfl
  intro n _
  rw [shell]
  change (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n), F v) =
    GaussianInt.toComplex (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n),
      gaussianPoint v^(4*j)) * _
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have hnv := (Finset.mem_filter.mp hv).2
  have hcast : (gaussianPoint v:ℂ) = (v.1:ℂ)+Complex.I*(v.2:ℂ) := by
    rw [gaussianPoint,GaussianInt.toComplex_def']
    ring
  rw [map_pow]
  change F v = (gaussianPoint v:ℂ)^(4*j)*_
  dsimp only [F]
  rw [hcast,Complex.ofReal_exp,←hnv,shellIndex_z]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem imag_certificate : ∀ m : Fin 3, ∀ n : Fin 61, (shell (m.val+1) n.val).im=0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem zero_certificate : ∀ m : Fin 3, shell (m.val+1) 0 = 0 := by
  decide +kernel

@[simp] theorem zeroWeight (m : Fin 3) : qN (m.val+1) 0 = 0 := by
  simp [qN,zero_certificate m]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weightSum_bound : ∀ m : Fin 3,
    ∑ n ∈ Finset.range 61, |qN (m.val+1) n| ≤ 600000000000 := by
  decide +kernel

theorem finiteTheta_shellWeights (m : Fin 3) (x : ℝ) :
    finiteTheta (m.val+1) (thetaCells 60) x =
      ∑ n ∈ (Finset.range 61).erase 0, (qN (m.val+1) n:ℂ) *
        Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [finiteTheta_shells]
  have hz := Finset.sum_erase_add (Finset.range 61)
    (fun n => (shell (m.val+1) n:ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x))
    (a:=0) (by decide)
  have h0 : ((0:GaussianInt):ℂ)=0 := GaussianInt.toComplex.map_zero
  rw [zero_certificate m,h0,zero_mul,add_zero] at hz
  rw [←hz]
  apply Finset.sum_congr rfl
  intro n hn
  have hi := imag_certificate m ⟨n,Finset.mem_range.mp (Finset.mem_erase.mp hn).2⟩
  rw [GaussianInt.toComplex_def,hi]
  simp [qN]

/-- Finite extraction of the exact integer shell weights before quadrature. -/
theorem finiteMellin_shellWeights (m : Fin 3) (w : ℂ)
    (hAtom : ∀ n ∈ (Finset.range 61).erase 0,
      IntegrableOn (fun x : ℝ => (x:ℂ)^(w-1)* Complex.exp (-(Real.pi:ℂ)*n*x))
        (Ioi (1:ℝ))) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) w =
      ∑ n ∈ (Finset.range 61).erase 0, (qN (m.val+1) n:ℂ) *
        (∫ x in Ioi (1:ℝ), (x:ℂ)^(w-1)*Complex.exp (-(Real.pi:ℂ)*n*x)) := by
  let a (n : ℕ) (x : ℝ) := (x:ℂ)^(w-1) * Complex.exp (-(Real.pi:ℂ)*n*x)
  let I := (Finset.range 61).erase 0
  let f (x : ℝ) := (x:ℂ)^(w-1) * finiteTheta (m.val+1) (thetaCells 60) x
  have hi : (fun x : ℝ => (x:ℂ)^(w-1) •
        ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60)) x)) =
      (Ioi (1:ℝ)).indicator f := by
    funext x
    by_cases hx : x∈Ioi (1:ℝ)
    · simp [Set.indicator_of_mem hx, f, smul_eq_mul]
    · simp [Set.indicator_of_notMem hx]
  unfold mellin
  rw [hi,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [Set.Ioi_inter_Ioi, max_eq_left (by norm_num : (0:ℝ)≤1)]
  have hf : f = fun x => ∑ n ∈ I, (qN (m.val+1) n:ℂ)*a n x := by
    funext x
    dsimp only [f, I]
    rw [finiteTheta_shellWeights,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [a]
    ring
  rw [hf,integral_finset_sum _ (fun n hn => (hAtom n hn).const_mul _)]
  simp_rw [integral_const_mul]
end A263979Quadrature
end

/- GaussianEndpointWeights -/
section


namespace A263979Quadrature

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem weight_table_check : ∀ (m : Fin 3) (n : Fin 61),
    finiteWeight m n = qN (m.val+1) n.val := by decide +kernel

theorem weightTable_eq (m : Fin 3) (n : ℕ) (hn : n<61) :
    weightTable m n = qN (m.val+1) n := by
  simpa [weightTable,hn] using weight_table_check m ⟨n,hn⟩
end A263979Quadrature
end

/- GaussianEndpointMargin -/
section


namespace A263979Quadrature

open A263979Fixed

/-- A signed integer clearance survives the full analytic quadrature budget. -/
theorem positive_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : 0<w.re := by
  have hs : (0:ℝ)<S := by exact_mod_cast S_pos
  have hx : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
    have hh := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
    simpa [center,Complex.mul_re] using hh
  have hu : (S:ℝ)/(10:ℝ)^29 ≤ (guardUnits:ℝ) := by
    have h := ceilDiv_ge S (10^29) (by decide)
    change (S:ℝ) / ((10^29:ℤ):ℝ) ≤ (guardUnits:ℝ) at h
    norm_num only [Int.cast_pow,Int.cast_ofNat,Int.reduceNeg] at h
    exact_mod_cast h
  have hg' : (a.r:ℝ)+(guardUnits:ℝ)<(a.x:ℝ) := by exact_mod_cast hg
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs.le
  apply pos_of_mul_pos_right (a:=(S:ℝ)) _ hs.le
  linarith only [(abs_le.mp hx).1,hu,hg',hw]

theorem negative_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < -a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : w.re<0 := by
  have h := positive_of_guard (a:=neg a) (w:= -w) (neg_valid ha) hg
  simp only [Complex.neg_re] at h
  apply neg_pos.mp (h _)
  rwa [show -w.re - -z.re = -(w.re-z.re) by ring,abs_neg]
end A263979Quadrature
end

/- GaussianQuadratureAtom -/
section


namespace A263979Quadrature

open Finset Complex MeasureTheory Set
open scoped Interval

/-- On the critical line the Mellin integrand has exponent 2j−1/2+it. -/
noncomputable def atomExponent (j : ℕ) (t : ℝ) : ℂ := ⟨2*(j:ℝ)-1/2,t⟩

noncomputable def atomFunction (j : ℕ) (t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^atomExponent j t * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)

noncomputable def atomIntegral (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (1:ℝ), atomFunction j t n x

noncomputable def atomPanel (j : ℕ) (t : ℝ) (n k : ℕ) : ℂ :=
  ((qM k:ℝ):ℂ) * panel (coeff (row (qJ k:ℝ) (qM k:ℝ) (atomExponent j t) n)) 72

noncomputable def atomApprox (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ qK n, atomPanel j t n k

private theorem atom_continuous (j : ℕ) (t : ℝ) (n : ℕ) : ContinuousOn (atomFunction j t n) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul (by fun_prop)

private theorem cutoff_lower (n : ℕ) : (1:ℝ) ≤ (qH (panelStop n):ℝ) := by
  have h : (1:ℚ) ≤ qH (panelStop n) :=
    panelLower_zero ▸ qO.monotone (Nat.zero_le _)
  exact_mod_cast h

private theorem atom_tail (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (qH (panelStop n):ℝ)) ∧
    ‖∫ x in Ioi (qH (panelStop n):ℝ), atomFunction j t n x‖ ≤
      (64:ℝ)^6*Real.exp (-192)/2 := by
  have ht := A263979Hecke.atom_mellin_radial_tail n (by omega) _ (cutoff_lower n)
    (by exact_mod_cast panelStop_threshold n hn) (atomExponent j t + 1) (by
      simp [atomExponent]
      have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
      linarith)
  unfold atomFunction
  simpa only [add_sub_cancel_right] using ht

theorem atom_integrable (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (1:ℝ)) := by
  let L : ℝ := qH (panelStop n)
  have hL : 1 ≤ L := cutoff_lower n
  have hc : ContinuousOn (atomFunction j t n) (Icc 1 L) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  rw [← Ioc_union_Ioi_eq_Ioi hL]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union (atom_tail j t n hj hn).1

theorem atom_approx_error_sharp (j : ℕ) (t : ℝ) (n : ℕ)
    (hj₁ : 1≤j) (hj₃ : j≤3) (ht : |t|≤26) (hn : 1≤n) :
    ‖atomIntegral j t n - atomApprox j t n‖ ≤
      63 * ((96:ℝ)^6*3^21)/(7*8^72) + 64^6*Real.exp (-192)/2 := by
  let f := atomFunction j t n
  let L : ℝ := qH (panelStop n)
  let I : ℕ → ℂ := fun k => ∫ x in (qH k:ℝ)..(qH (k+1):ℝ), f x
  let B : ℝ := (96^6*3^21)/(7*8^72)
  have he (k : ℕ) (hk : k ∈ qK n) : ‖I k - atomPanel j t n k‖ ≤ 2*(qM k:ℝ)*B := by
    have ⟨hcl,hcu,hh,hr⟩ := panel_bounds k (mem_range.mp (mem_filter.mp hk).1)
    have hp := physical_panel (qJ k:ℝ) (qM k:ℝ) (by exact_mod_cast hcl)
      (by exact_mod_cast hcu) (by exact_mod_cast hh.le) (by exact_mod_cast hr) (atomExponent j t)
      (by
        change (0:ℝ)≤2*j-1/2
        have h : 1≤(j:ℝ) := by exact_mod_cast hj₁
        linarith)
      (by
        change 2*(j:ℝ)-1/2≤6
        have h : (j:ℝ)≤3 := by exact_mod_cast hj₃
        linarith)
      ht n 72
    have hl : (qJ k:ℝ)-(qM k:ℝ)=(qH k:ℝ) := by exact_mod_cast (panel_edges k).1
    have hu : (qJ k:ℝ)+(qM k:ℝ)=(qH (k+1):ℝ) := by exact_mod_cast (panel_edges k).2
    rw [hl,hu] at hp
    dsimp only [I,f,atomFunction,atomPanel,B]
    simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
    exact hp.trans_eq (by ring)
  have hc : ContinuousOn f (Icc 1 64) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  have hsum : ∑ k ∈ qK n, I k = ∫ x in (1:ℝ)..L, f x :=
    integral_activePanels_of_continuousOn n f hc
  have htail := atom_tail j t n hj₃ hn
  have hsplit : ∑ k ∈ qK n, I k + (∫ x in Ioi L, f x) = atomIntegral j t n := by
    rw [hsum]
    exact intervalIntegral.integral_interval_add_Ioi (atom_integrable j t n hj₃ hn) htail.1
  have hw : (∑ k ∈ qK n, 2*(qM k:ℝ)) ≤ 63 := by exact_mod_cast sum_active_widths_le n
  have hhead : ‖∑ k ∈ qK n, (I k-atomPanel j t n k)‖ ≤ 63 * B := by
    calc
      _ ≤ ∑ k ∈ qK n, ‖I k-atomPanel j t n k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ qK n, (2*(qM k:ℝ))*B := sum_le_sum he
      _ = (∑ k ∈ qK n, 2*(qM k:ℝ))*B := (sum_mul ..).symm
      _ ≤ 63*B := mul_le_mul_of_nonneg_right hw (by dsimp [B]; positivity)
  rw [←hsplit,atomApprox]
  rw [show (∑ k ∈ qK n, I k) + (∫ x in Ioi L, f x) -
      (∑ k ∈ qK n, atomPanel j t n k) =
      (∑ k ∈ qK n, (I k-atomPanel j t n k)) + ∫ x in Ioi L, f x by rw [sum_sub_distrib]; abel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 63*B+64^6*Real.exp (-192)/2 := add_le_add hhead htail.2
    _ = _ := by dsimp [B]; ring
end A263979Quadrature
end

/- GaussianEndpointSemantic -/
section


namespace A263979Quadrature

open A263979Fixed A263979Hecke A263979Known Complex MeasureTheory Finset Set

private noncomputable def targetW (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  atomExponent (m.val+1) (heightQ m i upper:ℝ) + 1

noncomputable def endpointValue (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  mellin (thetaUpper (m.val+1)) (targetW m i upper)

noncomputable def endpointApprox (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  ∑ n ∈ Finset.range 61, (qN (m.val+1) n:ℂ) *
    atomApprox (m.val+1) (heightQ m i upper:ℝ) n

private theorem sample_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ)
    (hk : k<48) :
    Valid (sampleBall m (endpointMilli m i upper) n k)
      (atomPanel (m.val+1) (heightQ m i upper:ℝ) n k) := by
  have hc : 0<qJ k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  let a : ℚ := ((2*(m.val+1):ℕ):ℚ)-1/2
  have hp := panelBall_valid (endpointV0 m i upper n k)
    (qJ k) (qM k) a (heightQ m i upper) hc n 72
    (endpointV0_valid m i upper n k hk)
  have he : exponent a (heightQ m i upper) = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    apply Complex.ext <;> simp [a,exponent,atomExponent,Complex.mul_re,Complex.mul_im]
  rw [he] at hp
  simpa only [sampleBall,endpointMilli_cast,endpointV0,atomPanel,
    Complex.ofReal_ratCast] using hp

/-- Every arithmetic endpoint output encloses the exact finite panel sum. -/
theorem endpointSum_valid (m : Fin 3) (i : Fin 10) (upper : Bool) :
    Valid (endpointSum m (endpointMilli m i upper)) (endpointApprox m i upper) := by
  unfold endpointSum endpointApprox
  refine sumBallRange_valid _ _ 61 ?_
  intro n hn
  have hw := weightTable_eq m n hn
  by_cases he : weightTable m n=0
  · have hz : qN (m.val+1) n=0 := hw ▸ he
    simpa only [he,if_true,hz,Int.cast_zero,zero_mul] using zeroBall_valid
  · rw [if_neg he,←hw]
    apply scale_valid
    unfold atomApprox qK
    rw [Finset.sum_filter]
    apply sumBallRange_valid
    intro k hk
    by_cases h : (n:ℚ)*qH k<64
    · simpa only [h,if_true] using sample_valid m i upper n k hk
    · simpa only [h,if_false] using zeroBall_valid

private theorem weight_norm (z : ℤ) : ‖(z:ℂ)‖ = (|z|:ℤ) := by
  rw [show (z:ℂ) = ((z:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs,Int.cast_abs]

private theorem coeff_sum_bound (m : Fin 3) :
    (∑ n ∈ (Finset.range 61).erase 0, ‖(qN (m.val+1) n:ℂ)‖) ≤ 600000000000 := by
  have h := weightSum_bound m
  have hr : (∑ n ∈ Finset.range 61, ((|qN (m.val+1) n|:ℤ):ℝ)) ≤
      600000000000 := by exact_mod_cast h
  simp_rw [weight_norm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
    (fun n _ _ => by positivity)).trans hr

private theorem targetW_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    (targetW m i upper).re≤7 := by
  unfold targetW atomExponent
  simp only [Complex.add_re, Complex.one_re]
  have hh : m.val≤2 := by omega
  have h : (m.val:ℝ)≤2 := by exact_mod_cast hh
  push_cast
  linarith only [h]

private theorem height_abs_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(heightQ m i upper:ℝ)|≤26 := by
  have h : ∀ (m : Fin 3) (i : Fin 10) (b : Bool), |heightQ m i b|≤26 := by decide +kernel
  exact_mod_cast h m i upper

private theorem finite_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper) =
      ∑ n ∈ (Finset.range 61).erase 0, (qN (m.val+1) n:ℂ) *
        atomIntegral (m.val+1) (heightQ m i upper:ℝ) n := by
  have he : (targetW m i upper)-1 = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    simp [targetW]
  have hsame (n : ℕ) (x : ℝ) :
      (x:ℂ)^(targetW m i upper-1)*Complex.exp (-(Real.pi:ℂ)*n*x) =
        atomFunction (m.val+1) (heightQ m i upper:ℝ) n x := by
    rw [he,atomFunction,Complex.ofReal_exp]
    push_cast
    ring
  rw [finiteMellin_shellWeights m _ (fun n hn => by
    simp_rw [hsame]
    exact atom_integrable _ _ _ (by omega) (by
      have := (Finset.mem_erase.mp hn).1
      omega))]
  simp_rw [hsame,atomIntegral]

private theorem approx_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    endpointApprox m i upper =
      ∑ n ∈ (Finset.range 61).erase 0, (qN (m.val+1) n:ℂ) *
        atomApprox (m.val+1) (heightQ m i upper:ℝ) n := by
  unfold endpointApprox
  have h := Finset.sum_erase_add (Finset.range 61) (fun n =>
    (qN (m.val+1) n:ℂ) * atomApprox (m.val+1) (heightQ m i upper:ℝ) n)
    (a:=0) (by decide)
  simpa only [zeroWeight,Int.cast_zero,zero_mul,add_zero] using h.symm

private theorem exp192_bound : Real.exp (-(192:ℝ)) ≤ (1/2:ℝ)^(192:ℕ) := by
  have hv : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_two]
  rw [show -(192:ℝ) = ((192:ℕ):ℝ)*(-1) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hv _

/-- A single rational clearance covers lattice truncation, the quadrature
errors of all retained panels, and the radial cutoffs. -/
theorem endpoint_error (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(endpointValue m i upper).re-(endpointApprox m i upper).re|≤1/(10:ℝ)^29 := by
  let M := mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper)
  let B : ℝ := 63*(96^6*3^21)/(7*8^72)+64^6*(1/2:ℝ)^192/2
  have h₁ : ‖endpointValue m i upper-M‖ ≤ 1/(10:ℝ)^31 := by
    exact upper_mellin_error_60 _ (by omega) (by omega) _ (targetW_le m i upper)
  have h₂ : ‖M-endpointApprox m i upper‖ ≤ 600000000000*B := by
    dsimp only [M]
    rw [finite_split,approx_split,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0,
          ‖(qN (m.val+1) n:ℂ)*atomIntegral (m.val+1) (heightQ m i upper:ℝ) n -
            (qN (m.val+1) n:ℂ)*atomApprox (m.val+1) (heightQ m i upper:ℝ) n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0, ‖(qN (m.val+1) n:ℂ)‖*B := by
        apply Finset.sum_le_sum
        intro n hn
        rw [←mul_sub,norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (atom_approx_error_sharp _ _ _ (by omega) (by omega) (height_abs_le m i upper)
          (Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1)).trans
        dsimp [B]
        gcongr
        exact exp192_bound
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (coeff_sum_bound m) (by dsimp [B]; positivity)
  rw [←Complex.sub_re]
  calc
    _ ≤ ‖endpointValue m i upper-endpointApprox m i upper‖ := Complex.abs_re_le_norm _
    _ ≤ ‖endpointValue m i upper-M‖+‖M-endpointApprox m i upper‖ := by
      rw [show endpointValue m i upper-endpointApprox m i upper =
        (endpointValue m i upper-M)+(M-endpointApprox m i upper) by ring]
      exact norm_add_le _ _
    _ ≤ 1/(10:ℝ)^31+600000000000*B := add_le_add h₁ h₂
    _ ≤ _ := by norm_num [B]

private theorem targetW_describe (m : Fin 3) (i : Fin 10) (upper : Bool) :
    targetW m i upper = (1/2:ℂ)+((heightQ m i upper:ℝ):ℂ)*I+(2*(m.val+1):ℕ) := by
  apply Complex.ext <;> simp [targetW,atomExponent,Complex.mul_re,Complex.mul_im] <;> ring

/-- Opposite certified integer signs imply a genuine critical-line sign change. -/
theorem sign_at (m : Fin 3) (i : Fin 10) (h : ∀ b : Bool, endpointGuard m i b) :
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((left m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((right m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re < 0 := by
  have hv₀ := endpointSum_valid m i false
  have hv₁ := endpointSum_valid m i true
  have he₀ := endpoint_error m i false
  have he₁ := endpoint_error m i true
  have h₀ := h false
  have h₁ := h true
  unfold endpointGuard at h₀ h₁
  have heq : positiveEndpoint i true = !positiveEndpoint i false := by
    unfold positiveEndpoint
    cases (i.val%2==0) <;> decide
  rw [heq] at h₁
  have hs : (endpointValue m i false).re * (endpointValue m i true).re < 0 := by
    cases hp : positiveEndpoint i false
    · simp only [hp,Bool.not_false,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_neg_of_pos (negative_of_guard hv₀ h₀ he₀) (positive_of_guard hv₁ h₁ he₁)
    · simp only [hp,Bool.not_true,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_pos_of_neg (positive_of_guard hv₀ h₀ he₀) (negative_of_guard hv₁ h₁ he₁)
  simpa only [endpointValue,targetW_describe,heightQ_left,heightQ_right] using hs
end A263979Quadrature
end

/-! The finite endpoint evaluator. The independent analytic development verifies this
integer program via GaussianEndpointRuntimeBridge. No transcendental functions appear. -/

namespace A263979EndpointRuntime

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩

def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩

def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩

def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩

def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

def one : Ball := ⟨S,0,0⟩

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def oneBall : Ball := ⟨S,0,0⟩

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

def qH (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def qM (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def qJ (k : ℕ) : ℚ := qH k + qM k

def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

def iBall : Ball := ⟨0,S,0⟩

def ratioBall (c h : ℚ) : Ball := rat (h/c)

def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))

def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def zeroBall : Ball := ⟨0,0,0⟩

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (qJ k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (qJ k) (qM k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*qH k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  upperMillis m i - (if upper then 0 else 1)

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x

def qB (m : Fin 3) (milli n : ℕ) : Ball :=
  let w := weightTable m n
  if w=0 then zeroBall else scale (sumBallRange (fun k =>
    if (n:ℚ)*qH k<64 then sampleBall m milli n k else zeroBall) 48) w

def valueAt (table : Fin 61 → Ball) (n : ℕ) : Ball :=
  if h : n<61 then table ⟨n,h⟩ else zeroBall

instance (m : Fin 3) (i : Fin 10) (b : Bool) : Decidable (endpointGuard m i b) := by
  unfold endpointGuard; infer_instance

theorem sumBallRange_congr (N : ℕ) (f g : ℕ → Ball) (he : ∀ n<N, f n=g n) :
    sumBallRange f N = sumBallRange g N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,sumBallRange,ih (fun n hn => he n (by omega)),he k (by omega)]

theorem endpointSum_eq_table (m : Fin 3) (milli : ℕ) (table : Fin 61 → Ball)
    (ht : ∀ n : Fin 61, qB m milli n.val = table n) :
    endpointSum m milli = sumBallRange (valueAt table) 61 := by
  apply sumBallRange_congr
  intro n hn
  exact (ht ⟨n,hn⟩).trans (by simp [valueAt,hn])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def qI (a : Ball) : A263979Fixed.Ball := ⟨a.x,a.y,a.r⟩
def realState (s : RowState) : A263979Fixed.RowState :=
  ⟨qI s.prev,qI s.cur,qI s.total,qI s.linear⟩

@[simp] theorem ball_add (a b : Ball) :
    qI (add a b) = A263979Fixed.add (qI a) (qI b) := rfl
@[simp] theorem ball_neg (a : Ball) : qI (neg a) = A263979Fixed.neg (qI a) := rfl
@[simp] theorem ball_scale (a : Ball) (n : ℤ) :
    qI (scale a n)=A263979Fixed.scale (qI a) n := rfl
@[simp] theorem ball_mul (a b : Ball) :
    qI (mul a b)=A263979Fixed.mul (qI a) (qI b) := rfl
@[simp] theorem ball_div (a : Ball) (n : ℤ) :
    qI (divide a n)=A263979Fixed.divide (qI a) n := rfl
@[simp] theorem ball_rat (q : ℚ) : qI (rat q)=A263979Fixed.rat q := rfl
@[simp] theorem ball_inflate (a : Ball) (n : ℤ) :
    qI (inflate a n)=A263979Fixed.inflate (qI a) n := rfl
@[simp] theorem ball_pi : qI piLiteral = A263979Quadrature.piLiteral := rfl
@[simp] theorem ball_log (i : Fin 9) : qI (logLiteral i) = A263979Quadrature.logLiteral i := by
  fin_cases i <;> rfl

@[simp] theorem ball_powLoop (acc a : Ball) (n : ℕ) :
    qI (powLoop acc a n) = A263979Fixed.powLoop (qI acc) (qI a) n := by
  induction n using Nat.strong_induction_on generalizing acc a with
  | h n ih =>
    rw [powLoop,A263979Fixed.powLoop]
    split_ifs with hn hp
    · rfl
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (mul acc a) (mul a a)
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) acc (mul a a)
@[simp] theorem ball_pow (a : Ball) (n : ℕ) :
    qI (powNat a n) = A263979Fixed.powNat (qI a) n := ball_powLoop one a n

private theorem partial_compat (a : Ball) (k : ℕ) :
    qI (expPartial a k).1 = (A263979Fixed.expPartial (qI a) k).1 ∧
    qI (expPartial a k).2 = (A263979Fixed.expPartial (qI a) k).2 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [expPartial,A263979Fixed.expPartial,ball_add,ball_div,ball_mul,ih.1,ih.2,and_self]

@[simp] theorem ball_expSmall (a : Ball) :
    qI (expSmallBall a) = A263979Fixed.expSmallBall (qI a) := by
  simp only [expSmallBall,A263979Fixed.expSmallBall,ball_inflate,(partial_compat a 65).2]

@[simp] theorem ball_squareLoop (a : Ball) (n : ℕ) :
    qI (squareLoop a n) = A263979Fixed.squareLoop (qI a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squareLoop,A263979Fixed.squareLoop,ball_mul,ih]

@[simp] theorem ball_phase (t : ℚ) (b : Ball) :
    qI (phaseBall t b) = A263979Fixed.phaseBall t (qI b) := by
  simp only [phaseBall,A263979Fixed.phaseBall,ball_squareLoop,ball_expSmall]
  rfl

@[simp] theorem ball_logPanel (k : ℕ) :
    qI (panelLogBall k) = A263979Quadrature.panelLogBall k := by
  simp only [panelLogBall,A263979Quadrature.panelLogBall,ball_add,ball_scale,ball_log]
  rfl

@[simp] theorem ball_v0 (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) :
    qI (v0Ball j n c t m logC) = A263979Fixed.v0Ball j n c t m (qI logC) := by
  simp only [v0Ball,A263979Fixed.v0Ball,ball_mul,ball_phase,ball_rat,ball_pow]
  rfl

private theorem step_compat (de p : Ball) (k : ℕ) (st : RowState) :
    realState (rowStep de p k st) = A263979Fixed.rowStep (qI de) (qI p) k (realState st) := by
  by_cases hk : (k+1)%2=0 <;> simp [realState,rowStep,A263979Fixed.rowStep,hk]

private theorem run_compat (v l de p : Ball) (k : ℕ) :
    realState (rowRun v l de p k) =
      A263979Fixed.rowRun (qI v) (qI l) (qI de) (qI p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rowRun,A263979Fixed.rowRun,step_compat,ih]

@[simp] theorem ball_panel (v : Ball) (c h α t : ℚ) (n d : ℕ) :
    qI (panelBall v c h α t n d) = A263979Quadrature.panelBall (qI v) c h α t n d := by
  simp only [panelBall,A263979Quadrature.panelBall,ball_mul,ball_rat]
  congr 1
  exact congrArg A263979Fixed.RowState.total
    (run_compat v (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d)

@[simp] theorem ball_sample (m : Fin 3) (t n k : ℕ) :
    qI (sampleBall m t n k) = A263979Quadrature.sampleBall m t n k := by
  simp only [sampleBall,A263979Quadrature.sampleBall,ball_panel,ball_v0,ball_logPanel]
  rfl

theorem ball_sum (f : ℕ → Ball) (N : ℕ) :
    qI (sumBallRange f N) = A263979Quadrature.sumBallRange (fun i => qI (f i)) N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,A263979Quadrature.sumBallRange,ball_add,ih]

theorem endpointSum_agrees (m : Fin 3) (milli : ℕ) :
    qI (endpointSum m milli) = A263979Quadrature.endpointSum m milli := by
  unfold endpointSum A263979Quadrature.endpointSum
  rw [ball_sum]
  congr 1
  funext n
  dsimp only
  change qI (if weightTable m n=0 then _ else _) = (if weightTable m n=0 then _ else _)
  split_ifs with hw
  · rfl
  · rw [ball_scale,ball_sum]
    congr 2
    funext k
    change qI (if (n:ℚ)*qH k<64 then _ else _) = (if (n:ℚ)*qH k<64 then _ else _)
    split_ifs with hk
    · apply ball_sample
    · rfl

theorem endpointGuard_agrees (m : Fin 3) (i : Fin 10) (b : Bool) :
    endpointGuard m i b ↔ A263979Quadrature.endpointGuard m i b := by
  unfold endpointGuard A263979Quadrature.endpointGuard
  rw [← endpointSum_agrees]
  rfl

end A263979EndpointRuntime
namespace A263979EndpointRuntime

private theorem add_assocB (a b c : Ball) : add (add a b) c = add a (add b c) := by
  simp [add,add_assoc]

private theorem add_zeroB (a : Ball) : add a zeroBall = a := by cases a; simp [add,zeroBall]
private theorem add_zeroL (a : Ball) : add zeroBall a = a := by cases a; simp [add,zeroBall]

private theorem sum_add (f : ℕ → Ball) (a b : ℕ) :
    sumBallRange f (a+b) = add (sumBallRange f a) (sumBallRange (fun k => f (a+k)) b) := by
  induction b with
  | zero => simp [sumBallRange,add_zeroB]
  | succ k ih =>
    rw [Nat.add_succ,sumBallRange,ih,sumBallRange,add_assocB]
  
private theorem sum_blocks (f : ℕ → Ball) (N : ℕ) :
    sumBallRange f (4*N) = sumBallRange (fun b => sumBallRange (fun k => f (4*b+k)) 4) N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,sum_add,ih]; rfl

def numericalCell (m : Fin 3) (milli n k : ℕ) : Ball :=
  if (n:ℚ)*qH k<64 then sampleBall m milli n k else zeroBall

def qA (m : Fin 3) (milli n block : ℕ) : Ball :=
  sumBallRange (fun k => numericalCell m milli n (4*block+k)) 4

def blockAt (v : Fin 12 → Ball) (k : ℕ) : Ball := if hk : k<12 then v ⟨k,hk⟩ else zeroBall

theorem qC (m : Fin 3) (milli n : ℕ) (v : Fin 12 → Ball) (w : Ball)
    (ht : ∀ b : Fin 12, qA m milli n b.val = v b)
    (hw : scale (sumBallRange (blockAt v) 12) (weightTable m n) = w)
    (hn : weightTable m n ≠ 0) :
    qB m milli n = w := by
  unfold qB
  simp only [hn,if_false]
  change scale (sumBallRange (numericalCell m milli n) (4*12)) _ = _
  rw [sum_blocks]
  refine Eq.trans (congrArg (fun s => scale s (weightTable m n)) ?_) hw
  apply sumBallRange_congr
  intro k hk
  exact (ht ⟨k,hk⟩).trans (by simp [blockAt,hk])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def qG : Fin 61 → Ball := ![⟨0,0,0⟩,⟨3307594483777038218899931586688021420231868965778460009831872780,41307512322260220720763243882777112145050355853536282815144541988,10876964⟩,⟨-3331109522278320535200229897737417310074015379668724153323544752,-5311249638064877168320376682423670383192731215543784170468379200,7836480⟩,⟨0,0,0⟩,⟨24368033293734098513330967082515643676759006688343932665975424,15673734425462422879861012005552965481423022973528475179088384,5643712⟩,⟨-803835750902420412161465878766116277827121443274468419990552,-404336822742557156135797516299351330382628067895906880969760,11050368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-203054155312152024872759953787959160086911287271215860992,-62309482215749213384057691968814765320196651402861936640,4271872⟩,⟨9983040111715424509217335905611691934462455516183922968,2713839138177727076479582621939008290598824256140873304,8955036⟩,⟨270478866538895581555056338369189556954060893707025856,66010325828192796234186975255282935471189653006330400,8104768⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-72201783391372105935969546228378388798084068487504,-13491238929312663221781112508220866304148038207832,111812400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5115014256025217952103482554584643193721662464,774519722918112979640743042100037718596456448,3640320⟩,⟨261875826136276082988947063969303382377948048,37297006051628636636350828141700301651271472,6269984⟩,⟨-10760460152914968773227336808675066400848784,-1446579913475287238999338233280303967270448,7332768⟩,⟨0,0,0⟩,⟨-12511935570841606678982962949073009199360,-1512419940153444020104942300544785081216,6845440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2890057554212192955933537147319224,-279018866125328475926295903496824,45408792⟩,⟨266476191113641801119863808952256,24731173747418810012038335622208,93627296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1660278707544605992491176808,138059655138589599695441096,12759528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1515817244970101974061056,-114171648307506155724800,3432448⟩,⟨0,0,0⟩,⟨-3350262899826885635488,-237429959458566153664,5816608⟩,⟨0,0,0⟩,⟨5944109696242631424,397748265190865856,6920640⟩,⟨416878288581614176,27138157415995080,11527784⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12891935365120,776055863296,6383104⟩,⟨-1842666016688,-108206925008,27548584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1814400,-113400,15286320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,53206160⟩,⟨0,0,42646032⟩,⟨0,0,0⟩,⟨0,0,87766784⟩,⟨0,0,69426504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,12305248⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell0 : qB 0 7535 0 = qG 0 := by decide +kernel

private def fast00Blocks1 : Fin 12 → Ball := ![⟨3248402813135290093527876642755750232661098994218003850802776352,15565858943177648316649351833231212739208804238164595359288724458,1029⟩,⟨-4635343962505350762437237090498517807456215664858728738099436515,-5128883667907929688572318605093841789243114519911552847641751077,581⟩,⟨2402008636297529586321032327231065484596813210520684249400272331,-192394245079373169170829232392935579524030670310060785441879116,361⟩,⟨-188483783995171202982319612805365202688653352003346707382132956,96780405511101870235607397446136465781848942628106612133811887,168⟩,⟨302447890846642772151723930368574771180159953524052932460754,-14533523204484994664938521599513706371362050226551402407855936,348⟩,⟨12615325045493899569032444866442889704591412765139461529700,50206441904335430668677497735876560655609219698263248391864,406⟩,⟨-145204892738299725119608424487289013688236294481257339644,-38373883017993037544839160636894519122781519633853827723,1357⟩,⟨962444935336652777837774151809712810669999768382521,71524070013496611547551100674143397652539970608646,1789⟩,⟨-3011701659609248186555179869469132934176974946,4206293469934958815679465700590637173664720582,14538⟩,⟨53672529975366112589522900392830206,-101861700037705245479386860548945428,22572⟩,⟨1057034506947670615600392,1871938092452285374137340,1089260⟩,⟨0,0,1586832⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block0 : qA 0 7535 1 0 = fast00Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block1 : qA 0 7535 1 1 = fast00Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block2 : qA 0 7535 1 2 = fast00Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block3 : qA 0 7535 1 3 = fast00Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block4 : qA 0 7535 1 4 = fast00Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block5 : qA 0 7535 1 5 = fast00Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block6 : qA 0 7535 1 6 = fast00Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block7 : qA 0 7535 1 7 = fast00Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block8 : qA 0 7535 1 8 = fast00Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block9 : qA 0 7535 1 9 = fast00Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block10 : qA 0 7535 1 10 = fast00Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1Block11 : qA 0 7535 1 11 = fast00Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell1 : qB 0 7535 1 = qG 1 := by
  apply qC 0 7535 1 fast00Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell1Block0
  · exact fast00Shell1Block1
  · exact fast00Shell1Block2
  · exact fast00Shell1Block3
  · exact fast00Shell1Block4
  · exact fast00Shell1Block5
  · exact fast00Shell1Block6
  · exact fast00Shell1Block7
  · exact fast00Shell1Block8
  · exact fast00Shell1Block9
  · exact fast00Shell1Block10
  · exact fast00Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast00Blocks2 : Fin 12 → Ball := ![⟨237140285374286126812926252018772836752609968063765281535534148,353868114383330674965865138113053139915189300895443552628680577,94⟩,⟨-31207051154438314104032841435437150263639600716695679112998264,-20712633813575232526834430958833167043273354721943326125858306,73⟩,⟨2267771774493104844680201212524070783910579100152425986242925,-1208634678883289474588303746573237491094189038443022549062341,143⟩,⟨-6654229216608439615313822830149568089609759862027293305289,6282198828205929676404126832430394474111227186600344575538,154⟩,⟨-6622801370836698499164887227861519254466955083741066986,-25710800160813947447144197557226440486114334318397814831,392⟩,⟨72096081658369417841381575026499708801532155627772,154625041072223792684222004473567414947088727686176,481⟩,⟨-908903799637742100115466017680993432124984170,-101220041530966914231801955889606020356746198,3045⟩,⟨20346920576990826683446458612210669,-519517372306012035046431896233095,4138⟩,⟨-197429702364216434539258,324719233282388279046180,192550⟩,⟨0,0,288710⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block0 : qA 0 7535 2 0 = fast00Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block1 : qA 0 7535 2 1 = fast00Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block2 : qA 0 7535 2 2 = fast00Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block3 : qA 0 7535 2 3 = fast00Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block4 : qA 0 7535 2 4 = fast00Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block5 : qA 0 7535 2 5 = fast00Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block6 : qA 0 7535 2 6 = fast00Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block7 : qA 0 7535 2 7 = fast00Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block8 : qA 0 7535 2 8 = fast00Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block9 : qA 0 7535 2 9 = fast00Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block10 : qA 0 7535 2 10 = fast00Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2Block11 : qA 0 7535 2 11 = fast00Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell2 : qB 0 7535 2 = qG 2 := by
  apply qC 0 7535 2 fast00Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell2Block0
  · exact fast00Shell2Block1
  · exact fast00Shell2Block2
  · exact fast00Shell2Block3
  · exact fast00Shell2Block4
  · exact fast00Shell2Block5
  · exact fast00Shell2Block6
  · exact fast00Shell2Block7
  · exact fast00Shell2Block8
  · exact fast00Shell2Block9
  · exact fast00Shell2Block10
  · exact fast00Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell3 : qB 0 7535 3 = qG 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast00Blocks4 : Fin 12 → Ball := ![⟨382290828885316736068754211096710149452069431577949053110632,245389086261020706953148870179171335607543829332348534720919,71⟩,⟨-1543702261592279514271653315637956175262893227580807782883,-483743703642277705120488030830643882686785816270403393307,72⟩,⟨3393608493186506785907329561748668876731802951502262855,-3242184003231772067212217355979649956032018667903337915,154⟩,⟨-17622290899129079657806420409040678770717302774355,24475308953619642731526616023580378095316489589847,170⟩,⟨-62891343026626047743625181054232289049389164,-148931752503169181235812572163868206156560267,695⟩,⟨1837527154605034924257006898316110,3093434993363730509498897073494329,926⟩,⟨-67136981901946345837329,-2405001262035209840350,36769⟩,⟨0,0,49326⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block0 : qA 0 7535 4 0 = fast00Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block1 : qA 0 7535 4 1 = fast00Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block2 : qA 0 7535 4 2 = fast00Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block3 : qA 0 7535 4 3 = fast00Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block4 : qA 0 7535 4 4 = fast00Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block5 : qA 0 7535 4 5 = fast00Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block6 : qA 0 7535 4 6 = fast00Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block7 : qA 0 7535 4 7 = fast00Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block8 : qA 0 7535 4 8 = fast00Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block9 : qA 0 7535 4 9 = fast00Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block10 : qA 0 7535 4 10 = fast00Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4Block11 : qA 0 7535 4 11 = fast00Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell4 : qB 0 7535 4 = qG 4 := by
  apply qC 0 7535 4 fast00Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell4Block0
  · exact fast00Shell4Block1
  · exact fast00Shell4Block2
  · exact fast00Shell4Block3
  · exact fast00Shell4Block4
  · exact fast00Shell4Block5
  · exact fast00Shell4Block6
  · exact fast00Shell4Block7
  · exact fast00Shell4Block8
  · exact fast00Shell4Block9
  · exact fast00Shell4Block10
  · exact fast00Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast00Blocks5 : Fin 12 → Ball := ![⟨14365613612293169230642027889890251061261039551619430336578,7222977246743022847982269662754683986150662605433668510403,72⟩,⟨-11408566625288362028372137708981870175832382486157325417,-2671695310563002364633131070604360629667925003274834004,72⟩,⟨4791876413626412025298277794435375032422188568094646,-5145316989988996038727243142815726359751412925111592,162⟩,⟨-1072849097765624833498300835184310915719245470,1622217641145753143881062053436382229143264293,181⟩,⟨-187453304802070237405402193272938203305,-409216480810702858409815918035752934174,1087⟩,⟨9872978944114848788852683,15886251531533515300728527,1499⟩,⟨-652179295598,-13536748993,152735⟩,⟨0,0,41520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block0 : qA 0 7535 5 0 = fast00Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block1 : qA 0 7535 5 1 = fast00Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block2 : qA 0 7535 5 2 = fast00Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block3 : qA 0 7535 5 3 = fast00Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block4 : qA 0 7535 5 4 = fast00Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block5 : qA 0 7535 5 5 = fast00Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block6 : qA 0 7535 5 6 = fast00Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block7 : qA 0 7535 5 7 = fast00Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block8 : qA 0 7535 5 8 = fast00Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block9 : qA 0 7535 5 9 = fast00Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block10 : qA 0 7535 5 10 = fast00Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5Block11 : qA 0 7535 5 11 = fast00Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell5 : qB 0 7535 5 = qG 5 := by
  apply qC 0 7535 5 fast00Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell5Block0
  · exact fast00Shell5Block1
  · exact fast00Shell5Block2
  · exact fast00Shell5Block3
  · exact fast00Shell5Block4
  · exact fast00Shell5Block5
  · exact fast00Shell5Block6
  · exact fast00Shell5Block7
  · exact fast00Shell5Block8
  · exact fast00Shell5Block9
  · exact fast00Shell5Block10
  · exact fast00Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell6 : qB 0 7535 6 = qG 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell7 : qB 0 7535 7 = qG 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast00Blocks8 : Fin 12 → Ball := ![⟨793185591305366465155013000194509320381364646025554736,243397019015318720959450684052515737266596454282737979,72⟩,⟨-5297134811805109693003627262322989904234875810759,-604087484523653278327738490003209350868041100618,76⟩,⟨17539187114216993724637768918979206249014416,-22563832525247602073465534812707907959825198,217⟩,⟨-318420807663869436948919820125906,550605012633040711317277636265233,258⟩,⟨-5427783993481675445530,-10562923836786375647956,6659⟩,⟨0,0,9405⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block0 : qA 0 7535 8 0 = fast00Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block1 : qA 0 7535 8 1 = fast00Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block2 : qA 0 7535 8 2 = fast00Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block3 : qA 0 7535 8 3 = fast00Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block4 : qA 0 7535 8 4 = fast00Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block5 : qA 0 7535 8 5 = fast00Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block6 : qA 0 7535 8 6 = fast00Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block7 : qA 0 7535 8 7 = fast00Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block8 : qA 0 7535 8 8 = fast00Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block9 : qA 0 7535 8 9 = fast00Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block10 : qA 0 7535 8 10 = fast00Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8Block11 : qA 0 7535 8 11 = fast00Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell8 : qB 0 7535 8 = qG 8 := by
  apply qC 0 7535 8 fast00Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell8Block0
  · exact fast00Shell8Block1
  · exact fast00Shell8Block2
  · exact fast00Shell8Block3
  · exact fast00Shell8Block4
  · exact fast00Shell8Block5
  · exact fast00Shell8Block6
  · exact fast00Shell8Block7
  · exact fast00Shell8Block8
  · exact fast00Shell8Block9
  · exact fast00Shell8Block10
  · exact fast00Shell8Block11

private def fast00Blocks9 : Fin 12 → Ball := ![⟨30811894571820065641119576622208559993411315233733642,8376050611929390637344369368601105454679114836081987,74⟩,⟨-42375195978115859067239626295757549996983054477,-3889120733028676209299713425285861343280533514,77⟩,⟨28457256274500353796226883494871863555289,-37895026941092912855873830656573543400040,252⟩,⟨-22373379441921836209565395722,39701804639035760004216607824,306⟩,⟨-17080303029752550,-32566806376469611,13286⟩,⟨0,0,13644⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block0 : qA 0 7535 9 0 = fast00Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block1 : qA 0 7535 9 1 = fast00Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block2 : qA 0 7535 9 2 = fast00Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block3 : qA 0 7535 9 3 = fast00Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block4 : qA 0 7535 9 4 = fast00Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block5 : qA 0 7535 9 5 = fast00Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block6 : qA 0 7535 9 6 = fast00Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block7 : qA 0 7535 9 7 = fast00Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block8 : qA 0 7535 9 8 = fast00Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block9 : qA 0 7535 9 9 = fast00Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block10 : qA 0 7535 9 10 = fast00Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9Block11 : qA 0 7535 9 11 = fast00Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell9 : qB 0 7535 9 = qG 9 := by
  apply qC 0 7535 9 fast00Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell9Block0
  · exact fast00Shell9Block1
  · exact fast00Shell9Block2
  · exact fast00Shell9Block3
  · exact fast00Shell9Block4
  · exact fast00Shell9Block5
  · exact fast00Shell9Block6
  · exact fast00Shell9Block7
  · exact fast00Shell9Block8
  · exact fast00Shell9Block9
  · exact fast00Shell9Block10
  · exact fast00Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zu : Fin 12 → Ball := ![⟨1207495282780122843627672505393416284106626487764853,294688979952730437074769075919991619025833656474554,76⟩,⟨-342874385924251084343781620459927127962373549,-25362519767842291387771456104889803260079979,78⟩,⟨46926851341921991062842455618479061625,-64257472714408653808192222674260352868,298⟩,⟨-1597548144518719487087518,2894928640011699433268816,372⟩,⟨-54241887617,-101761246548,27050⟩,⟨0,0,8308⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block0 : qA 0 7535 10 0 = zu 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block1 : qA 0 7535 10 1 = zu 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block2 : qA 0 7535 10 2 = zu 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block3 : qA 0 7535 10 3 = zu 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block4 : qA 0 7535 10 4 = zu 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block5 : qA 0 7535 10 5 = zu 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block6 : qA 0 7535 10 6 = zu 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block7 : qA 0 7535 10 7 = zu 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block8 : qA 0 7535 10 8 = zu 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block9 : qA 0 7535 10 9 = zu 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block10 : qA 0 7535 10 10 = zu 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10Block11 : qA 0 7535 10 11 = zu 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell10 : qB 0 7535 10 = qG 10 := by
  apply qC 0 7535 10 zu _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell10Block0
  · exact fast00Shell10Block1
  · exact fast00Shell10Block2
  · exact fast00Shell10Block3
  · exact fast00Shell10Block4
  · exact fast00Shell10Block5
  · exact fast00Shell10Block6
  · exact fast00Shell10Block7
  · exact fast00Shell10Block8
  · exact fast00Shell10Block9
  · exact fast00Shell10Block10
  · exact fast00Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell11 : qB 0 7535 11 = qG 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell12 : qB 0 7535 12 = qG 12 := by decide +kernel

private def zt : Fin 12 → Ball := ![⟨75842209635875036613500998946140677594684558932,14171469470632328152416546063724234720325155025,81⟩,⟨-191156438166730621368478834516164061741,-7068605953359214584247104218951350039,84⟩,⟨225466540729458313844552490890,-327438515819581263714118290375,594⟩,⟨-622564512779,1179286542330,780⟩,⟨0,0,115911⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block0 : qA 0 7535 13 0 = zt 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block1 : qA 0 7535 13 1 = zt 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block2 : qA 0 7535 13 2 = zt 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block3 : qA 0 7535 13 3 = zt 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block4 : qA 0 7535 13 4 = zt 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block5 : qA 0 7535 13 5 = zt 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block6 : qA 0 7535 13 6 = zt 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block7 : qA 0 7535 13 7 = zt 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block8 : qA 0 7535 13 8 = zt 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block9 : qA 0 7535 13 9 = zt 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block10 : qA 0 7535 13 10 = zt 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13Block11 : qA 0 7535 13 11 = zt 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell13 : qB 0 7535 13 = qG 13 := by
  apply qC 0 7535 13 zt _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell13Block0
  · exact fast00Shell13Block1
  · exact fast00Shell13Block2
  · exact fast00Shell13Block3
  · exact fast00Shell13Block4
  · exact fast00Shell13Block5
  · exact fast00Shell13Block6
  · exact fast00Shell13Block7
  · exact fast00Shell13Block8
  · exact fast00Shell13Block9
  · exact fast00Shell13Block10
  · exact fast00Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell14 : qB 0 7535 14 = qG 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell15 : qB 0 7535 15 = qG 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zs : Fin 12 → Ball := ![⟨4995131109512054683383617507312630587317168,756366916913776236578007145665323180746819,90⟩,⟨-112427777033720742597218727285702,-1556529895844500836574083282963,94⟩,⟨1160417496153758837345,-1749517777931012897004,1444⟩,⟨0,0,1927⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block0 : qA 0 7535 16 0 = zs 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block1 : qA 0 7535 16 1 = zs 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block2 : qA 0 7535 16 2 = zs 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block3 : qA 0 7535 16 3 = zs 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block4 : qA 0 7535 16 4 = zs 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block5 : qA 0 7535 16 5 = zs 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block6 : qA 0 7535 16 6 = zs 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block7 : qA 0 7535 16 7 = zs 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block8 : qA 0 7535 16 8 = zs 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block9 : qA 0 7535 16 9 = zs 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block10 : qA 0 7535 16 10 = zs 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16Block11 : qA 0 7535 16 11 = zs 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell16 : qB 0 7535 16 = qG 16 := by
  apply qC 0 7535 16 zs _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell16Block0
  · exact fast00Shell16Block1
  · exact fast00Shell16Block2
  · exact fast00Shell16Block3
  · exact fast00Shell16Block4
  · exact fast00Shell16Block5
  · exact fast00Shell16Block6
  · exact fast00Shell16Block7
  · exact fast00Shell16Block8
  · exact fast00Shell16Block9
  · exact fast00Shell16Block10
  · exact fast00Shell16Block11

private def zr : Fin 12 → Ball := ![⟨203319740789984270096429971793332470808953,28957302835122949677509943357571485219541,94⟩,⟨-950044173336450008857543263482,-7548562327646744894495694017,100⟩,⟨2024775543226474675,-3082216946941659630,2001⟩,⟨0,0,2673⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block0 : qA 0 7535 17 0 = zr 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block1 : qA 0 7535 17 1 = zr 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block2 : qA 0 7535 17 2 = zr 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block3 : qA 0 7535 17 3 = zr 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block4 : qA 0 7535 17 4 = zr 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block5 : qA 0 7535 17 5 = zr 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block6 : qA 0 7535 17 6 = zr 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block7 : qA 0 7535 17 7 = zr 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block8 : qA 0 7535 17 8 = zr 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block9 : qA 0 7535 17 9 = zr 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block10 : qA 0 7535 17 10 = zr 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17Block11 : qA 0 7535 17 11 = zr 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell17 : qB 0 7535 17 = qG 17 := by
  apply qC 0 7535 17 zr _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell17Block0
  · exact fast00Shell17Block1
  · exact fast00Shell17Block2
  · exact fast00Shell17Block3
  · exact fast00Shell17Block4
  · exact fast00Shell17Block5
  · exact fast00Shell17Block6
  · exact fast00Shell17Block7
  · exact fast00Shell17Block8
  · exact fast00Shell17Block9
  · exact fast00Shell17Block10
  · exact fast00Shell17Block11

private def zq : Fin 12 → Ball := ![⟨8302824192072075142102091122765712952844,1116188204842064380116175760070712959058,98⟩,⟨-8056026957544663918500976928,-21757431495750042152548576,105⟩,⟨3547846512098813,-5447312276485119,2805⟩,⟨0,0,2650⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block0 : qA 0 7535 18 0 = zq 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block1 : qA 0 7535 18 1 = zq 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block2 : qA 0 7535 18 2 = zq 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block3 : qA 0 7535 18 3 = zq 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block4 : qA 0 7535 18 4 = zq 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block5 : qA 0 7535 18 5 = zq 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block6 : qA 0 7535 18 6 = zq 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block7 : qA 0 7535 18 7 = zq 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block8 : qA 0 7535 18 8 = zq 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block9 : qA 0 7535 18 9 = zq 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block10 : qA 0 7535 18 10 = zq 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18Block11 : qA 0 7535 18 11 = zq 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell18 : qB 0 7535 18 = qG 18 := by
  apply qC 0 7535 18 zq _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell18Block0
  · exact fast00Shell18Block1
  · exact fast00Shell18Block2
  · exact fast00Shell18Block3
  · exact fast00Shell18Block4
  · exact fast00Shell18Block5
  · exact fast00Shell18Block6
  · exact fast00Shell18Block7
  · exact fast00Shell18Block8
  · exact fast00Shell18Block9
  · exact fast00Shell18Block10
  · exact fast00Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell19 : qB 0 7535 19 = qG 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zp : Fin 12 → Ball := ![⟨13964213806743449093371204463607251974,1687968683206965138341942177583207143,110⟩,⟨-584496292004754670378658,3634096609514287502478,119⟩,⟨11010681594,-17155547700,5610⟩,⟨0,0,1801⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block0 : qA 0 7535 20 0 = zp 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block1 : qA 0 7535 20 1 = zp 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block2 : qA 0 7535 20 2 = zp 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block3 : qA 0 7535 20 3 = zp 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block4 : qA 0 7535 20 4 = zp 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block5 : qA 0 7535 20 5 = zp 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block6 : qA 0 7535 20 6 = zp 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block7 : qA 0 7535 20 7 = zp 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block8 : qA 0 7535 20 8 = zp 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block9 : qA 0 7535 20 9 = zp 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block10 : qA 0 7535 20 10 = zp 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20Block11 : qA 0 7535 20 11 = zp 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell20 : qB 0 7535 20 = qG 20 := by
  apply qC 0 7535 20 zp _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell20Block0
  · exact fast00Shell20Block1
  · exact fast00Shell20Block2
  · exact fast00Shell20Block3
  · exact fast00Shell20Block4
  · exact fast00Shell20Block5
  · exact fast00Shell20Block6
  · exact fast00Shell20Block7
  · exact fast00Shell20Block8
  · exact fast00Shell20Block9
  · exact fast00Shell20Block10
  · exact fast00Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell21 : qB 0 7535 21 = qG 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell22 : qB 0 7535 22 = qG 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell23 : qB 0 7535 23 = qG 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell24 : qB 0 7535 24 = qG 24 := by decide +kernel

private def zo : Fin 12 → Ball := ![⟨1684182723899879372243408575537,162598406832942001680001695188,164⟩,⟨-27293794853323,608049530626,184⟩,⟨0,0,26114⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block0 : qA 0 7535 25 0 = zo 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block1 : qA 0 7535 25 1 = zo 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block2 : qA 0 7535 25 2 = zo 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block3 : qA 0 7535 25 3 = zo 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block4 : qA 0 7535 25 4 = zo 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block5 : qA 0 7535 25 5 = zo 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block6 : qA 0 7535 25 6 = zo 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block7 : qA 0 7535 25 7 = zo 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block8 : qA 0 7535 25 8 = zo 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block9 : qA 0 7535 25 9 = zo 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block10 : qA 0 7535 25 10 = zo 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25Block11 : qA 0 7535 25 11 = zo 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell25 : qB 0 7535 25 = qG 25 := by
  apply qC 0 7535 25 zo _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell25Block0
  · exact fast00Shell25Block1
  · exact fast00Shell25Block2
  · exact fast00Shell25Block3
  · exact fast00Shell25Block4
  · exact fast00Shell25Block5
  · exact fast00Shell25Block6
  · exact fast00Shell25Block7
  · exact fast00Shell25Block8
  · exact fast00Shell25Block9
  · exact fast00Shell25Block10
  · exact fast00Shell25Block11

private def zn : Fin 12 → Ball := ![⟨69977991363876523638990509937,6494530921065863967916927491,183⟩,⟨-235664929855,5832635435,205⟩,⟨0,0,24199⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block0 : qA 0 7535 26 0 = zn 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block1 : qA 0 7535 26 1 = zn 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block2 : qA 0 7535 26 2 = zn 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block3 : qA 0 7535 26 3 = zn 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block4 : qA 0 7535 26 4 = zn 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block5 : qA 0 7535 26 5 = zn 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block6 : qA 0 7535 26 6 = zn 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block7 : qA 0 7535 26 7 = zn 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block8 : qA 0 7535 26 8 = zn 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block9 : qA 0 7535 26 9 = zn 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block10 : qA 0 7535 26 10 = zn 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26Block11 : qA 0 7535 26 11 = zn 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell26 : qB 0 7535 26 = qG 26 := by
  apply qC 0 7535 26 zn _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell26Block0
  · exact fast00Shell26Block1
  · exact fast00Shell26Block2
  · exact fast00Shell26Block3
  · exact fast00Shell26Block4
  · exact fast00Shell26Block5
  · exact fast00Shell26Block6
  · exact fast00Shell26Block7
  · exact fast00Shell26Block8
  · exact fast00Shell26Block9
  · exact fast00Shell26Block10
  · exact fast00Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell27 : qB 0 7535 27 = qG 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell28 : qB 0 7535 28 = qG 28 := by decide +kernel

private def zm : Fin 12 → Ball := ![⟨5061825327879896318723668,420913582739602438091092,262⟩,⟨-153007,4765,294⟩,⟨0,0,38345⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block0 : qA 0 7535 29 0 = zm 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block1 : qA 0 7535 29 1 = zm 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block2 : qA 0 7535 29 2 = zm 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block3 : qA 0 7535 29 3 = zm 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block4 : qA 0 7535 29 4 = zm 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block5 : qA 0 7535 29 5 = zm 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block6 : qA 0 7535 29 6 = zm 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block7 : qA 0 7535 29 7 = zm 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block8 : qA 0 7535 29 8 = zm 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block9 : qA 0 7535 29 9 = zm 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block10 : qA 0 7535 29 10 = zm 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29Block11 : qA 0 7535 29 11 = zm 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell29 : qB 0 7535 29 = qG 29 := by
  apply qC 0 7535 29 zm _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell29Block0
  · exact fast00Shell29Block1
  · exact fast00Shell29Block2
  · exact fast00Shell29Block3
  · exact fast00Shell29Block4
  · exact fast00Shell29Block5
  · exact fast00Shell29Block6
  · exact fast00Shell29Block7
  · exact fast00Shell29Block8
  · exact fast00Shell29Block9
  · exact fast00Shell29Block10
  · exact fast00Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell30 : qB 0 7535 30 = qG 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell31 : qB 0 7535 31 = qG 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zl : Fin 12 → Ball := ![⟨370072569572778802261,27873937575074745050,392⟩,⟨0,0,446⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block0 : qA 0 7535 32 0 = zl 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block1 : qA 0 7535 32 1 = zl 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block2 : qA 0 7535 32 2 = zl 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block3 : qA 0 7535 32 3 = zl 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block4 : qA 0 7535 32 4 = zl 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block5 : qA 0 7535 32 5 = zl 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block6 : qA 0 7535 32 6 = zl 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block7 : qA 0 7535 32 7 = zl 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block8 : qA 0 7535 32 8 = zl 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block9 : qA 0 7535 32 9 = zl 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block10 : qA 0 7535 32 10 = zl 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32Block11 : qA 0 7535 32 11 = zl 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell32 : qB 0 7535 32 = qG 32 := by
  apply qC 0 7535 32 zl _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell32Block0
  · exact fast00Shell32Block1
  · exact fast00Shell32Block2
  · exact fast00Shell32Block3
  · exact fast00Shell32Block4
  · exact fast00Shell32Block5
  · exact fast00Shell32Block6
  · exact fast00Shell32Block7
  · exact fast00Shell32Block8
  · exact fast00Shell32Block9
  · exact fast00Shell32Block10
  · exact fast00Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell33 : qB 0 7535 33 = qG 33 := by decide +kernel

private def zk : Fin 12 → Ball := ![⟨650283947947765069,46085007658883182,528⟩,⟨0,0,601⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block0 : qA 0 7535 34 0 = zk 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block1 : qA 0 7535 34 1 = zk 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block2 : qA 0 7535 34 2 = zk 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block3 : qA 0 7535 34 3 = zk 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block4 : qA 0 7535 34 4 = zk 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block5 : qA 0 7535 34 5 = zk 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block6 : qA 0 7535 34 6 = zk 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block7 : qA 0 7535 34 7 = zk 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block8 : qA 0 7535 34 8 = zk 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block9 : qA 0 7535 34 9 = zk 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block10 : qA 0 7535 34 10 = zk 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34Block11 : qA 0 7535 34 11 = zk 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell34 : qB 0 7535 34 = qG 34 := by
  apply qC 0 7535 34 zk _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell34Block0
  · exact fast00Shell34Block1
  · exact fast00Shell34Block2
  · exact fast00Shell34Block3
  · exact fast00Shell34Block4
  · exact fast00Shell34Block5
  · exact fast00Shell34Block6
  · exact fast00Shell34Block7
  · exact fast00Shell34Block8
  · exact fast00Shell34Block9
  · exact fast00Shell34Block10
  · exact fast00Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell35 : qB 0 7535 35 = qG 35 := by decide +kernel

private def zj : Fin 12 → Ball := ![⟨1146626098812236,76726131402559,720⟩,⟨0,0,615⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block0 : qA 0 7535 36 0 = zj 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block1 : qA 0 7535 36 1 = zj 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block2 : qA 0 7535 36 2 = zj 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block3 : qA 0 7535 36 3 = zj 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block4 : qA 0 7535 36 4 = zj 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block5 : qA 0 7535 36 5 = zj 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block6 : qA 0 7535 36 6 = zj 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block7 : qA 0 7535 36 7 = zj 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block8 : qA 0 7535 36 8 = zj 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block9 : qA 0 7535 36 9 = zj 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block10 : qA 0 7535 36 10 = zj 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36Block11 : qA 0 7535 36 11 = zj 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell36 : qB 0 7535 36 = qG 36 := by
  apply qC 0 7535 36 zj _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell36Block0
  · exact fast00Shell36Block1
  · exact fast00Shell36Block2
  · exact fast00Shell36Block3
  · exact fast00Shell36Block4
  · exact fast00Shell36Block5
  · exact fast00Shell36Block6
  · exact fast00Shell36Block7
  · exact fast00Shell36Block8
  · exact fast00Shell36Block9
  · exact fast00Shell36Block10
  · exact fast00Shell36Block11

private def zi : Fin 12 → Ball := ![⟨48205167504812,3138084807585,846⟩,⟨0,0,487⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block0 : qA 0 7535 37 0 = zi 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block1 : qA 0 7535 37 1 = zi 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block2 : qA 0 7535 37 2 = zi 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block3 : qA 0 7535 37 3 = zi 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block4 : qA 0 7535 37 4 = zi 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block5 : qA 0 7535 37 5 = zi 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block6 : qA 0 7535 37 6 = zi 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block7 : qA 0 7535 37 7 = zi 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block8 : qA 0 7535 37 8 = zi 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block9 : qA 0 7535 37 9 = zi 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block10 : qA 0 7535 37 10 = zi 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37Block11 : qA 0 7535 37 11 = zi 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell37 : qB 0 7535 37 = qG 37 := by
  apply qC 0 7535 37 zi _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell37Block0
  · exact fast00Shell37Block1
  · exact fast00Shell37Block2
  · exact fast00Shell37Block3
  · exact fast00Shell37Block4
  · exact fast00Shell37Block5
  · exact fast00Shell37Block6
  · exact fast00Shell37Block7
  · exact fast00Shell37Block8
  · exact fast00Shell37Block9
  · exact fast00Shell37Block10
  · exact fast00Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell38 : qB 0 7535 38 = qG 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell39 : qB 0 7535 39 = qG 39 := by decide +kernel

private def zh : Fin 12 → Ball := ![⟨3597080180,216533444,1406⟩,⟨0,0,375⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block0 : qA 0 7535 40 0 = zh 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block1 : qA 0 7535 40 1 = zh 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block2 : qA 0 7535 40 2 = zh 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block3 : qA 0 7535 40 3 = zh 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block4 : qA 0 7535 40 4 = zh 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block5 : qA 0 7535 40 5 = zh 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block6 : qA 0 7535 40 6 = zh 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block7 : qA 0 7535 40 7 = zh 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block8 : qA 0 7535 40 8 = zh 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block9 : qA 0 7535 40 9 = zh 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block10 : qA 0 7535 40 10 = zh 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40Block11 : qA 0 7535 40 11 = zh 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell40 : qB 0 7535 40 = qG 40 := by
  apply qC 0 7535 40 zh _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell40Block0
  · exact fast00Shell40Block1
  · exact fast00Shell40Block2
  · exact fast00Shell40Block3
  · exact fast00Shell40Block4
  · exact fast00Shell40Block5
  · exact fast00Shell40Block6
  · exact fast00Shell40Block7
  · exact fast00Shell40Block8
  · exact fast00Shell40Block9
  · exact fast00Shell40Block10
  · exact fast00Shell40Block11

private def zg : Fin 12 → Ball := ![⟨151634794,8904454,1662⟩,⟨0,0,605⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block0 : qA 0 7535 41 0 = zg 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block1 : qA 0 7535 41 1 = zg 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block2 : qA 0 7535 41 2 = zg 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block3 : qA 0 7535 41 3 = zg 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block4 : qA 0 7535 41 4 = zg 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block5 : qA 0 7535 41 5 = zg 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block6 : qA 0 7535 41 6 = zg 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block7 : qA 0 7535 41 7 = zg 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block8 : qA 0 7535 41 8 = zg 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block9 : qA 0 7535 41 9 = zg 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block10 : qA 0 7535 41 10 = zg 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41Block11 : qA 0 7535 41 11 = zg 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell41 : qB 0 7535 41 = qG 41 := by
  apply qC 0 7535 41 zg _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell41Block0
  · exact fast00Shell41Block1
  · exact fast00Shell41Block2
  · exact fast00Shell41Block3
  · exact fast00Shell41Block4
  · exact fast00Shell41Block5
  · exact fast00Shell41Block6
  · exact fast00Shell41Block7
  · exact fast00Shell41Block8
  · exact fast00Shell41Block9
  · exact fast00Shell41Block10
  · exact fast00Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell42 : qB 0 7535 42 = qG 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell43 : qB 0 7535 43 = qG 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell44 : qB 0 7535 44 = qG 44 := by decide +kernel

private def zf : Fin 12 → Ball := ![⟨400,25,3370⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block0 : qA 0 7535 45 0 = zf 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block1 : qA 0 7535 45 1 = zf 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block2 : qA 0 7535 45 2 = zf 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block3 : qA 0 7535 45 3 = zf 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block4 : qA 0 7535 45 4 = zf 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block5 : qA 0 7535 45 5 = zf 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block6 : qA 0 7535 45 6 = zf 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block7 : qA 0 7535 45 7 = zf 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block8 : qA 0 7535 45 8 = zf 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block9 : qA 0 7535 45 9 = zf 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block10 : qA 0 7535 45 10 = zf 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45Block11 : qA 0 7535 45 11 = zf 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell45 : qB 0 7535 45 = qG 45 := by
  apply qC 0 7535 45 zf _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell45Block0
  · exact fast00Shell45Block1
  · exact fast00Shell45Block2
  · exact fast00Shell45Block3
  · exact fast00Shell45Block4
  · exact fast00Shell45Block5
  · exact fast00Shell45Block6
  · exact fast00Shell45Block7
  · exact fast00Shell45Block8
  · exact fast00Shell45Block9
  · exact fast00Shell45Block10
  · exact fast00Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell46 : qB 0 7535 46 = qG 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell47 : qB 0 7535 47 = qG 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell48 : qB 0 7535 48 = qG 48 := by decide +kernel

private def ze : Fin 12 → Ball := ![⟨0,0,5540⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block0 : qA 0 7535 49 0 = ze 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block1 : qA 0 7535 49 1 = ze 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block2 : qA 0 7535 49 2 = ze 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block3 : qA 0 7535 49 3 = ze 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block4 : qA 0 7535 49 4 = ze 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block5 : qA 0 7535 49 5 = ze 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block6 : qA 0 7535 49 6 = ze 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block7 : qA 0 7535 49 7 = ze 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block8 : qA 0 7535 49 8 = ze 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block9 : qA 0 7535 49 9 = ze 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block10 : qA 0 7535 49 10 = ze 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49Block11 : qA 0 7535 49 11 = ze 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell49 : qB 0 7535 49 = qG 49 := by
  apply qC 0 7535 49 ze _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell49Block0
  · exact fast00Shell49Block1
  · exact fast00Shell49Block2
  · exact fast00Shell49Block3
  · exact fast00Shell49Block4
  · exact fast00Shell49Block5
  · exact fast00Shell49Block6
  · exact fast00Shell49Block7
  · exact fast00Shell49Block8
  · exact fast00Shell49Block9
  · exact fast00Shell49Block10
  · exact fast00Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zd : Fin 12 → Ball := ![⟨0,0,6213⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block0 : qA 0 7535 50 0 = zd 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block1 : qA 0 7535 50 1 = zd 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block2 : qA 0 7535 50 2 = zd 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block3 : qA 0 7535 50 3 = zd 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block4 : qA 0 7535 50 4 = zd 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block5 : qA 0 7535 50 5 = zd 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block6 : qA 0 7535 50 6 = zd 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block7 : qA 0 7535 50 7 = zd 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block8 : qA 0 7535 50 8 = zd 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block9 : qA 0 7535 50 9 = zd 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block10 : qA 0 7535 50 10 = zd 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50Block11 : qA 0 7535 50 11 = zd 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell50 : qB 0 7535 50 = qG 50 := by
  apply qC 0 7535 50 zd _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell50Block0
  · exact fast00Shell50Block1
  · exact fast00Shell50Block2
  · exact fast00Shell50Block3
  · exact fast00Shell50Block4
  · exact fast00Shell50Block5
  · exact fast00Shell50Block6
  · exact fast00Shell50Block7
  · exact fast00Shell50Block8
  · exact fast00Shell50Block9
  · exact fast00Shell50Block10
  · exact fast00Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell51 : qB 0 7535 51 = qG 51 := by decide +kernel

private def zc : Fin 12 → Ball := ![⟨0,0,5762⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block0 : qA 0 7535 52 0 = zc 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block1 : qA 0 7535 52 1 = zc 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block2 : qA 0 7535 52 2 = zc 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block3 : qA 0 7535 52 3 = zc 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block4 : qA 0 7535 52 4 = zc 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block5 : qA 0 7535 52 5 = zc 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block6 : qA 0 7535 52 6 = zc 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block7 : qA 0 7535 52 7 = zc 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block8 : qA 0 7535 52 8 = zc 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block9 : qA 0 7535 52 9 = zc 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block10 : qA 0 7535 52 10 = zc 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52Block11 : qA 0 7535 52 11 = zc 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell52 : qB 0 7535 52 = qG 52 := by
  apply qC 0 7535 52 zc _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell52Block0
  · exact fast00Shell52Block1
  · exact fast00Shell52Block2
  · exact fast00Shell52Block3
  · exact fast00Shell52Block4
  · exact fast00Shell52Block5
  · exact fast00Shell52Block6
  · exact fast00Shell52Block7
  · exact fast00Shell52Block8
  · exact fast00Shell52Block9
  · exact fast00Shell52Block10
  · exact fast00Shell52Block11

private def zb : Fin 12 → Ball := ![⟨0,0,6993⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block0 : qA 0 7535 53 0 = zb 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block1 : qA 0 7535 53 1 = zb 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block2 : qA 0 7535 53 2 = zb 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block3 : qA 0 7535 53 3 = zb 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block4 : qA 0 7535 53 4 = zb 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block5 : qA 0 7535 53 5 = zb 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block6 : qA 0 7535 53 6 = zb 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block7 : qA 0 7535 53 7 = zb 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block8 : qA 0 7535 53 8 = zb 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block9 : qA 0 7535 53 9 = zb 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block10 : qA 0 7535 53 10 = zb 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53Block11 : qA 0 7535 53 11 = zb 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell53 : qB 0 7535 53 = qG 53 := by
  apply qC 0 7535 53 zb _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell53Block0
  · exact fast00Shell53Block1
  · exact fast00Shell53Block2
  · exact fast00Shell53Block3
  · exact fast00Shell53Block4
  · exact fast00Shell53Block5
  · exact fast00Shell53Block6
  · exact fast00Shell53Block7
  · exact fast00Shell53Block8
  · exact fast00Shell53Block9
  · exact fast00Shell53Block10
  · exact fast00Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell54 : qB 0 7535 54 = qG 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell55 : qB 0 7535 55 = qG 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell56 : qB 0 7535 56 = qG 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell57 : qB 0 7535 57 = qG 57 := by decide +kernel

private def za : Fin 12 → Ball := ![⟨0,0,9379⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block0 : qA 0 7535 58 0 = za 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block1 : qA 0 7535 58 1 = za 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block2 : qA 0 7535 58 2 = za 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block3 : qA 0 7535 58 3 = za 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block4 : qA 0 7535 58 4 = za 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block5 : qA 0 7535 58 5 = za 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block6 : qA 0 7535 58 6 = za 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block7 : qA 0 7535 58 7 = za 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block8 : qA 0 7535 58 8 = za 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block9 : qA 0 7535 58 9 = za 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block10 : qA 0 7535 58 10 = za 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58Block11 : qA 0 7535 58 11 = za 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell58 : qB 0 7535 58 = qG 58 := by
  apply qC 0 7535 58 za _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast00Shell58Block0
  · exact fast00Shell58Block1
  · exact fast00Shell58Block2
  · exact fast00Shell58Block3
  · exact fast00Shell58Block4
  · exact fast00Shell58Block5
  · exact fast00Shell58Block6
  · exact fast00Shell58Block7
  · exact fast00Shell58Block8
  · exact fast00Shell58Block9
  · exact fast00Shell58Block10
  · exact fast00Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell59 : qB 0 7535 59 = qG 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shell60 : qB 0 7535 60 = qG 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast00Shells_correct : ∀ n : Fin 61, qB 0 7535 n.val = qG n := by
  intro n
  fin_cases n
  · exact fast00Shell0
  · exact fast00Shell1
  · exact fast00Shell2
  · exact fast00Shell3
  · exact fast00Shell4
  · exact fast00Shell5
  · exact fast00Shell6
  · exact fast00Shell7
  · exact fast00Shell8
  · exact fast00Shell9
  · exact fast00Shell10
  · exact fast00Shell11
  · exact fast00Shell12
  · exact fast00Shell13
  · exact fast00Shell14
  · exact fast00Shell15
  · exact fast00Shell16
  · exact fast00Shell17
  · exact fast00Shell18
  · exact fast00Shell19
  · exact fast00Shell20
  · exact fast00Shell21
  · exact fast00Shell22
  · exact fast00Shell23
  · exact fast00Shell24
  · exact fast00Shell25
  · exact fast00Shell26
  · exact fast00Shell27
  · exact fast00Shell28
  · exact fast00Shell29
  · exact fast00Shell30
  · exact fast00Shell31
  · exact fast00Shell32
  · exact fast00Shell33
  · exact fast00Shell34
  · exact fast00Shell35
  · exact fast00Shell36
  · exact fast00Shell37
  · exact fast00Shell38
  · exact fast00Shell39
  · exact fast00Shell40
  · exact fast00Shell41
  · exact fast00Shell42
  · exact fast00Shell43
  · exact fast00Shell44
  · exact fast00Shell45
  · exact fast00Shell46
  · exact fast00Shell47
  · exact fast00Shell48
  · exact fast00Shell49
  · exact fast00Shell50
  · exact fast00Shell51
  · exact fast00Shell52
  · exact fast00Shell53
  · exact fast00Shell54
  · exact fast00Shell55
  · exact fast00Shell56
  · exact fast00Shell57
  · exact fast00Shell58
  · exact fast00Shell59
  · exact fast00Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert00 : endpointGuard 0 0 false := by
  have h := endpointSum_eq_table 0 7535 qG fast00Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 0 false = 7535 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def qF : Fin 61 → Ball := ![⟨0,0,0⟩,⟨3306528147265763437685270667945447648605817689169420433262058296,41300720307122824985378032835856392344217577584690669587343794620,10870772⟩,⟨-3330354698345113315708014585651416910365211450179076336590630032,-5310989649655921905999732980715425190555328647954841285627540688,7840848⟩,⟨0,0,0⟩,⟨24366139452618126675902028117591323267096347542833744059124288,15674742513614158490544002861410861331979381985333421555099200,5639936⟩,⟨-803793369245829595934456769203334494745399646147974313309736,-404371320070191304411918028718613857549589556775528688014312,11034968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-203049633318608008513750388067181274542491584984647364864,-62316459564363169908615097346622116688863255643842240768,4264960⟩,⟨9982862237951875061016593160067107503784107754731112648,2714153961333251429663241459820276119459400535774069604,8955360⟩,⟨270474926040940068132439453063020479394861733700797568,66018179308727789350377731474100266934359630350352288,8105216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-72201149995699167875481719642825350206848970116104,-13492916374016598219008658483669796971936712781784,111836200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5114984357026089053509543678081009404191156224,774618153399692783434258136413465203340577792,3640320⟩,⟨261874467270954920570449231305985043376368512,37301769149133348716324571854147699527249752,6269984⟩,⟨-10760410258239467532523806173558071868160240,-1446765410559301936630764685628176884950208,7332768⟩,⟨0,0,0⟩,⟨-12511888441269026153232711947357153984896,-1512615134211872611666363798337459679104,6845440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2890050554979927411994090533822744,-279055236560013543240190624313412,45413940⟩,⟨266475594065121032211722268729472,24734401809310587385488899228736,93631104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1660275712875480842466263320,138077733824527235423808968,12759856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1515814996923307110223872,-114186634409079449706496,3432448⟩,⟨0,0,0⟩,⟨-3350258495883763448992,-237461163279590560128,5816608⟩,⟨0,0,0⟩,⟨5944102723178047296,397800593334118080,6920640⟩,⟨416877825512675600,27141729386191816,11527784⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12891923140096,776158082560,6383104⟩,⟨-1842664303256,-108221142848,27548584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1814400,-113400,15286320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,53206160⟩,⟨0,0,42659760⟩,⟨0,0,0⟩,⟨0,0,87812480⟩,⟨0,0,69426504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,12305248⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell0 : qB 0 7536 0 = qF 0 := by decide +kernel

private def fast01Blocks1 : Fin 12 → Ball := ![⟨3245335809427959071674754491054846989806318961914419780930404300,15564595964973236631295747663036519962313483842235359984034129464,1029⟩,⟨-4632408602519416071762513947049917300430199437115883382457983642,-5131041027246101214419834340504323881585854812428604054471694632,581⟩,⟨2401959474908323282506135087560415481716349238664646237682878678,-190446312613364303895882951344492628655139498287930219024323409,361⟩,⟨-188590564711540772097762282465277553469802882588847628688233768,96553811078330030546672385077029720809988918289531168159190008,168⟩,⟨323542136285825040755061765755844355614976800907233586312954,-14532549431238765925993641145524298212422824510086643207799243,348⟩,⟨12522695638479747743630696507312653750072887786442280027009,50228700564774329361928889752404350864116201270588968316817,406⟩,⟨-145121771210177789578222414724344207656831381873326267838,-38680794849802265703152033289995251953965680390155024587,1355⟩,⟨962257513421534215807808985727756086715089690461335,73940018847287001761591684272077687414988846559975,1789⟩,⟨-3023426330623359202172215702323403645716338638,4197855581207098271305630853199161363962133954,14556⟩,⟨53997255049068573686771274676005044,-101689765963051921560224093445089060,22576⟩,⟨1050521110625579658249140,1875599312454703169549368,1088376⟩,⟨0,0,1586148⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block0 : qA 0 7536 1 0 = fast01Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block1 : qA 0 7536 1 1 = fast01Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block2 : qA 0 7536 1 2 = fast01Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block3 : qA 0 7536 1 3 = fast01Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block4 : qA 0 7536 1 4 = fast01Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block5 : qA 0 7536 1 5 = fast01Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block6 : qA 0 7536 1 6 = fast01Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block7 : qA 0 7536 1 7 = fast01Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block8 : qA 0 7536 1 8 = fast01Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block9 : qA 0 7536 1 9 = fast01Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block10 : qA 0 7536 1 10 = fast01Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1Block11 : qA 0 7536 1 11 = fast01Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell1 : qB 0 7536 1 = qF 1 := by
  apply qC 0 7536 1 fast01Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell1Block0
  · exact fast01Shell1Block1
  · exact fast01Shell1Block2
  · exact fast01Shell1Block3
  · exact fast01Shell1Block4
  · exact fast01Shell1Block5
  · exact fast01Shell1Block6
  · exact fast01Shell1Block7
  · exact fast01Shell1Block8
  · exact fast01Shell1Block9
  · exact fast01Shell1Block10
  · exact fast01Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast01Blocks2 : Fin 12 → Ball := ![⟨237080927492860271083349736994739035661606397795439418539628305,353864530898738651382086060252571053304775257680594820831997246,94⟩,⟨-31195698475851282936048958119030643388660990160882353487074526,-20727056761097567740313414416549999510702022585233490732154700,73⟩,⟨2268607531026526966527244482128720225698601408269958020755505,-1206869767347302033075126012108993863924830232729573666822243,143⟩,⟨-6661315424484882405318640576598055676025081628278134925105,6274452975599730618984922120630752816460802415016958268714,154⟩,⟨-6586113261634328681956237816562886884656565656993907440,-25719929017172934633626059938618503880622774657443338256,392⟩,⟨71814543343609331333456680225156004398306863057082,154755061728858996665556789092123877175137902084076,480⟩,⟨-908686720509490726204822892025187422708260097,-103127418821455548496073718514813409953455659,3041⟩,⟨20348128542540684684811167616198127,-468685948095518292209146288684887,4138⟩,⟨-198332332462868678557474,324168384752882743827002,192828⟩,⟨0,0,288710⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block0 : qA 0 7536 2 0 = fast01Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block1 : qA 0 7536 2 1 = fast01Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block2 : qA 0 7536 2 2 = fast01Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block3 : qA 0 7536 2 3 = fast01Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block4 : qA 0 7536 2 4 = fast01Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block5 : qA 0 7536 2 5 = fast01Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block6 : qA 0 7536 2 6 = fast01Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block7 : qA 0 7536 2 7 = fast01Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block8 : qA 0 7536 2 8 = fast01Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block9 : qA 0 7536 2 9 = fast01Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block10 : qA 0 7536 2 10 = fast01Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2Block11 : qA 0 7536 2 11 = fast01Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell2 : qB 0 7536 2 = qF 2 := by
  apply qC 0 7536 2 fast01Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell2Block0
  · exact fast01Shell2Block1
  · exact fast01Shell2Block2
  · exact fast01Shell2Block3
  · exact fast01Shell2Block4
  · exact fast01Shell2Block5
  · exact fast01Shell2Block6
  · exact fast01Shell2Block7
  · exact fast01Shell2Block8
  · exact fast01Shell2Block9
  · exact fast01Shell2Block10
  · exact fast01Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell3 : qB 0 7536 3 = qF 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast01Blocks4 : Fin 12 → Ball := ![⟨382260988770011009436897730658948525186551607386458831381982,245405527395062328968535998884709282019940029280620281986353,71⟩,⟨-1543455745790947867781279470522629789688780911589524396737,-484435975923599476450586377683093384347140614071611308392,72⟩,⟨3395940587945699762576451288096483608286359608659270006,-3239668372708397173418280034206037714329889500842526713,154⟩,⟨-17649715276202368823992219387596903028539807667334,24455354339439746128771596087902647939290528339008,170⟩,⟨-62681707471310295540587158562429624840979687,-149019601698742961514791725580159474179135492,695⟩,⟨1831938194209796544084875382550224,3096742644420667485896852780858375,925⟩,⟨-67131761104411449234637,-2545268932882246414714,36708⟩,⟨0,0,49329⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block0 : qA 0 7536 4 0 = fast01Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block1 : qA 0 7536 4 1 = fast01Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block2 : qA 0 7536 4 2 = fast01Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block3 : qA 0 7536 4 3 = fast01Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block4 : qA 0 7536 4 4 = fast01Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block5 : qA 0 7536 4 5 = fast01Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block6 : qA 0 7536 4 6 = fast01Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block7 : qA 0 7536 4 7 = fast01Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block8 : qA 0 7536 4 8 = fast01Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block9 : qA 0 7536 4 9 = fast01Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block10 : qA 0 7536 4 10 = fast01Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4Block11 : qA 0 7536 4 11 = fast01Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell4 : qB 0 7536 4 = qF 4 := by
  apply qC 0 7536 4 fast01Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell4Block0
  · exact fast01Shell4Block1
  · exact fast01Shell4Block2
  · exact fast01Shell4Block3
  · exact fast01Shell4Block4
  · exact fast01Shell4Block5
  · exact fast01Shell4Block6
  · exact fast01Shell4Block7
  · exact fast01Shell4Block8
  · exact fast01Shell4Block9
  · exact fast01Shell4Block10
  · exact fast01Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast01Blocks5 : Fin 12 → Ball := ![⟨14364855466233731639865503698784912577213042092109093451125,7223598316063740341995722265888951691285177122769193926328,72⟩,⟨-11407239551722045377374621467187737908009893338985909085,-2676744430053263935343993542942902609507376393009904057,72⟩,⟨4795566022137059367082125980508316160211866745637157,-5141810463366251852905592777763252223658363963805915,162⟩,⟨-1074661102460562481091994502037128694945128870,1621010242346154477662674777511806733546625367,181⟩,⟨-186879004045935791273275606686789559702,-409478151255662147965398627387913537751,1087⟩,⟨9844321971149468000700371,15904007111389362914197015,1494⟩,⟨-652149310465,-14898072160,152465⟩,⟨0,0,41520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block0 : qA 0 7536 5 0 = fast01Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block1 : qA 0 7536 5 1 = fast01Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block2 : qA 0 7536 5 2 = fast01Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block3 : qA 0 7536 5 3 = fast01Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block4 : qA 0 7536 5 4 = fast01Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block5 : qA 0 7536 5 5 = fast01Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block6 : qA 0 7536 5 6 = fast01Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block7 : qA 0 7536 5 7 = fast01Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block8 : qA 0 7536 5 8 = fast01Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block9 : qA 0 7536 5 9 = fast01Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block10 : qA 0 7536 5 10 = fast01Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5Block11 : qA 0 7536 5 11 = fast01Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell5 : qB 0 7536 5 = qF 5 := by
  apply qC 0 7536 5 fast01Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell5Block0
  · exact fast01Shell5Block1
  · exact fast01Shell5Block2
  · exact fast01Shell5Block3
  · exact fast01Shell5Block4
  · exact fast01Shell5Block5
  · exact fast01Shell5Block6
  · exact fast01Shell5Block7
  · exact fast01Shell5Block8
  · exact fast01Shell5Block9
  · exact fast01Shell5Block10
  · exact fast01Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell6 : qB 0 7536 6 = qF 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell7 : qB 0 7536 7 = qF 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast01Blocks8 : Fin 12 → Ball := ![⟨793167926980535996648083472265988744027134894648936955,243424276565425921526631606069318618112607626867756707,72⟩,⟨-5296847278679797023827537428757812295898769713187,-606369581029264900555726649485492483485517891406,76⟩,⟨17555216406096841038382075140404669675523939,-22551259806753576260277009797668518918352295,217⟩,⟨-319032379509794647238670551214203,550249927861090977662190884876772,258⟩,⟨-5413026397241157254735,-10570484245720957631025,6660⟩,⟨0,0,9377⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block0 : qA 0 7536 8 0 = fast01Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block1 : qA 0 7536 8 1 = fast01Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block2 : qA 0 7536 8 2 = fast01Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block3 : qA 0 7536 8 3 = fast01Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block4 : qA 0 7536 8 4 = fast01Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block5 : qA 0 7536 8 5 = fast01Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block6 : qA 0 7536 8 6 = fast01Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block7 : qA 0 7536 8 7 = fast01Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block8 : qA 0 7536 8 8 = fast01Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block9 : qA 0 7536 8 9 = fast01Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block10 : qA 0 7536 8 10 = fast01Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8Block11 : qA 0 7536 8 11 = fast01Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell8 : qB 0 7536 8 = qF 8 := by
  apply qC 0 7536 8 fast01Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell8Block0
  · exact fast01Shell8Block1
  · exact fast01Shell8Block2
  · exact fast01Shell8Block3
  · exact fast01Shell8Block4
  · exact fast01Shell8Block5
  · exact fast01Shell8Block6
  · exact fast01Shell8Block7
  · exact fast01Shell8Block8
  · exact fast01Shell8Block9
  · exact fast01Shell8Block10
  · exact fast01Shell8Block11

private def fast01Blocks9 : Fin 12 → Ball := ![⟨30811345576883013358680437225235675753022519411539448,8377022306483368092933031678536538227452557488641836,74⟩,⟨-42373356327533170995569461323883352692900519911,-3907268791442787145597816203421537644802732110,77⟩,⟨28484115899818910007644323645161329462612,-37874706740859523603581445200706986709898,252⟩,⟨-22417426726102872406483321063,39676896444571442430420435031,306⟩,⟨-17034841373423084,-32590585083295138,13286⟩,⟨0,0,13645⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block0 : qA 0 7536 9 0 = fast01Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block1 : qA 0 7536 9 1 = fast01Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block2 : qA 0 7536 9 2 = fast01Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block3 : qA 0 7536 9 3 = fast01Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block4 : qA 0 7536 9 4 = fast01Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block5 : qA 0 7536 9 5 = fast01Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block6 : qA 0 7536 9 6 = fast01Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block7 : qA 0 7536 9 7 = fast01Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block8 : qA 0 7536 9 8 = fast01Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block9 : qA 0 7536 9 9 = fast01Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block10 : qA 0 7536 9 10 = fast01Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9Block11 : qA 0 7536 9 11 = fast01Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell9 : qB 0 7536 9 = qF 9 := by
  apply qC 0 7536 9 fast01Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell9Block0
  · exact fast01Shell9Block1
  · exact fast01Shell9Block2
  · exact fast01Shell9Block3
  · exact fast01Shell9Block4
  · exact fast01Shell9Block5
  · exact fast01Shell9Block6
  · exact fast01Shell9Block7
  · exact fast01Shell9Block8
  · exact fast01Shell9Block9
  · exact fast01Shell9Block10
  · exact fast01Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zZ : Fin 12 → Ball := ![⟨1207477691259433202041774433136015094900720017655640,294724040279810613339073416339932287133896033653726,76⟩,⟨-342862426298759739577677028623849219640892348,-25508640186814340121148326003064980476507120,78⟩,⟨46972309212704458826157485783239199190,-64224067689854003953946531620051989224,299⟩,⟨-1600756916953025347727123,2893152425562626109919003,372⟩,⟨-54099928227,-101836726598,27051⟩,⟨0,0,8308⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block0 : qA 0 7536 10 0 = zZ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block1 : qA 0 7536 10 1 = zZ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block2 : qA 0 7536 10 2 = zZ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block3 : qA 0 7536 10 3 = zZ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block4 : qA 0 7536 10 4 = zZ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block5 : qA 0 7536 10 5 = zZ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block6 : qA 0 7536 10 6 = zZ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block7 : qA 0 7536 10 7 = zZ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block8 : qA 0 7536 10 8 = zZ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block9 : qA 0 7536 10 9 = zZ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block10 : qA 0 7536 10 10 = zZ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10Block11 : qA 0 7536 10 11 = zZ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell10 : qB 0 7536 10 = qF 10 := by
  apply qC 0 7536 10 zZ _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell10Block0
  · exact fast01Shell10Block1
  · exact fast01Shell10Block2
  · exact fast01Shell10Block3
  · exact fast01Shell10Block4
  · exact fast01Shell10Block5
  · exact fast01Shell10Block6
  · exact fast01Shell10Block7
  · exact fast01Shell10Block8
  · exact fast01Shell10Block9
  · exact fast01Shell10Block10
  · exact fast01Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell11 : qB 0 7536 11 = qF 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell12 : qB 0 7536 12 = qF 12 := by decide +kernel

private def zY : Fin 12 → Ball := ![⟨75841544304282445849272370955397991201143937504,14173231492460752835996942080494894305191773167,81⟩,⟨-191153068054505577858832993677521224413,-7149199757658390610769572615797582265,84⟩,⟨225697198124890202897356578364,-327279036255786460502510646191,594⟩,⟨-623869028728,1178596195606,780⟩,⟨0,0,115936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block0 : qA 0 7536 13 0 = zY 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block1 : qA 0 7536 13 1 = zY 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block2 : qA 0 7536 13 2 = zY 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block3 : qA 0 7536 13 3 = zY 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block4 : qA 0 7536 13 4 = zY 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block5 : qA 0 7536 13 5 = zY 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block6 : qA 0 7536 13 6 = zY 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block7 : qA 0 7536 13 7 = zY 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block8 : qA 0 7536 13 8 = zY 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block9 : qA 0 7536 13 9 = zY 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block10 : qA 0 7536 13 10 = zY 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13Block11 : qA 0 7536 13 11 = zY 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell13 : qB 0 7536 13 = qF 13 := by
  apply qC 0 7536 13 zY _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell13Block0
  · exact fast01Shell13Block1
  · exact fast01Shell13Block2
  · exact fast01Shell13Block3
  · exact fast01Shell13Block4
  · exact fast01Shell13Block5
  · exact fast01Shell13Block6
  · exact fast01Shell13Block7
  · exact fast01Shell13Block8
  · exact fast01Shell13Block9
  · exact fast01Shell13Block10
  · exact fast01Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell14 : qB 0 7536 14 = qF 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell15 : qB 0 7536 15 = qF 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zX : Fin 12 → Ball := ![⟨4995101911270717061119007901380483237949585,756463040430991083695090888320603184544447,90⟩,⟨-112426969802255799677519995430564,-1603599870824476794384111713508,94⟩,⟨1161646423022503761405,-1748700184944460193656,1444⟩,⟨0,0,1927⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block0 : qA 0 7536 16 0 = zX 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block1 : qA 0 7536 16 1 = zX 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block2 : qA 0 7536 16 2 = zX 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block3 : qA 0 7536 16 3 = zX 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block4 : qA 0 7536 16 4 = zX 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block5 : qA 0 7536 16 5 = zX 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block6 : qA 0 7536 16 6 = zX 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block7 : qA 0 7536 16 7 = zX 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block8 : qA 0 7536 16 8 = zX 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block9 : qA 0 7536 16 9 = zX 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block10 : qA 0 7536 16 10 = zX 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16Block11 : qA 0 7536 16 11 = zX 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell16 : qB 0 7536 16 = qF 16 := by
  apply qC 0 7536 16 zX _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell16Block0
  · exact fast01Shell16Block1
  · exact fast01Shell16Block2
  · exact fast01Shell16Block3
  · exact fast01Shell16Block4
  · exact fast01Shell16Block5
  · exact fast01Shell16Block6
  · exact fast01Shell16Block7
  · exact fast01Shell16Block8
  · exact fast01Shell16Block9
  · exact fast01Shell16Block10
  · exact fast01Shell16Block11

private def zW : Fin 12 → Ball := ![⟨203318685770324978174367481346650298552846,28961000892192222547534587379129860527580,94⟩,⟨-950039843275384600882447358844,-7945593863360737875154771888,100⟩,⟨2026939003145216222,-3080791761150222113,2001⟩,⟨0,0,2673⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block0 : qA 0 7536 17 0 = zW 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block1 : qA 0 7536 17 1 = zW 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block2 : qA 0 7536 17 2 = zW 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block3 : qA 0 7536 17 3 = zW 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block4 : qA 0 7536 17 4 = zW 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block5 : qA 0 7536 17 5 = zW 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block6 : qA 0 7536 17 6 = zW 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block7 : qA 0 7536 17 7 = zW 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block8 : qA 0 7536 17 8 = zW 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block9 : qA 0 7536 17 9 = zW 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block10 : qA 0 7536 17 10 = zW 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17Block11 : qA 0 7536 17 11 = zW 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell17 : qB 0 7536 17 = qF 17 := by
  apply qC 0 7536 17 zW _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell17Block0
  · exact fast01Shell17Block1
  · exact fast01Shell17Block2
  · exact fast01Shell17Block3
  · exact fast01Shell17Block4
  · exact fast01Shell17Block5
  · exact fast01Shell17Block6
  · exact fast01Shell17Block7
  · exact fast01Shell17Block8
  · exact fast01Shell17Block9
  · exact fast01Shell17Block10
  · exact fast01Shell17Block11

private def zV : Fin 12 → Ball := ![⟨8302785693094064907455238783966366168840,1116331335308128464813158418757954872064,98⟩,⟨-8056008902922757271184873074,-25118647439481943686691251,105⟩,⟨3551667528479049,-5444817218115265,2805⟩,⟨0,0,2650⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block0 : qA 0 7536 18 0 = zV 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block1 : qA 0 7536 18 1 = zV 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block2 : qA 0 7536 18 2 = zV 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block3 : qA 0 7536 18 3 = zV 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block4 : qA 0 7536 18 4 = zV 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block5 : qA 0 7536 18 5 = zV 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block6 : qA 0 7536 18 6 = zV 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block7 : qA 0 7536 18 7 = zV 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block8 : qA 0 7536 18 8 = zV 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block9 : qA 0 7536 18 9 = zV 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block10 : qA 0 7536 18 10 = zV 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18Block11 : qA 0 7536 18 11 = zV 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell18 : qB 0 7536 18 = qF 18 := by
  apply qC 0 7536 18 zV _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell18Block0
  · exact fast01Shell18Block1
  · exact fast01Shell18Block2
  · exact fast01Shell18Block3
  · exact fast01Shell18Block4
  · exact fast01Shell18Block5
  · exact fast01Shell18Block6
  · exact fast01Shell18Block7
  · exact fast01Shell18Block8
  · exact fast01Shell18Block9
  · exact fast01Shell18Block10
  · exact fast01Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell19 : qB 0 7536 19 = qF 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zU : Fin 12 → Ball := ![⟨13964161206774051186141645212827827641,1688186533718604434615693915374713893,110⟩,⟨-584497265850639746562724,3390904801412417588062,119⟩,⟨11022701584,-17147815706,5610⟩,⟨0,0,1801⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block0 : qA 0 7536 20 0 = zU 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block1 : qA 0 7536 20 1 = zU 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block2 : qA 0 7536 20 2 = zU 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block3 : qA 0 7536 20 3 = zU 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block4 : qA 0 7536 20 4 = zU 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block5 : qA 0 7536 20 5 = zU 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block6 : qA 0 7536 20 6 = zU 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block7 : qA 0 7536 20 7 = zU 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block8 : qA 0 7536 20 8 = zU 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block9 : qA 0 7536 20 9 = zU 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block10 : qA 0 7536 20 10 = zU 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20Block11 : qA 0 7536 20 11 = zU 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell20 : qB 0 7536 20 = qF 20 := by
  apply qC 0 7536 20 zU _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell20Block0
  · exact fast01Shell20Block1
  · exact fast01Shell20Block2
  · exact fast01Shell20Block3
  · exact fast01Shell20Block4
  · exact fast01Shell20Block5
  · exact fast01Shell20Block6
  · exact fast01Shell20Block7
  · exact fast01Shell20Block8
  · exact fast01Shell20Block9
  · exact fast01Shell20Block10
  · exact fast01Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell21 : qB 0 7536 21 = qF 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell22 : qB 0 7536 22 = qF 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell23 : qB 0 7536 23 = qF 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell24 : qB 0 7536 24 = qF 24 := by decide +kernel

private def zT : Fin 12 → Ball := ![⟨1684178645093197819831378381544,162619601724949616676087604255,164⟩,⟨-27294029585610,596750754902,184⟩,⟨0,0,26117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block0 : qA 0 7536 25 0 = zT 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block1 : qA 0 7536 25 1 = zT 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block2 : qA 0 7536 25 2 = zT 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block3 : qA 0 7536 25 3 = zT 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block4 : qA 0 7536 25 4 = zT 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block5 : qA 0 7536 25 5 = zT 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block6 : qA 0 7536 25 6 = zT 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block7 : qA 0 7536 25 7 = zT 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block8 : qA 0 7536 25 8 = zT 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block9 : qA 0 7536 25 9 = zT 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block10 : qA 0 7536 25 10 = zT 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25Block11 : qA 0 7536 25 11 = zT 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell25 : qB 0 7536 25 = qF 25 := by
  apply qC 0 7536 25 zT _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell25Block0
  · exact fast01Shell25Block1
  · exact fast01Shell25Block2
  · exact fast01Shell25Block3
  · exact fast01Shell25Block4
  · exact fast01Shell25Block5
  · exact fast01Shell25Block6
  · exact fast01Shell25Block7
  · exact fast01Shell25Block8
  · exact fast01Shell25Block9
  · exact fast01Shell25Block10
  · exact fast01Shell25Block11

private def zS : Fin 12 → Ball := ![⟨69977834575924641047569061632,6495378626394587017765082039,183⟩,⟨-235667205348,5735154103,205⟩,⟨0,0,24200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block0 : qA 0 7536 26 0 = zS 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block1 : qA 0 7536 26 1 = zS 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block2 : qA 0 7536 26 2 = zS 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block3 : qA 0 7536 26 3 = zS 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block4 : qA 0 7536 26 4 = zS 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block5 : qA 0 7536 26 5 = zS 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block6 : qA 0 7536 26 6 = zS 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block7 : qA 0 7536 26 7 = zS 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block8 : qA 0 7536 26 8 = zS 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block9 : qA 0 7536 26 9 = zS 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block10 : qA 0 7536 26 10 = zS 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26Block11 : qA 0 7536 26 11 = zS 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell26 : qB 0 7536 26 = qF 26 := by
  apply qC 0 7536 26 zS _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell26Block0
  · exact fast01Shell26Block1
  · exact fast01Shell26Block2
  · exact fast01Shell26Block3
  · exact fast01Shell26Block4
  · exact fast01Shell26Block5
  · exact fast01Shell26Block6
  · exact fast01Shell26Block7
  · exact fast01Shell26Block8
  · exact fast01Shell26Block9
  · exact fast01Shell26Block10
  · exact fast01Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell27 : qB 0 7536 27 = qF 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell28 : qB 0 7536 28 = qF 28 := by decide +kernel

private def zR : Fin 12 → Ball := ![⟨5061816197791100129623323,420968700684534254336181,262⟩,⟨-153008,4700,294⟩,⟨0,0,38346⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block0 : qA 0 7536 29 0 = zR 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block1 : qA 0 7536 29 1 = zR 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block2 : qA 0 7536 29 2 = zR 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block3 : qA 0 7536 29 3 = zR 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block4 : qA 0 7536 29 4 = zR 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block5 : qA 0 7536 29 5 = zR 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block6 : qA 0 7536 29 6 = zR 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block7 : qA 0 7536 29 7 = zR 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block8 : qA 0 7536 29 8 = zR 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block9 : qA 0 7536 29 9 = zR 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block10 : qA 0 7536 29 10 = zR 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29Block11 : qA 0 7536 29 11 = zR 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell29 : qB 0 7536 29 = qF 29 := by
  apply qC 0 7536 29 zR _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell29Block0
  · exact fast01Shell29Block1
  · exact fast01Shell29Block2
  · exact fast01Shell29Block3
  · exact fast01Shell29Block4
  · exact fast01Shell29Block5
  · exact fast01Shell29Block6
  · exact fast01Shell29Block7
  · exact fast01Shell29Block8
  · exact fast01Shell29Block9
  · exact fast01Shell29Block10
  · exact fast01Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell30 : qB 0 7536 30 = qF 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell31 : qB 0 7536 31 = qF 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zQ : Fin 12 → Ball := ![⟨370072020733229274957,27877596291279162526,392⟩,⟨0,0,446⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block0 : qA 0 7536 32 0 = zQ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block1 : qA 0 7536 32 1 = zQ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block2 : qA 0 7536 32 2 = zQ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block3 : qA 0 7536 32 3 = zQ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block4 : qA 0 7536 32 4 = zQ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block5 : qA 0 7536 32 5 = zQ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block6 : qA 0 7536 32 6 = zQ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block7 : qA 0 7536 32 7 = zQ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block8 : qA 0 7536 32 8 = zQ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block9 : qA 0 7536 32 9 = zQ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block10 : qA 0 7536 32 10 = zQ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32Block11 : qA 0 7536 32 11 = zQ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell32 : qB 0 7536 32 = qF 32 := by
  apply qC 0 7536 32 zQ _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell32Block0
  · exact fast01Shell32Block1
  · exact fast01Shell32Block2
  · exact fast01Shell32Block3
  · exact fast01Shell32Block4
  · exact fast01Shell32Block5
  · exact fast01Shell32Block6
  · exact fast01Shell32Block7
  · exact fast01Shell32Block8
  · exact fast01Shell32Block9
  · exact fast01Shell32Block10
  · exact fast01Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell33 : qB 0 7536 33 = qF 33 := by decide +kernel

private def zP : Fin 12 → Ball := ![⟨650283093145140421,46091064301162764,528⟩,⟨0,0,601⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block0 : qA 0 7536 34 0 = zP 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block1 : qA 0 7536 34 1 = zP 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block2 : qA 0 7536 34 2 = zP 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block3 : qA 0 7536 34 3 = zP 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block4 : qA 0 7536 34 4 = zP 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block5 : qA 0 7536 34 5 = zP 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block6 : qA 0 7536 34 6 = zP 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block7 : qA 0 7536 34 7 = zP 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block8 : qA 0 7536 34 8 = zP 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block9 : qA 0 7536 34 9 = zP 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block10 : qA 0 7536 34 10 = zP 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34Block11 : qA 0 7536 34 11 = zP 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell34 : qB 0 7536 34 = qF 34 := by
  apply qC 0 7536 34 zP _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell34Block0
  · exact fast01Shell34Block1
  · exact fast01Shell34Block2
  · exact fast01Shell34Block3
  · exact fast01Shell34Block4
  · exact fast01Shell34Block5
  · exact fast01Shell34Block6
  · exact fast01Shell34Block7
  · exact fast01Shell34Block8
  · exact fast01Shell34Block9
  · exact fast01Shell34Block10
  · exact fast01Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell35 : qB 0 7536 35 = qF 35 := by decide +kernel

private def zO : Fin 12 → Ball := ![⟨1146624753699469,76736225565995,720⟩,⟨0,0,615⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block0 : qA 0 7536 36 0 = zO 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block1 : qA 0 7536 36 1 = zO 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block2 : qA 0 7536 36 2 = zO 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block3 : qA 0 7536 36 3 = zO 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block4 : qA 0 7536 36 4 = zO 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block5 : qA 0 7536 36 5 = zO 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block6 : qA 0 7536 36 6 = zO 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block7 : qA 0 7536 36 7 = zO 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block8 : qA 0 7536 36 8 = zO 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block9 : qA 0 7536 36 9 = zO 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block10 : qA 0 7536 36 10 = zO 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36Block11 : qA 0 7536 36 11 = zO 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell36 : qB 0 7536 36 = qF 36 := by
  apply qC 0 7536 36 zO _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell36Block0
  · exact fast01Shell36Block1
  · exact fast01Shell36Block2
  · exact fast01Shell36Block3
  · exact fast01Shell36Block4
  · exact fast01Shell36Block5
  · exact fast01Shell36Block6
  · exact fast01Shell36Block7
  · exact fast01Shell36Block8
  · exact fast01Shell36Block9
  · exact fast01Shell36Block10
  · exact fast01Shell36Block11

private def zN : Fin 12 → Ball := ![⟨48205113958450,3138497847617,846⟩,⟨0,0,487⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block0 : qA 0 7536 37 0 = zN 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block1 : qA 0 7536 37 1 = zN 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block2 : qA 0 7536 37 2 = zN 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block3 : qA 0 7536 37 3 = zN 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block4 : qA 0 7536 37 4 = zN 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block5 : qA 0 7536 37 5 = zN 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block6 : qA 0 7536 37 6 = zN 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block7 : qA 0 7536 37 7 = zN 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block8 : qA 0 7536 37 8 = zN 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block9 : qA 0 7536 37 9 = zN 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block10 : qA 0 7536 37 10 = zN 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37Block11 : qA 0 7536 37 11 = zN 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell37 : qB 0 7536 37 = qF 37 := by
  apply qC 0 7536 37 zN _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell37Block0
  · exact fast01Shell37Block1
  · exact fast01Shell37Block2
  · exact fast01Shell37Block3
  · exact fast01Shell37Block4
  · exact fast01Shell37Block5
  · exact fast01Shell37Block6
  · exact fast01Shell37Block7
  · exact fast01Shell37Block8
  · exact fast01Shell37Block9
  · exact fast01Shell37Block10
  · exact fast01Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell38 : qB 0 7536 38 = qF 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell39 : qB 0 7536 39 = qF 39 := by decide +kernel

private def zM : Fin 12 → Ball := ![⟨3597076769,216561965,1406⟩,⟨0,0,375⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block0 : qA 0 7536 40 0 = zM 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block1 : qA 0 7536 40 1 = zM 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block2 : qA 0 7536 40 2 = zM 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block3 : qA 0 7536 40 3 = zM 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block4 : qA 0 7536 40 4 = zM 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block5 : qA 0 7536 40 5 = zM 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block6 : qA 0 7536 40 6 = zM 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block7 : qA 0 7536 40 7 = zM 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block8 : qA 0 7536 40 8 = zM 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block9 : qA 0 7536 40 9 = zM 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block10 : qA 0 7536 40 10 = zM 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40Block11 : qA 0 7536 40 11 = zM 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell40 : qB 0 7536 40 = qF 40 := by
  apply qC 0 7536 40 zM _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell40Block0
  · exact fast01Shell40Block1
  · exact fast01Shell40Block2
  · exact fast01Shell40Block3
  · exact fast01Shell40Block4
  · exact fast01Shell40Block5
  · exact fast01Shell40Block6
  · exact fast01Shell40Block7
  · exact fast01Shell40Block8
  · exact fast01Shell40Block9
  · exact fast01Shell40Block10
  · exact fast01Shell40Block11

private def zL : Fin 12 → Ball := ![⟨151634653,8905624,1662⟩,⟨0,0,605⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block0 : qA 0 7536 41 0 = zL 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block1 : qA 0 7536 41 1 = zL 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block2 : qA 0 7536 41 2 = zL 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block3 : qA 0 7536 41 3 = zL 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block4 : qA 0 7536 41 4 = zL 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block5 : qA 0 7536 41 5 = zL 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block6 : qA 0 7536 41 6 = zL 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block7 : qA 0 7536 41 7 = zL 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block8 : qA 0 7536 41 8 = zL 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block9 : qA 0 7536 41 9 = zL 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block10 : qA 0 7536 41 10 = zL 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41Block11 : qA 0 7536 41 11 = zL 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell41 : qB 0 7536 41 = qF 41 := by
  apply qC 0 7536 41 zL _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell41Block0
  · exact fast01Shell41Block1
  · exact fast01Shell41Block2
  · exact fast01Shell41Block3
  · exact fast01Shell41Block4
  · exact fast01Shell41Block5
  · exact fast01Shell41Block6
  · exact fast01Shell41Block7
  · exact fast01Shell41Block8
  · exact fast01Shell41Block9
  · exact fast01Shell41Block10
  · exact fast01Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell42 : qB 0 7536 42 = qF 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell43 : qB 0 7536 43 = qF 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell44 : qB 0 7536 44 = qF 44 := by decide +kernel

private def zK : Fin 12 → Ball := ![⟨400,25,3370⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block0 : qA 0 7536 45 0 = zK 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block1 : qA 0 7536 45 1 = zK 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block2 : qA 0 7536 45 2 = zK 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block3 : qA 0 7536 45 3 = zK 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block4 : qA 0 7536 45 4 = zK 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block5 : qA 0 7536 45 5 = zK 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block6 : qA 0 7536 45 6 = zK 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block7 : qA 0 7536 45 7 = zK 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block8 : qA 0 7536 45 8 = zK 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block9 : qA 0 7536 45 9 = zK 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block10 : qA 0 7536 45 10 = zK 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45Block11 : qA 0 7536 45 11 = zK 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell45 : qB 0 7536 45 = qF 45 := by
  apply qC 0 7536 45 zK _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell45Block0
  · exact fast01Shell45Block1
  · exact fast01Shell45Block2
  · exact fast01Shell45Block3
  · exact fast01Shell45Block4
  · exact fast01Shell45Block5
  · exact fast01Shell45Block6
  · exact fast01Shell45Block7
  · exact fast01Shell45Block8
  · exact fast01Shell45Block9
  · exact fast01Shell45Block10
  · exact fast01Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell46 : qB 0 7536 46 = qF 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell47 : qB 0 7536 47 = qF 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell48 : qB 0 7536 48 = qF 48 := by decide +kernel

private def zJ : Fin 12 → Ball := ![⟨0,0,5540⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block0 : qA 0 7536 49 0 = zJ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block1 : qA 0 7536 49 1 = zJ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block2 : qA 0 7536 49 2 = zJ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block3 : qA 0 7536 49 3 = zJ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block4 : qA 0 7536 49 4 = zJ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block5 : qA 0 7536 49 5 = zJ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block6 : qA 0 7536 49 6 = zJ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block7 : qA 0 7536 49 7 = zJ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block8 : qA 0 7536 49 8 = zJ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block9 : qA 0 7536 49 9 = zJ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block10 : qA 0 7536 49 10 = zJ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49Block11 : qA 0 7536 49 11 = zJ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell49 : qB 0 7536 49 = qF 49 := by
  apply qC 0 7536 49 zJ _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell49Block0
  · exact fast01Shell49Block1
  · exact fast01Shell49Block2
  · exact fast01Shell49Block3
  · exact fast01Shell49Block4
  · exact fast01Shell49Block5
  · exact fast01Shell49Block6
  · exact fast01Shell49Block7
  · exact fast01Shell49Block8
  · exact fast01Shell49Block9
  · exact fast01Shell49Block10
  · exact fast01Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zI : Fin 12 → Ball := ![⟨0,0,6215⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block0 : qA 0 7536 50 0 = zI 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block1 : qA 0 7536 50 1 = zI 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block2 : qA 0 7536 50 2 = zI 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block3 : qA 0 7536 50 3 = zI 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block4 : qA 0 7536 50 4 = zI 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block5 : qA 0 7536 50 5 = zI 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block6 : qA 0 7536 50 6 = zI 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block7 : qA 0 7536 50 7 = zI 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block8 : qA 0 7536 50 8 = zI 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block9 : qA 0 7536 50 9 = zI 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block10 : qA 0 7536 50 10 = zI 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50Block11 : qA 0 7536 50 11 = zI 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell50 : qB 0 7536 50 = qF 50 := by
  apply qC 0 7536 50 zI _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell50Block0
  · exact fast01Shell50Block1
  · exact fast01Shell50Block2
  · exact fast01Shell50Block3
  · exact fast01Shell50Block4
  · exact fast01Shell50Block5
  · exact fast01Shell50Block6
  · exact fast01Shell50Block7
  · exact fast01Shell50Block8
  · exact fast01Shell50Block9
  · exact fast01Shell50Block10
  · exact fast01Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell51 : qB 0 7536 51 = qF 51 := by decide +kernel

private def zH : Fin 12 → Ball := ![⟨0,0,5765⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block0 : qA 0 7536 52 0 = zH 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block1 : qA 0 7536 52 1 = zH 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block2 : qA 0 7536 52 2 = zH 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block3 : qA 0 7536 52 3 = zH 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block4 : qA 0 7536 52 4 = zH 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block5 : qA 0 7536 52 5 = zH 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block6 : qA 0 7536 52 6 = zH 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block7 : qA 0 7536 52 7 = zH 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block8 : qA 0 7536 52 8 = zH 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block9 : qA 0 7536 52 9 = zH 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block10 : qA 0 7536 52 10 = zH 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52Block11 : qA 0 7536 52 11 = zH 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell52 : qB 0 7536 52 = qF 52 := by
  apply qC 0 7536 52 zH _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell52Block0
  · exact fast01Shell52Block1
  · exact fast01Shell52Block2
  · exact fast01Shell52Block3
  · exact fast01Shell52Block4
  · exact fast01Shell52Block5
  · exact fast01Shell52Block6
  · exact fast01Shell52Block7
  · exact fast01Shell52Block8
  · exact fast01Shell52Block9
  · exact fast01Shell52Block10
  · exact fast01Shell52Block11

private def zG : Fin 12 → Ball := ![⟨0,0,6993⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block0 : qA 0 7536 53 0 = zG 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block1 : qA 0 7536 53 1 = zG 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block2 : qA 0 7536 53 2 = zG 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block3 : qA 0 7536 53 3 = zG 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block4 : qA 0 7536 53 4 = zG 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block5 : qA 0 7536 53 5 = zG 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block6 : qA 0 7536 53 6 = zG 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block7 : qA 0 7536 53 7 = zG 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block8 : qA 0 7536 53 8 = zG 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block9 : qA 0 7536 53 9 = zG 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block10 : qA 0 7536 53 10 = zG 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53Block11 : qA 0 7536 53 11 = zG 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell53 : qB 0 7536 53 = qF 53 := by
  apply qC 0 7536 53 zG _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell53Block0
  · exact fast01Shell53Block1
  · exact fast01Shell53Block2
  · exact fast01Shell53Block3
  · exact fast01Shell53Block4
  · exact fast01Shell53Block5
  · exact fast01Shell53Block6
  · exact fast01Shell53Block7
  · exact fast01Shell53Block8
  · exact fast01Shell53Block9
  · exact fast01Shell53Block10
  · exact fast01Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell54 : qB 0 7536 54 = qF 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell55 : qB 0 7536 55 = qF 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell56 : qB 0 7536 56 = qF 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell57 : qB 0 7536 57 = qF 57 := by decide +kernel

private def zF : Fin 12 → Ball := ![⟨0,0,9379⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block0 : qA 0 7536 58 0 = zF 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block1 : qA 0 7536 58 1 = zF 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block2 : qA 0 7536 58 2 = zF 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block3 : qA 0 7536 58 3 = zF 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block4 : qA 0 7536 58 4 = zF 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block5 : qA 0 7536 58 5 = zF 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block6 : qA 0 7536 58 6 = zF 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block7 : qA 0 7536 58 7 = zF 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block8 : qA 0 7536 58 8 = zF 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block9 : qA 0 7536 58 9 = zF 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block10 : qA 0 7536 58 10 = zF 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58Block11 : qA 0 7536 58 11 = zF 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell58 : qB 0 7536 58 = qF 58 := by
  apply qC 0 7536 58 zF _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast01Shell58Block0
  · exact fast01Shell58Block1
  · exact fast01Shell58Block2
  · exact fast01Shell58Block3
  · exact fast01Shell58Block4
  · exact fast01Shell58Block5
  · exact fast01Shell58Block6
  · exact fast01Shell58Block7
  · exact fast01Shell58Block8
  · exact fast01Shell58Block9
  · exact fast01Shell58Block10
  · exact fast01Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell59 : qB 0 7536 59 = qF 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shell60 : qB 0 7536 60 = qF 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast01Shells_correct : ∀ n : Fin 61, qB 0 7536 n.val = qF n := by
  intro n
  fin_cases n
  · exact fast01Shell0
  · exact fast01Shell1
  · exact fast01Shell2
  · exact fast01Shell3
  · exact fast01Shell4
  · exact fast01Shell5
  · exact fast01Shell6
  · exact fast01Shell7
  · exact fast01Shell8
  · exact fast01Shell9
  · exact fast01Shell10
  · exact fast01Shell11
  · exact fast01Shell12
  · exact fast01Shell13
  · exact fast01Shell14
  · exact fast01Shell15
  · exact fast01Shell16
  · exact fast01Shell17
  · exact fast01Shell18
  · exact fast01Shell19
  · exact fast01Shell20
  · exact fast01Shell21
  · exact fast01Shell22
  · exact fast01Shell23
  · exact fast01Shell24
  · exact fast01Shell25
  · exact fast01Shell26
  · exact fast01Shell27
  · exact fast01Shell28
  · exact fast01Shell29
  · exact fast01Shell30
  · exact fast01Shell31
  · exact fast01Shell32
  · exact fast01Shell33
  · exact fast01Shell34
  · exact fast01Shell35
  · exact fast01Shell36
  · exact fast01Shell37
  · exact fast01Shell38
  · exact fast01Shell39
  · exact fast01Shell40
  · exact fast01Shell41
  · exact fast01Shell42
  · exact fast01Shell43
  · exact fast01Shell44
  · exact fast01Shell45
  · exact fast01Shell46
  · exact fast01Shell47
  · exact fast01Shell48
  · exact fast01Shell49
  · exact fast01Shell50
  · exact fast01Shell51
  · exact fast01Shell52
  · exact fast01Shell53
  · exact fast01Shell54
  · exact fast01Shell55
  · exact fast01Shell56
  · exact fast01Shell57
  · exact fast01Shell58
  · exact fast01Shell59
  · exact fast01Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert01 : endpointGuard 0 0 true := by
  have h := endpointSum_eq_table 0 7536 qF fast01Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 0 true = 7536 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def qE : Fin 61 → Ball := ![⟨0,0,0⟩,⟨1955542138069774419594728062215096564519901019120992315539963024,30165265001668658004944247102929217423021793555918290794510867756,11858548⟩,⟨-1974737705433988384948680310504462819328932121990425771620968688,-4553085513980445744463708148249390690715136476696493662972046608,8511104⟩,⟨0,0,0⟩,⟨19888172902307444724215201580337753700927518272067964941305984,17288950595133264957088859976523876719116616275836009238460096,6108864⟩,⟨-698453490429068002175722715791657156418894813428100891003176,-470278892889326017732652191829381911003166069222704743604400,11972576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-191056688075170126811727383311691747953386030084734934016,-77723675193207212662945378806762912656017511146325006592,4545024⟩,⟨9506337012428740786483046707425785261871131314686058920,3422120154474901499686243124691150918288677226472079784,9823680⟩,⟨259838846815850675534946286596877232984233591709923616,83910479532371102407817765038005065127348771649488896,9166080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-70467843900939476773742549739473750697638643864344,-17402818369009451718284330331309702261955936679656,122635688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5032575904138153787012362553174541943929414656,1006676754306274769284697504499088620917155840,3960832⟩,⟨258122995170200303828084570495178715048710600,48559873022516597940045895980373584640388136,6837992⟩,⟨-10622473273685263770575647246870729054029072,-1886149652318297433197034997580519152882032,8042976⟩,⟨0,0,0⟩,⟨-12381308867401062053617019894517495441024,-1976534405482474842742320300655726555648,7490560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2870591123069731064281967826129564,-365950734294146293599455160037740,49228608⟩,⟨264814884787264916388034861840128,32452273945093953757469868543072,108505152⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1651936453180579506228373968,181375245399040516890794480,13639552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1509549584415202541322240,-150122583056734367178752,3694592⟩,⟨0,0,0⟩,⟨-3337979038045735587168,-312335801792674831584,6280288⟩,⟨0,0,0⟩,⟨5924652536264928768,523433347414721856,7418304⟩,⟨415585959500531640,35719639148685808,12271512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12857705720832,1021900963328,6888448⟩,⟨-1838007863440,-142503368784,30282784⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1918728,-63504,16515576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,57873704⟩,⟨0,0,46270224⟩,⟨0,0,0⟩,⟨0,0,99464960⟩,⟨0,0,78292208⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,14058080⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell0 : qB 0 9948 0 = qE 0 := by decide +kernel

private def fast02Blocks1 : Fin 12 → Ball := ![⟨-2128281497439792910748898882650360522602350672435251784090258607,10959271820654295251228147813022703271606717970642396396099145807,1135⟩,⟨2970943009914878082546319922991554593897575582826290561552720488,-5136563915754012460755348866994293418701300654753476568446589257,608⟩,⟨-484708302016494378304081908955722558838185266691967604156274772,1838887947253892891217506368766715132286171578024256668355715019,436⟩,⟨135688269666127008200700786993748728154513871210047340503690004,-132567514086100753241389074089820533893453451642899902716523162,166⟩,⟨-4798644421608265542618479929115649214492539412932966535781462,12312421938444873003860786204633707915155687773121471569310032,354⟩,⟨42787346160724771832821342431091341603994157806473589827699,-24625494184970268133681332853080348946036570920222412379979,405⟩,⟨-88532767665746066440049785638993026445505223438919169153,115904972942739348748708047751727712704578537412524438696,1424⟩,⟨941014237258063439008850194383583436287198745505177,-143275126801986024923356539817930737022310293254899,1831⟩,⟨-4515763867736463597623944454441744469602290282,2438871667434766845606690420448474037941228946,15884⟩,⟨108478844816042581024346236041901640,37328036096558311950647594659176320,23790⟩,⟨-2144979387409468244879976,-40210733541878652550584,1223776⟩,⟨0,0,1694828⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block0 : qA 0 9948 1 0 = fast02Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block1 : qA 0 9948 1 1 = fast02Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block2 : qA 0 9948 1 2 = fast02Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block3 : qA 0 9948 1 3 = fast02Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block4 : qA 0 9948 1 4 = fast02Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block5 : qA 0 9948 1 5 = fast02Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block6 : qA 0 9948 1 6 = fast02Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block7 : qA 0 9948 1 7 = fast02Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block8 : qA 0 9948 1 8 = fast02Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block9 : qA 0 9948 1 9 = fast02Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block10 : qA 0 9948 1 10 = fast02Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1Block11 : qA 0 9948 1 11 = fast02Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell1 : qB 0 9948 1 = qE 1 := by
  apply qC 0 9948 1 fast02Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell1Block0
  · exact fast02Shell1Block1
  · exact fast02Shell1Block2
  · exact fast02Shell1Block3
  · exact fast02Shell1Block4
  · exact fast02Shell1Block5
  · exact fast02Shell1Block6
  · exact fast02Shell1Block7
  · exact fast02Shell1Block8
  · exact fast02Shell1Block9
  · exact fast02Shell1Block10
  · exact fast02Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast02Blocks2 : Fin 12 → Ball := ![⟨116699224079364733900582865990592339363748861024842987621826781,315270337160037746244354564845253361511396312981907134445336338,96⟩,⟨6161529392209042381837064797310850127801894737010316495475227,-32963327204979975399404274544920122924961775336801542509090280,73⟩,⟨556666036848995548804697305387316872864573274053792727581897,2268718359453838868080933527531072529813172983423824025962770,145⟩,⟨3688113576049701752440805021023436862844962276688177062304,-7909452689932047276079292331292555523573407979145641391327,155⟩,⟨-1032496124994694429878608164558577907019604050020820942,25762072509477221081555764912414494738013378476886256715,401⟩,⟨121577926517114835400289084977787054287847344673747,-116328925595172385570369700402477952898972958305004,482⟩,⟨-405507234468060372883721802904945705369210922,811600705565480051889305941257136408706521892,3305⟩,⟨19485644764416399780440915041279299,-5620694994638409331880125626681407,4315⟩,⟨-314393283961181291556848,212100587244796607143216,214500⟩,⟨0,0,308472⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block0 : qA 0 9948 2 0 = fast02Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block1 : qA 0 9948 2 1 = fast02Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block2 : qA 0 9948 2 2 = fast02Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block3 : qA 0 9948 2 3 = fast02Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block4 : qA 0 9948 2 4 = fast02Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block5 : qA 0 9948 2 5 = fast02Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block6 : qA 0 9948 2 6 = fast02Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block7 : qA 0 9948 2 7 = fast02Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block8 : qA 0 9948 2 8 = fast02Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block9 : qA 0 9948 2 9 = fast02Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block10 : qA 0 9948 2 10 = fast02Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2Block11 : qA 0 9948 2 11 = fast02Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell2 : qB 0 9948 2 = qE 2 := by
  apply qC 0 9948 2 fast02Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell2Block0
  · exact fast02Shell2Block1
  · exact fast02Shell2Block2
  · exact fast02Shell2Block3
  · exact fast02Shell2Block4
  · exact fast02Shell2Block5
  · exact fast02Shell2Block6
  · exact fast02Shell2Block7
  · exact fast02Shell2Block8
  · exact fast02Shell2Block9
  · exact fast02Shell2Block10
  · exact fast02Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell3 : qB 0 9948 3 = qE 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast02Blocks4 : Fin 12 → Ball := ![⟨311020240328731611192094917451850883134670561236187623274270,271654950862046127662184196099197621574739260420439332133736,71⟩,⟨-270006648349158407226936235852627718538212609766712338129,-1518929605832956536950339355013326958913863800584489496124,72⟩,⟨2467912401372638405374149434857869153929315420765628173,3831821924540789745549816068068212397268046796912409389,157⟩,⟨5769974602137647995767114846509030210861840484593,-29180605569683444774946844896333858940890777382848,171⟩,⟨23790451519083674844228747545306203394812123,158609217478140641278360586724749378012500639,736⟩,⟨2247902329240383788007021172464464,-2792761222618902970691201031822257,943⟩,⟨-23934168464866132117588,62624569525999686008404,41054⟩,⟨0,0,52247⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block0 : qA 0 9948 4 0 = fast02Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block1 : qA 0 9948 4 1 = fast02Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block2 : qA 0 9948 4 2 = fast02Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block3 : qA 0 9948 4 3 = fast02Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block4 : qA 0 9948 4 4 = fast02Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block5 : qA 0 9948 4 5 = fast02Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block6 : qA 0 9948 4 6 = fast02Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block7 : qA 0 9948 4 7 = fast02Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block8 : qA 0 9948 4 8 = fast02Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block9 : qA 0 9948 4 9 = fast02Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block10 : qA 0 9948 4 10 = fast02Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4Block11 : qA 0 9948 4 11 = fast02Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell4 : qB 0 9948 4 = qE 4 := by
  apply qC 0 9948 4 fast02Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell4Block0
  · exact fast02Shell4Block1
  · exact fast02Shell4Block2
  · exact fast02Shell4Block3
  · exact fast02Shell4Block4
  · exact fast02Shell4Block5
  · exact fast02Shell4Block6
  · exact fast02Shell4Block7
  · exact fast02Shell4Block8
  · exact fast02Shell4Block9
  · exact fast02Shell4Block10
  · exact fast02Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast02Blocks5 : Fin 12 → Ball := ![⟨12475388719372107134501321158211385695323289472829994057284,8408765902876009697397723229463787514037376558727915125466,72⟩,⟨-3009113898956088356697981073409996588951092968393147648,-10934035173374162140206098701122851580321228998845383647,72⟩,⟨4152188501332208993941116292996638374033423026748145,5505322950877658310540338104185524452855608873939629,166⟩,⟨276231843452991734708761137502120195724668685,-1907525272650761833308807688012365756740868781,185⟩,⟨83692672004889022937772013263028264203,439897944828660353189465809329749700081,1171⟩,⟨11313746563693264606039467,-14839854996107689958700945,1534⟩,⟨-220470719365,613019466847,171300⟩,⟨0,0,39296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block0 : qA 0 9948 5 0 = fast02Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block1 : qA 0 9948 5 1 = fast02Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block2 : qA 0 9948 5 2 = fast02Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block3 : qA 0 9948 5 3 = fast02Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block4 : qA 0 9948 5 4 = fast02Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block5 : qA 0 9948 5 5 = fast02Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block6 : qA 0 9948 5 6 = fast02Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block7 : qA 0 9948 5 7 = fast02Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block8 : qA 0 9948 5 8 = fast02Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block9 : qA 0 9948 5 9 = fast02Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block10 : qA 0 9948 5 10 = fast02Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5Block11 : qA 0 9948 5 11 = fast02Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell5 : qB 0 9948 5 = qE 5 := by
  apply qC 0 9948 5 fast02Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell5Block0
  · exact fast02Shell5Block1
  · exact fast02Shell5Block2
  · exact fast02Shell5Block3
  · exact fast02Shell5Block4
  · exact fast02Shell5Block5
  · exact fast02Shell5Block6
  · exact fast02Shell5Block7
  · exact fast02Shell5Block8
  · exact fast02Shell5Block9
  · exact fast02Shell5Block10
  · exact fast02Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell6 : qB 0 9948 6 = qE 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell7 : qB 0 9948 7 = qE 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast02Blocks8 : Fin 12 → Ball := ![⟨746317317632469681547355806077004656091223362091348107,303612913875358937397067852753942478255238126945921981,73⟩,⟨-2129858391869430920536209960717670044024137822349,-4807672421834647393924999371071997600870648915632,76⟩,⟨19555495741833352249128458503737114885079705,20528571715588853224813260310273593786931877,227⟩,⟨41468945120593704786761413139481,-632395015478530300683037625276094,267⟩,⟨2899813210965766750892,11491295340590456669925,7366⟩,⟨0,0,9745⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block0 : qA 0 9948 8 0 = fast02Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block1 : qA 0 9948 8 1 = fast02Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block2 : qA 0 9948 8 2 = fast02Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block3 : qA 0 9948 8 3 = fast02Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block4 : qA 0 9948 8 4 = fast02Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block5 : qA 0 9948 8 5 = fast02Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block6 : qA 0 9948 8 6 = fast02Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block7 : qA 0 9948 8 7 = fast02Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block8 : qA 0 9948 8 8 = fast02Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block9 : qA 0 9948 8 9 = fast02Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block10 : qA 0 9948 8 10 = fast02Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8Block11 : qA 0 9948 8 11 = fast02Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell8 : qB 0 9948 8 = qE 8 := by
  apply qC 0 9948 8 fast02Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell8Block0
  · exact fast02Shell8Block1
  · exact fast02Shell8Block2
  · exact fast02Shell8Block3
  · exact fast02Shell8Block4
  · exact fast02Shell8Block5
  · exact fast02Shell8Block6
  · exact fast02Shell8Block7
  · exact fast02Shell8Block8
  · exact fast02Shell8Block9
  · exact fast02Shell8Block10
  · exact fast02Shell8Block11

private def fast02Blocks9 : Fin 12 → Ball := ![⟨29340564469504728985008056864009021623389618245202927,10562137220582203381913269989773533997549314915864266,76⟩,⟨-18134881333990655224630068374773407676636519037,-37978409101150112227580239380519705921002019543,78⟩,⟨33212371335581219682741773437205167297044,33383878341728666630100589805713154568559,266⟩,⟨2310036442422364309412377549,-45382673047565218517065115229,318⟩,⟨9374356511289847,35497426127788613,14755⟩,⟨0,0,14827⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block0 : qA 0 9948 9 0 = fast02Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block1 : qA 0 9948 9 1 = fast02Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block2 : qA 0 9948 9 2 = fast02Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block3 : qA 0 9948 9 3 = fast02Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block4 : qA 0 9948 9 4 = fast02Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block5 : qA 0 9948 9 5 = fast02Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block6 : qA 0 9948 9 6 = fast02Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block7 : qA 0 9948 9 7 = fast02Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block8 : qA 0 9948 9 8 = fast02Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block9 : qA 0 9948 9 9 = fast02Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block10 : qA 0 9948 9 10 = fast02Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9Block11 : qA 0 9948 9 11 = fast02Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell9 : qB 0 9948 9 = qE 9 := by
  apply qC 0 9948 9 fast02Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell9Block0
  · exact fast02Shell9Block1
  · exact fast02Shell9Block2
  · exact fast02Shell9Block3
  · exact fast02Shell9Block4
  · exact fast02Shell9Block5
  · exact fast02Shell9Block6
  · exact fast02Shell9Block7
  · exact fast02Shell9Block8
  · exact fast02Shell9Block9
  · exact fast02Shell9Block10
  · exact fast02Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zE : Fin 12 → Ball := ![⟨1159995005688506734361682321924422231457703802526926,374600659075050148480530242821260139187349683746026,76⟩,⟨-153832087303017479390472021478926340158946286,-304019877148821228611140824588550813324832402,80⟩,⟨56798722521562154575848240081276215846,55136089884822678339500300411698588530,319⟩,⟨129082475050996087334385,-3296252438761394980721702,390⟩,⟨30384431288,111082369052,30126⟩,⟨0,0,9929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block0 : qA 0 9948 10 0 = zE 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block1 : qA 0 9948 10 1 = zE 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block2 : qA 0 9948 10 2 = zE 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block3 : qA 0 9948 10 3 = zE 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block4 : qA 0 9948 10 4 = zE 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block5 : qA 0 9948 10 5 = zE 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block6 : qA 0 9948 10 6 = zE 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block7 : qA 0 9948 10 7 = zE 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block8 : qA 0 9948 10 8 = zE 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block9 : qA 0 9948 10 9 = zE 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block10 : qA 0 9948 10 10 = zE 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10Block11 : qA 0 9948 10 11 = zE 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell10 : qB 0 9948 10 = qE 10 := by
  apply qC 0 9948 10 zE _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell10Block0
  · exact fast02Shell10Block1
  · exact fast02Shell10Block2
  · exact fast02Shell10Block3
  · exact fast02Shell10Block4
  · exact fast02Shell10Block5
  · exact fast02Shell10Block6
  · exact fast02Shell10Block7
  · exact fast02Shell10Block8
  · exact fast02Shell10Block9
  · exact fast02Shell10Block10
  · exact fast02Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell11 : qB 0 9948 11 = qE 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell12 : qB 0 9948 12 = qE 12 := by decide +kernel

private def zD : Fin 12 → Ball := ![⟨74020844527712585217013477032249010913131507584,18280271561453089893392235863476224625793810720,82⟩,⟨-93952630916973429827613656861160206122,-165434758522072321883791993013932583831,86⟩,⟨294227336975484131955298588146,265533374183456213272150846950,652⟩,⟨19661458989,-1331537350436,829⟩,⟨0,0,127170⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block0 : qA 0 9948 13 0 = zD 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block1 : qA 0 9948 13 1 = zD 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block2 : qA 0 9948 13 2 = zD 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block3 : qA 0 9948 13 3 = zD 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block4 : qA 0 9948 13 4 = zD 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block5 : qA 0 9948 13 5 = zD 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block6 : qA 0 9948 13 6 = zD 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block7 : qA 0 9948 13 7 = zD 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block8 : qA 0 9948 13 8 = zD 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block9 : qA 0 9948 13 9 = zD 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block10 : qA 0 9948 13 10 = zD 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13Block11 : qA 0 9948 13 11 = zD 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell13 : qB 0 9948 13 = qE 13 := by
  apply qC 0 9948 13 zD _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell13Block0
  · exact fast02Shell13Block1
  · exact fast02Shell13Block2
  · exact fast02Shell13Block3
  · exact fast02Shell13Block4
  · exact fast02Shell13Block5
  · exact fast02Shell13Block6
  · exact fast02Shell13Block7
  · exact fast02Shell13Block8
  · exact fast02Shell13Block9
  · exact fast02Shell13Block10
  · exact fast02Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell14 : qB 0 9948 14 = qE 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell15 : qB 0 9948 15 = qE 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def zC : Fin 12 → Ball := ![⟨4914624906443164365416769863604720423369032,983082767972921262617838485353136170407129,92⟩,⟨-58248557789096516085531451624049,-95699808239618887207944866970174,98⟩,⟨1586958315324645373586,1367808592199927927455,1609⟩,⟨0,0,2069⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block0 : qA 0 9948 16 0 = zC 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block1 : qA 0 9948 16 1 = zC 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block2 : qA 0 9948 16 2 = zC 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block3 : qA 0 9948 16 3 = zC 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block4 : qA 0 9948 16 4 = zC 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block5 : qA 0 9948 16 5 = zC 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block6 : qA 0 9948 16 6 = zC 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block7 : qA 0 9948 16 7 = zC 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block8 : qA 0 9948 16 8 = zC 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block9 : qA 0 9948 16 9 = zC 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block10 : qA 0 9948 16 10 = zC 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16Block11 : qA 0 9948 16 11 = zC 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell16 : qB 0 9948 16 = qE 16 := by
  apply qC 0 9948 16 zC _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell16Block0
  · exact fast02Shell16Block1
  · exact fast02Shell16Block2
  · exact fast02Shell16Block3
  · exact fast02Shell16Block4
  · exact fast02Shell16Block5
  · exact fast02Shell16Block6
  · exact fast02Shell16Block7
  · exact fast02Shell16Block8
  · exact fast02Shell16Block9
  · exact fast02Shell16Block10
  · exact fast02Shell16Block11

private def zB : Fin 12 → Ball := ![⟨200406052151275262379246540926789926833023,37701764769839756118131360435636839081224,95⟩,⟨-498628972351384731386315557512,-805130388284449298743074291684,102⟩,⟨2802263586074321314,2386984514297819457,2237⟩,⟨0,0,2875⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block0 : qA 0 9948 17 0 = zB 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block1 : qA 0 9948 17 1 = zB 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block2 : qA 0 9948 17 2 = zB 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block3 : qA 0 9948 17 3 = zB 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block4 : qA 0 9948 17 4 = zB 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block5 : qA 0 9948 17 5 = zB 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block6 : qA 0 9948 17 6 = zB 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block7 : qA 0 9948 17 7 = zB 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block8 : qA 0 9948 17 8 = zB 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block9 : qA 0 9948 17 9 = zB 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block10 : qA 0 9948 17 10 = zB 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17Block11 : qA 0 9948 17 11 = zB 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell17 : qB 0 9948 17 = qE 17 := by
  apply qC 0 9948 17 zB _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell17Block0
  · exact fast02Shell17Block1
  · exact fast02Shell17Block2
  · exact fast02Shell17Block3
  · exact fast02Shell17Block4
  · exact fast02Shell17Block5
  · exact fast02Shell17Block6
  · exact fast02Shell17Block7
  · exact fast02Shell17Block8
  · exact fast02Shell17Block9
  · exact fast02Shell17Block10
  · exact fast02Shell17Block11

private def zA : Fin 12 → Ball := ![⟨8196352834637967617174537047357136079812,1455362386054869076668441109868584285048,101⟩,⟨-4276436174814195912813362915,-6800069571967671209372996513,108⟩,⟨4962499141059360,4182930695465232,3139⟩,⟨0,0,2858⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block0 : qA 0 9948 18 0 = zA 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block1 : qA 0 9948 18 1 = zA 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block2 : qA 0 9948 18 2 = zA 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block3 : qA 0 9948 18 3 = zA 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block4 : qA 0 9948 18 4 = zA 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block5 : qA 0 9948 18 5 = zA 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block6 : qA 0 9948 18 6 = zA 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block7 : qA 0 9948 18 7 = zA 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block8 : qA 0 9948 18 8 = zA 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block9 : qA 0 9948 18 9 = zA 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block10 : qA 0 9948 18 10 = zA 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18Block11 : qA 0 9948 18 11 = zA 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell18 : qB 0 9948 18 = qE 18 := by
  apply qC 0 9948 18 zA _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell18Block0
  · exact fast02Shell18Block1
  · exact fast02Shell18Block2
  · exact fast02Shell18Block3
  · exact fast02Shell18Block4
  · exact fast02Shell18Block5
  · exact fast02Shell18Block6
  · exact fast02Shell18Block7
  · exact fast02Shell18Block8
  · exact fast02Shell18Block9
  · exact fast02Shell18Block10
  · exact fast02Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell19 : qB 0 9948 19 = qE 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qz : Fin 12 → Ball := ![⟨13818425075224715819998830444198822694,2205953577547894931983530372226249285,113⟩,⟨-316206586977899034373104,-489973565762192513211843,124⟩,⟨15680969429,12983085946,6308⟩,⟨0,0,1815⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block0 : qA 0 9948 20 0 = qz 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block1 : qA 0 9948 20 1 = qz 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block2 : qA 0 9948 20 2 = qz 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block3 : qA 0 9948 20 3 = qz 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block4 : qA 0 9948 20 4 = qz 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block5 : qA 0 9948 20 5 = qz 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block6 : qA 0 9948 20 6 = qz 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block7 : qA 0 9948 20 7 = qz 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block8 : qA 0 9948 20 8 = qz 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block9 : qA 0 9948 20 9 = qz 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block10 : qA 0 9948 20 10 = qz 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20Block11 : qA 0 9948 20 11 = qz 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell20 : qB 0 9948 20 = qE 20 := by
  apply qC 0 9948 20 qz _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell20Block0
  · exact fast02Shell20Block1
  · exact fast02Shell20Block2
  · exact fast02Shell20Block3
  · exact fast02Shell20Block4
  · exact fast02Shell20Block5
  · exact fast02Shell20Block6
  · exact fast02Shell20Block7
  · exact fast02Shell20Block8
  · exact fast02Shell20Block9
  · exact fast02Shell20Block10
  · exact fast02Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell21 : qB 0 9948 21 = qE 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell22 : qB 0 9948 22 = qE 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell23 : qB 0 9948 23 = qE 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell24 : qB 0 9948 24 = qE 24 := by decide +kernel

private def qy : Fin 12 → Ball := ![⟨1672838649807535600507700108121,213258003667917443099395890728,173⟩,⟨-15261798111542,-22586892883713,196⟩,⟨0,0,28319⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block0 : qA 0 9948 25 0 = qy 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block1 : qA 0 9948 25 1 = qy 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block2 : qA 0 9948 25 2 = qy 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block3 : qA 0 9948 25 3 = qy 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block4 : qA 0 9948 25 4 = qy 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block5 : qA 0 9948 25 5 = qy 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block6 : qA 0 9948 25 6 = qy 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block7 : qA 0 9948 25 7 = qy 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block8 : qA 0 9948 25 8 = qy 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block9 : qA 0 9948 25 9 = qy 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block10 : qA 0 9948 25 10 = qy 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25Block11 : qA 0 9948 25 11 = qy 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell25 : qB 0 9948 25 = qE 25 := by
  apply qC 0 9948 25 qy _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell25Block0
  · exact fast02Shell25Block1
  · exact fast02Shell25Block2
  · exact fast02Shell25Block3
  · exact fast02Shell25Block4
  · exact fast02Shell25Block5
  · exact fast02Shell25Block6
  · exact fast02Shell25Block7
  · exact fast02Shell25Block8
  · exact fast02Shell25Block9
  · exact fast02Shell25Block10
  · exact fast02Shell25Block11

private def qx : Fin 12 → Ball := ![⟨69541723946235534898197745054,8522130762892319983878776387,193⟩,⟨-132432287638,-194627235278,218⟩,⟨0,0,28083⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block0 : qA 0 9948 26 0 = qx 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block1 : qA 0 9948 26 1 = qx 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block2 : qA 0 9948 26 2 = qx 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block3 : qA 0 9948 26 3 = qx 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block4 : qA 0 9948 26 4 = qx 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block5 : qA 0 9948 26 5 = qx 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block6 : qA 0 9948 26 6 = qx 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block7 : qA 0 9948 26 7 = qx 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block8 : qA 0 9948 26 8 = qx 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block9 : qA 0 9948 26 9 = qx 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block10 : qA 0 9948 26 10 = qx 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26Block11 : qA 0 9948 26 11 = qx 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell26 : qB 0 9948 26 = qE 26 := by
  apply qC 0 9948 26 qx _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell26Block0
  · exact fast02Shell26Block1
  · exact fast02Shell26Block2
  · exact fast02Shell26Block3
  · exact fast02Shell26Block4
  · exact fast02Shell26Block5
  · exact fast02Shell26Block6
  · exact fast02Shell26Block7
  · exact fast02Shell26Block8
  · exact fast02Shell26Block9
  · exact fast02Shell26Block10
  · exact fast02Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell27 : qB 0 9948 27 = qE 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell28 : qB 0 9948 28 = qE 28 := by decide +kernel

private def qw : Fin 12 → Ball := ![⟨5036391625550547275173591,552973309143416210158600,277⟩,⟨-87085,-125690,318⟩,⟨0,0,40989⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block0 : qA 0 9948 29 0 = qw 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block1 : qA 0 9948 29 1 = qw 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block2 : qA 0 9948 29 2 = qw 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block3 : qA 0 9948 29 3 = qw 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block4 : qA 0 9948 29 4 = qw 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block5 : qA 0 9948 29 5 = qw 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block6 : qA 0 9948 29 6 = qw 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block7 : qA 0 9948 29 7 = qw 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block8 : qA 0 9948 29 8 = qw 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block9 : qA 0 9948 29 9 = qw 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block10 : qA 0 9948 29 10 = qw 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29Block11 : qA 0 9948 29 11 = qw 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell29 : qB 0 9948 29 = qE 29 := by
  apply qC 0 9948 29 qw _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell29Block0
  · exact fast02Shell29Block1
  · exact fast02Shell29Block2
  · exact fast02Shell29Block3
  · exact fast02Shell29Block4
  · exact fast02Shell29Block5
  · exact fast02Shell29Block6
  · exact fast02Shell29Block7
  · exact fast02Shell29Block8
  · exact fast02Shell29Block9
  · exact fast02Shell29Block10
  · exact fast02Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell30 : qB 0 9948 30 = qE 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell31 : qB 0 9948 31 = qE 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qv : Fin 12 → Ball := ![⟨368542379007617807940,36651021254085538862,419⟩,⟨0,0,483⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block0 : qA 0 9948 32 0 = qv 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block1 : qA 0 9948 32 1 = qv 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block2 : qA 0 9948 32 2 = qv 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block3 : qA 0 9948 32 3 = qv 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block4 : qA 0 9948 32 4 = qv 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block5 : qA 0 9948 32 5 = qv 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block6 : qA 0 9948 32 6 = qv 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block7 : qA 0 9948 32 7 = qv 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block8 : qA 0 9948 32 8 = qv 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block9 : qA 0 9948 32 9 = qv 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block10 : qA 0 9948 32 10 = qv 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32Block11 : qA 0 9948 32 11 = qv 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell32 : qB 0 9948 32 = qE 32 := by
  apply qC 0 9948 32 qv _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell32Block0
  · exact fast02Shell32Block1
  · exact fast02Shell32Block2
  · exact fast02Shell32Block3
  · exact fast02Shell32Block4
  · exact fast02Shell32Block5
  · exact fast02Shell32Block6
  · exact fast02Shell32Block7
  · exact fast02Shell32Block8
  · exact fast02Shell32Block9
  · exact fast02Shell32Block10
  · exact fast02Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell33 : qB 0 9948 33 = qE 33 := by decide +kernel

private def qu : Fin 12 → Ball := ![⟨647899658005771659,60624185130565767,565⟩,⟨0,0,654⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block0 : qA 0 9948 34 0 = qu 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block1 : qA 0 9948 34 1 = qu 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block2 : qA 0 9948 34 2 = qu 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block3 : qA 0 9948 34 3 = qu 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block4 : qA 0 9948 34 4 = qu 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block5 : qA 0 9948 34 5 = qu 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block6 : qA 0 9948 34 6 = qu 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block7 : qA 0 9948 34 7 = qu 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block8 : qA 0 9948 34 8 = qu 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block9 : qA 0 9948 34 9 = qu 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block10 : qA 0 9948 34 10 = qu 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34Block11 : qA 0 9948 34 11 = qu 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell34 : qB 0 9948 34 = qE 34 := by
  apply qC 0 9948 34 qu _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell34Block0
  · exact fast02Shell34Block1
  · exact fast02Shell34Block2
  · exact fast02Shell34Block3
  · exact fast02Shell34Block4
  · exact fast02Shell34Block5
  · exact fast02Shell34Block6
  · exact fast02Shell34Block7
  · exact fast02Shell34Block8
  · exact fast02Shell34Block9
  · exact fast02Shell34Block10
  · exact fast02Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell35 : qB 0 9948 35 = qE 35 := by decide +kernel

private def qt : Fin 12 → Ball := ![⟨1142872788631352,100970938930309,771⟩,⟨0,0,660⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block0 : qA 0 9948 36 0 = qt 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block1 : qA 0 9948 36 1 = qt 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block2 : qA 0 9948 36 2 = qt 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block3 : qA 0 9948 36 3 = qt 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block4 : qA 0 9948 36 4 = qt 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block5 : qA 0 9948 36 5 = qt 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block6 : qA 0 9948 36 6 = qt 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block7 : qA 0 9948 36 7 = qt 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block8 : qA 0 9948 36 8 = qt 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block9 : qA 0 9948 36 9 = qt 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block10 : qA 0 9948 36 10 = qt 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36Block11 : qA 0 9948 36 11 = qt 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell36 : qB 0 9948 36 = qE 36 := by
  apply qC 0 9948 36 qt _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell36Block0
  · exact fast02Shell36Block1
  · exact fast02Shell36Block2
  · exact fast02Shell36Block3
  · exact fast02Shell36Block4
  · exact fast02Shell36Block5
  · exact fast02Shell36Block6
  · exact fast02Shell36Block7
  · exact fast02Shell36Block8
  · exact fast02Shell36Block9
  · exact fast02Shell36Block10
  · exact fast02Shell36Block11

private def qs : Fin 12 → Ball := ![⟨48055730747055,4130393056046,912⟩,⟨0,0,507⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block0 : qA 0 9948 37 0 = qs 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block1 : qA 0 9948 37 1 = qs 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block2 : qA 0 9948 37 2 = qs 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block3 : qA 0 9948 37 3 = qs 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block4 : qA 0 9948 37 4 = qs 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block5 : qA 0 9948 37 5 = qs 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block6 : qA 0 9948 37 6 = qs 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block7 : qA 0 9948 37 7 = qs 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block8 : qA 0 9948 37 8 = qs 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block9 : qA 0 9948 37 9 = qs 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block10 : qA 0 9948 37 10 = qs 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37Block11 : qA 0 9948 37 11 = qs 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell37 : qB 0 9948 37 = qE 37 := by
  apply qC 0 9948 37 qs _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell37Block0
  · exact fast02Shell37Block1
  · exact fast02Shell37Block2
  · exact fast02Shell37Block3
  · exact fast02Shell37Block4
  · exact fast02Shell37Block5
  · exact fast02Shell37Block6
  · exact fast02Shell37Block7
  · exact fast02Shell37Block8
  · exact fast02Shell37Block9
  · exact fast02Shell37Block10
  · exact fast02Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell38 : qB 0 9948 38 = qE 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell39 : qB 0 9948 39 = qE 39 := by decide +kernel

private def qr : Fin 12 → Ball := ![⟨3587529498,285128617,1515⟩,⟨0,0,407⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block0 : qA 0 9948 40 0 = qr 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block1 : qA 0 9948 40 1 = qr 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block2 : qA 0 9948 40 2 = qr 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block3 : qA 0 9948 40 3 = qr 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block4 : qA 0 9948 40 4 = qr 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block5 : qA 0 9948 40 5 = qr 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block6 : qA 0 9948 40 6 = qr 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block7 : qA 0 9948 40 7 = qr 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block8 : qA 0 9948 40 8 = qr 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block9 : qA 0 9948 40 9 = qr 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block10 : qA 0 9948 40 10 = qr 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40Block11 : qA 0 9948 40 11 = qr 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell40 : qB 0 9948 40 = qE 40 := by
  apply qC 0 9948 40 qr _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell40Block0
  · exact fast02Shell40Block1
  · exact fast02Shell40Block2
  · exact fast02Shell40Block3
  · exact fast02Shell40Block4
  · exact fast02Shell40Block5
  · exact fast02Shell40Block6
  · exact fast02Shell40Block7
  · exact fast02Shell40Block8
  · exact fast02Shell40Block9
  · exact fast02Shell40Block10
  · exact fast02Shell40Block11

private def qq : Fin 12 → Ball := ![⟨151251470,11726742,1795⟩,⟨0,0,697⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block0 : qA 0 9948 41 0 = qq 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block1 : qA 0 9948 41 1 = qq 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block2 : qA 0 9948 41 2 = qq 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block3 : qA 0 9948 41 3 = qq 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block4 : qA 0 9948 41 4 = qq 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block5 : qA 0 9948 41 5 = qq 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block6 : qA 0 9948 41 6 = qq 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block7 : qA 0 9948 41 7 = qq 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block8 : qA 0 9948 41 8 = qq 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block9 : qA 0 9948 41 9 = qq 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block10 : qA 0 9948 41 10 = qq 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41Block11 : qA 0 9948 41 11 = qq 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell41 : qB 0 9948 41 = qE 41 := by
  apply qC 0 9948 41 qq _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell41Block0
  · exact fast02Shell41Block1
  · exact fast02Shell41Block2
  · exact fast02Shell41Block3
  · exact fast02Shell41Block4
  · exact fast02Shell41Block5
  · exact fast02Shell41Block6
  · exact fast02Shell41Block7
  · exact fast02Shell41Block8
  · exact fast02Shell41Block9
  · exact fast02Shell41Block10
  · exact fast02Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell42 : qB 0 9948 42 = qE 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell43 : qB 0 9948 43 = qE 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell44 : qB 0 9948 44 = qE 44 := by decide +kernel

private def qp : Fin 12 → Ball := ![⟨423,14,3641⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block0 : qA 0 9948 45 0 = qp 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block1 : qA 0 9948 45 1 = qp 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block2 : qA 0 9948 45 2 = qp 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block3 : qA 0 9948 45 3 = qp 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block4 : qA 0 9948 45 4 = qp 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block5 : qA 0 9948 45 5 = qp 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block6 : qA 0 9948 45 6 = qp 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block7 : qA 0 9948 45 7 = qp 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block8 : qA 0 9948 45 8 = qp 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block9 : qA 0 9948 45 9 = qp 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block10 : qA 0 9948 45 10 = qp 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45Block11 : qA 0 9948 45 11 = qp 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell45 : qB 0 9948 45 = qE 45 := by
  apply qC 0 9948 45 qp _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell45Block0
  · exact fast02Shell45Block1
  · exact fast02Shell45Block2
  · exact fast02Shell45Block3
  · exact fast02Shell45Block4
  · exact fast02Shell45Block5
  · exact fast02Shell45Block6
  · exact fast02Shell45Block7
  · exact fast02Shell45Block8
  · exact fast02Shell45Block9
  · exact fast02Shell45Block10
  · exact fast02Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell46 : qB 0 9948 46 = qE 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell47 : qB 0 9948 47 = qE 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell48 : qB 0 9948 48 = qE 48 := by decide +kernel

private def qo : Fin 12 → Ball := ![⟨0,0,6026⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block0 : qA 0 9948 49 0 = qo 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block1 : qA 0 9948 49 1 = qo 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block2 : qA 0 9948 49 2 = qo 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block3 : qA 0 9948 49 3 = qo 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block4 : qA 0 9948 49 4 = qo 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block5 : qA 0 9948 49 5 = qo 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block6 : qA 0 9948 49 6 = qo 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block7 : qA 0 9948 49 7 = qo 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block8 : qA 0 9948 49 8 = qo 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block9 : qA 0 9948 49 9 = qo 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block10 : qA 0 9948 49 10 = qo 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49Block11 : qA 0 9948 49 11 = qo 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell49 : qB 0 9948 49 = qE 49 := by
  apply qC 0 9948 49 qo _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell49Block0
  · exact fast02Shell49Block1
  · exact fast02Shell49Block2
  · exact fast02Shell49Block3
  · exact fast02Shell49Block4
  · exact fast02Shell49Block5
  · exact fast02Shell49Block6
  · exact fast02Shell49Block7
  · exact fast02Shell49Block8
  · exact fast02Shell49Block9
  · exact fast02Shell49Block10
  · exact fast02Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qn : Fin 12 → Ball := ![⟨0,0,6741⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block0 : qA 0 9948 50 0 = qn 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block1 : qA 0 9948 50 1 = qn 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block2 : qA 0 9948 50 2 = qn 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block3 : qA 0 9948 50 3 = qn 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block4 : qA 0 9948 50 4 = qn 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block5 : qA 0 9948 50 5 = qn 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block6 : qA 0 9948 50 6 = qn 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block7 : qA 0 9948 50 7 = qn 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block8 : qA 0 9948 50 8 = qn 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block9 : qA 0 9948 50 9 = qn 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block10 : qA 0 9948 50 10 = qn 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50Block11 : qA 0 9948 50 11 = qn 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell50 : qB 0 9948 50 = qE 50 := by
  apply qC 0 9948 50 qn _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell50Block0
  · exact fast02Shell50Block1
  · exact fast02Shell50Block2
  · exact fast02Shell50Block3
  · exact fast02Shell50Block4
  · exact fast02Shell50Block5
  · exact fast02Shell50Block6
  · exact fast02Shell50Block7
  · exact fast02Shell50Block8
  · exact fast02Shell50Block9
  · exact fast02Shell50Block10
  · exact fast02Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell51 : qB 0 9948 51 = qE 51 := by decide +kernel

private def qm : Fin 12 → Ball := ![⟨0,0,6530⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block0 : qA 0 9948 52 0 = qm 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block1 : qA 0 9948 52 1 = qm 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block2 : qA 0 9948 52 2 = qm 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block3 : qA 0 9948 52 3 = qm 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block4 : qA 0 9948 52 4 = qm 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block5 : qA 0 9948 52 5 = qm 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block6 : qA 0 9948 52 6 = qm 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block7 : qA 0 9948 52 7 = qm 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block8 : qA 0 9948 52 8 = qm 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block9 : qA 0 9948 52 9 = qm 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block10 : qA 0 9948 52 10 = qm 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52Block11 : qA 0 9948 52 11 = qm 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell52 : qB 0 9948 52 = qE 52 := by
  apply qC 0 9948 52 qm _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell52Block0
  · exact fast02Shell52Block1
  · exact fast02Shell52Block2
  · exact fast02Shell52Block3
  · exact fast02Shell52Block4
  · exact fast02Shell52Block5
  · exact fast02Shell52Block6
  · exact fast02Shell52Block7
  · exact fast02Shell52Block8
  · exact fast02Shell52Block9
  · exact fast02Shell52Block10
  · exact fast02Shell52Block11

private def ql : Fin 12 → Ball := ![⟨0,0,7886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block0 : qA 0 9948 53 0 = ql 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block1 : qA 0 9948 53 1 = ql 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block2 : qA 0 9948 53 2 = ql 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block3 : qA 0 9948 53 3 = ql 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block4 : qA 0 9948 53 4 = ql 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block5 : qA 0 9948 53 5 = ql 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block6 : qA 0 9948 53 6 = ql 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block7 : qA 0 9948 53 7 = ql 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block8 : qA 0 9948 53 8 = ql 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block9 : qA 0 9948 53 9 = ql 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block10 : qA 0 9948 53 10 = ql 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53Block11 : qA 0 9948 53 11 = ql 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell53 : qB 0 9948 53 = qE 53 := by
  apply qC 0 9948 53 ql _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell53Block0
  · exact fast02Shell53Block1
  · exact fast02Shell53Block2
  · exact fast02Shell53Block3
  · exact fast02Shell53Block4
  · exact fast02Shell53Block5
  · exact fast02Shell53Block6
  · exact fast02Shell53Block7
  · exact fast02Shell53Block8
  · exact fast02Shell53Block9
  · exact fast02Shell53Block10
  · exact fast02Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell54 : qB 0 9948 54 = qE 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell55 : qB 0 9948 55 = qE 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell56 : qB 0 9948 56 = qE 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell57 : qB 0 9948 57 = qE 57 := by decide +kernel

private def qk : Fin 12 → Ball := ![⟨0,0,10715⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block0 : qA 0 9948 58 0 = qk 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block1 : qA 0 9948 58 1 = qk 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block2 : qA 0 9948 58 2 = qk 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block3 : qA 0 9948 58 3 = qk 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block4 : qA 0 9948 58 4 = qk 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block5 : qA 0 9948 58 5 = qk 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block6 : qA 0 9948 58 6 = qk 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block7 : qA 0 9948 58 7 = qk 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block8 : qA 0 9948 58 8 = qk 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block9 : qA 0 9948 58 9 = qk 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block10 : qA 0 9948 58 10 = qk 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58Block11 : qA 0 9948 58 11 = qk 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell58 : qB 0 9948 58 = qE 58 := by
  apply qC 0 9948 58 qk _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast02Shell58Block0
  · exact fast02Shell58Block1
  · exact fast02Shell58Block2
  · exact fast02Shell58Block3
  · exact fast02Shell58Block4
  · exact fast02Shell58Block5
  · exact fast02Shell58Block6
  · exact fast02Shell58Block7
  · exact fast02Shell58Block8
  · exact fast02Shell58Block9
  · exact fast02Shell58Block10
  · exact fast02Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell59 : qB 0 9948 59 = qE 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shell60 : qB 0 9948 60 = qE 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast02Shells_correct : ∀ n : Fin 61, qB 0 9948 n.val = qE n := by
  intro n
  fin_cases n
  · exact fast02Shell0
  · exact fast02Shell1
  · exact fast02Shell2
  · exact fast02Shell3
  · exact fast02Shell4
  · exact fast02Shell5
  · exact fast02Shell6
  · exact fast02Shell7
  · exact fast02Shell8
  · exact fast02Shell9
  · exact fast02Shell10
  · exact fast02Shell11
  · exact fast02Shell12
  · exact fast02Shell13
  · exact fast02Shell14
  · exact fast02Shell15
  · exact fast02Shell16
  · exact fast02Shell17
  · exact fast02Shell18
  · exact fast02Shell19
  · exact fast02Shell20
  · exact fast02Shell21
  · exact fast02Shell22
  · exact fast02Shell23
  · exact fast02Shell24
  · exact fast02Shell25
  · exact fast02Shell26
  · exact fast02Shell27
  · exact fast02Shell28
  · exact fast02Shell29
  · exact fast02Shell30
  · exact fast02Shell31
  · exact fast02Shell32
  · exact fast02Shell33
  · exact fast02Shell34
  · exact fast02Shell35
  · exact fast02Shell36
  · exact fast02Shell37
  · exact fast02Shell38
  · exact fast02Shell39
  · exact fast02Shell40
  · exact fast02Shell41
  · exact fast02Shell42
  · exact fast02Shell43
  · exact fast02Shell44
  · exact fast02Shell45
  · exact fast02Shell46
  · exact fast02Shell47
  · exact fast02Shell48
  · exact fast02Shell49
  · exact fast02Shell50
  · exact fast02Shell51
  · exact fast02Shell52
  · exact fast02Shell53
  · exact fast02Shell54
  · exact fast02Shell55
  · exact fast02Shell56
  · exact fast02Shell57
  · exact fast02Shell58
  · exact fast02Shell59
  · exact fast02Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert02 : endpointGuard 0 1 false := by
  have h := endpointSum_eq_table 0 9948 qE fast02Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 1 false = 9948 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def qD : Fin 61 → Ball := ![⟨0,0,0⟩,⟨1955160364089735712078993723962621866637986046523864012497904316,30162044741811729006202540358375277489604077403795491797282113684,11865572⟩,⟨-1974339838554226327972679175393451200707140573682385877226991056,-4552758741117516813104280307055097078329759072205163378093962304,8504432⟩,⟨0,0,0⟩,⟨19886395285266473618148948042422215789106085348072440344528320,17289313275769983405588807260343072313495595790562875957246784,6108928⟩,⟨-698409429674133392834587725798759122955153318288862465187864,-470299314559765196250369242280872342872421899371988222651800,11973136⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-191051326669357086568189545496866329621431586961700984832,-77729452549789176211882437905536117925981173392359057920,4545280⟩,⟨9506121799015471125791027241254072123196399862320793140,3422391376863011800128125746584162680117322736356817056,9824004⟩,⟨259834006748051228292074095438218361244535228621307136,83917438189095715875032968054704342239636036052986752,9166304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-70467044156437409428522567608646760923091206306096,-17404378984950125163429506913837485809287876965112,122639496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5032537606400239160340312651392764892821527552,1006770568974705806345665630977395464002841600,3960832⟩,⟨258121248885981627516115691092463366096517520,48564437294870343895801372264694204648243016,6837992⟩,⟨-10622408975848889295341433192708157984564512,-1886328213077413823517488102360241724007760,8044272⟩,⟨0,0,0⟩,⟨-12381247864896721434512564851045287062016,-1976723645196966883786206284210190513152,7490560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2870582000813833354066704165776868,-365986385939002277764475847862032,49232040⟩,⟨264814105908077755561006439509440,32455442917326486781005100919072,108516576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1651932537574609583884897904,181393056867054788693451736,13643488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1509546640081611342684160,-150137386584416019927040,3694592⟩,⟨0,0,0⟩,⟨-3337973264936308450368,-312366668200472764928,6280288⟩,⟨0,0,0⟩,⟨5924643388456948416,523485169972262208,7418304⟩,⟨415585351809912936,35723178421815008,12271512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12857689675264,1022002404864,6888448⟩,⟨-1838005639624,-142517586624,30282784⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1918728,-63504,16515576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,57873704⟩,⟨0,0,46277088⟩,⟨0,0,0⟩,⟨0,0,99480192⟩,⟨0,0,78292208⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,14059392⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell0 : qB 0 9949 0 = qD 0 := by decide +kernel

private def fast03Blocks1 : Fin 12 → Ball := ![⟨-2129581909862155811339504695964706370875608791022568203664481506,10956964565460011095662399452003246183831004833994094407882980952,1135⟩,⟨2973387740714947084146608083236195514925300263365567965643374023,-5134640671482673376991733691358179157749614932976764985182353158,608⟩,⟨-486078964027785294249941344715485109562758821438483226521852659,1838308042585668562821946687054646011452533429263278532936282630,436⟩,⟨135836671081195711690565787896453449995555222076483933679101940,-132401283370332298002770604725253718192964460051618493002409448,166⟩,⟨-4816189674531815352025204758306612175781803439458300089442552,12304962874710377642303426665678947969252086859434765135563269,354⟩,⟨42831566351872397531552699313303611231354409629458384700612,-24546330196998719746333479770901092806490314515714078861142,405⟩,⟨-88776529179607711166905692760580603196402240293232980437,115715885798352424027456407531997700315642813226869392353,1424⟩,⟨941364856764074569370779083398483126833994876191834,-140911640433090775729410941010516542046375077310387,1831⟩,⟨-4522538655174845715540724655376559138877232422,2426245216715099927499046782189770686062243808,15858⟩,⟨108358987781633280934656030946673510,37673957627925968487069066905870336,23776⟩,⟨-2144824602896218019576264,-47665602642169130870792,1225084⟩,⟨0,0,1695316⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block0 : qA 0 9949 1 0 = fast03Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block1 : qA 0 9949 1 1 = fast03Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block2 : qA 0 9949 1 2 = fast03Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block3 : qA 0 9949 1 3 = fast03Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block4 : qA 0 9949 1 4 = fast03Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block5 : qA 0 9949 1 5 = fast03Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block6 : qA 0 9949 1 6 = fast03Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block7 : qA 0 9949 1 7 = fast03Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block8 : qA 0 9949 1 8 = fast03Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block9 : qA 0 9949 1 9 = fast03Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block10 : qA 0 9949 1 10 = fast03Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1Block11 : qA 0 9949 1 11 = fast03Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell1 : qB 0 9949 1 = qD 1 := by
  apply qC 0 9949 1 fast03Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell1Block0
  · exact fast03Shell1Block1
  · exact fast03Shell1Block2
  · exact fast03Shell1Block3
  · exact fast03Shell1Block4
  · exact fast03Shell1Block5
  · exact fast03Shell1Block6
  · exact fast03Shell1Block7
  · exact fast03Shell1Block8
  · exact fast03Shell1Block9
  · exact fast03Shell1Block10
  · exact fast03Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast03Blocks2 : Fin 12 → Ball := ![⟨116660558379077420375320836192571351755878533987800912256136358,315244908290725660010901523889973888226803299434184619724358098,96⟩,⟨6177042598297008561689202008977821629077657097536069688460371,-32958645337838881189469427078090788768208704521783751827095523,73⟩,⟨554942926338794730323842187378521421357686620828250300446500,2269037664140878936252863171320723719226447960673814665606203,145⟩,⟨3697074919358457284629448306977987537747646522882924089016,-7905057296589791279485736408997908615990762315680510231950,155⟩,⟨-1069115224535572683546257484851463327064993064045398425,25760229839114644235520955628294445775116309335009597534,402⟩,⟨121788316454854248554096924297825367364374594991853,-116107072776993244660690954026292417731284759080432,482⟩,⟨-407208232096940176351307379893835008786949958,810744802673425796919187878433974605350381886,3305⟩,⟨19499591529132524023964533728918160,-5571992133413695997237276852422452,4315⟩,⟨-314981930039833334006934,211224766748330329759280,214174⟩,⟨0,0,308380⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block0 : qA 0 9949 2 0 = fast03Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block1 : qA 0 9949 2 1 = fast03Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block2 : qA 0 9949 2 2 = fast03Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block3 : qA 0 9949 2 3 = fast03Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block4 : qA 0 9949 2 4 = fast03Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block5 : qA 0 9949 2 5 = fast03Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block6 : qA 0 9949 2 6 = fast03Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block7 : qA 0 9949 2 7 = fast03Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block8 : qA 0 9949 2 8 = fast03Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block9 : qA 0 9949 2 9 = fast03Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block10 : qA 0 9949 2 10 = fast03Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2Block11 : qA 0 9949 2 11 = fast03Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell2 : qB 0 9949 2 = qD 2 := by
  apply qC 0 9949 2 fast03Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell2Block0
  · exact fast03Shell2Block1
  · exact fast03Shell2Block2
  · exact fast03Shell2Block3
  · exact fast03Shell2Block4
  · exact fast03Shell2Block5
  · exact fast03Shell2Block6
  · exact fast03Shell2Block7
  · exact fast03Shell2Block8
  · exact fast03Shell2Block9
  · exact fast03Shell2Block10
  · exact fast03Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell3 : qB 0 9949 3 = qD 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast03Blocks4 : Fin 12 → Ball := ![⟨310991777897686187565938109590844228016480895960947474154441,271660704242472761917991254717888718408956577044658366203433,71⟩,⟨-269316656633976829632317661620757491829388111724217137701,-1519017847290856540354562970682523095303527578961599326825,72⟩,⟨2465085433686291258032563117055465709051395709104574493,3833567897841022884433316914158355440970558269397372929,157⟩,⟨5802729688627524936164925301256649371205965617889,-29173914330106608188552788610298543595150926644453,171⟩,⟨23567385961481406201769982583874361672419105,158641910599355987655200080073539146098392338,736⟩,⟨2252935468667247728243913970923880,-2788694715423081231474923386721069,943⟩,⟨-24064937170782090168852,62574365734506987555628,41055⟩,⟨0,0,52247⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block0 : qA 0 9949 4 0 = fast03Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block1 : qA 0 9949 4 1 = fast03Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block2 : qA 0 9949 4 2 = fast03Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block3 : qA 0 9949 4 3 = fast03Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block4 : qA 0 9949 4 4 = fast03Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block5 : qA 0 9949 4 5 = fast03Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block6 : qA 0 9949 4 6 = fast03Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block7 : qA 0 9949 4 7 = fast03Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block8 : qA 0 9949 4 8 = fast03Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block9 : qA 0 9949 4 9 = fast03Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block10 : qA 0 9949 4 10 = fast03Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4Block11 : qA 0 9949 4 11 = fast03Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell4 : qB 0 9949 4 = qD 4 := by
  apply qC 0 9949 4 fast03Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell4Block0
  · exact fast03Shell4Block1
  · exact fast03Shell4Block2
  · exact fast03Shell4Block3
  · exact fast03Shell4Block4
  · exact fast03Shell4Block5
  · exact fast03Shell4Block6
  · exact fast03Shell4Block7
  · exact fast03Shell4Block8
  · exact fast03Shell4Block9
  · exact fast03Shell4Block10
  · exact fast03Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast03Blocks5 : Fin 12 → Ball := ![⟨12474597032463558647964708734234625075958666529051799298208,8409131740246902815147013087637801961208061590334694423666,72⟩,⟨-3004222167599899240306203047188715036627368245462573382,-10935202808035740771540356635571239898195297146027173808,72⟩,⟨4148170430614962640206208072230671830990063803022938,5508273132922232892684326681732242234517572326409037,166⟩,⟨278365418948128135854394023089137272863456796,-1907206863214154271015825729016494753531948323,185⟩,⟨83075666589324298120414062373154459619,440013779671981457179625795717297643962,1171⟩,⟨11340461793047720993206336,-14819423747623551812923089,1534⟩,⟨-221749706446,612557544480,171309⟩,⟨0,0,39297⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block0 : qA 0 9949 5 0 = fast03Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block1 : qA 0 9949 5 1 = fast03Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block2 : qA 0 9949 5 2 = fast03Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block3 : qA 0 9949 5 3 = fast03Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block4 : qA 0 9949 5 4 = fast03Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block5 : qA 0 9949 5 5 = fast03Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block6 : qA 0 9949 5 6 = fast03Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block7 : qA 0 9949 5 7 = fast03Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block8 : qA 0 9949 5 8 = fast03Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block9 : qA 0 9949 5 9 = fast03Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block10 : qA 0 9949 5 10 = fast03Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5Block11 : qA 0 9949 5 11 = fast03Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell5 : qB 0 9949 5 = qD 5 := by
  apply qC 0 9949 5 fast03Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell5Block0
  · exact fast03Shell5Block1
  · exact fast03Shell5Block2
  · exact fast03Shell5Block3
  · exact fast03Shell5Block4
  · exact fast03Shell5Block5
  · exact fast03Shell5Block6
  · exact fast03Shell5Block7
  · exact fast03Shell5Block8
  · exact fast03Shell5Block9
  · exact fast03Shell5Block10
  · exact fast03Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell6 : qB 0 9949 6 = qD 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell7 : qB 0 9949 7 = qD 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast03Blocks8 : Fin 12 → Ball := ![⟨746296372556199036547623111804514557124150827543389945,303635482560517010642202985428448301601092115673171358,73⟩,⟨-2127773563707671439881673423265424814614708939648,-4808558445464890525192265340112195248325145633960,76⟩,⟨19540790530765010056452875637800625212091609,20542423826620327352476332016655827872947428,227⟩,⟨42171909587048983087121764579329,-632347447095556095884912610258997,267⟩,⟨2883763493176758023237,11495321749252773676741,7367⟩,⟨0,0,9745⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block0 : qA 0 9949 8 0 = fast03Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block1 : qA 0 9949 8 1 = fast03Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block2 : qA 0 9949 8 2 = fast03Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block3 : qA 0 9949 8 3 = fast03Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block4 : qA 0 9949 8 4 = fast03Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block5 : qA 0 9949 8 5 = fast03Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block6 : qA 0 9949 8 6 = fast03Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block7 : qA 0 9949 8 7 = fast03Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block8 : qA 0 9949 8 8 = fast03Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block9 : qA 0 9949 8 9 = fast03Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block10 : qA 0 9949 8 10 = fast03Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8Block11 : qA 0 9949 8 11 = fast03Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell8 : qB 0 9949 8 = qD 8 := by
  apply qC 0 9949 8 fast03Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell8Block0
  · exact fast03Shell8Block1
  · exact fast03Shell8Block2
  · exact fast03Shell8Block3
  · exact fast03Shell8Block4
  · exact fast03Shell8Block5
  · exact fast03Shell8Block6
  · exact fast03Shell8Block7
  · exact fast03Shell8Block8
  · exact fast03Shell8Block9
  · exact fast03Shell8Block10
  · exact fast03Shell8Block11

private def zv : Fin 12 → Ball := ![⟨29339900214218156068457580786590159358913817887561564,10562974334283848668369446409367785150020299193392415,76⟩,⟨-18118524581880028526035159086923577843648861153,-37985974627023073164767820481635018118994575400,78⟩,⟨33188545493866472265489855467175253739293,33407367444892585953660812830939636571156,266⟩,⟨2360420944252947341231353902,-45380018980782734541697374854,318⟩,⟨9324817493245879,35510442653211427,14755⟩,⟨0,0,14828⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block0 : qA 0 9949 9 0 = zv 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block1 : qA 0 9949 9 1 = zv 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block2 : qA 0 9949 9 2 = zv 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block3 : qA 0 9949 9 3 = zv 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block4 : qA 0 9949 9 4 = zv 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block5 : qA 0 9949 9 5 = zv 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block6 : qA 0 9949 9 6 = zv 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block7 : qA 0 9949 9 7 = zv 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block8 : qA 0 9949 9 8 = zv 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block9 : qA 0 9949 9 9 = zv 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block10 : qA 0 9949 9 10 = zv 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9Block11 : qA 0 9949 9 11 = zv 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell9 : qB 0 9949 9 = qD 9 := by
  apply qC 0 9949 9 zv _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell9Block0
  · exact fast03Shell9Block1
  · exact fast03Shell9Block2
  · exact fast03Shell9Block3
  · exact fast03Shell9Block4
  · exact fast03Shell9Block5
  · exact fast03Shell9Block6
  · exact fast03Shell9Block7
  · exact fast03Shell9Block8
  · exact fast03Shell9Block9
  · exact fast03Shell9Block10
  · exact fast03Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qj : Fin 12 → Ball := ![⟨1159973398112778547337419257410086988605882861466021,374631724571087239616581042222720159838710223028965,76⟩,⟨-153701892323379778400694792267325506426968993,-304084107969948116785740595174643493564564658,80⟩,⟨56759489118497786870339116171160490273,55176202218639915337308390973237067556,319⟩,⟨132738338016525874706864,-3296103622873640144850428,390⟩,⟨30229508099,111124555113,30127⟩,⟨0,0,9929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block0 : qA 0 9949 10 0 = qj 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block1 : qA 0 9949 10 1 = qj 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block2 : qA 0 9949 10 2 = qj 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block3 : qA 0 9949 10 3 = qj 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block4 : qA 0 9949 10 4 = qj 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block5 : qA 0 9949 10 5 = qj 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block6 : qA 0 9949 10 6 = qj 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block7 : qA 0 9949 10 7 = qj 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block8 : qA 0 9949 10 8 = qj 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block9 : qA 0 9949 10 9 = qj 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block10 : qA 0 9949 10 10 = qj 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10Block11 : qA 0 9949 10 11 = qj 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell10 : qB 0 9949 10 = qD 10 := by
  apply qC 0 9949 10 qj _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell10Block0
  · exact fast03Shell10Block1
  · exact fast03Shell10Block2
  · exact fast03Shell10Block3
  · exact fast03Shell10Block4
  · exact fast03Shell10Block5
  · exact fast03Shell10Block6
  · exact fast03Shell10Block7
  · exact fast03Shell10Block8
  · exact fast03Shell10Block9
  · exact fast03Shell10Block10
  · exact fast03Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell11 : qB 0 9949 11 = qD 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell12 : qB 0 9949 12 = qD 12 := by decide +kernel

private def qi : Fin 12 → Ball := ![⟨74020004459888330728829977228127481953827889312,18281910863950947488667106717698242088015178398,82⟩,⟨-93882648850051712165446103477607124043,-165473925523914365415930050454317710239,86⟩,⟨294039558055645051043706307912,265740438229573706556312105736,652⟩,⟨21135118317,-1331513904814,829⟩,⟨0,0,127174⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block0 : qA 0 9949 13 0 = qi 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block1 : qA 0 9949 13 1 = qi 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block2 : qA 0 9949 13 2 = qi 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block3 : qA 0 9949 13 3 = qi 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block4 : qA 0 9949 13 4 = qi 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block5 : qA 0 9949 13 5 = qi 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block6 : qA 0 9949 13 6 = qi 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block7 : qA 0 9949 13 7 = qi 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block8 : qA 0 9949 13 8 = qi 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block9 : qA 0 9949 13 9 = qi 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block10 : qA 0 9949 13 10 = qi 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13Block11 : qA 0 9949 13 11 = qi 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell13 : qB 0 9949 13 = qD 13 := by
  apply qC 0 9949 13 qi _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell13Block0
  · exact fast03Shell13Block1
  · exact fast03Shell13Block2
  · exact fast03Shell13Block3
  · exact fast03Shell13Block4
  · exact fast03Shell13Block5
  · exact fast03Shell13Block6
  · exact fast03Shell13Block7
  · exact fast03Shell13Block8
  · exact fast03Shell13Block9
  · exact fast03Shell13Block10
  · exact fast03Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell14 : qB 0 9949 14 = qD 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell15 : qB 0 9949 15 = qD 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qh : Fin 12 → Ball := ![⟨4914587506308441949060261251663052625386101,983174383860085158888153996338868797584442,92⟩,⟨-58208394042010672791466666840853,-95724019880083826230455863730641,98⟩,⟨1585994754161007100775,1368922642949823961474,1609⟩,⟨0,0,2069⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block0 : qA 0 9949 16 0 = qh 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block1 : qA 0 9949 16 1 = qh 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block2 : qA 0 9949 16 2 = qh 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block3 : qA 0 9949 16 3 = qh 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block4 : qA 0 9949 16 4 = qh 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block5 : qA 0 9949 16 5 = qh 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block6 : qA 0 9949 16 6 = qh 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block7 : qA 0 9949 16 7 = qh 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block8 : qA 0 9949 16 8 = qh 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block9 : qA 0 9949 16 9 = qh 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block10 : qA 0 9949 16 10 = qh 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16Block11 : qA 0 9949 16 11 = qh 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell16 : qB 0 9949 16 = qD 16 := by
  apply qC 0 9949 16 qh _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell16Block0
  · exact fast03Shell16Block1
  · exact fast03Shell16Block2
  · exact fast03Shell16Block3
  · exact fast03Shell16Block4
  · exact fast03Shell16Block5
  · exact fast03Shell16Block6
  · exact fast03Shell16Block7
  · exact fast03Shell16Block8
  · exact fast03Shell16Block9
  · exact fast03Shell16Block10
  · exact fast03Shell16Block11

private def qg : Fin 12 → Ball := ![⟨200404696340546139209209619996181242699930,37705308459555604450944800322771437913261,95⟩,⟨-498291758812039296912746993028,-805337451101403353374706037784,102⟩,⟨2800583699956231388,2388950396905273780,2237⟩,⟨0,0,2875⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block0 : qA 0 9949 17 0 = qg 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block1 : qA 0 9949 17 1 = qg 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block2 : qA 0 9949 17 2 = qg 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block3 : qA 0 9949 17 3 = qg 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block4 : qA 0 9949 17 4 = qg 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block5 : qA 0 9949 17 5 = qg 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block6 : qA 0 9949 17 6 = qg 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block7 : qA 0 9949 17 7 = qg 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block8 : qA 0 9949 17 8 = qg 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block9 : qA 0 9949 17 9 = qg 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block10 : qA 0 9949 17 10 = qg 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17Block11 : qA 0 9949 17 11 = qg 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell17 : qB 0 9949 17 = qD 17 := by
  apply qC 0 9949 17 qg _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell17Block0
  · exact fast03Shell17Block1
  · exact fast03Shell17Block2
  · exact fast03Shell17Block3
  · exact fast03Shell17Block4
  · exact fast03Shell17Block5
  · exact fast03Shell17Block6
  · exact fast03Shell17Block7
  · exact fast03Shell17Block8
  · exact fast03Shell17Block9
  · exact fast03Shell17Block10
  · exact fast03Shell17Block11

private def qf : Fin 12 → Ball := ![⟨8196303222109898049540355860939521864467,1455500164418386584169259345534401125787,101⟩,⟨-4273593258390764395414261322,-6801843800831354197246552993,108⟩,⟨4959557866150377,4186409945522891,3140⟩,⟨0,0,2858⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block0 : qA 0 9949 18 0 = qf 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block1 : qA 0 9949 18 1 = qf 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block2 : qA 0 9949 18 2 = qf 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block3 : qA 0 9949 18 3 = qf 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block4 : qA 0 9949 18 4 = qf 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block5 : qA 0 9949 18 5 = qf 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block6 : qA 0 9949 18 6 = qf 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block7 : qA 0 9949 18 7 = qf 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block8 : qA 0 9949 18 8 = qf 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block9 : qA 0 9949 18 9 = qf 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block10 : qA 0 9949 18 10 = qf 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18Block11 : qA 0 9949 18 11 = qf 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell18 : qB 0 9949 18 = qD 18 := by
  apply qC 0 9949 18 qf _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell18Block0
  · exact fast03Shell18Block1
  · exact fast03Shell18Block2
  · exact fast03Shell18Block3
  · exact fast03Shell18Block4
  · exact fast03Shell18Block5
  · exact fast03Shell18Block6
  · exact fast03Shell18Block7
  · exact fast03Shell18Block8
  · exact fast03Shell18Block9
  · exact fast03Shell18Block10
  · exact fast03Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell19 : qB 0 9949 19 = qD 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qe : Fin 12 → Ball := ![⟨13818356992072549746250862315314813176,2206164782586390644473526031030505537,113⟩,⟨-316002375231916873623141,-490104533563673254272040,124⟩,⟨15671853561,12994068415,6308⟩,⟨0,0,1815⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block0 : qA 0 9949 20 0 = qe 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block1 : qA 0 9949 20 1 = qe 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block2 : qA 0 9949 20 2 = qe 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block3 : qA 0 9949 20 3 = qe 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block4 : qA 0 9949 20 4 = qe 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block5 : qA 0 9949 20 5 = qe 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block6 : qA 0 9949 20 6 = qe 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block7 : qA 0 9949 20 7 = qe 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block8 : qA 0 9949 20 8 = qe 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block9 : qA 0 9949 20 9 = qe 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block10 : qA 0 9949 20 10 = qe 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20Block11 : qA 0 9949 20 11 = qe 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell20 : qB 0 9949 20 = qD 20 := by
  apply qC 0 9949 20 qe _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell20Block0
  · exact fast03Shell20Block1
  · exact fast03Shell20Block2
  · exact fast03Shell20Block3
  · exact fast03Shell20Block4
  · exact fast03Shell20Block5
  · exact fast03Shell20Block6
  · exact fast03Shell20Block7
  · exact fast03Shell20Block8
  · exact fast03Shell20Block9
  · exact fast03Shell20Block10
  · exact fast03Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell21 : qB 0 9949 21 = qD 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell22 : qB 0 9949 22 = qD 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell23 : qB 0 9949 23 = qD 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell24 : qB 0 9949 24 = qD 24 := by decide +kernel

private def qd : Fin 12 → Ball := ![⟨1672833333807595209930003165119,213278779684733284693702724299,173⟩,⟨-15252436634946,-22593192323447,196⟩,⟨0,0,28321⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block0 : qA 0 9949 25 0 = qd 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block1 : qA 0 9949 25 1 = qd 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block2 : qA 0 9949 25 2 = qd 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block3 : qA 0 9949 25 3 = qd 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block4 : qA 0 9949 25 4 = qd 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block5 : qA 0 9949 25 5 = qd 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block6 : qA 0 9949 25 6 = qd 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block7 : qA 0 9949 25 7 = qd 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block8 : qA 0 9949 25 8 = qd 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block9 : qA 0 9949 25 9 = qd 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block10 : qA 0 9949 25 10 = qd 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25Block11 : qA 0 9949 25 11 = qd 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell25 : qB 0 9949 25 = qD 25 := by
  apply qC 0 9949 25 qd _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell25Block0
  · exact fast03Shell25Block1
  · exact fast03Shell25Block2
  · exact fast03Shell25Block3
  · exact fast03Shell25Block4
  · exact fast03Shell25Block5
  · exact fast03Shell25Block6
  · exact fast03Shell25Block7
  · exact fast03Shell25Block8
  · exact fast03Shell25Block9
  · exact fast03Shell25Block10
  · exact fast03Shell25Block11

private def qc : Fin 12 → Ball := ![⟨69541519408633864512868087469,8522962950978594412382785842,193⟩,⟨-132351690539,-194681866483,218⟩,⟨0,0,28086⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block0 : qA 0 9949 26 0 = qc 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block1 : qA 0 9949 26 1 = qc 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block2 : qA 0 9949 26 2 = qc 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block3 : qA 0 9949 26 3 = qc 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block4 : qA 0 9949 26 4 = qc 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block5 : qA 0 9949 26 5 = qc 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block6 : qA 0 9949 26 6 = qc 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block7 : qA 0 9949 26 7 = qc 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block8 : qA 0 9949 26 8 = qc 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block9 : qA 0 9949 26 9 = qc 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block10 : qA 0 9949 26 10 = qc 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26Block11 : qA 0 9949 26 11 = qc 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell26 : qB 0 9949 26 = qD 26 := by
  apply qC 0 9949 26 qc _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell26Block0
  · exact fast03Shell26Block1
  · exact fast03Shell26Block2
  · exact fast03Shell26Block3
  · exact fast03Shell26Block4
  · exact fast03Shell26Block5
  · exact fast03Shell26Block6
  · exact fast03Shell26Block7
  · exact fast03Shell26Block8
  · exact fast03Shell26Block9
  · exact fast03Shell26Block10
  · exact fast03Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell27 : qB 0 9949 27 = qD 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell28 : qB 0 9949 28 = qD 28 := by decide +kernel

private def qb : Fin 12 → Ball := ![⟨5036379687727468243638551,553027612399557282727713,277⟩,⟨-87033,-125726,318⟩,⟨0,0,41001⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block0 : qA 0 9949 29 0 = qb 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block1 : qA 0 9949 29 1 = qb 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block2 : qA 0 9949 29 2 = qb 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block3 : qA 0 9949 29 3 = qb 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block4 : qA 0 9949 29 4 = qb 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block5 : qA 0 9949 29 5 = qb 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block6 : qA 0 9949 29 6 = qb 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block7 : qA 0 9949 29 7 = qb 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block8 : qA 0 9949 29 8 = qb 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block9 : qA 0 9949 29 9 = qb 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block10 : qA 0 9949 29 10 = qb 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29Block11 : qA 0 9949 29 11 = qb 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell29 : qB 0 9949 29 = qD 29 := by
  apply qC 0 9949 29 qb _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell29Block0
  · exact fast03Shell29Block1
  · exact fast03Shell29Block2
  · exact fast03Shell29Block3
  · exact fast03Shell29Block4
  · exact fast03Shell29Block5
  · exact fast03Shell29Block6
  · exact fast03Shell29Block7
  · exact fast03Shell29Block8
  · exact fast03Shell29Block9
  · exact fast03Shell29Block10
  · exact fast03Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell30 : qB 0 9949 30 = qD 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell31 : qB 0 9949 31 = qD 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qa : Fin 12 → Ball := ![⟨368541660176174644210,36654635396585942365,419⟩,⟨0,0,483⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block0 : qA 0 9949 32 0 = qa 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block1 : qA 0 9949 32 1 = qa 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block2 : qA 0 9949 32 2 = qa 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block3 : qA 0 9949 32 3 = qa 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block4 : qA 0 9949 32 4 = qa 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block5 : qA 0 9949 32 5 = qa 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block6 : qA 0 9949 32 6 = qa 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block7 : qA 0 9949 32 7 = qa 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block8 : qA 0 9949 32 8 = qa 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block9 : qA 0 9949 32 9 = qa 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block10 : qA 0 9949 32 10 = qa 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32Block11 : qA 0 9949 32 11 = qa 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell32 : qB 0 9949 32 = qD 32 := by
  apply qC 0 9949 32 qa _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell32Block0
  · exact fast03Shell32Block1
  · exact fast03Shell32Block2
  · exact fast03Shell32Block3
  · exact fast03Shell32Block4
  · exact fast03Shell32Block5
  · exact fast03Shell32Block6
  · exact fast03Shell32Block7
  · exact fast03Shell32Block8
  · exact fast03Shell32Block9
  · exact fast03Shell32Block10
  · exact fast03Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell33 : qB 0 9949 33 = qD 33 := by decide +kernel

private def qZ : Fin 12 → Ball := ![⟨647898537448817634,60630176281147664,565⟩,⟨0,0,654⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block0 : qA 0 9949 34 0 = qZ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block1 : qA 0 9949 34 1 = qZ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block2 : qA 0 9949 34 2 = qZ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block3 : qA 0 9949 34 3 = qZ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block4 : qA 0 9949 34 4 = qZ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block5 : qA 0 9949 34 5 = qZ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block6 : qA 0 9949 34 6 = qZ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block7 : qA 0 9949 34 7 = qZ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block8 : qA 0 9949 34 8 = qZ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block9 : qA 0 9949 34 9 = qZ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block10 : qA 0 9949 34 10 = qZ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34Block11 : qA 0 9949 34 11 = qZ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell34 : qB 0 9949 34 = qD 34 := by
  apply qC 0 9949 34 qZ _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell34Block0
  · exact fast03Shell34Block1
  · exact fast03Shell34Block2
  · exact fast03Shell34Block3
  · exact fast03Shell34Block4
  · exact fast03Shell34Block5
  · exact fast03Shell34Block6
  · exact fast03Shell34Block7
  · exact fast03Shell34Block8
  · exact fast03Shell34Block9
  · exact fast03Shell34Block10
  · exact fast03Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell35 : qB 0 9949 35 = qD 35 := by decide +kernel

private def qY : Fin 12 → Ball := ![⟨1142871024007899,100980935565637,771⟩,⟨0,0,660⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block0 : qA 0 9949 36 0 = qY 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block1 : qA 0 9949 36 1 = qY 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block2 : qA 0 9949 36 2 = qY 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block3 : qA 0 9949 36 3 = qY 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block4 : qA 0 9949 36 4 = qY 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block5 : qA 0 9949 36 5 = qY 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block6 : qA 0 9949 36 6 = qY 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block7 : qA 0 9949 36 7 = qY 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block8 : qA 0 9949 36 8 = qY 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block9 : qA 0 9949 36 9 = qY 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block10 : qA 0 9949 36 10 = qY 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36Block11 : qA 0 9949 36 11 = qY 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell36 : qB 0 9949 36 = qD 36 := by
  apply qC 0 9949 36 qY _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell36Block0
  · exact fast03Shell36Block1
  · exact fast03Shell36Block2
  · exact fast03Shell36Block3
  · exact fast03Shell36Block4
  · exact fast03Shell36Block5
  · exact fast03Shell36Block6
  · exact fast03Shell36Block7
  · exact fast03Shell36Block8
  · exact fast03Shell36Block9
  · exact fast03Shell36Block10
  · exact fast03Shell36Block11

private def qX : Fin 12 → Ball := ![⟨48055660477557,4130802315196,912⟩,⟨0,0,507⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block0 : qA 0 9949 37 0 = qX 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block1 : qA 0 9949 37 1 = qX 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block2 : qA 0 9949 37 2 = qX 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block3 : qA 0 9949 37 3 = qX 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block4 : qA 0 9949 37 4 = qX 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block5 : qA 0 9949 37 5 = qX 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block6 : qA 0 9949 37 6 = qX 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block7 : qA 0 9949 37 7 = qX 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block8 : qA 0 9949 37 8 = qX 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block9 : qA 0 9949 37 9 = qX 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block10 : qA 0 9949 37 10 = qX 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37Block11 : qA 0 9949 37 11 = qX 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell37 : qB 0 9949 37 = qD 37 := by
  apply qC 0 9949 37 qX _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell37Block0
  · exact fast03Shell37Block1
  · exact fast03Shell37Block2
  · exact fast03Shell37Block3
  · exact fast03Shell37Block4
  · exact fast03Shell37Block5
  · exact fast03Shell37Block6
  · exact fast03Shell37Block7
  · exact fast03Shell37Block8
  · exact fast03Shell37Block9
  · exact fast03Shell37Block10
  · exact fast03Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell38 : qB 0 9949 38 = qD 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell39 : qB 0 9949 39 = qD 39 := by decide +kernel

private def qW : Fin 12 → Ball := ![⟨3587525021,285156921,1515⟩,⟨0,0,407⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block0 : qA 0 9949 40 0 = qW 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block1 : qA 0 9949 40 1 = qW 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block2 : qA 0 9949 40 2 = qW 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block3 : qA 0 9949 40 3 = qW 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block4 : qA 0 9949 40 4 = qW 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block5 : qA 0 9949 40 5 = qW 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block6 : qA 0 9949 40 6 = qW 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block7 : qA 0 9949 40 7 = qW 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block8 : qA 0 9949 40 8 = qW 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block9 : qA 0 9949 40 9 = qW 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block10 : qA 0 9949 40 10 = qW 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40Block11 : qA 0 9949 40 11 = qW 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell40 : qB 0 9949 40 = qD 40 := by
  apply qC 0 9949 40 qW _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell40Block0
  · exact fast03Shell40Block1
  · exact fast03Shell40Block2
  · exact fast03Shell40Block3
  · exact fast03Shell40Block4
  · exact fast03Shell40Block5
  · exact fast03Shell40Block6
  · exact fast03Shell40Block7
  · exact fast03Shell40Block8
  · exact fast03Shell40Block9
  · exact fast03Shell40Block10
  · exact fast03Shell40Block11

private def qV : Fin 12 → Ball := ![⟨151251287,11727912,1795⟩,⟨0,0,697⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block0 : qA 0 9949 41 0 = qV 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block1 : qA 0 9949 41 1 = qV 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block2 : qA 0 9949 41 2 = qV 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block3 : qA 0 9949 41 3 = qV 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block4 : qA 0 9949 41 4 = qV 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block5 : qA 0 9949 41 5 = qV 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block6 : qA 0 9949 41 6 = qV 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block7 : qA 0 9949 41 7 = qV 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block8 : qA 0 9949 41 8 = qV 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block9 : qA 0 9949 41 9 = qV 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block10 : qA 0 9949 41 10 = qV 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41Block11 : qA 0 9949 41 11 = qV 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell41 : qB 0 9949 41 = qD 41 := by
  apply qC 0 9949 41 qV _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell41Block0
  · exact fast03Shell41Block1
  · exact fast03Shell41Block2
  · exact fast03Shell41Block3
  · exact fast03Shell41Block4
  · exact fast03Shell41Block5
  · exact fast03Shell41Block6
  · exact fast03Shell41Block7
  · exact fast03Shell41Block8
  · exact fast03Shell41Block9
  · exact fast03Shell41Block10
  · exact fast03Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell42 : qB 0 9949 42 = qD 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell43 : qB 0 9949 43 = qD 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell44 : qB 0 9949 44 = qD 44 := by decide +kernel

private def qU : Fin 12 → Ball := ![⟨423,14,3641⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block0 : qA 0 9949 45 0 = qU 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block1 : qA 0 9949 45 1 = qU 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block2 : qA 0 9949 45 2 = qU 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block3 : qA 0 9949 45 3 = qU 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block4 : qA 0 9949 45 4 = qU 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block5 : qA 0 9949 45 5 = qU 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block6 : qA 0 9949 45 6 = qU 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block7 : qA 0 9949 45 7 = qU 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block8 : qA 0 9949 45 8 = qU 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block9 : qA 0 9949 45 9 = qU 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block10 : qA 0 9949 45 10 = qU 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45Block11 : qA 0 9949 45 11 = qU 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell45 : qB 0 9949 45 = qD 45 := by
  apply qC 0 9949 45 qU _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell45Block0
  · exact fast03Shell45Block1
  · exact fast03Shell45Block2
  · exact fast03Shell45Block3
  · exact fast03Shell45Block4
  · exact fast03Shell45Block5
  · exact fast03Shell45Block6
  · exact fast03Shell45Block7
  · exact fast03Shell45Block8
  · exact fast03Shell45Block9
  · exact fast03Shell45Block10
  · exact fast03Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell46 : qB 0 9949 46 = qD 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell47 : qB 0 9949 47 = qD 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell48 : qB 0 9949 48 = qD 48 := by decide +kernel

private def qT : Fin 12 → Ball := ![⟨0,0,6026⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block0 : qA 0 9949 49 0 = qT 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block1 : qA 0 9949 49 1 = qT 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block2 : qA 0 9949 49 2 = qT 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block3 : qA 0 9949 49 3 = qT 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block4 : qA 0 9949 49 4 = qT 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block5 : qA 0 9949 49 5 = qT 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block6 : qA 0 9949 49 6 = qT 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block7 : qA 0 9949 49 7 = qT 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block8 : qA 0 9949 49 8 = qT 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block9 : qA 0 9949 49 9 = qT 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block10 : qA 0 9949 49 10 = qT 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49Block11 : qA 0 9949 49 11 = qT 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell49 : qB 0 9949 49 = qD 49 := by
  apply qC 0 9949 49 qT _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell49Block0
  · exact fast03Shell49Block1
  · exact fast03Shell49Block2
  · exact fast03Shell49Block3
  · exact fast03Shell49Block4
  · exact fast03Shell49Block5
  · exact fast03Shell49Block6
  · exact fast03Shell49Block7
  · exact fast03Shell49Block8
  · exact fast03Shell49Block9
  · exact fast03Shell49Block10
  · exact fast03Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def qS : Fin 12 → Ball := ![⟨0,0,6742⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block0 : qA 0 9949 50 0 = qS 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block1 : qA 0 9949 50 1 = qS 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block2 : qA 0 9949 50 2 = qS 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block3 : qA 0 9949 50 3 = qS 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block4 : qA 0 9949 50 4 = qS 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block5 : qA 0 9949 50 5 = qS 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block6 : qA 0 9949 50 6 = qS 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block7 : qA 0 9949 50 7 = qS 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block8 : qA 0 9949 50 8 = qS 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block9 : qA 0 9949 50 9 = qS 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block10 : qA 0 9949 50 10 = qS 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50Block11 : qA 0 9949 50 11 = qS 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell50 : qB 0 9949 50 = qD 50 := by
  apply qC 0 9949 50 qS _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell50Block0
  · exact fast03Shell50Block1
  · exact fast03Shell50Block2
  · exact fast03Shell50Block3
  · exact fast03Shell50Block4
  · exact fast03Shell50Block5
  · exact fast03Shell50Block6
  · exact fast03Shell50Block7
  · exact fast03Shell50Block8
  · exact fast03Shell50Block9
  · exact fast03Shell50Block10
  · exact fast03Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell51 : qB 0 9949 51 = qD 51 := by decide +kernel

private def qR : Fin 12 → Ball := ![⟨0,0,6531⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block0 : qA 0 9949 52 0 = qR 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block1 : qA 0 9949 52 1 = qR 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block2 : qA 0 9949 52 2 = qR 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block3 : qA 0 9949 52 3 = qR 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block4 : qA 0 9949 52 4 = qR 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block5 : qA 0 9949 52 5 = qR 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block6 : qA 0 9949 52 6 = qR 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block7 : qA 0 9949 52 7 = qR 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block8 : qA 0 9949 52 8 = qR 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block9 : qA 0 9949 52 9 = qR 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block10 : qA 0 9949 52 10 = qR 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52Block11 : qA 0 9949 52 11 = qR 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell52 : qB 0 9949 52 = qD 52 := by
  apply qC 0 9949 52 qR _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell52Block0
  · exact fast03Shell52Block1
  · exact fast03Shell52Block2
  · exact fast03Shell52Block3
  · exact fast03Shell52Block4
  · exact fast03Shell52Block5
  · exact fast03Shell52Block6
  · exact fast03Shell52Block7
  · exact fast03Shell52Block8
  · exact fast03Shell52Block9
  · exact fast03Shell52Block10
  · exact fast03Shell52Block11

private def qQ : Fin 12 → Ball := ![⟨0,0,7886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block0 : qA 0 9949 53 0 = qQ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block1 : qA 0 9949 53 1 = qQ 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block2 : qA 0 9949 53 2 = qQ 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block3 : qA 0 9949 53 3 = qQ 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block4 : qA 0 9949 53 4 = qQ 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block5 : qA 0 9949 53 5 = qQ 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block6 : qA 0 9949 53 6 = qQ 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block7 : qA 0 9949 53 7 = qQ 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block8 : qA 0 9949 53 8 = qQ 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block9 : qA 0 9949 53 9 = qQ 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block10 : qA 0 9949 53 10 = qQ 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53Block11 : qA 0 9949 53 11 = qQ 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell53 : qB 0 9949 53 = qD 53 := by
  apply qC 0 9949 53 qQ _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell53Block0
  · exact fast03Shell53Block1
  · exact fast03Shell53Block2
  · exact fast03Shell53Block3
  · exact fast03Shell53Block4
  · exact fast03Shell53Block5
  · exact fast03Shell53Block6
  · exact fast03Shell53Block7
  · exact fast03Shell53Block8
  · exact fast03Shell53Block9
  · exact fast03Shell53Block10
  · exact fast03Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell54 : qB 0 9949 54 = qD 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell55 : qB 0 9949 55 = qD 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell56 : qB 0 9949 56 = qD 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell57 : qB 0 9949 57 = qD 57 := by decide +kernel

private def qP : Fin 12 → Ball := ![⟨0,0,10716⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block0 : qA 0 9949 58 0 = qP 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block1 : qA 0 9949 58 1 = qP 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block2 : qA 0 9949 58 2 = qP 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block3 : qA 0 9949 58 3 = qP 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block4 : qA 0 9949 58 4 = qP 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block5 : qA 0 9949 58 5 = qP 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block6 : qA 0 9949 58 6 = qP 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block7 : qA 0 9949 58 7 = qP 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block8 : qA 0 9949 58 8 = qP 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block9 : qA 0 9949 58 9 = qP 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block10 : qA 0 9949 58 10 = qP 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58Block11 : qA 0 9949 58 11 = qP 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell58 : qB 0 9949 58 = qD 58 := by
  apply qC 0 9949 58 qP _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast03Shell58Block0
  · exact fast03Shell58Block1
  · exact fast03Shell58Block2
  · exact fast03Shell58Block3
  · exact fast03Shell58Block4
  · exact fast03Shell58Block5
  · exact fast03Shell58Block6
  · exact fast03Shell58Block7
  · exact fast03Shell58Block8
  · exact fast03Shell58Block9
  · exact fast03Shell58Block10
  · exact fast03Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell59 : qB 0 9949 59 = qD 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shell60 : qB 0 9949 60 = qD 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast03Shells_correct : ∀ n : Fin 61, qB 0 9949 n.val = qD n := by
  intro n
  fin_cases n
  · exact fast03Shell0
  · exact fast03Shell1
  · exact fast03Shell2
  · exact fast03Shell3
  · exact fast03Shell4
  · exact fast03Shell5
  · exact fast03Shell6
  · exact fast03Shell7
  · exact fast03Shell8
  · exact fast03Shell9
  · exact fast03Shell10
  · exact fast03Shell11
  · exact fast03Shell12
  · exact fast03Shell13
  · exact fast03Shell14
  · exact fast03Shell15
  · exact fast03Shell16
  · exact fast03Shell17
  · exact fast03Shell18
  · exact fast03Shell19
  · exact fast03Shell20
  · exact fast03Shell21
  · exact fast03Shell22
  · exact fast03Shell23
  · exact fast03Shell24
  · exact fast03Shell25
  · exact fast03Shell26
  · exact fast03Shell27
  · exact fast03Shell28
  · exact fast03Shell29
  · exact fast03Shell30
  · exact fast03Shell31
  · exact fast03Shell32
  · exact fast03Shell33
  · exact fast03Shell34
  · exact fast03Shell35
  · exact fast03Shell36
  · exact fast03Shell37
  · exact fast03Shell38
  · exact fast03Shell39
  · exact fast03Shell40
  · exact fast03Shell41
  · exact fast03Shell42
  · exact fast03Shell43
  · exact fast03Shell44
  · exact fast03Shell45
  · exact fast03Shell46
  · exact fast03Shell47
  · exact fast03Shell48
  · exact fast03Shell49
  · exact fast03Shell50
  · exact fast03Shell51
  · exact fast03Shell52
  · exact fast03Shell53
  · exact fast03Shell54
  · exact fast03Shell55
  · exact fast03Shell56
  · exact fast03Shell57
  · exact fast03Shell58
  · exact fast03Shell59
  · exact fast03Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert03 : endpointGuard 0 1 true := by
  have h := endpointSum_eq_table 0 9949 qD fast03Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 1 true = 9949 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro i hi
  have h (b : Bool) : A263979Quadrature.endpointGuard 0 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 0 i b).mp
    have ih : i=0 ∨ i=1 := by
      have e : i.val = 0 ∨ i.val = 1 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert00
    · exact A263979EndpointRuntime.endpointCert01
    · exact A263979EndpointRuntime.endpointCert02
    · exact A263979EndpointRuntime.endpointCert03
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 0 i h
